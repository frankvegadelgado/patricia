module

public import Mathlib

@[expose] public section

/-!
# MAX-CUT and unconstrained maximum-weight vertex cover with independence edges on bipartite graphs

A graph is a list of edges between vertices, and a vertex is a bit string. An instance of MAX-CUT
is a list of edges without loops and a number `k`. An instance of the cover problem is a list of
vertex weights, a list of ordinary edges (at least one endpoint selected), a list of independence
edges (exactly one endpoint selected) and a bound `k` on the total weight of the selected vertices.
-/

namespace Patricia

/-- Vertices are bit strings. -/
abbrev Variable := List Bool

/-- An edge between two vertices. -/
abbrev Edge := Variable × Variable

/-- No edge is a loop. -/
def NoLoops (edges : List Edge) : Prop := ∀ e ∈ edges, e.1 ≠ e.2

/-- The number of edges with exactly one endpoint in `S`. -/
def cutSize (edges : List Edge) (S : Finset Variable) : Nat :=
  (edges.filter (fun e => decide (¬ (e.1 ∈ S ↔ e.2 ∈ S)))).length

/-- An instance of the cover problem. -/
structure CoverInstance where
  weight : List (Variable × Nat)
  edges : List Edge
  indep : List Edge
  bound : Nat

/-- The total weight of the vertices of `S`. -/
def CoverInstance.weightOf (I : CoverInstance) (S : Finset Variable) : Nat :=
  ((I.weight.filter (fun p => decide (p.1 ∈ S))).map Prod.snd).sum

/-- `S` is a feasible selection: every ordinary edge has an endpoint in `S` and every independence
edge has exactly one endpoint in `S`. -/
def CoverInstance.Feasible (I : CoverInstance) (S : Finset Variable) : Prop :=
  (∀ e ∈ I.edges, e.1 ∈ S ∨ e.2 ∈ S) ∧ (∀ e ∈ I.indep, ¬ (e.1 ∈ S ↔ e.2 ∈ S))

/-- The graph of the ordinary and independence edges is bipartite: some two-colouring gives
different colours to the endpoints of every edge. -/
def CoverInstance.Bipartite (I : CoverInstance) : Prop :=
  ∃ colour : Variable → Bool,
    (∀ e ∈ I.edges, colour e.1 ≠ colour e.2) ∧ (∀ e ∈ I.indep, colour e.1 ≠ colour e.2)

/-! ### Encoding -/

/-- A vertex is a sequence of pairs `1 b` for its bits followed by a terminating `0`. -/
def encodeVar (var : Variable) : List Bool :=
  var.flatMap (fun bit => [true, bit]) ++ [false]

/-- A natural number in unary, terminated by `0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- The endpoints of an edge. -/
def edgeVars (e : Edge) : List Variable := [e.1, e.2]

/-- The encoding of a MAX-CUT instance: the number `c` followed by the endpoints of the edges, each
vertex encoded by `encodeVar`. -/
def encodeCutInstance (edges : List Edge) (c : Nat) : List Bool :=
  encodeNat c ++ (edges.flatMap edgeVars).flatMap encodeVar

/-- The encoding of a cover instance: the bound and the three list lengths in unary, then the
vertices of the weights (each followed by its weight as a string of ones), the edges and the
independence edges, each vertex encoded by `encodeVar`. -/
def encodeCover (I : CoverInstance) : List Bool :=
  encodeNat I.bound ++ encodeNat I.weight.length ++ encodeNat I.edges.length ++
    encodeNat I.indep.length ++
    ((I.weight.flatMap (fun p => [p.1, List.replicate p.2 true])) ++
      I.edges.flatMap edgeVars ++ I.indep.flatMap edgeVars).flatMap encodeVar

/-- MAX-CUT: a list of edges without loops and a number `c` such that some set of vertices has at
least `c` edges with exactly one endpoint in it. -/
def maxCutLang : Set (List Bool) :=
  {bits | ∃ (edges : List Edge) (c : Nat), encodeCutInstance edges c = bits ∧ NoLoops edges ∧
    ∃ S : Finset Variable, c ≤ cutSize edges S}

/-- Unconstrained maximum-weight vertex cover with independence edges on bipartite graphs: a cover
instance whose graph is bipartite and for which some feasible selection has weight at least the
bound. -/
def bipCoverLang : Set (List Bool) :=
  {bits | ∃ I : CoverInstance, encodeCover I = bits ∧ I.Bipartite ∧
    ∃ S : Finset Variable, I.Feasible S ∧ I.bound ≤ I.weightOf S}

/-! ### Complexity classes on bit strings -/

abbrev Bits := List Bool

def bitStringEncoding : Bits → List Bool := id

def boolEncoding : Bool → List Bool := fun bit => [bit]

def InP (language : Set Bits) : Prop :=
  ∃ decide : Bits → Bool, (∀ input, decide input = true ↔ input ∈ language) ∧
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding decide)

def pairBits (input witness : Bits) : Bits :=
  input.flatMap (fun bit => [true, bit]) ++ [false] ++ witness

def InNP (language : Set Bits) : Prop :=
  ∃ (verifier : Set Bits) (bound : Polynomial ℕ), InP verifier ∧
    ∀ input, input ∈ language ↔
      ∃ witness : Bits, witness.length ≤ bound.eval input.length ∧ pairBits input witness ∈ verifier

def PolyTimeManyOneReduces (source target : Set Bits) : Prop :=
  ∃ reduce : Bits → Bits, (∀ input, input ∈ source ↔ reduce input ∈ target) ∧
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding reduce)

def NPComplete (language : Set Bits) : Prop :=
  InNP language ∧ ∀ source : Set Bits, InNP source → PolyTimeManyOneReduces source language

/-! ### The encoding is injective -/

theorem encodeNat_append_inj : ∀ {k k' : Nat} {r r' : List Bool},
    encodeNat k ++ r = encodeNat k' ++ r' → k = k' ∧ r = r'
  | 0, 0, r, r', h => by simpa [encodeNat] using h
  | 0, k' + 1, r, r', h => by simp [encodeNat, List.replicate_succ] at h
  | k + 1, 0, r, r', h => by simp [encodeNat, List.replicate_succ] at h
  | k + 1, k' + 1, r, r', h => by
    simp only [encodeNat, List.replicate_succ, List.cons_append, List.cons.injEq,
      true_and] at h
    have := encodeNat_append_inj (k := k) (k' := k') (r := r) (r' := r') (by
      simpa [encodeNat] using h)
    obtain ⟨h1, h2⟩ := this
    subst h1
    exact ⟨rfl, h2⟩

theorem encodeVar_append_inj : ∀ {v v' : Variable} {r r' : List Bool},
    encodeVar v ++ r = encodeVar v' ++ r' → v = v' ∧ r = r'
  | [], [], r, r', h => by simpa [encodeVar] using h
  | [], b :: t, r, r', h => by simp [encodeVar] at h
  | b :: t, [], r, r', h => by simp [encodeVar] at h
  | b :: t, b' :: t', r, r', h => by
    simp only [encodeVar, List.flatMap_cons, List.cons_append, List.cons.injEq,
      true_and] at h
    obtain ⟨hb, h⟩ := h
    have := encodeVar_append_inj (v := t) (v' := t') (r := r) (r' := r') (by
      simpa [encodeVar, List.append_assoc] using h)
    obtain ⟨h1, h2⟩ := this
    subst hb; subst h1
    exact ⟨rfl, h2⟩

theorem one_le_encodeVar_length (v : Variable) : 1 ≤ (encodeVar v).length := by
  simp [encodeVar]

theorem flatMap_encodeVar_inj : ∀ {vs vs' : List Variable},
    vs.flatMap encodeVar = vs'.flatMap encodeVar → vs = vs'
  | [], [], _ => rfl
  | [], v :: t, h => by
    have := one_le_encodeVar_length v
    simp at h
    simp [encodeVar] at h
  | v :: t, [], h => by simp [encodeVar] at h
  | v :: t, v' :: t', h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := encodeVar_append_inj h
    subst h1
    rw [flatMap_encodeVar_inj h2]

theorem edgeVars_inj {e e' : Edge} (h : edgeVars e = edgeVars e') : e = e' := by
  obtain ⟨u, v⟩ := e
  obtain ⟨u', v'⟩ := e'
  simp only [edgeVars, List.cons.injEq, and_true] at h
  obtain ⟨hu, hv⟩ := h
  subst hu; subst hv; rfl

theorem flatMap_edgeVars_inj : ∀ {L L' : List Edge},
    L.flatMap edgeVars = L'.flatMap edgeVars → L = L'
  | [], [], _ => rfl
  | [], t :: L', h => by simp [edgeVars] at h
  | t :: L, [], h => by simp [edgeVars] at h
  | t :: L, t' :: L', h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [edgeVars])
    rw [edgeVars_inj h1, flatMap_edgeVars_inj h2]

theorem encodeCutInstance_inj {L L' : List Edge} {c c' : Nat}
    (h : encodeCutInstance L c = encodeCutInstance L' c') : L = L' ∧ c = c' := by
  obtain ⟨hc, he⟩ := encodeNat_append_inj h
  exact ⟨flatMap_edgeVars_inj (flatMap_encodeVar_inj he), hc⟩

end Patricia


/-!
# Cited results and the main theorem

Polynomial running time is not modelled, so the facts about Turing machines enter as explicit
hypotheses. Nothing is assumed as an axiom.

* `SourceNPComplete`: MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976).
* `ReducesToBipCover`: MAX-CUT reduces in polynomial time to unconstrained maximum-weight vertex cover with
  independence edges on bipartite graphs.
* `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time
  decider is a polynomial-time decider.
* `PSubNP`: every language in P belongs to NP.
* `BipCoverInP`: unconstrained maximum-weight vertex cover with independence edges on bipartite graphs is solvable
  in polynomial time (Theorem `thm:bipP` of the paper, by a minimum cut, Ford and Fulkerson 1962, Picard 1976).
-/

namespace Patricia

/-- MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976). -/
def SourceNPComplete : Prop := NPComplete maxCutLang

/-- Hypothesis: MAX-CUT reduces in polynomial time to unconstrained maximum-weight vertex cover with
independence edges on bipartite graphs. -/
def ReducesToBipCover : Prop := PolyTimeManyOneReduces maxCutLang bipCoverLang

/-- Composition of a polynomial-time map with a polynomial-time decider. -/
def CompPolyTimeBool : Prop :=
  ∀ (f : Bits → Bits) (g : Bits → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding (g ∘ f))

/-- Every language in P belongs to NP. -/
def PSubNP : Prop := ∀ language : Set Bits, InP language → InNP language

/-- Unconstrained maximum-weight vertex cover with independence edges on bipartite graphs is solvable in
polynomial time. -/
def BipCoverInP : Prop := InP bipCoverLang

/-- If MAX-CUT reduces in polynomial time to unconstrained maximum-weight vertex cover with independence edges
on bipartite graphs, and that problem is solvable in polynomial time, then P = NP. -/
theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP) (hNPC : SourceNPComplete)
    (hred : ReducesToBipCover) (hP : BipCoverInP) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} := by
  ext L
  constructor
  · exact hsub L
  · intro hL
    obtain ⟨r, hr, hrp⟩ := hNPC.2 L hL
    obtain ⟨s, hs, hsp⟩ := hred
    obtain ⟨d, hd, hdp⟩ := hP
    exact ⟨(d ∘ s) ∘ r, fun i => (hd (s (r i))).trans ((hs (r i)).symm.trans (hr i).symm),
      hc r (d ∘ s) hrp (hc s d hsp hdp)⟩

end Patricia

namespace Patricia.Public

theorem p_eq_np (hc : CompPolyTimeBool) (hsub : PSubNP) (hNPC : SourceNPComplete)
    (hred : ReducesToBipCover) (hP : BipCoverInP) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} :=
  Patricia.p_eq_np hc hsub hNPC hred hP

end Patricia.Public
