module

public import Mathlib

@[expose] public section
/-!
# MAX-CUT and monotone MAX-2SAT as languages of bit strings

A variable is a bit string. An instance is a threshold `k` and a list of triples `(s, u, v)`.
For MAX-CUT the triple `(true, u, v)` is the edge `{u, v}` and the instance asks for a
partition of the vertices in which at least `k` edges cross. For monotone MAX-2SAT the triple
`(true, u, v)` is the clause `(u ∨ v)`, the triple `(false, u, v)` is the clause `(¬u ∨ ¬v)`,
and the instance asks for an assignment satisfying at least `k` clauses.
-/

namespace Patricia

/-- Variable identifiers (vertices of the graph, variables of the formula) are bit strings. -/
abbrev Variable := List Bool

/-- A sign and two variables. -/
abbrev Triple := Bool × Variable × Variable

/-- An edge of a graph. -/
abbrev Edge := Variable × Variable

/-- The number of edges whose endpoints lie on different sides of `side`. -/
def cutSize (side : Variable → Bool) (edges : List Edge) : ℕ :=
  edges.countP (fun e => side e.1 != side e.2)

/-- The clause `(u ∨ v)` for the sign `true` and `(¬u ∨ ¬v)` for the sign `false`. -/
def clauseSat (assignment : Variable → Bool) (clause : Triple) : Bool :=
  if clause.1 then assignment clause.2.1 || assignment clause.2.2
  else !assignment clause.2.1 || !assignment clause.2.2

/-- The number of satisfied clauses. -/
def satCount (assignment : Variable → Bool) (clauses : List Triple) : ℕ :=
  clauses.countP (clauseSat assignment)

/-- An edge as a triple. -/
def edgeTriple (e : Edge) : Triple := (true, e.1, e.2)

/-! ### Encoding -/

/-- A variable is a sequence of pairs `1 b` for its bits followed by a terminating `0`. -/
def encodeVar (var : Variable) : List Bool :=
  var.flatMap (fun bit => [true, bit]) ++ [false]

/-- A sign as a variable. -/
def signVar (sign : Bool) : Variable := if sign then [true] else []

/-- The three variables of a triple. -/
def tripleVars (t : Triple) : List Variable := [signVar t.1, t.2.1, t.2.2]

/-- The encoding of the threshold `k` in unary followed by the triples. -/
def encodeInstance (k : ℕ) (triples : List Triple) : List Bool :=
  (List.replicate k true :: triples.flatMap tripleVars).flatMap encodeVar

/-- MAX-CUT: there is a partition of the vertices in which at least `k` edges cross. -/
def maxCutLang : Set (List Bool) :=
  {bits | ∃ (k : ℕ) (edges : List Edge), encodeInstance k (edges.map edgeTriple) = bits ∧
    ∃ side : Variable → Bool, k ≤ cutSize side edges}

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

theorem tripleVars_inj {t t' : Triple} (h : tripleVars t = tripleVars t') : t = t' := by
  obtain ⟨s, u, v⟩ := t
  obtain ⟨s', u', v'⟩ := t'
  simp only [tripleVars, List.cons.injEq, and_true] at h
  obtain ⟨hs, hu, hv⟩ := h
  have : s = s' := by
    cases s <;> cases s' <;> simp [signVar] at hs ⊢
  subst this; subst hu; subst hv; rfl

theorem flatMap_tripleVars_inj : ∀ {L L' : List Triple},
    L.flatMap tripleVars = L'.flatMap tripleVars → L = L'
  | [], [], _ => rfl
  | [], t :: L', h => by simp [tripleVars] at h
  | t :: L, [], h => by simp [tripleVars] at h
  | t :: L, t' :: L', h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [tripleVars])
    rw [tripleVars_inj h1, flatMap_tripleVars_inj h2]

theorem encodeInstance_inj {k k' : ℕ} {L L' : List Triple}
    (h : encodeInstance k L = encodeInstance k' L') : k = k' ∧ L = L' := by
  have h1 := flatMap_encodeVar_inj h
  simp only [List.cons.injEq] at h1
  obtain ⟨hk, hL⟩ := h1
  refine ⟨?_, flatMap_tripleVars_inj hL⟩
  simpa using congrArg List.length hk

end Patricia

/-!
# The reduction from MAX-CUT to the monotone MAX-2SAT family of edge clauses

Every edge `{u, v}` of the graph gives the two clauses `(u ∨ v)` and `(¬u ∨ ¬v)`. If `u` and `v`
are on different sides, both clauses are satisfied; otherwise exactly one is. So a partition with
`k` crossing edges satisfies `|E| + k` clauses.
-/

namespace Patricia

/-- The two clauses `(u ∨ v)` and `(¬u ∨ ¬v)` of every edge. -/
def reduceClauses (edges : List Edge) : List Triple :=
  edges.flatMap (fun e => [(true, e.1, e.2), (false, e.1, e.2)])

/-- The family of monotone MAX-2SAT instances created by the reduction: the clauses are
`reduceClauses edges` for a graph `edges`, and there is an assignment satisfying at least `m`
of them. -/
def edgeClauseLang : Set (List Bool) :=
  {bits | ∃ (m : ℕ) (edges : List Edge), encodeInstance m (reduceClauses edges) = bits ∧
    ∃ assignment : Variable → Bool, m ≤ satCount assignment (reduceClauses edges)}

/-- The two clauses of an edge satisfy `1 +` one more if the endpoints are on different sides. -/
theorem edge_count (assignment : Variable → Bool) (e : Edge) :
    satCount assignment [(true, e.1, e.2), (false, e.1, e.2)] =
      1 + (if assignment e.1 != assignment e.2 then 1 else 0) := by
  simp only [satCount, clauseSat, List.countP_cons, List.countP_nil]
  cases assignment e.1 <;> cases assignment e.2 <;> simp

/-- A partition with `c` crossing edges satisfies exactly `|E| + c` clauses. -/
theorem satCount_reduceClauses (assignment : Variable → Bool) (edges : List Edge) :
    satCount assignment (reduceClauses edges) = edges.length + cutSize assignment edges := by
  induction edges with
  | nil => simp [reduceClauses, satCount, cutSize]
  | cons e t ih =>
    have h1 : reduceClauses (e :: t) =
        [(true, e.1, e.2), (false, e.1, e.2)] ++ reduceClauses t := by
      simp [reduceClauses]
    have hE := edge_count assignment e
    unfold satCount at ih hE ⊢
    rw [h1, List.countP_append, ih, hE]
    simp only [cutSize, List.countP_cons, List.length_cons]
    split_ifs <;> omega

/-- The instance `(|E| + k, clauses)` is satisfiable exactly when some partition has at least `k`
crossing edges. -/
theorem reduce_correct (k : ℕ) (edges : List Edge) :
    (∃ side : Variable → Bool, k ≤ cutSize side edges) ↔
      ∃ assignment : Variable → Bool,
        edges.length + k ≤ satCount assignment (reduceClauses edges) := by
  constructor
  · rintro ⟨side, h⟩
    exact ⟨side, by rw [satCount_reduceClauses]; omega⟩
  · rintro ⟨assignment, h⟩
    exact ⟨assignment, by rw [satCount_reduceClauses] at h; omega⟩

open Classical in
/-- The reduction on bit strings: decode an instance of MAX-CUT, if there is one, and map it to
the instance `(|E| + k, reduceClauses E)` of the family. Other inputs go to the instance
`(1, [])`, which has no satisfying assignment. -/
noncomputable def reduceBits (bits : List Bool) : List Bool :=
  if h : ∃ (k : ℕ) (edges : List Edge), encodeInstance k (edges.map edgeTriple) = bits then
    encodeInstance (h.choose_spec.choose.length + h.choose) (reduceClauses h.choose_spec.choose)
  else encodeInstance 1 []

theorem edgeTriple_injective : Function.Injective edgeTriple := by
  intro e e' h
  simpa [edgeTriple, Prod.ext_iff] using h

/-- MAX-CUT reduces to the family of edge clauses by `reduceBits`. -/
theorem reduceBits_iff (bits : List Bool) :
    bits ∈ maxCutLang ↔ reduceBits bits ∈ edgeClauseLang := by
  classical
  by_cases h : ∃ (k : ℕ) (edges : List Edge), encodeInstance k (edges.map edgeTriple) = bits
  · have hr : reduceBits bits = encodeInstance (h.choose_spec.choose.length + h.choose)
        (reduceClauses h.choose_spec.choose) := by simp [reduceBits, h]
    have hc := h.choose_spec.choose_spec
    constructor
    · rintro ⟨k, edges, he, hs⟩
      have hinj := encodeInstance_inj (he.trans hc.symm)
      obtain ⟨rfl, hm⟩ := hinj
      have hm' := (List.map_injective_iff.2 edgeTriple_injective) hm
      subst hm'
      rw [hr]
      exact ⟨_, _, rfl, (reduce_correct _ _).1 hs⟩
    · rintro ⟨m, E, he, σ, hs⟩
      rw [hr] at he
      obtain ⟨hm, hE⟩ := encodeInstance_inj he
      refine ⟨h.choose, h.choose_spec.choose, hc, ?_⟩
      rw [reduce_correct]
      refine ⟨σ, ?_⟩
      rw [← hE, ← hm]
      exact hs
  · have hr : reduceBits bits = encodeInstance 1 [] := by simp [reduceBits, h]
    constructor
    · rintro ⟨k, edges, he, _⟩
      exact absurd ⟨k, edges, he⟩ h
    · rintro ⟨m, E, he, σ, hs⟩
      rw [hr] at he
      obtain ⟨hm, hE⟩ := encodeInstance_inj he
      rw [hE] at hs
      simp [satCount] at hs
      omega

end Patricia

/-!
# Cited results and the main theorem

Polynomial running time is not modelled, so the facts about Turing machines enter as explicit
hypotheses. Nothing is assumed as an axiom.

* `SourceNPComplete`: MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976).
* `ReductionPolyTime`: the reduction `reduceBits` is computable in polynomial time.
* `CompPolyTime`: the composition of two polynomial-time computable maps is polynomial-time
  computable.
* `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time
  decider is a polynomial-time decider.
* `PSubNP`: every language in P belongs to NP.
-/

namespace Patricia

/-- MAX-CUT is NP-complete (Garey, Johnson and Stockmeyer 1976). -/
def SourceNPComplete : Prop := NPComplete maxCutLang

/-- The map `reduceBits` is computable in polynomial time. -/
def ReductionPolyTime : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding reduceBits)

/-- Composition of two polynomial-time computable maps. -/
def CompPolyTime : Prop :=
  ∀ f g : Bits → Bits,
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding (g ∘ f))

/-- Composition of a polynomial-time map with a polynomial-time decider. -/
def CompPolyTimeBool : Prop :=
  ∀ (f : Bits → Bits) (g : Bits → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding (g ∘ f))

/-- Every language in P is in NP. -/
def PSubNP : Prop := ∀ language : Set Bits, InP language → InNP language

/-- If the monotone MAX-2SAT family `edgeClauseLang` created by the reduction is solvable in
polynomial time, then P = NP. -/
theorem p_eq_np (hcomp : CompPolyTime) (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hR : ReductionPolyTime) (hP : InP edgeClauseLang) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} := by
  ext L
  constructor
  · exact hsub L
  · intro hL
    obtain ⟨r, hr, hrp⟩ := hNPC.2 L hL
    obtain ⟨d, hd, hdp⟩ := hP
    have hrp' := hcomp r reduceBits hrp hR
    refine ⟨d ∘ (reduceBits ∘ r), fun i => ?_, hc _ d hrp' hdp⟩
    exact ((hd (reduceBits (r i))).trans (reduceBits_iff (r i)).symm).trans (hr i).symm

end Patricia

/-!
# Bipartite graphs with normal edges and independence edges

A bipartite graph has two kinds of edges. On a normal edge `uv` at least one endpoint is true
(`x u + x v ≥ 1`). On an independence edge `uv` exactly one endpoint is true (`x u + x v = 1`).
The linear program over the reals with `0 ≤ x ≤ 1` has an integral optimum: from every feasible
real point a feasible `0/1` point of no larger cost is obtained by rounding steps, and every step
makes at least one more coordinate integral.
-/

namespace Patricia

section Bipartite

variable {V : Type} [Fintype V]

/-- Feasible points of the linear program for normal edges `N` and independence edges `I`. -/
structure BipFeasible (N I : V → V → Prop) (x : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ x v
  le_one : ∀ v, x v ≤ 1
  normal : ∀ u v, N u v → 1 ≤ x u + x v
  indep : ∀ u v, I u v → x u + x v = 1

open Classical in
/-- The coordinates that are not integral. -/
noncomputable def frac (x : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => 0 < x v ∧ x v < 1)

open Classical in
theorem mem_frac (x : V → ℝ) (v : V) : v ∈ frac x ↔ 0 < x v ∧ x v < 1 := by
  simp [frac]

/-- One rounding step: a feasible point with a non-integral coordinate is replaced by a feasible
point of no larger cost with fewer non-integral coordinates. -/
theorem bip_step (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x) (hF : (frac x).Nonempty) :
    ∃ x' : V → ℝ, BipFeasible N I x' ∧ ∑ v, w v * x' v ≤ ∑ v, w v * x v ∧
      (frac x').card < (frac x).card := by
  classical
  have hsum : ∀ s : ℝ, ∑ v ∈ frac x, w v * (if side v then s else -s) =
      s * ∑ v ∈ frac x, w v * (if side v then (1:ℝ) else -1) := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases side v <;> simp <;> ring
  obtain ⟨s, hs, hc⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∑ v ∈ frac x, w v * (if side v then s else -s) ≤ 0 := by
    by_cases h : ∑ v ∈ frac x, w v * (if side v then (1:ℝ) else -1) ≤ 0
    · exact ⟨1, Or.inl rfl, by rw [hsum]; linarith⟩
    · exact ⟨-1, Or.inr rfl, by rw [hsum]; linarith⟩
  let e : V → ℝ := fun v => if v ∈ frac x then (if side v then s else -s) else 0
  have he : ∀ v ∈ frac x, e v = 1 ∨ e v = -1 := by
    intro v hv
    simp only [e, hv, if_true]
    rcases hs with rfl | rfl <;> cases side v <;> simp
  have he0 : ∀ v, v ∉ frac x → e v = 0 := by
    intro v hv; simp [e, hv]
  let g : V → ℝ := fun v => if 0 < e v then 1 - x v else x v
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image (frac x) g hF
  have hgpos : ∀ v ∈ frac x, 0 < g v := by
    intro v hv
    have := (mem_frac x v).1 hv
    simp only [g]; split_ifs <;> linarith [this.1, this.2]
  set t := g v0 with ht
  have htpos : 0 < t := hgpos v0 hv0
  have hbounds : ∀ u ∈ frac x, 0 ≤ x u + t * e u ∧ x u + t * e u ≤ 1 := by
    intro u hu
    have hu' := (mem_frac x u).1 hu
    have hle : t ≤ g u := hmin u hu
    rcases he u hu with h1 | h1
    · have : g u = 1 - x u := by simp [g, h1]
      rw [h1]; constructor <;> nlinarith [hu'.1, hu'.2]
    · have : g u = x u := by simp [g, h1]
      rw [h1]; constructor <;> nlinarith [hu'.1, hu'.2]
  have hend : (0 : ℝ) = x v0 + t * e v0 ∨ x v0 + t * e v0 = 1 := by
    rcases he v0 hv0 with h1 | h1
    · right
      have : g v0 = 1 - x v0 := by simp [g, h1]
      rw [h1]; linarith
    · left
      have : g v0 = x v0 := by simp [g, h1]
      rw [h1]; linarith
  have key : ∀ a b : V, 1 ≤ x a + x b → a ∈ frac x → b ∉ frac x → x b = 1 := by
    intro a b hab ha hb'
    have ha' := (mem_frac x a).1 ha
    have hb0 := hx.nonneg b
    have hb1 := hx.le_one b
    have : ¬ (0 < x b ∧ x b < 1) := fun h => hb' ((mem_frac x b).2 h)
    by_contra hne
    have : x b = 0 := by
      by_contra h0
      exact this ⟨lt_of_le_of_ne hb0 (Ne.symm h0), lt_of_le_of_ne hb1 hne⟩
    linarith [ha'.2]
  have key2 : ∀ a b : V, x a + x b = 1 → a ∈ frac x → b ∉ frac x → False := by
    intro a b hab ha hb'
    have h := key a b (by linarith) ha hb'
    have := (mem_frac x a).1 ha
    linarith [this.1]
  refine ⟨fun v => x v + t * e v, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ frac x
    · exact (hbounds v hv).1
    · simp [he0 v hv, hx.nonneg v]
  · intro v
    by_cases hv : v ∈ frac x
    · exact (hbounds v hv).2
    · simp [he0 v hv, hx.le_one v]
  · intro u v huv
    have hn := hx.normal u v huv
    by_cases hu : u ∈ frac x <;> by_cases hv : v ∈ frac x
    · have hsd := hb u v (Or.inl huv)
      have : e u + e v = 0 := by
        simp only [e, hu, hv, if_true]
        cases hs1 : side u <;> cases hs2 : side v <;> simp_all
      nlinarith
    · have h1 := key u v hn hu hv
      have := (hbounds u hu).1
      simp only [he0 v hv, mul_zero, add_zero, h1]; linarith
    · have h1 := key v u (by linarith) hv hu
      have := (hbounds v hv).1
      simp only [he0 u hu, mul_zero, add_zero, h1]; linarith
    · simp [he0 u hu, he0 v hv, hn]
  · intro u v huv
    have hn := hx.indep u v huv
    by_cases hu : u ∈ frac x <;> by_cases hv : v ∈ frac x
    · have hsd := hb u v (Or.inr huv)
      have : e u + e v = 0 := by
        simp only [e, hu, hv, if_true]
        cases hs1 : side u <;> cases hs2 : side v <;> simp_all
      nlinarith
    · exact (key2 u v hn hu hv).elim
    · exact (key2 v u (by linarith) hv hu).elim
    · simp [he0 u hu, he0 v hv, hn]
  · have hcost : ∑ v, w v * (x v + t * e v) = ∑ v, w v * x v + t * ∑ v, w v * e v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have hE : ∑ v, w v * e v = ∑ v ∈ frac x, w v * (if side v then s else -s) := by
      rw [← Finset.sum_subset (Finset.subset_univ (frac x))]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [e, hv]
      · intro v _ hv
        simp [he0 v hv]
    rw [hcost, hE]
    nlinarith
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨v0, hv0, ?_⟩
      rw [mem_frac]
      rintro ⟨h1, h2⟩
      rcases hend with h | h <;> linarith
    · intro v hv
      rw [mem_frac] at hv
      by_contra hn
      simp [he0 v hn] at hv
      exact hn ((mem_frac x v).2 hv)

/-- Rounding: a feasible real point is replaced by a feasible `0/1` point of no larger cost. -/
theorem bip_round (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w : V → ℝ) :
    ∀ (n : ℕ) (x : V → ℝ), BipFeasible N I x → (frac x).card = n →
      ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
        ∑ v, w v * (if y v then (1:ℝ) else 0) ≤ ∑ v, w v * x v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    by_cases hF : (frac x).Nonempty
    · obtain ⟨x', hx', hc, hlt⟩ := bip_step N I side hb w x hx hF
      obtain ⟨y, hy, hyc⟩ := ih _ (hn ▸ hlt) x' hx' rfl
      exact ⟨y, hy, hyc.trans hc⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      have hxy : ∀ v, (if decide (0 < x v) = true then (1:ℝ) else 0) = x v := by
        intro v
        have : ¬ (0 < x v ∧ x v < 1) := fun h => by
          have : v ∈ frac x := (mem_frac x v).2 h
          simp [hF] at this
        by_cases h0 : 0 < x v
        · have : x v = 1 := le_antisymm (hx.le_one v) (not_lt.1 fun h => this ⟨h0, h⟩)
          simp [this]
        · have : x v = 0 := le_antisymm (not_lt.1 h0) (hx.nonneg v)
          simp [this]
      have hfun : (fun v => if decide (0 < x v) = true then (1:ℝ) else 0) = x :=
        funext hxy
      refine ⟨fun v => decide (0 < x v), ?_, ?_⟩
      · rw [hfun]; exact hx
      · exact le_of_eq (Finset.sum_congr rfl fun v _ => by rw [hxy v])

/-- The linear program is integral: every feasible real point is dominated in cost by a feasible
`0/1` point. -/
theorem bipartite_lp_integral (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) ≤ ∑ v, w v * x v :=
  bip_round N I side hb w _ x hx rfl

/-- The optimum of the linear program is attained by a `0/1` point. -/
theorem bipartite_lp_optimal_integral (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x)
    (hopt : ∀ x' : V → ℝ, BipFeasible N I x' → ∑ v, w v * x v ≤ ∑ v, w v * x' v) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) = ∑ v, w v * x v := by
  obtain ⟨y, hy, hc⟩ := bipartite_lp_integral N I side hb w x hx
  exact ⟨y, hy, le_antisymm hc (hopt _ hy)⟩

end Bipartite

end Patricia

/-!
# Minimum vertex cover with independence edges encodes MAX-CUT

A graph is given by an orientation of its edges: every edge `e` has a tail `tail e` and a head
`head e`. For every edge `e` there is a path `a e - b e - c e` of normal edges with weights
`1, 2, 1`. The vertex `a e` represents `¬ x (tail e)` and the vertex `c e` represents
`x (head e)`: an independence edge joins `a e` and `c f` whenever `tail e = head f`. Every vertex
that is incident to an edge has an incoming and an outgoing edge, so all the vertices that
represent the same variable are tied together.

A selection of cost at most `k` exists if and only if some partition has at least `3 |E| - k`
crossing edges.
-/

namespace Patricia

section CoverGadget

variable {V ι : Type} [Fintype ι]

/-- Feasible selections: the two normal edges of every path are covered, and exactly one of the
endpoints of every independence edge is selected. -/
structure GadgetFeasible (tail head : ι → V) (a b c : ι → Bool) : Prop where
  cover1 : ∀ e, a e = true ∨ b e = true
  cover2 : ∀ e, b e = true ∨ c e = true
  indep : ∀ e f, tail e = head f → a e ≠ c f

/-- The weights are `1, 2, 1` on the three vertices of every path. -/
def gadgetCost (a b c : ι → Bool) : ℕ :=
  ∑ e, ((a e).toNat + 2 * (b e).toNat + (c e).toNat)

/-- The number of edges whose endpoints are on the same side. -/
def eqCount (tail head : ι → V) (σ : V → Bool) : ℕ :=
  ∑ e, if σ (tail e) = σ (head e) then 1 else 0

/-- The number of edges that cross the cut. -/
def cutCount (tail head : ι → V) (σ : V → Bool) : ℕ :=
  ∑ e, if σ (tail e) = σ (head e) then 0 else 1

theorem eqCount_add_cutCount (tail head : ι → V) (σ : V → Bool) :
    eqCount tail head σ + cutCount tail head σ = Fintype.card ι := by
  unfold eqCount cutCount
  rw [← Finset.sum_add_distrib]
  have : ∀ e : ι, ((if σ (tail e) = σ (head e) then 1 else 0) +
      (if σ (tail e) = σ (head e) then 0 else 1)) = 1 := by
    intro e; split_ifs <;> simp
  simp [this]

/-- The literal vertices are consistent: from a feasible selection, a partition with
`a e = ¬ σ (tail e)` and `c e = σ (head e)`. -/
theorem gadget_partition (tail head : ι → V) (a b c : ι → Bool)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e)
    (hf : GadgetFeasible tail head a b c) :
    ∃ σ : V → Bool, (∀ e, a e = !σ (tail e)) ∧ (∀ e, c e = σ (head e)) := by
  classical
  let σ : V → Bool := fun u =>
    if h : ∃ e, tail e = u then !a h.choose else
      if h2 : ∃ f, head f = u then c h2.choose else false
  have ha : ∀ e, a e = !σ (tail e) := by
    intro e
    have h : ∃ e', tail e' = tail e := ⟨e, rfl⟩
    have hσ : σ (tail e) = !a h.choose := by simp only [σ, dif_pos h]
    obtain ⟨f, hf'⟩ := hin e
    have h1 := hf.indep e f hf'.symm
    have h2 := hf.indep h.choose f (h.choose_spec.trans hf'.symm)
    rw [hσ]
    cases hae : a e <;> cases hac : a h.choose <;> cases hcf : c f <;> simp_all
  refine ⟨σ, ha, fun f => ?_⟩
  obtain ⟨e, he⟩ := hout f
  have h1 := hf.indep e f he
  have h2 := ha e
  rw [he] at h2
  have h3 : σ (head f) = !a e := by rw [h2]; exact (Bool.not_not _).symm
  rw [h3]
  revert h1
  generalize a e = p
  generalize c f = q
  cases p <;> cases q <;> decide

/-- Every selection of cost at most `k` gives a partition with `2 |E| + eqCount ≤ k`. -/
theorem gadget_cost_lower (tail head : ι → V) (a b c : ι → Bool)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e)
    (hf : GadgetFeasible tail head a b c) :
    ∃ σ : V → Bool, 2 * Fintype.card ι + eqCount tail head σ ≤ gadgetCost a b c := by
  obtain ⟨σ, ha, hc⟩ := gadget_partition tail head a b c hin hout hf
  refine ⟨σ, ?_⟩
  have hsum : 2 * Fintype.card ι + eqCount tail head σ =
      ∑ e, (2 + if σ (tail e) = σ (head e) then 1 else 0) := by
    simp [eqCount, Finset.sum_add_distrib, mul_comm]
  rw [hsum, gadgetCost]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 := hf.cover1 e
  have h2 := hf.cover2 e
  rw [ha e] at h1 ⊢
  rw [hc e] at h2 ⊢
  cases hs : σ (tail e) <;> cases ht : σ (head e) <;> cases hb : b e <;> simp_all

/-- Every partition gives a feasible selection of cost `2 |E| + eqCount`. -/
theorem gadget_of_partition (tail head : ι → V) (σ : V → Bool) :
    ∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧
      gadgetCost a b c = 2 * Fintype.card ι + eqCount tail head σ := by
  refine ⟨fun e => !σ (tail e), fun e => !(!σ (tail e) && σ (head e)), fun e => σ (head e),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e; cases σ (tail e) <;> cases σ (head e) <;> simp
  · intro e; cases σ (tail e) <;> cases σ (head e) <;> simp
  · intro e f h
    rw [h]
    cases σ (head f) <;> simp
  · have hsum : 2 * Fintype.card ι + eqCount tail head σ =
        ∑ e, (2 + if σ (tail e) = σ (head e) then 1 else 0) := by
      simp [eqCount, Finset.sum_add_distrib, mul_comm]
    rw [hsum, gadgetCost]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases σ (tail e) <;> cases σ (head e) <;> simp

/-- A selection of cost at most `k` exists if and only if some partition has `2 |E|` plus the
number of uncut edges at most `k`. -/
theorem gadget_iff (tail head : ι → V)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e) (k : ℕ) :
    (∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧ gadgetCost a b c ≤ k) ↔
      ∃ σ : V → Bool, 2 * Fintype.card ι + eqCount tail head σ ≤ k := by
  constructor
  · rintro ⟨a, b, c, hf, hk⟩
    obtain ⟨σ, hσ⟩ := gadget_cost_lower tail head a b c hin hout hf
    exact ⟨σ, hσ.trans hk⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨a, b, c, hf, hc⟩ := gadget_of_partition tail head σ
    exact ⟨a, b, c, hf, hc ▸ hσ⟩

/-- A selection of cost at most `k` exists if and only if some partition has at least
`3 |E| - k` crossing edges. -/
theorem gadget_iff_cut (tail head : ι → V)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e) (k : ℕ) :
    (∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧ gadgetCost a b c ≤ k) ↔
      ∃ σ : V → Bool, 3 * Fintype.card ι ≤ k + cutCount tail head σ := by
  rw [gadget_iff tail head hin hout]
  refine exists_congr fun σ => ?_
  have := eqCount_add_cutCount tail head σ
  omega

end CoverGadget

end Patricia

namespace Patricia.Public

theorem satCount_reduceClauses (assignment : Variable → Bool) (edges : List Edge) :
    satCount assignment (reduceClauses edges) = edges.length + cutSize assignment edges :=
  Patricia.satCount_reduceClauses assignment edges

theorem reduce_correct (k : ℕ) (edges : List Edge) :
    (∃ side : Variable → Bool, k ≤ cutSize side edges) ↔
      ∃ assignment : Variable → Bool,
        edges.length + k ≤ satCount assignment (reduceClauses edges) :=
  Patricia.reduce_correct k edges

theorem reduceBits_iff (bits : List Bool) :
    bits ∈ maxCutLang ↔ reduceBits bits ∈ edgeClauseLang :=
  Patricia.reduceBits_iff bits

theorem p_eq_np (hcomp : CompPolyTime) (hc : CompPolyTimeBool) (hsub : PSubNP)
    (hNPC : SourceNPComplete) (hR : ReductionPolyTime) (hP : InP edgeClauseLang) :
    {language : Set Bits | InP language} = {language : Set Bits | InNP language} :=
  Patricia.p_eq_np hcomp hc hsub hNPC hR hP

theorem bipartite_lp_integral {V : Type} [Fintype V] (N I : V → V → Prop) (side : V → Bool)
    (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) ≤ ∑ v, w v * x v :=
  Patricia.bipartite_lp_integral N I side hb w x hx

theorem bipartite_lp_optimal_integral {V : Type} [Fintype V] (N I : V → V → Prop)
    (side : V → Bool) (hb : ∀ u v, (N u v ∨ I u v) → side u ≠ side v) (w x : V → ℝ)
    (hx : BipFeasible N I x)
    (hopt : ∀ x' : V → ℝ, BipFeasible N I x' → ∑ v, w v * x v ≤ ∑ v, w v * x' v) :
    ∃ y : V → Bool, BipFeasible N I (fun v => if y v then 1 else 0) ∧
      ∑ v, w v * (if y v then (1:ℝ) else 0) = ∑ v, w v * x v :=
  Patricia.bipartite_lp_optimal_integral N I side hb w x hx hopt

theorem gadget_iff_cut {V ι : Type} [Fintype ι] (tail head : ι → V)
    (hin : ∀ e, ∃ f, head f = tail e) (hout : ∀ e, ∃ f, tail f = head e) (k : ℕ) :
    (∃ a b c : ι → Bool, GadgetFeasible tail head a b c ∧ gadgetCost a b c ≤ k) ↔
      ∃ σ : V → Bool, 3 * Fintype.card ι ≤ k + cutCount tail head σ :=
  Patricia.gadget_iff_cut tail head hin hout k

end Patricia.Public
