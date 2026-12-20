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
