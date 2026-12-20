module

public import Patricia.Semantics

@[expose] public section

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
