-- Generated from the patricia repository: Definitions bundle
import Mathlib

section Bundle_Semantics/-!
# Exact Cut and minimum-weight vertex cover with independence edges on bipartite graphs

A graph is a list of edges between vertices, and a vertex is a bit string. An instance of Exact Cut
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

/-- The encoding of an Exact Cut instance: the number `k` followed by the endpoints of the edges,
each vertex encoded by `encodeVar`. -/
def encodeCutInstance (edges : List Edge) (k : Nat) : List Bool :=
  encodeNat k ++ (edges.flatMap edgeVars).flatMap encodeVar

/-- The encoding of a cover instance: the bound and the three list lengths in unary, then the
vertices of the weights (each followed by its weight as a string of ones), the edges and the
independence edges, each vertex encoded by `encodeVar`. -/
def encodeCover (I : CoverInstance) : List Bool :=
  encodeNat I.bound ++ encodeNat I.weight.length ++ encodeNat I.edges.length ++
    encodeNat I.indep.length ++
    ((I.weight.flatMap (fun p => [p.1, List.replicate p.2 true])) ++
      I.edges.flatMap edgeVars ++ I.indep.flatMap edgeVars).flatMap encodeVar

/-- Exact Cut: a list of edges without loops and a number `k` such that some set of vertices has
exactly `k` edges with exactly one endpoint in it. -/
def exactCutLang : Set (List Bool) :=
  {bits | ∃ (edges : List Edge) (k : Nat), encodeCutInstance edges k = bits ∧ NoLoops edges ∧
    ∃ S : Finset Variable, cutSize edges S = k}

/-- Minimum-weight vertex cover with independence edges on bipartite graphs: a cover instance whose
graph is bipartite and for which some feasible selection has weight at most the bound. -/
def bipCoverLang : Set (List Bool) :=
  {bits | ∃ I : CoverInstance, encodeCover I = bits ∧ I.Bipartite ∧
    ∃ S : Finset Variable, I.Feasible S ∧ I.weightOf S ≤ I.bound}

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

end Patricia

end Bundle_Semantics

section Bundle_CitedResults
/-!
# Cited results and the main theorem

Polynomial running time is not modelled, so the facts about Turing machines enter as explicit
hypotheses. Nothing is assumed as an axiom.

* `SourceNPComplete`: Exact Cut is NP-complete (it is NP-complete by a reduction from MAX-CUT,
  Garey, Johnson and Stockmeyer 1976, given in the paper).
* `ReducesToBipCover`: Exact Cut reduces in polynomial time to minimum-weight vertex cover with
  independence edges on bipartite graphs.
* `CompPolyTimeBool`: the composition of a polynomial-time computable map with a polynomial-time
  decider is a polynomial-time decider.
* `PSubNP`: every language in P belongs to NP.
* `BipCoverInP`: minimum-weight vertex cover with independence edges on bipartite graphs is solvable
  in polynomial time.
-/

namespace Patricia

/-- Exact Cut is NP-complete. -/
def SourceNPComplete : Prop := NPComplete exactCutLang

/-- Hypothesis: Exact Cut reduces in polynomial time to minimum-weight vertex cover with
independence edges on bipartite graphs. -/
def ReducesToBipCover : Prop := PolyTimeManyOneReduces exactCutLang bipCoverLang

/-- Composition of a polynomial-time map with a polynomial-time decider. -/
def CompPolyTimeBool : Prop :=
  ∀ (f : Bits → Bits) (g : Bits → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding g) →
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding (g ∘ f))

/-- Every language in P belongs to NP. -/
def PSubNP : Prop := ∀ language : Set Bits, InP language → InNP language

/-- Minimum-weight vertex cover with independence edges on bipartite graphs is solvable in
polynomial time. -/
def BipCoverInP : Prop := InP bipCoverLang

end Patricia

end Bundle_CitedResults
