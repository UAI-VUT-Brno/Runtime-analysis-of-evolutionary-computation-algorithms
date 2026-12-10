import ECRuntime.BitString
import ECRuntime.Mutation
import Mathlib

/-!
# Multiobjective archive semantics (development infrastructure)

Biobjective maximization is expressed in objective space. The archive stores
one representative per objective vector. These are definitions, not claims of
formal verification of a source-paper theorem. The proof obligations are
listed in docs/research/moco-continuous-literature-2026.md.
-/

namespace ECRuntimeMOCO

/-- Componentwise weak dominance for biobjective maximization. -/
def weakDominates (a b : Nat × Nat) : Prop :=
  And (b.1 <= a.1) (b.2 <= a.2)

/-- Strict dominance: weak dominance with distinct objective vectors. -/
def strictDominates (a b : Nat × Nat) : Prop :=
  And (weakDominates a b) (Ne a b)

/-- The nondominated objective vectors from a finite set of observed vectors. -/
noncomputable def nondominatedValues (seen : Finset (Nat × Nat)) :
    Finset (Nat × Nat) := by
  classical
  exact seen.filter (fun a => forall b, b ∈ seen -> Not (strictDominates b a))

/-- An objective vector is admissible exactly when no archived vector weakly dominates it. -/
def admissible (archive : Finset (Nat × Nat)) (child : Nat × Nat) : Prop :=
  forall a, a ∈ archive -> Not (weakDominates a child)

/-- SEMO-style archive update, including duplicate-vector rejection.

The caller is responsible for ensuring that the input archive is nondominated.
The incoming candidate is rejected if it is dominated or has an existing
objective vector. Otherwise it is inserted and all vectors it strictly
dominates are deleted. Antichain preservation is a proof candidate in
`ECRuntimeMOCO.ArchiveInvariants`.
-/
noncomputable def updateArchive (archive : Finset (Nat × Nat))
    (child : Nat × Nat) : Finset (Nat × Nat) := by
  classical
  exact if admissible archive child then
    insert child (archive.filter (fun a => Not (strictDominates child a)))
  else archive

/-- Flip one given coordinate of a binary decision vector (SEMO variation). -/
def oneBitOffspring {n : Nat} (parent : ECRuntime.BitString n)
    (index : Fin n) : ECRuntime.BitString n :=
  ECRuntime.mutateWithMask parent {index}

/-- Exact SEMO environmental selection on a *genotype* population.

A child is rejected when an existing member has an equal or dominating
objective vector; otherwise every strictly dominated resident is removed.
The caller supplies a nondominated input population with no duplicate
objective values. The corresponding invariant proof remains a candidate.
-/
noncomputable def semoSelect {n : Nat}
    (fitness : ECRuntime.BitString n -> Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) : Finset (ECRuntime.BitString n) := by
  classical
  exact if ∃ parent ∈ population, weakDominates (fitness parent) (fitness child) then
    population
  else
    insert child (population.filter (fun parent => Not (strictDominates (fitness child) (fitness parent))))

/-- A legal parent and one-bit index for a given SEMO population.

This encodes membership and bit-coordinate validity, *not* a probability
law: uniform selection must be supplied by a later kernel construction.
-/
structure SEMOChoice {n : Nat}
    (population : Finset (ECRuntime.BitString n)) where
  parent : ECRuntime.BitString n
  parent_mem : parent ∈ population
  flip_index : Fin n

/-- One deterministic SEMO step conditional on a legal selection choice. -/
noncomputable def semoStep {n : Nat}
    (fitness : ECRuntime.BitString n -> Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population) : Finset (ECRuntime.BitString n) :=
  semoSelect fitness population (oneBitOffspring choice.parent choice.flip_index)

/-- The image of a population under a biobjective fitness function. -/
noncomputable def populationImage {n : Nat}
    (fitness : ECRuntime.BitString n -> Nat × Nat)
    (population : Finset (ECRuntime.BitString n)) : Finset (Nat × Nat) := by
  classical
  exact population.image fitness

end ECRuntimeMOCO
