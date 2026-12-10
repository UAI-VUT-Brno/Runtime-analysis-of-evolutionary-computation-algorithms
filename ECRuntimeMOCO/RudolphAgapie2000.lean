import ECRuntimeMOCO.ParetoArchive

/-!
# M1: Rudolph and Agapie (2000) - abstract VV archive

This layer records the objective-vector archive used by the base algorithm VV.
The paper's irreducible finite Markov chain, convergence in probability one,
and convergence in mean remain statement-gated future work. In particular,
one-step full support must not silently replace irreducibility.
-/

namespace ECRuntimeMOCO

/-- Exact nondominated objective values of an observed finite population. -/
noncomputable def vvInitialArchive (observed : Finset (Nat × Nat)) :
    Finset (Nat × Nat) :=
  nondominatedValues observed

/-- An abstract VV update for one generation of already-evaluated offspring.

There is no assumption that the offspring were independently sampled, and
no Markov property is built into this deterministic archive operation.
-/
noncomputable def vvGeneration (archive offspring : Finset (Nat × Nat)) :
    Finset (Nat × Nat) :=
  nondominatedValues (archive ∪ offspring)

/-- Complete coverage of a designated finite Pareto front. -/
def vvCoversFront (front archive : Finset (Nat × Nat)) : Prop :=
  front ⊆ archive

end ECRuntimeMOCO
