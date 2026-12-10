import ECRuntimeMOCO.ParetoArchive

/-!
# M3: Covantes Osuna, Gao, Neumann and Sudholt (2020) - OneMinMax

This is the uniform-parent SEMO baseline of Theorem 2.4, not any diversity-
biased parent-selection algorithm. The tight Theta(n^2 log n) result is a
future statement candidate; its upper bound originates in earlier work.
-/

namespace ECRuntimeMOCO

/-- OneMinMax as a maximization problem: zero count and one count. -/
def oneMinMax {n : Nat} (x : ECRuntime.BitString n) : Nat × Nat :=
  (ECRuntime.zeroCount x, ECRuntime.oneCount x)

/-- The distinct Hamming weights represented in an SEMO population. -/
noncomputable def representedWeights {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Finset Nat := by
  classical
  exact population.image ECRuntime.oneCount

/-- The whole OneMinMax Pareto front is represented by weights 0,...,n. -/
def oneMinMaxFullFront {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  forall k : Nat, k <= n -> k ∈ representedWeights population

/-- A one-bit SEMO step on the objective archive for OneMinMax. -/
noncomputable def oneMinMaxStep {n : Nat} (archive : Finset (Nat × Nat))
    (parent : ECRuntime.BitString n) (index : Fin n) : Finset (Nat × Nat) :=
  updateArchive archive (oneMinMax (oneBitOffspring parent index))

/-- Deterministic oneMinMax SEMO population step with a legal parent and flip. -/
noncomputable def oneMinMaxPopulationStep {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population) : Finset (ECRuntime.BitString n) :=
  semoStep oneMinMax population choice

end ECRuntimeMOCO
