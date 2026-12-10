import ECRuntimeMOCO.OneMinMaxExactRuntimeIdentification
import ECRuntimeMOCO.OneMinMaxIntervalInvariant

/-!
M3 B5 source-init bridge, pass A: The certified unrestricted exact runtime
holds for every valid interval archive. A singleton has exactly one occupied
weight, is weight-unique, and forms an interval. Consequently its missing
weight count is n and the true SEMO complete-front runtime is precisely
n(n+1) H_n - n². This is a source-model specialization, not a new stochastic
assumption. Paper evaluation-count and initialization conventions still need
independent correspondence audit.
Pass B: reuse the certified interval singleton lemma and exact runtime proof.
-/
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- The genuine single-individual initialization satisfies the invariant
required by the certified true-kernel exact runtime theorem. -/
theorem oneMinMax_singleton_validInterval {n : Nat}
    (parent : ECRuntime.BitString n) :
    oneMinMaxValidInterval ({parent} : Finset (ECRuntime.BitString n)) := by
  classical
  constructor
  · constructor
    · simp
    · intro x hx y hy _
      simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
      exact hx.trans hy.symm
  · exact oneMinMaxIntervalWeights_singleton parent

/-- The source singleton initial archive leaves exactly n weights missing. -/
theorem oneMinMax_singleton_missingCount {n : Nat}
    (parent : ECRuntime.BitString n) :
    oneMinMaxMissingCount ({parent} : Finset (ECRuntime.BitString n)) = n := by
  classical
  simp [oneMinMaxMissingCount, representedWeights]

/-- Exact true-SEMO full-front waiting time from any singleton start.
The initial objective evaluation itself is not included in `runtimeSup`. -/
theorem oneMinMax_singleton_exactRuntime {n : Nat} (hn : 0 < n)
    (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget ({parent} : Finset (ECRuntime.BitString n)) =
    ENNReal.ofReal
      ((n : Real) * ((n + 1 : Nat) : Real) * ECRuntime.harmonicReal n -
        (n : Real) * (n : Real)) := by
  classical
  have h := oneMinMax_interval_exactRuntime_eq_budget hn
    ({parent} : Finset (ECRuntime.BitString n))
    (oneMinMax_singleton_validInterval parent)
  simpa [oneMinMax_singleton_missingCount, oneMinMaxExactBudget] using h

end ECRuntimeMOCO
