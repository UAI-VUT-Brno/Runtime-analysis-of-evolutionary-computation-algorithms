import ECRuntimeMOCO.OneMinMaxIntervalExactExpansionHazard
import ECRuntimeMOCO.OneMinMaxGuardedRuntime

/-!
# M3 / Proof 68: closure of the source-faithful interval state space

Pass A. A singleton archive has contiguous represented OneMinMax weights
and distinct weights (certified). Every genuine positive-probability SEMO
transition out of a nonempty valid population is realized by an actual
parent/bit choice (`semoTransitionWeight_has_choice`) and preserves
validity (`oneMinMax_valid_successor_of_positive_weight`). The independently
certified one-choice interval invariant then establishes closure of the
intersection of these two invariants under the actual normalized stochastic
transition matrix, including its positive-mass support. This is the
necessary pathwise induction premise for the exact lower-bound recurrence.

Pass B. Import the certified definition `oneMinMaxValid` from
`OneMinMaxGuardedRuntime` (the Proof 68 attempt omitted that import), then
use the original SEMO support representation and the two already
verified single-step invariants. No proxy kernel, independence assumption,
extra axiom, or bound on a fictitious population size is introduced. This
module is a candidate until independent HPC build, type and axiom gates pass.
-/

namespace ECRuntimeMOCO

/-- Every positive-mass successor of a valid interval archive under the
actual SEMO matrix remains a valid interval archive. -/
theorem oneMinMax_interval_valid_successor_of_positive_weight {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hvalid : oneMinMaxValid population)
    (hinterval : oneMinMaxIntervalWeights population)
    (hweight : semoTotalTransition oneMinMax population next ≠ 0) :
    oneMinMaxValid next ∧ oneMinMaxIntervalWeights next := by
  classical
  obtain ⟨hpop, hunique⟩ := hvalid
  have hraw : semoTransitionWeight oneMinMax population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row oneMinMax population next hpop hn]
      using hweight
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice oneMinMax population next hraw
  have hvalidNext : oneMinMaxValid next :=
    oneMinMax_valid_successor_of_positive_weight
      population next hn hpop hunique hweight
  have hchoice : next = oneMinMaxPopulationStep population
      (⟨parent, hp, index⟩ : SEMOChoice population) := by
    simpa only [oneMinMaxPopulationStep, semoStep] using hnext.symm
  refine ⟨hvalidNext, ?_⟩
  rw [hchoice]
  exact oneMinMaxIntervalWeights_step population
    (⟨parent, hp, index⟩ : SEMOChoice population) hinterval

end ECRuntimeMOCO
