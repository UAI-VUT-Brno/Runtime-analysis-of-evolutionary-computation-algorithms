import ECRuntimeMOCO.OneMinMaxInitialDeficitRuntime

/-!
# M3 / Covantes Osuna et al. (2020), Stage 578

Every valid starting population already represents at least one weight.
Its initial missing-front count is at most n (rather than n+1). This
sharpens the genuine, initial-state-sensitive SEMO cubic expected-runtime
bound to n^2(n+1). The logarithmic improvement of the source paper is open.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- From every legitimate nonempty weight-unique population, at least one
of the n+1 OneMinMax objective values is already represented. -/
theorem oneMinMaxMissingCount_le_n_of_valid {n : Nat}
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start) :
    oneMinMaxMissingCount start ≤ n := by
  classical
  obtain ⟨x, hx⟩ := hstart.1
  have hweights : (representedWeights start).Nonempty :=
    ⟨ECRuntime.oneCount x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hcard : 0 < (representedWeights start).card :=
    Finset.card_pos.mpr hweights
  unfold oneMinMaxMissingCount
  omega

/-- A uniform `n^2(n+1)` upper bound for actual full-front completion
from every valid OneMinMax SEMO initialization. -/
theorem oneMinMaxSEMO_runtimeSup_completeFront_le_nonempty_cubic {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start ≤
      ENNReal.ofReal
        (((n + 1 : Nat) : Real) * (n : Real) * (n : Real)) := by
  have hmissing := oneMinMaxMissingCount_le_n_of_valid start hstart
  have hscale : (0 : Real) ≤ ((n + 1 : Nat) : Real) * (n : Real) := by
    positivity
  have hnumeric :
      ((n + 1 : Nat) : Real) * (n : Real) *
          (oneMinMaxMissingCount start : Real) ≤
        ((n + 1 : Nat) : Real) * (n : Real) * (n : Real) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hmissing) hscale
  exact (oneMinMaxSEMO_runtimeSup_completeFront_le_initial_deficit
    hn start hstart).trans (ENNReal.ofReal_le_ofReal hnumeric)

/-- Complete valid populations are immediate target states, with zero
expected iterations to discovery of the already-complete front. -/
theorem oneMinMaxSEMO_runtimeSup_completeFront_eq_zero_of_complete {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start)
    (hcomplete : oneMinMaxMissingCount start = 0) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start = 0 := by
  have hbound := oneMinMaxSEMO_runtimeSup_completeFront_le_initial_deficit
    hn start hstart
  rw [hcomplete] at hbound
  have hzero : ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start ≤ 0 := by
    simpa using hbound
  exact le_antisymm hzero bot_le

end ECRuntimeMOCO
