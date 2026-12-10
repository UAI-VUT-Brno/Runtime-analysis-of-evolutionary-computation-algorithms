import ECRuntimeMOCO.OneMinMaxHarmonicKernelDrift
import ECRuntimeMOCO.OneMinMaxMissingLevelHazard
import ECRuntimeMOCO.OneMinMaxQuadraticRuntimeCertificate

/-!
# M3 / Proof 60: direct harmonic runtime certificate for actual SEMO

Pass A. On a legitimate OneMinMax population with m>0 missing objective
levels, the independently certified gap geometry and the candidate actual
occupancy/hazard bridge give Pr[new level] >= m/[n(n+1)]. The actual-kernel
harmonic drift identity gives a decrease of at least 1/[n(n+1)] in H_m.
Use the existing closed valid-state invariant and zero-guard on invalid
populations to apply ECRuntime.additiveDrift_runtimeSup_le on the *whole*
finite stochastic state space. Then use the already verified invariant
transport theorem to identify the target with the actual complete front
when started in a valid population. This yields the harmonic O(n^2 log n)
upper certificate, NOT the source's matching lower bound.

Pass B. The approved hazard statement is preserved unchanged. Reuse
ECRuntime.harmonicReal_nonneg and the certified additive-drift/runtime
transport APIs; no proxy Markov chain and no unverified transition axiom.
This candidate is NOT promoted until its independent HPC verification.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- H_m on genuine OneMinMax SEMO populations, zero off the reachable
valid population invariant, allowing a global finite-state certificate. -/
noncomputable def oneMinMaxGuardedHarmonicPotential {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if oneMinMaxValid population then
    ECRuntime.harmonicReal (oneMinMaxMissingCount population) else 0

/-- The true SEMO kernel has constant harmonic drift under the
state-dependent (not uniform-in-m) missing-level hazard. -/
theorem oneMinMaxHarmonicMissing_drift_ge_uniform {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : oneMinMaxValid population)
    (hm : 0 < oneMinMaxMissingCount population) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      (fun next : Finset (ECRuntime.BitString n) =>
        ECRuntime.harmonicReal (oneMinMaxMissingCount next)) population := by
  have hprob :
      (oneMinMaxMissingCount population : Real) /
          (((n + 1 : Nat) : Real) * (n : Real)) ≤
        oneMinMaxExpansionMass population := by
    calc
      (oneMinMaxMissingCount population : Real) /
          (((n + 1 : Nat) : Real) * (n : Real)) ≤
          ECRuntime.driftAt (semoTotalTransition oneMinMax)
            oneMinMaxMissingReal population :=
        oneMinMaxMissingReal_drift_ge_missing_uniform population hn hvalid
      _ = oneMinMaxExpansionMass population :=
        oneMinMaxMissingReal_drift_eq_expansion population hvalid.1 hn
  have hmReal : (0 : Real) < (oneMinMaxMissingCount population : Real) := by
    exact_mod_cast hm
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hden : (0 : Real) <
      (((n + 1 : Nat) : Real) * (n : Real)) := by positivity
  have hdiv := div_le_div_of_nonneg_right hprob hmReal.le
  have hcancel :
      ((oneMinMaxMissingCount population : Real) /
        (((n + 1 : Nat) : Real) * (n : Real))) /
          (oneMinMaxMissingCount population : Real) =
      1 / (((n + 1 : Nat) : Real) * (n : Real)) := by
    field_simp [ne_of_gt hmReal, ne_of_gt hden]
  calc
    1 / (((n + 1 : Nat) : Real) * (n : Real)) =
        ((oneMinMaxMissingCount population : Real) /
          (((n + 1 : Nat) : Real) * (n : Real))) /
            (oneMinMaxMissingCount population : Real) := hcancel.symm
    _ ≤ oneMinMaxExpansionMass population /
          (oneMinMaxMissingCount population : Real) := hdiv
    _ = ECRuntime.driftAt (semoTotalTransition oneMinMax)
          (fun next : Finset (ECRuntime.BitString n) =>
            ECRuntime.harmonicReal (oneMinMaxMissingCount next)) population :=
      (oneMinMaxHarmonicMissing_drift_eq_expansion_div
        population hvalid.1 hn hm).symm

/-- Global nonnegativity for the guarded harmonic potential. -/
theorem oneMinMaxGuardedHarmonicPotential_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ oneMinMaxGuardedHarmonicPotential population := by
  classical
  by_cases hv : oneMinMaxValid population
  · simpa [oneMinMaxGuardedHarmonicPotential, hv] using
      ECRuntime.harmonicReal_nonneg (oneMinMaxMissingCount population)
  · simp [oneMinMaxGuardedHarmonicPotential, hv]

/-- The potential vanishes at a complete front and at all guarded invalid
states; the latter are unreachable from valid starts. -/
theorem oneMinMaxGuardedHarmonicPotential_zero_on_target {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ oneMinMaxResolvedOrInvalid) :
    oneMinMaxGuardedHarmonicPotential population = 0 := by
  classical
  change ¬ oneMinMaxValid population ∨
    oneMinMaxMissingCount population = 0 at htarget
  rcases htarget with hbad | hzero
  · simp [oneMinMaxGuardedHarmonicPotential, hbad]
  · by_cases hv : oneMinMaxValid population
    · simp [oneMinMaxGuardedHarmonicPotential, hv, hzero]
    · simp [oneMinMaxGuardedHarmonicPotential, hv]

/-- Guarding does not alter expected harmonic drift in any valid state;
this uses the already verified positive-mass successor closure. -/
theorem oneMinMaxGuardedHarmonicPotential_drift_eq_of_valid {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (hn : 0 < n)
    (hvalid : oneMinMaxValid population) :
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxGuardedHarmonicPotential population =
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      (fun next : Finset (ECRuntime.BitString n) =>
        ECRuntime.harmonicReal (oneMinMaxMissingCount next)) population := by
  classical
  obtain ⟨hpop, hunique⟩ := hvalid
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [show oneMinMaxGuardedHarmonicPotential population =
    ECRuntime.harmonicReal (oneMinMaxMissingCount population) from
      (by simp [oneMinMaxGuardedHarmonicPotential,
        oneMinMaxValid, hpop, hunique])]
  apply congrArg (fun z : Real =>
    ECRuntime.harmonicReal (oneMinMaxMissingCount population) - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hweight : semoTotalTransition oneMinMax population next = 0
  · simp [hweight]
  · have hnext := oneMinMax_valid_successor_of_positive_weight
      population next hn hpop hunique hweight
    rw [show oneMinMaxGuardedHarmonicPotential next =
      ECRuntime.harmonicReal (oneMinMaxMissingCount next) from
        (by simp [oneMinMaxGuardedHarmonicPotential,
          oneMinMaxValid, hnext])]

/-- Constant harmonic drift outside the enlarged, unreachable-invalid
completion target. -/
theorem oneMinMaxGuardedHarmonicPotential_drift_ge_uniform {n : Nat}
    (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ oneMinMaxResolvedOrInvalid) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxGuardedHarmonicPotential population := by
  classical
  have hvalid : oneMinMaxValid population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hm : 0 < oneMinMaxMissingCount population := by
    by_contra hbad
    have hz : oneMinMaxMissingCount population = 0 := by omega
    exact houtside (Or.inr hz)
  rw [oneMinMaxGuardedHarmonicPotential_drift_eq_of_valid
    population hn hvalid]
  exact oneMinMaxHarmonicMissing_drift_ge_uniform population hn hvalid hm

/-- Genuine SEMO runtime to cover all OneMinMax objective weights is
bounded by a harmonic (rather than cubic) expected-runtime certificate.
The source's matching lower bound is NOT a consequence of this result. -/
theorem oneMinMaxSEMO_runtimeSup_completeFront_le_harmonic {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      oneMinMaxGuardedHarmonicPotential start) := by
  classical
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValid q}) :
      (p ∈ oneMinMaxCompleteTarget ↔ p ∈ oneMinMaxResolvedOrInvalid) := by
    change oneMinMaxValid p at hp
    change (oneMinMaxMissingCount p = 0) ↔
      (¬ oneMinMaxValid p ∨ oneMinMaxMissingCount p = 0)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValid q})
      (q : Finset (ECRuntime.BitString n))
      (hq : q ∉ {r | oneMinMaxValid r}) :
      semoTotalTransition oneMinMax p q = 0 := by
    change oneMinMaxValid p at hp
    change ¬ oneMinMaxValid q at hq
    exact oneMinMax_invalid_successor_mass_zero p q hn hp.1 hp.2 hq
  have heq := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition oneMinMax)
    {p : Finset (ECRuntime.BitString n) | oneMinMaxValid p}
    oneMinMaxCompleteTarget oneMinMaxResolvedOrInvalid
    hagrees hclosed start hstart
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hdelta : (0 : Real) <
      1 / (((n + 1 : Nat) : Real) * (n : Real)) := by positivity
  calc
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxCompleteTarget start =
      ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxResolvedOrInvalid start := heq
    _ ≤ ENNReal.ofReal (ECRuntime.additiveDriftRuntime
          (1 / (((n + 1 : Nat) : Real) * (n : Real)))
          oneMinMaxGuardedHarmonicPotential start) :=
      ECRuntime.additiveDrift_runtimeSup_le
        (semoTotalTransition oneMinMax) oneMinMaxResolvedOrInvalid
        oneMinMaxGuardedHarmonicPotential _
        (semoTotalTransition_stochastic oneMinMax)
        hdelta oneMinMaxGuardedHarmonicPotential_nonneg
        oneMinMaxGuardedHarmonicPotential_zero_on_target
        (oneMinMaxGuardedHarmonicPotential_drift_ge_uniform hn) start

end ECRuntimeMOCO
