import ECRuntimeMOCO.OneMinMaxReachableInvariant
import ECRuntimeMOCO.OneMinMaxMissingPotential
import ECRuntime.AdditiveDrift

/-!
# M3 / Covantes Osuna et al. (2020), Stage 558: first coarse runtime

The preceding proofs established both a dimension-only drift floor on
nonempty weight-unique OneMinMax populations and preservation of this
invariant under every positive-mass SEMO transition. We extend the potential
by zero on invalid states and enlarge the target by invalid states, enabling
ECRuntime's *existing certified finite-state additive-drift theorem* to
apply on the entire finite state space. This yields a first unconditional
polynomial bound for the valid-or-complete target. The subsequent path-space
step must show that invalid states are unreachable from a valid initial
archive, so the target is equivalent to complete Pareto-front discovery.
The tighter harmonic bound of the paper is still open.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The SEMO population invariant required by the quantitative drift bound. -/
def oneMinMaxValid {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  population.Nonempty ∧ oneMinMaxWeightUnique population

/-- A finite-state potential extended by zero off the valid population
subspace, allowing global finite-state drift certification. -/
noncomputable def oneMinMaxGuardedPotential {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if oneMinMaxValid population then oneMinMaxMissingReal population else 0

/-- The explicit enlarged target includes completed fronts and formally
absorbing invalid states; this distinction is essential for soundness. -/
def oneMinMaxResolvedOrInvalid {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ¬ oneMinMaxValid population ∨ oneMinMaxMissingCount population = 0}

/-- Guarding does not change the potential of a valid archive. -/
theorem oneMinMaxGuardedPotential_eq_of_valid {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hvalid : oneMinMaxValid population) :
    oneMinMaxGuardedPotential population = oneMinMaxMissingReal population := by
  simp [oneMinMaxGuardedPotential, hvalid]

/-- The guarded potential is nonnegative for every finite population. -/
theorem oneMinMaxGuardedPotential_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ oneMinMaxGuardedPotential population := by
  unfold oneMinMaxGuardedPotential
  split_ifs
  · change (0 : Real) ≤ ((oneMinMaxMissingCount population : Nat) : Real)
    exact_mod_cast (Nat.zero_le (oneMinMaxMissingCount population))
  · exact le_refl _

/-- The guarded potential vanishes on both pieces of the enlarged target. -/
theorem oneMinMaxGuardedPotential_zero_on_target {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ oneMinMaxResolvedOrInvalid) :
    oneMinMaxGuardedPotential population = 0 := by
  change ¬ oneMinMaxValid population ∨
    oneMinMaxMissingCount population = 0 at htarget
  rcases htarget with hbad | hzero
  · simp [oneMinMaxGuardedPotential, hbad]
  · by_cases hvalid : oneMinMaxValid population
    · simp [oneMinMaxGuardedPotential, oneMinMaxMissingReal, hvalid, hzero]
    · simp [oneMinMaxGuardedPotential, hvalid]

/-- On valid states, the guarded and unguarded potentials have *exactly*
the same drift. The proof uses the certified positive-weight successor
invariant; it does not assume closure of every mathematically possible
population. -/
theorem oneMinMaxGuardedPotential_drift_eq_of_valid {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (hn : 0 < n)
    (hvalid : oneMinMaxValid population) :
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxGuardedPotential population =
    ECRuntime.driftAt (semoTotalTransition oneMinMax)
      oneMinMaxMissingReal population := by
  classical
  obtain ⟨hpop, hunique⟩ := hvalid
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [oneMinMaxGuardedPotential_eq_of_valid population ⟨hpop, hunique⟩]
  apply congrArg (fun z : Real => oneMinMaxMissingReal population - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hweight : semoTotalTransition oneMinMax population next = 0
  · simp [hweight]
  · have hnext := oneMinMax_valid_successor_of_positive_weight
      population next hn hpop hunique hweight
    rw [oneMinMaxGuardedPotential_eq_of_valid next hnext]

/-- The actual stochastic SEMO matrix decreases the guarded potential by
at least `1/(n(n+1))` outside the enlarged target. -/
theorem oneMinMaxGuardedPotential_uniform_drift {n : Nat}
    (hn : 0 < n)
    (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ oneMinMaxResolvedOrInvalid) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition oneMinMax)
        oneMinMaxGuardedPotential population := by
  classical
  have hvalid : oneMinMaxValid population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hmissing : ∃ j : Nat, j ≤ n ∧
      j ∉ representedWeights population := by
    by_contra hnone
    push Not at hnone
    have hzero := (oneMinMaxMissingCount_eq_zero_iff population).2 hnone
    exact houtside (Or.inr hzero)
  rw [oneMinMaxGuardedPotential_drift_eq_of_valid population hn hvalid]
  exact oneMinMaxMissingReal_drift_ge_uniform population hn
    hvalid.1 hvalid.2 hmissing

/-- A first certified-form, coarse expected-runtime upper bound for the
actual OneMinMax SEMO stochastic matrix. The target *explicitly* includes
invalid states; a separate reachability/path argument will identify the
first-hitting time with complete-front discovery for valid starts. -/
theorem oneMinMaxSEMO_runtimeSup_resolvedOrInvalid_le {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n)) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxResolvedOrInvalid start ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      oneMinMaxGuardedPotential start) := by
  classical
  have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hdelta : (0 : Real) <
      1 / (((n + 1 : Nat) : Real) * (n : Real)) := by positivity
  exact ECRuntime.additiveDrift_runtimeSup_le
    (semoTotalTransition oneMinMax) oneMinMaxResolvedOrInvalid
    oneMinMaxGuardedPotential _
    (semoTotalTransition_stochastic oneMinMax)
    hdelta oneMinMaxGuardedPotential_nonneg
    oneMinMaxGuardedPotential_zero_on_target
    (oneMinMaxGuardedPotential_uniform_drift hn) start

end ECRuntimeMOCO
