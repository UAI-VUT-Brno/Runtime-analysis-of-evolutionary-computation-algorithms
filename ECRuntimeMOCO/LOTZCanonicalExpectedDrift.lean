import ECRuntimeMOCO.LOTZStrictProgressMass
import ECRuntimeMOCO.OneMinMaxConcreteDrift

/-!
# M2, Stage 602: actual-archive canonical coverage drift

No canonical-interval closure is assumed. Every nonzero actual SEMO
transition preserves discovered canonical LOTZ points, and every strict
improvement drops their missing-count potential by at least one. The
whole transition-matrix expected drift consequently dominates the
strict-progress event mass established in Stage 597. This gives a
quantitative drift floor on arbitrary seeded, incomplete populations;
initial access to a canonical point remains open.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- Every positive-mass LOTZ SEMO successor retains previously discovered
canonical Pareto genotypes, even if the population is noncanonical. -/
theorem lotzMissingCanonicalCount_mono_of_positive_weight {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hweight : semoTransitionWeight lotz population next ≠ 0) :
    lotzMissingCanonicalCount next ≤ lotzMissingCanonicalCount population := by
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice lotz population next hweight
  rw [← hnext]
  exact lotzMissingCanonicalCount_select_le population
    (oneBitOffspring parent index)

/-- Real-valued canonical-front deficit for actual stochastic drift. -/
noncomputable def lotzMissingCanonicalReal {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  (lotzMissingCanonicalCount population : Real)

/-- Strict canonical coverage progress contributes at least its probability
mass to the expected one-step reduction of the missing-front potential. -/
theorem lotzMissingCanonicalReal_drift_ge_progress {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty) (hn : 0 < n) :
    lotzStrictProgressMass population ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzMissingCanonicalReal population := by
  classical
  have hpoint (next : Finset (ECRuntime.BitString n)) :
      (if lotzMissingCanonicalCount next < lotzMissingCanonicalCount population
       then semoTransitionWeight lotz population next else 0) ≤
      semoTransitionWeight lotz population next *
        (lotzMissingCanonicalReal population - lotzMissingCanonicalReal next) := by
    by_cases hz : semoTransitionWeight lotz population next = 0
    · simp [hz]
    · have hmono : lotzMissingCanonicalCount next ≤
          lotzMissingCanonicalCount population :=
        lotzMissingCanonicalCount_mono_of_positive_weight population next hz
      by_cases hdrop : lotzMissingCanonicalCount next <
          lotzMissingCanonicalCount population
      · have hstep : lotzMissingCanonicalCount next + 1 ≤
            lotzMissingCanonicalCount population := Nat.succ_le_of_lt hdrop
        have hreal : (lotzMissingCanonicalCount next : Real) + 1 ≤
            (lotzMissingCanonicalCount population : Real) := by
          exact_mod_cast hstep
        have hdelta : 1 ≤ lotzMissingCanonicalReal population -
            lotzMissingCanonicalReal next := by
          unfold lotzMissingCanonicalReal
          linarith
        simp only [if_pos hdrop]
        have hmul := mul_le_mul_of_nonneg_left hdelta
          (semoTransitionWeight_nonneg lotz population next)
        simpa only [mul_one] using hmul
      · simp only [if_neg hdrop]
        have hreal : lotzMissingCanonicalReal next ≤
            lotzMissingCanonicalReal population := by
          unfold lotzMissingCanonicalReal
          exact_mod_cast hmono
        exact mul_nonneg
          (semoTransitionWeight_nonneg lotz population next)
          (sub_nonneg.mpr hreal)
  have hsum : ECRuntime.driftAt (semoTotalTransition lotz)
      lotzMissingCanonicalReal population =
      ∑ next : Finset (ECRuntime.BitString n),
        semoTransitionWeight lotz population next *
          (lotzMissingCanonicalReal population - lotzMissingCanonicalReal next) := by
    rw [driftAt_eq_sum_weighted_decrease
      (semoTotalTransition lotz)
      (semoTotalTransition_stochastic lotz)
      lotzMissingCanonicalReal population]
    apply Finset.sum_congr rfl
    intro next _
    rw [semoTotalTransition_valid_row lotz population next hpop hn]
  calc
    lotzStrictProgressMass population =
        ∑ next : Finset (ECRuntime.BitString n),
          (if lotzMissingCanonicalCount next < lotzMissingCanonicalCount population
           then semoTransitionWeight lotz population next else 0) := rfl
    _ ≤ ∑ next : Finset (ECRuntime.BitString n),
        semoTransitionWeight lotz population next *
          (lotzMissingCanonicalReal population - lotzMissingCanonicalReal next) :=
      Finset.sum_le_sum (fun next _ => hpoint next)
    _ = ECRuntime.driftAt (semoTotalTransition lotz)
        lotzMissingCanonicalReal population := hsum.symm

/-- Current-cardinality, actual-matrix drift lower bound for every
incomplete SEMO state already containing a canonical LOTZ point. -/
theorem lotzMissingCanonicalReal_drift_ge_seeded {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hseed : ∃ k : Nat, k ≤ n ∧ canonicalLOTZ n k ∈ population)
    (hmissing : ∃ j : Nat, j ≤ n ∧ canonicalLOTZ n j ∉ population) :
    1 / ((population.card : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzMissingCanonicalReal population := by
  have hpop : population.Nonempty := by
    obtain ⟨k, _hk, hmem⟩ := hseed
    exact ⟨canonicalLOTZ n k, hmem⟩
  exact (lotzStrictProgressMass_ge_of_seeded_incomplete
    population hseed hmissing).trans
      (lotzMissingCanonicalReal_drift_ge_progress population hpop hn)

end ECRuntimeMOCO
