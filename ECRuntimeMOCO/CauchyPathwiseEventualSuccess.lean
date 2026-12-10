import ECRuntimeMOCO.CauchyAdaptiveBatchSurvival
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# C2 / Stage 635: pathwise success from a genuine survival recurrence

Finite-generation non-hit mass must be attached to events of one common
trajectory law, rather than multiplying unrelated generation marginals.
Under the explicit path-level contraction, Mathlib's geometric-decay lemma
shows that almost every success-indicator trajectory eventually succeeds.
The source-faithful multi-parent EP kernel must still supply the recurrence.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Conditional geometric survival for the *same path law* implies that
there is almost surely some generation whose success flag is true.
The recurrence is explicit, not a covert independence assumption. -/
theorem cauchy_path_eventually_successful_of_survival_contraction
    (pathLaw : Measure (Nat → Bool)) (q : ENNReal) (hq : q < 1)
    (hstart : pathLaw {path : Nat → Bool |
      ∀ s : Nat, s ≤ 0 → path s ≠ true} ≤ 1)
    (hstep : ∀ t : Nat,
      pathLaw {path : Nat → Bool |
        ∀ s : Nat, s ≤ t + 1 → path s ≠ true} ≤
      q * pathLaw {path : Nat → Bool |
        ∀ s : Nat, s ≤ t → path s ≠ true}) :
    ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = true := by
  have hbound (t : Nat) :
      pathLaw {path : Nat → Bool |
        ∀ s : Nat, s ≤ t → path s ≠ true} ≤ q ^ t := by
    induction t with
    | zero => simpa using hstart
    | succ t ih =>
        calc
          pathLaw {path : Nat → Bool |
            ∀ s : Nat, s ≤ t + 1 → path s ≠ true} ≤
              q * pathLaw {path : Nat → Bool |
                ∀ s : Nat, s ≤ t → path s ≠ true} := hstep t
          _ ≤ q * q ^ t := mul_le_mul_right ih q
          _ = q ^ (t + 1) := by rw [pow_succ]; ac_rfl
  have hnever : pathLaw {path : Nat → Bool |
        ∀ t : Nat, path t ≠ true} = 0 := by
    apply ENNReal.eq_zero_of_le_mul_pow (ε := (1 : NNReal)) hq
    intro t
    calc
      pathLaw {path : Nat → Bool | ∀ s : Nat, path s ≠ true} ≤
        pathLaw {path : Nat → Bool |
          ∀ s : Nat, s ≤ t → path s ≠ true} := by
        apply measure_mono
        intro path hp s _
        exact hp s
      _ ≤ q ^ t := hbound t
      _ = ((1 : NNReal) : ENNReal) * q ^ t := by simp
  rw [ae_iff]
  simpa only [Set.mem_setOf_eq, not_exists, not_not] using hnever

end ECRuntimeMOCO
