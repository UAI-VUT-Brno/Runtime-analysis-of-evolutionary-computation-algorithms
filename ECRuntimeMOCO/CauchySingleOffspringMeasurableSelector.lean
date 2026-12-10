import ECRuntimeMOCO.CauchyMeasurableSelectedSuccess

/-!
# C2 / Stage 670: an entirely measurable one-offspring elitist selector

For a batch of exactly one Cauchy offspring, first-target retention has
an elementary measurable implementation; no nonmeasurable Classical.choose
is needed. This yields a genuinely normalized selected-survivor law with a
strict quantitative success bound. This *variant* is not claimed to be the
published multi-offspring EP tournament rule.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Retain a successful parent; otherwise accept the only batch offspring. -/
noncomputable def cauchyOneOffspringElitistSelect {d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (batch : Fin 1 → RealPoint d) : RealPoint d := by
  classical
  exact if parent ∈ target then parent else batch 0

/-- The single-offspring selector is measurable for any fixed parent and
measurable target (in fact, even without a target measurability premise). -/
theorem cauchyOneOffspringElitistSelect_measurable {d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d)) :
    Measurable (cauchyOneOffspringElitistSelect parent target) := by
  classical
  by_cases hp : parent ∈ target
  · have hfun : cauchyOneOffspringElitistSelect parent target =
        (fun _ : Fin 1 → RealPoint d => parent) := by
      funext batch
      simp [cauchyOneOffspringElitistSelect, hp]
    rw [hfun]
    exact measurable_const
  · have hfun : cauchyOneOffspringElitistSelect parent target =
        (fun batch : Fin 1 → RealPoint d => batch 0) := by
      funext batch
      simp [cauchyOneOffspringElitistSelect, hp]
    rw [hfun]
    exact measurable_pi_apply (0 : Fin 1)

/-- If the only offspring hits the target then the selected survivor does
so, regardless of whether the parent had already hit it. -/
theorem cauchyOneOffspringElitistSelect_retains {d : Nat}
    (parent : RealPoint d) (target : Set (RealPoint d))
    (batch : Fin 1 → RealPoint d)
    (hbatch : ∃ i : Fin 1, batch i ∈ target) :
    cauchyOneOffspringElitistSelect parent target batch ∈ target := by
  rcases hbatch with ⟨i, hi⟩
  have hzero : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  by_cases hp : parent ∈ target
  · simp [cauchyOneOffspringElitistSelect, hp]
  · simpa [cauchyOneOffspringElitistSelect, hp] using hi

/-- Real, normalized selected-survivor success for a single Cauchy
mutation, with no outstanding measurability or retention hypotheses. -/
theorem cauchyOneOffspringElitist_selected_success_ge {d : Nat}
    (parent : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hminor : q ≤ independentTranslatedCauchyLaw d parent scale target) :
    1 - (1 - q) ^ (1 : Nat) ≤
      cauchyMeasurableSelectedBatchLaw 1 d parent scale
        (cauchyOneOffspringElitistSelect parent target) target := by
  exact cauchyMeasurableSelectedBatchLaw_success_ge
    1 d parent scale target htarget q hminor
    (cauchyOneOffspringElitistSelect parent target)
    (cauchyOneOffspringElitistSelect_measurable parent target)
    (fun batch hbatch =>
      cauchyOneOffspringElitistSelect_retains parent target batch hbatch)

end ECRuntimeMOCO
