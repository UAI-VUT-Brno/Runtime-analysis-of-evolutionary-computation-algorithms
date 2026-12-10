import ECRuntimeMOCO.CauchyElitistUniformRegion
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# C2 / Zhang--Hu (2015), Stage 550: k independent continuous offspring

One generation of the paper's continuous EP model may generate several
independent mutations. This module gives the *normalized* probability law
of a finite batch, the exact probability that all offspring miss a measurable
target, and the geometric upper bound from a single-offspring target minorant.
It does not assume a fictional globally uniform Cauchy minorant on unbounded
parent states, and does not yet model survivor selection among offspring.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Independent translated-Cauchy samples with the same current parent and
scale, indexed by a finite offspring batch of cardinality k. -/
noncomputable def independentCauchyBatchLaw (k d : Nat)
    (center : RealPoint d) (scale : NNReal) :
    Measure (Fin k → RealPoint d) :=
  Measure.pi (fun _ : Fin k => independentTranslatedCauchyLaw d center scale)

/-- A finite batch of normalized independent-Cauchy mutations remains a
probability distribution, including the empty batch. -/
theorem independentCauchyBatchLaw_probability (k d : Nat)
    (center : RealPoint d) (scale : NNReal) :
    IsProbabilityMeasure (independentCauchyBatchLaw k d center scale) := by
  letI : IsProbabilityMeasure (independentTranslatedCauchyLaw d center scale) :=
    independentTranslatedCauchyLaw_probability d center scale
  unfold independentCauchyBatchLaw
  infer_instance

/-- Exact probability that every independently generated offspring misses
the target. By construction this is a joint event for the *actual* product
probability measure, not an informal independence assertion. -/
theorem independentCauchyBatch_all_miss (k d : Nat)
    (center : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) :
    independentCauchyBatchLaw k d center scale
      (Set.univ.pi (fun _ : Fin k => targetᶜ)) =
      (independentTranslatedCauchyLaw d center scale targetᶜ) ^ k := by
  letI : IsProbabilityMeasure (independentTranslatedCauchyLaw d center scale) :=
    independentTranslatedCauchyLaw_probability d center scale
  unfold independentCauchyBatchLaw
  rw [Measure.pi_pi]
  simp

/-- The minorant q for one Cauchy offspring gives the familiar geometric
upper bound (1-q)^k on the all-fail event for k independent offspring. -/
theorem independentCauchyBatch_all_miss_le (k d : Nat)
    (center : RealPoint d) (scale : NNReal)
    (target : Set (RealPoint d)) (htarget : MeasurableSet target)
    (q : ENNReal)
    (hq : q ≤ independentTranslatedCauchyLaw d center scale target) :
    independentCauchyBatchLaw k d center scale
      (Set.univ.pi (fun _ : Fin k => targetᶜ)) ≤
      (1 - q) ^ k := by
  letI : IsProbabilityMeasure (independentTranslatedCauchyLaw d center scale) :=
    independentTranslatedCauchyLaw_probability d center scale
  rw [independentCauchyBatch_all_miss]
  rw [prob_compl_eq_one_sub htarget]
  have hfailure : 1 - independentTranslatedCauchyLaw d center scale target ≤
      1 - q := tsub_le_tsub_left hq 1
  exact pow_le_pow_left₀ (by exact bot_le) hfailure k

end ECRuntimeMOCO
