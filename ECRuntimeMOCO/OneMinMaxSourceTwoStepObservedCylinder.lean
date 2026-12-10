import ECRuntimeMOCO.OneMinMaxSourceObservedLumpability
import ECRuntimeMOCO.OneMinMaxSourceFinitePathSupport
import ECRuntimeMOCO.OneMinMaxReachableInvariant
import Mathlib

/-!
M3-B6aa / Pass B: a *joint two-step observed cylinder* for the literal
source genotype algorithm and the model genotype algorithm. The genotype
kernels differ when a tied objective-weight representative is replaced.
We do NOT identify their genotype trajectories. This theorem handles the
first genuinely joint two-observation event (not two separate marginals),
conditioned on a valid representative `anchor` of the intermediate observed
weight-set. Every source/model intermediate state of nonzero transition mass
is valid; the certified source strong lumpability and the verified model
projected-row identity identify its next observable row with the anchor's.
Then finite-sum factorization identifies the two-step cylinder masses.

This is the finite-fiber induction's nontrivial length-two case, not yet
an all-horizon source/model observed-prefix law. The eventual all-horizon
result must also handle unrepresented intermediate weight sets (both zero)
and carry the entire observed history. Owner-HPC source/type/axiom gates
are required. Theorem statement is approved as a distinct supporting result.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The probability of the ordered two-observation cylinder `(first,second)`
under the genuine source process agrees with the model's, provided `first`
has a valid genotype-level anchor. Both sides sum over the actual intervening
genotype archives. They do NOT identify the source and model genotype rows. -/
theorem oneMinMax_sourceModel_observedTwoStepCylinder_eq
    {n : Nat} (hn : 0 < n)
    (start anchor : Finset (ECRuntime.BitString n))
    (hstart : start.Nonempty) (hstartUnique : oneMinMaxWeightUnique start)
    (hanchor : anchor.Nonempty) (hanchorUnique : oneMinMaxWeightUnique anchor)
    (first second : Finset Nat) (hanchorWeights : representedWeights anchor = first) :
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        oneMinMaxSourceTotalTransition start mid *
          oneMinMaxSourceObservedRow mid second else 0) =
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        semoTotalTransition oneMinMax start mid *
          oneMinMaxActualProjectedTransition mid second else 0) := by
  classical
  let c : Real := oneMinMaxActualProjectedTransition anchor second
  have hsource_factor (mid : Finset (ECRuntime.BitString n)) :
      (if representedWeights mid = first then
        oneMinMaxSourceTotalTransition start mid *
          oneMinMaxSourceObservedRow mid second else 0) =
      (if representedWeights mid = first then
        oneMinMaxSourceTotalTransition start mid else 0) * c := by
    by_cases hw : representedWeights mid = first
    · simp only [if_pos hw]
      by_cases hm : oneMinMaxSourceTotalTransition start mid = 0
      · simp [hm]
      · have hmidPop : mid.Nonempty :=
          oneMinMaxSourceTotalTransition_preserves_nonempty start mid hstart hm
        have hmidUnique : oneMinMaxWeightUnique mid :=
          oneMinMaxSourceTotalTransition_preserves_weightUnique
            start mid hstartUnique hm
        have hrow : oneMinMaxSourceObservedRow mid second = c := by
          calc
            _ = oneMinMaxSourceObservedRow anchor second :=
              oneMinMaxSourceObservedRow_lumpable
                mid anchor hmidPop hanchor hn hmidUnique hanchorUnique
                (hw.trans hanchorWeights.symm) second
            _ = c := oneMinMaxSourceObservedRow_eq_actual
              anchor second hanchor hn
        rw [hrow]
    · simp [hw]
  have hmodel_factor (mid : Finset (ECRuntime.BitString n)) :
      (if representedWeights mid = first then
        semoTotalTransition oneMinMax start mid *
          oneMinMaxActualProjectedTransition mid second else 0) =
      (if representedWeights mid = first then
        semoTotalTransition oneMinMax start mid else 0) * c := by
    by_cases hw : representedWeights mid = first
    · simp only [if_pos hw]
      by_cases hm : semoTotalTransition oneMinMax start mid = 0
      · simp [hm]
      · have hvalid := oneMinMax_valid_successor_of_positive_weight
          start mid hn hstart hstartUnique hm
        have hrow : oneMinMaxActualProjectedTransition mid second = c :=
          oneMinMax_actualProjectedTransition_eq_of_weightUnique
            mid anchor hvalid.2 hanchorUnique
            (hw.trans hanchorWeights.symm) second
        rw [hrow]
    · simp [hw]
  have hproject :
      (∑ mid : Finset (ECRuntime.BitString n),
        if representedWeights mid = first then
          oneMinMaxSourceTotalTransition start mid else 0) =
      (∑ mid : Finset (ECRuntime.BitString n),
        if representedWeights mid = first then
          semoTotalTransition oneMinMax start mid else 0) := by
    calc
      _ = oneMinMaxSourceObservedRow start first := rfl
      _ = oneMinMaxActualProjectedTransition start first :=
        oneMinMaxSourceObservedRow_eq_actual start first hstart hn
      _ = _ := by
        unfold oneMinMaxActualProjectedTransition
        apply Finset.sum_congr rfl
        intro mid _
        by_cases hw : representedWeights mid = first
        · simpa only [if_pos hw] using
            (semoTotalTransition_valid_row oneMinMax start mid hstart hn).symm
        · simp [hw]
  calc
    _ = (∑ mid : Finset (ECRuntime.BitString n),
          if representedWeights mid = first then
            oneMinMaxSourceTotalTransition start mid else 0) * c := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro mid _
      exact hsource_factor mid
    _ = (∑ mid : Finset (ECRuntime.BitString n),
          if representedWeights mid = first then
            semoTotalTransition oneMinMax start mid else 0) * c := by
      rw [hproject]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro mid _
      exact (hmodel_factor mid).symm

end ECRuntimeMOCO
