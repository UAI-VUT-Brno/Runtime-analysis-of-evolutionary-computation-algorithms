import ECRuntimeMOCO.OneMinMaxSourceTwoStepObservedCylinder

/-!
M3-B6ab (Pass A/B): remove the intermediate-anchor assumption from the
true source/model two-step weight-history identity. Every nonzero source or
model row from a valid archive has a nonempty weight-unique successor.
Consequently a first weight class with NO such representative has zero
mass under BOTH actual genotype-level chains. Combined with certified
M3-B6aa, this covers every intermediate weight class, not only those for
which the caller supplies an anchor. This remains a two-step result, not
yet an equality of arbitrary-length observed path measures.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- An unrepresented valid intermediate weight class has zero mass under
both true genotype transition matrices, even when followed by another
observable row. No source/model genotype-row equality is assumed. -/
theorem oneMinMax_sourceModel_unrepresentedTwoStepCylinder_zero
    {n : Nat} (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : start.Nonempty) (hstartUnique : oneMinMaxWeightUnique start)
    (first second : Finset Nat)
    (hno : ¬ ∃ (anchor : Finset (ECRuntime.BitString n)),
       anchor.Nonempty ∧ oneMinMaxWeightUnique anchor ∧
       representedWeights anchor = first) :
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        oneMinMaxSourceTotalTransition start mid *
          oneMinMaxSourceObservedRow mid second else 0) = 0 ∧
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        semoTotalTransition oneMinMax start mid *
          oneMinMaxActualProjectedTransition mid second else 0) = 0 := by
  classical
  constructor
  · apply Finset.sum_eq_zero
    intro mid _
    by_cases hw : representedWeights mid = first
    · have hrow : oneMinMaxSourceTotalTransition start mid = 0 := by
        by_contra hnz
        apply hno
        exact ⟨mid,
          oneMinMaxSourceTotalTransition_preserves_nonempty start mid hstart hnz,
          oneMinMaxSourceTotalTransition_preserves_weightUnique start mid hstartUnique hnz,
          hw⟩
      simp [hw, hrow]
    · simp [hw]
  · apply Finset.sum_eq_zero
    intro mid _
    by_cases hw : representedWeights mid = first
    · have hrow : semoTotalTransition oneMinMax start mid = 0 := by
        by_contra hnz
        have hv := oneMinMax_valid_successor_of_positive_weight
          start mid hn hstart hstartUnique hnz
        apply hno
        exact ⟨mid, hv.1, hv.2, hw⟩
      simp [hw, hrow]
    · simp [hw]

/-- Complete *two-step* source/model observed-cylinder equality without
any representability or anchor assumption on the intermediate weight class.
Both sides are genuine sums over genotype successors. -/
theorem oneMinMax_sourceModel_observedTwoStepCylinder_all
    {n : Nat} (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : start.Nonempty) (hstartUnique : oneMinMaxWeightUnique start)
    (first second : Finset Nat) :
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        oneMinMaxSourceTotalTransition start mid *
          oneMinMaxSourceObservedRow mid second else 0) =
    (∑ mid : Finset (ECRuntime.BitString n),
      if representedWeights mid = first then
        semoTotalTransition oneMinMax start mid *
          oneMinMaxActualProjectedTransition mid second else 0) := by
  classical
  by_cases hex : ∃ (anchor : Finset (ECRuntime.BitString n)),
    anchor.Nonempty ∧ oneMinMaxWeightUnique anchor ∧
      representedWeights anchor = first
  · rcases hex with ⟨anchor, hanchor, hanchorUnique, hw⟩
    exact oneMinMax_sourceModel_observedTwoStepCylinder_eq
      hn start anchor hstart hstartUnique hanchor hanchorUnique
      first second hw
  · obtain ⟨hs, hm⟩ :=
      oneMinMax_sourceModel_unrepresentedTwoStepCylinder_zero
        hn start hstart hstartUnique first second hex
    exact hs.trans hm.symm

end ECRuntimeMOCO
