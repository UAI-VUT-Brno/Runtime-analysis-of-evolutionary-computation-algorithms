import ECRuntimeMOCO.OneMinMaxSourceTwoStepObservedCylinder
import Mathlib

/-!
M3-B6ac: all finite joint observed-weight *recursive cylinder masses* of the
literal source and the actual SEMO model. The two genotype kernels are NOT
equal: tied-objective incumbent replacement differs. The proof proceeds
by induction on the entire observed history, factoring each next observed
weight fiber against one valid reference archive. Such an archive need not
exist: the two genuine transition matrices then assign that fiber zero
probability, by their certified positive-step validity invariants.

This is the mathematical all-length finite-state recursion. An additional,
separately audited path-measure/pushforward identification must connect
this recursion to the original Ionescu--Tulcea observation-cylinder events
before claiming the final published paper source/model hitting-time law.
-/

namespace ECRuntimeMOCO
open scoped BigOperators
set_option maxHeartbeats 600000

/-- The probability weight of the entire ordered list of successive
represented-weight observations under an arbitrary genotype transition
matrix. This is the exact finite recursive path sum, not a product of
independent one-step marginals. -/
noncomputable def oneMinMaxObservedFiniteCylinderMass {n : Nat}
    (P : ECRuntime.TransitionMatrix (Finset (ECRuntime.BitString n))) :
    Finset (ECRuntime.BitString n) → List (Finset Nat) → Real
  | _, [] => 1
  | start, observed :: later =>
      ∑ next : Finset (ECRuntime.BitString n),
        if representedWeights next = observed then
          P start next * oneMinMaxObservedFiniteCylinderMass P next later
        else 0

/-- Equality of every joint finite observed-cylinder recursion of the
actual source tie-replacing chain and the formal SEMO genotype chain,
starting at ANY two valid archives with identical represented weights.
No independence or genotype-kernel equality is assumed. -/
theorem oneMinMax_sourceModel_observedFiniteCylinderMass_eq
    {n : Nat} (hn : 0 < n) :
    ∀ (observations : List (Finset Nat))
      (sourceStart modelStart : Finset (ECRuntime.BitString n)),
        sourceStart.Nonempty → oneMinMaxWeightUnique sourceStart →
        modelStart.Nonempty → oneMinMaxWeightUnique modelStart →
        representedWeights sourceStart = representedWeights modelStart →
        oneMinMaxObservedFiniteCylinderMass
          (oneMinMaxSourceTotalTransition (n := n)) sourceStart observations =
        oneMinMaxObservedFiniteCylinderMass
          (semoTotalTransition oneMinMax) modelStart observations := by
  classical
  intro observations
  induction observations with
  | nil =>
      intro sourceStart modelStart hs hsUnique hm hmUnique hw
      simp [oneMinMaxObservedFiniteCylinderMass]
  | cons observed later ih =>
      intro sourceStart modelStart hs hsUnique hm hmUnique hwStart
      by_cases hex : ∃ (anchor : Finset (ECRuntime.BitString n)),
        anchor.Nonempty ∧ oneMinMaxWeightUnique anchor ∧
          representedWeights anchor = observed
      · rcases hex with ⟨anchor, ha, haUnique, hwAnchor⟩
        let c : Real := oneMinMaxObservedFiniteCylinderMass
          (oneMinMaxSourceTotalTransition (n := n)) anchor later
        have hanchorEq :
            c = oneMinMaxObservedFiniteCylinderMass
              (semoTotalTransition oneMinMax) anchor later :=
          ih anchor anchor ha haUnique ha haUnique rfl
        have hsource_factor (mid : Finset (ECRuntime.BitString n)) :
            (if representedWeights mid = observed then
              oneMinMaxSourceTotalTransition sourceStart mid *
                oneMinMaxObservedFiniteCylinderMass
                  (oneMinMaxSourceTotalTransition (n := n)) mid later else 0) =
            (if representedWeights mid = observed then
              oneMinMaxSourceTotalTransition sourceStart mid else 0) * c := by
          by_cases hweight : representedWeights mid = observed
          · simp only [if_pos hweight]
            by_cases hzero : oneMinMaxSourceTotalTransition sourceStart mid = 0
            · simp [hzero]
            · have hmid : mid.Nonempty :=
                oneMinMaxSourceTotalTransition_preserves_nonempty
                  sourceStart mid hs hzero
              have hmidUnique : oneMinMaxWeightUnique mid :=
                oneMinMaxSourceTotalTransition_preserves_weightUnique
                  sourceStart mid hsUnique hzero
              have htail := ih mid anchor hmid hmidUnique ha haUnique
                (hweight.trans hwAnchor.symm)
              have htailC :
                  oneMinMaxObservedFiniteCylinderMass
                    (oneMinMaxSourceTotalTransition (n := n)) mid later = c :=
                htail.trans hanchorEq.symm
              rw [htailC]
          · simp [hweight]
        have hmodel_factor (mid : Finset (ECRuntime.BitString n)) :
            (if representedWeights mid = observed then
              semoTotalTransition oneMinMax modelStart mid *
                oneMinMaxObservedFiniteCylinderMass
                  (semoTotalTransition oneMinMax) mid later else 0) =
            (if representedWeights mid = observed then
              semoTotalTransition oneMinMax modelStart mid else 0) * c := by
          by_cases hweight : representedWeights mid = observed
          · simp only [if_pos hweight]
            by_cases hzero : semoTotalTransition oneMinMax modelStart mid = 0
            · simp [hzero]
            · have hvalid := oneMinMax_valid_successor_of_positive_weight
                modelStart mid hn hm hmUnique hzero
              have htail := ih anchor mid ha haUnique hvalid.1 hvalid.2
                (hwAnchor.trans hweight.symm)
              have htailC :
                  oneMinMaxObservedFiniteCylinderMass
                    (semoTotalTransition oneMinMax) mid later = c :=
                htail.symm
              rw [htailC]
          · simp [hweight]
        have hproject :
            (∑ mid : Finset (ECRuntime.BitString n),
              if representedWeights mid = observed then
                oneMinMaxSourceTotalTransition sourceStart mid else 0) =
            (∑ mid : Finset (ECRuntime.BitString n),
              if representedWeights mid = observed then
                semoTotalTransition oneMinMax modelStart mid else 0) := by
          calc
            _ = oneMinMaxSourceObservedRow sourceStart observed := rfl
            _ = oneMinMaxActualProjectedTransition sourceStart observed :=
              oneMinMaxSourceObservedRow_eq_actual
                sourceStart observed hs hn
            _ = oneMinMaxActualProjectedTransition modelStart observed :=
              oneMinMax_actualProjectedTransition_eq_of_weightUnique
                sourceStart modelStart hsUnique hmUnique hwStart observed
            _ = _ := by
              unfold oneMinMaxActualProjectedTransition
              apply Finset.sum_congr rfl
              intro mid _
              by_cases hw : representedWeights mid = observed
              · simpa only [if_pos hw] using
                  (semoTotalTransition_valid_row oneMinMax modelStart mid hm hn).symm
              · simp [hw]
        change
          (∑ mid : Finset (ECRuntime.BitString n),
            if representedWeights mid = observed then
              oneMinMaxSourceTotalTransition sourceStart mid *
                oneMinMaxObservedFiniteCylinderMass
                  (oneMinMaxSourceTotalTransition (n := n)) mid later else 0) =
          (∑ mid : Finset (ECRuntime.BitString n),
            if representedWeights mid = observed then
              semoTotalTransition oneMinMax modelStart mid *
                oneMinMaxObservedFiniteCylinderMass
                  (semoTotalTransition oneMinMax) mid later else 0)
        calc
          _ = (∑ mid : Finset (ECRuntime.BitString n),
                 if representedWeights mid = observed then
                   oneMinMaxSourceTotalTransition sourceStart mid else 0) * c := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro mid _
                exact hsource_factor mid
          _ = (∑ mid : Finset (ECRuntime.BitString n),
                 if representedWeights mid = observed then
                   semoTotalTransition oneMinMax modelStart mid else 0) * c := by
                rw [hproject]
          _ = _ := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro mid _
              exact (hmodel_factor mid).symm
      · have hsourceZero :
            (∑ mid : Finset (ECRuntime.BitString n),
              if representedWeights mid = observed then
                oneMinMaxSourceTotalTransition sourceStart mid *
                  oneMinMaxObservedFiniteCylinderMass
                    (oneMinMaxSourceTotalTransition (n := n)) mid later else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro mid _
          by_cases hweight : representedWeights mid = observed
          · have hzero : oneMinMaxSourceTotalTransition sourceStart mid = 0 := by
              by_contra hnz
              apply hex
              exact ⟨mid,
                oneMinMaxSourceTotalTransition_preserves_nonempty
                  sourceStart mid hs hnz,
                oneMinMaxSourceTotalTransition_preserves_weightUnique
                  sourceStart mid hsUnique hnz, hweight⟩
            simp [hweight, hzero]
          · simp [hweight]
        have hmodelZero :
            (∑ mid : Finset (ECRuntime.BitString n),
              if representedWeights mid = observed then
                semoTotalTransition oneMinMax modelStart mid *
                  oneMinMaxObservedFiniteCylinderMass
                    (semoTotalTransition oneMinMax) mid later else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro mid _
          by_cases hweight : representedWeights mid = observed
          · have hzero : semoTotalTransition oneMinMax modelStart mid = 0 := by
              by_contra hnz
              have hv := oneMinMax_valid_successor_of_positive_weight
                modelStart mid hn hm hmUnique hnz
              apply hex
              exact ⟨mid, hv.1, hv.2, hweight⟩
            simp [hweight, hzero]
          · simp [hweight]
        change
          (∑ mid : Finset (ECRuntime.BitString n),
            if representedWeights mid = observed then
              oneMinMaxSourceTotalTransition sourceStart mid *
                oneMinMaxObservedFiniteCylinderMass
                  (oneMinMaxSourceTotalTransition (n := n)) mid later else 0) =
          (∑ mid : Finset (ECRuntime.BitString n),
            if representedWeights mid = observed then
              semoTotalTransition oneMinMax modelStart mid *
                oneMinMaxObservedFiniteCylinderMass
                  (semoTotalTransition oneMinMax) mid later else 0)
        exact hsourceZero.trans hmodelZero.symm

end ECRuntimeMOCO
