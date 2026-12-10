import ECRuntimeMOCO.OneMinMaxRepresentativeWeightEquiv
import ECRuntimeMOCO.OneMinMaxRepresentativeNextWeight

/-!
# M3-B6j: exact aggregate one-bit mutation mass over the real SEMO archive

Pass A: A weight-unique archive chooses its parent uniformly among its actual
stored genotypes. Archives with the same represented weights admit a unique
parent matching in objective-weight space. For each matched pair, the verified
actual-bit mutation multiplicity theorem gives identical counts for *every*
next objective weight. The finite `Finset.sum_bij` therefore identifies the
ENTIRE aggregate mutation count over every real parent and coordinate.

This discharges the parent/offspring mass part of archive-level lumpability,
not merely the reachable support. It is not yet the complete pushforward
transition kernel on projected archives: that requires reindexing the target
population sum through `semoSelect`, and checking the published equal-fitness
tie-replacement rule. Only the actual OneMinMax SEMO archive model is used.

Pass B: reuse `oneMinMaxWeightUnique`, `representedWeights`, and the
certified `oneMinMax_equalWeight_oneBitTargetCount`; reindex via Mathlib
`Finset.sum_bij`. No extra model-specific axioms. HPC verification pending.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- In two weight-unique actual SEMO archives representing identical
objective weights, the total number of real (parent, bit) choices whose
one-bit offspring has any specified objective weight is identical. -/
theorem oneMinMax_archive_oneBitTargetCount_eq {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hp : oneMinMaxWeightUnique p) (hq : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (targetWeight : Nat) :
    (∑ x ∈ p, (Finset.univ.filter (fun i : Fin n =>
      ECRuntime.oneCount (oneBitOffspring x i) = targetWeight)).card) =
    (∑ y ∈ q, (Finset.univ.filter (fun j : Fin n =>
      ECRuntime.oneCount (oneBitOffspring y j) = targetWeight)).card) := by
  classical
  have hexists (x : ECRuntime.BitString n) (hx : x ∈ p) :
      ∃ y ∈ q, ECRuntime.oneCount y = ECRuntime.oneCount x := by
    have hw : ECRuntime.oneCount x ∈ representedWeights q := by
      rw [← hweights]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hw
    exact ⟨y, hy, heq⟩
  let partner (x : ECRuntime.BitString n) (hx : x ∈ p) :
      ECRuntime.BitString n := Classical.choose (hexists x hx)
  have hpartner_mem (x : ECRuntime.BitString n) (hx : x ∈ p) :
      partner x hx ∈ q := (Classical.choose_spec (hexists x hx)).1
  have hpartner_weight (x : ECRuntime.BitString n) (hx : x ∈ p) :
      ECRuntime.oneCount (partner x hx) = ECRuntime.oneCount x :=
    (Classical.choose_spec (hexists x hx)).2
  apply Finset.sum_bij partner
  · intro x hx
    exact hpartner_mem x hx
  · intro x hx y hy hsame
    apply hp hx hy
    calc
      ECRuntime.oneCount x = ECRuntime.oneCount (partner x hx) :=
        (hpartner_weight x hx).symm
      _ = ECRuntime.oneCount (partner y hy) := congrArg ECRuntime.oneCount hsame
      _ = ECRuntime.oneCount y := hpartner_weight y hy
  · intro y hy
    have hw : ECRuntime.oneCount y ∈ representedWeights p := by
      rw [hweights]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hw
    refine ⟨x, hx, ?_⟩
    apply hq (hpartner_mem x hx) hy
    calc
      ECRuntime.oneCount (partner x hx) = ECRuntime.oneCount x :=
        hpartner_weight x hx
      _ = ECRuntime.oneCount y := hxy
  · intro x hx
    exact oneMinMax_equalWeight_oneBitTargetCount
      x (partner x hx) (hpartner_weight x hx).symm targetWeight

end ECRuntimeMOCO
