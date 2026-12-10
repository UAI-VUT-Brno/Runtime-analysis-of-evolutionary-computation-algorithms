import ECRuntimeMOCO.CauchyAdaptiveBatchExtinction
import ECRuntimeMOCO.CauchyPathwiseEventualSuccess

/-!
# C2 / Stage 640: adaptive-batch bounds for one common infinite path law

Cumulative offspring growth and a conditional recurrence control
finite-prefix failure events of the *same* Boolean success trajectory.
Thus unbounded cumulative sampling yields eventual success almost surely,
without an independence assumption between generations.  The full
Zhang--Hu population-based survivor kernel and the recurrence it must
satisfy are still unproved.
-/

open MeasureTheory Filter

namespace ECRuntimeMOCO

/-- An adaptive batch schedule with unbounded cumulative offspring count
makes the event of never selecting a successful individual null whenever
the explicitly stated path-level survival recurrence holds. -/
theorem cauchy_adaptive_path_eventually_successful
    (pathLaw : Measure (Nat → Bool)) (q : ENNReal) (hq : 0 < q)
    (batchSize : Nat → Nat)
    (hunbounded : Tendsto
      (fun t : Nat => ∑ i ∈ Finset.range t, batchSize i) atTop atTop)
    (hstart : pathLaw {path : Nat → Bool |
      ∀ s : Nat, s ≤ 0 → path s ≠ true} ≤ 1)
    (hstep : ∀ t : Nat,
      pathLaw {path : Nat → Bool |
        ∀ s : Nat, s ≤ t + 1 → path s ≠ true} ≤
      (1 - q) ^ batchSize t *
        pathLaw {path : Nat → Bool |
          ∀ s : Nat, s ≤ t → path s ≠ true}) :
    ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = true := by
  let survival : Nat → ENNReal := fun t =>
    pathLaw {path : Nat → Bool |
      ∀ s : Nat, s ≤ t → path s ≠ true}
  have hlim : Tendsto survival atTop (nhds 0) :=
    cauchy_adaptive_survival_tendsto_zero q hq batchSize
      survival hstart hstep hunbounded
  have hnever_le (t : Nat) :
      pathLaw {path : Nat → Bool |
        ∀ s : Nat, path s ≠ true} ≤ survival t := by
    apply measure_mono
    intro path hp s _
    exact hp s
  have hnever : pathLaw {path : Nat → Bool |
      ∀ s : Nat, path s ≠ true} = 0 := by
    apply le_antisymm ?_ bot_le
    apply ge_of_tendsto hlim
    exact Filter.Eventually.of_forall hnever_le
  rw [ae_iff]
  simpa only [Set.mem_setOf_eq, not_exists, not_not] using hnever

end ECRuntimeMOCO
