import ECRuntimeMOCO.VVPointwiseAlmostSureCompletion
import ECRuntimeMOCO.VVGeometricTailPermanentRecovery

/-!
# M1 / Stage 626: block contraction yields permanent Pareto archive recovery

A common finite-time access probability is insufficient on its own for
geometric nonvisit tails: a conditional Markov/block-restart argument is
still required. This stage packages precisely that remaining assumption as
a recurrence for the genuine path-law event of avoiding a front point over
successive blocks. Induction, Mathlib's ENNReal geometric-zero lemma, and the
certified VV archive theorem then give almost-sure permanent exact recovery.
No independence between observations or visits to distinct points is used.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Geometric nonvisit bound from a one-block survival contraction under
one fixed observation law. The assumption is an event probability about
the actual path, not an independent-sampling surrogate. -/
theorem vv_block_avoid_mass_le_geometric
    (v : Nat × Nat) (pathLaw : Measure (Nat → Nat × Nat))
    (block : Nat) (q : ENNReal)
    (hstart : pathLaw {path : Nat → Nat × Nat |
      ∀ s : Nat, s ≤ block * 0 → path s ≠ v} ≤ 1)
    (hstep : ∀ t : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * (t + 1) → path s ≠ v} ≤
      q * pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * t → path s ≠ v})
    (t : Nat) :
    pathLaw {path : Nat → Nat × Nat |
      ∀ s : Nat, s ≤ block * t → path s ≠ v} ≤ q ^ t := by
  induction t with
  | zero => simpa using hstart
  | succ t ih =>
      calc
        pathLaw {path : Nat → Nat × Nat |
          ∀ s : Nat, s ≤ block * (t + 1) → path s ≠ v} ≤
            q * pathLaw {path : Nat → Nat × Nat |
              ∀ s : Nat, s ≤ block * t → path s ≠ v} := hstep t
        _ ≤ q * q ^ t := mul_le_mul_right ih q
        _ = q ^ (t + 1) := by rw [pow_succ]; ac_rfl

/-- A proper block-contraction factor forces the event of never observing
the specified front vector to have measure zero. -/
theorem vv_block_never_seen_measure_zero
    (v : Nat × Nat) (pathLaw : Measure (Nat → Nat × Nat))
    (block : Nat) (q : ENNReal) (hq : q < 1)
    (hstart : pathLaw {path : Nat → Nat × Nat |
      ∀ s : Nat, s ≤ block * 0 → path s ≠ v} ≤ 1)
    (hstep : ∀ t : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * (t + 1) → path s ≠ v} ≤
      q * pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * t → path s ≠ v}) :
    pathLaw {path : Nat → Nat × Nat |
      ∀ s : Nat, path s ≠ v} = 0 := by
  apply ENNReal.eq_zero_of_le_mul_pow (ε := (1 : NNReal)) hq
  intro t
  calc
    pathLaw {path : Nat → Nat × Nat | ∀ s : Nat, path s ≠ v} ≤
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * t → path s ≠ v} := by
      apply measure_mono
      intro path hp s _
      exact hp s
    _ ≤ q ^ t :=
      vv_block_avoid_mass_le_geometric v pathLaw block q hstart hstep t
    _ = ((1 : NNReal) : ENNReal) * q ^ t := by simp

/-- Block survival contraction for every Pareto point implies permanent
exact recovery by the actual finite-prefix VV update. Feasibility and
Pareto maximality are the source-faithful deterministic obligations. -/
theorem vvRun_permanent_completion_ae_of_block_contraction
    (feasible front start : Finset (Nat × Nat))
    (pathLaw : Measure (Nat → Nat × Nat))
    (block : Nat) (q : ENNReal) (hq : q < 1)
    (hprob : IsProbabilityMeasure pathLaw)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hfeasible : ∀ᵐ path ∂pathLaw, ∀ t : Nat, path t ∈ feasible)
    (hstep : ∀ v, v ∈ front → ∀ t : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * (t + 1) → path s ≠ v} ≤
      q * pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * t → path s ≠ v})
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    ∀ᵐ path ∂pathLaw, ∃ N : Nat, ∀ M : Nat, N ≤ M →
      vvRun start ((List.range (M + 1)).map
        (fun t => ({path t} : Finset (Nat × Nat)))) = front := by
  letI : IsProbabilityMeasure pathLaw := hprob
  apply vvRun_eventually_permanent_ae_of_pointwise_ae
    feasible front start pathLaw hstart hanti hfeasible
  · intro v hv
    have hinit : pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * 0 → path s ≠ v} ≤ 1 := by
      calc
        pathLaw {path : Nat → Nat × Nat |
          ∀ s : Nat, s ≤ block * 0 → path s ≠ v} ≤
            pathLaw Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hzero := vv_block_never_seen_measure_zero
      v pathLaw block q hq hinit (hstep v hv)
    rw [ae_iff]
    simpa only [Set.mem_setOf_eq, not_exists, not_not] using hzero
  · exact hpareto
  · exact hmax

end ECRuntimeMOCO
