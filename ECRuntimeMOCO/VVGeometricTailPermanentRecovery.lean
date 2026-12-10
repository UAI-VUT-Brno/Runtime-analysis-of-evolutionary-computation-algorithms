import ECRuntimeMOCO.VVPointwiseAlmostSureCompletion
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# M1 / Stage 621: geometric pointwise tails imply permanent VV recovery

A finite-front union bound is useful only after nonvisit tails have been
identified for the *actual* observation law. This stage closes the separate
measure-theoretic step: if every front vector has a geometric finite-prefix
nonvisit bound (under one common law), it is eventually visited almost surely.
The certified deterministic VV archive theorem then yields permanent exact
front recovery. No independence of observations or front-point events is used.
The chain-specific derivation of the geometric premise remains open.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- The zero-probability event of never visiting a given front point follows
from a uniform proper geometric bound on the finite-window nonvisit event. -/
theorem vv_point_never_seen_measure_zero_of_geometric
    (v : Nat × Nat) (pathLaw : Measure (Nat → Nat × Nat))
    (q : ENNReal) (hq : q < 1)
    (hpoint : ∀ N : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ t : Nat, t ≤ N → path t ≠ v} ≤ q ^ N) :
    pathLaw {path : Nat → Nat × Nat |
      ∀ t : Nat, path t ≠ v} = 0 := by
  apply ENNReal.eq_zero_of_le_mul_pow
    (ε := (1 : NNReal)) hq
  intro N
  calc
    pathLaw {path : Nat → Nat × Nat | ∀ t : Nat, path t ≠ v} ≤
        pathLaw {path : Nat → Nat × Nat |
          ∀ t : Nat, t ≤ N → path t ≠ v} := by
      apply measure_mono
      intro path hnever t _ht
      exact hnever t
    _ ≤ q ^ N := hpoint N
    _ = ((1 : NNReal) : ENNReal) * q ^ N := by simp

/-- Geometric nonvisit tails imply eventual visit almost surely. This is
an event statement about trajectories, not an assertion of independence. -/
theorem vv_point_eventually_seen_ae_of_geometric
    (v : Nat × Nat) (pathLaw : Measure (Nat → Nat × Nat))
    (q : ENNReal) (hq : q < 1)
    (hpoint : ∀ N : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ t : Nat, t ≤ N → path t ≠ v} ≤ q ^ N) :
    ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = v := by
  rw [ae_iff]
  simpa only [Set.mem_setOf_eq, not_exists, not_not] using
    vv_point_never_seen_measure_zero_of_geometric v pathLaw q hq hpoint

/-- Permanent *actual* VV archive completion follows from feasible paths
and geometric front-point nonvisitation tails. The input tails still need
to be derived from the source-faithful observation Markov chain. -/
theorem vvRun_permanent_completion_ae_of_geometric_tails
    (feasible front start : Finset (Nat × Nat))
    (pathLaw : Measure (Nat → Nat × Nat))
    (q : ENNReal) (hq : q < 1)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hfeasible : ∀ᵐ path ∂pathLaw, ∀ t : Nat, path t ∈ feasible)
    (hpoint : ∀ v, v ∈ front → ∀ N : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ t : Nat, t ≤ N → path t ≠ v} ≤ q ^ N)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    ∀ᵐ path ∂pathLaw, ∃ N : Nat, ∀ M : Nat, N ≤ M →
      vvRun start ((List.range (M + 1)).map
        (fun t => ({path t} : Finset (Nat × Nat)))) = front := by
  apply vvRun_eventually_permanent_ae_of_pointwise_ae
    feasible front start pathLaw hstart hanti hfeasible
  · intro v hv
    exact vv_point_eventually_seen_ae_of_geometric
      v pathLaw q hq (hpoint v hv)
  · exact hpareto
  · exact hmax

end ECRuntimeMOCO
