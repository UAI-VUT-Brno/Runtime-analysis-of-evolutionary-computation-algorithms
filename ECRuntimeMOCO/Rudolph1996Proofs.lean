import ECRuntimeMOCO.Rudolph1996
import ECRuntime.LevelExitTrajectory

/-!
# C1 proof candidates: absorbing targets and geometric hitting tails

A scalar conditional-survival lemma works for *arbitrary* state spaces once
an actual stochastic process has supplied the survival recursion. Its
finite-horizon mass consequence is proved without an unjustified infinite
expectation interchange. The existing ECRuntime theorem
`hasGeometricTailBound_transitionTrajectoryLevelExit` already proves the
fully stochastic finite-state analogue and is deliberately reused as the
next target, not reproved here. Constructing the genuine general-space
kernel and proving its conditional-survival recursion remain open.
-/

open scoped BigOperators

namespace ECRuntimeMOCO

/-- The uniform entry condition yields the indicated bound at any state
outside the target. -/
theorem targetMass_ge_of_uniformEntry {State : Type*} [MeasurableSpace State]
    (model : TargetTransition State) (delta : ENNReal)
    (h : uniformEntry model delta) (x : State) (hx : x ∉ model.target) :
    delta ≤ targetMass model x := h x hx

/-- Lowering the guaranteed target-entry probability preserves the condition. -/
theorem uniformEntry_mono {State : Type*} [MeasurableSpace State]
    (model : TargetTransition State) (delta small : ENNReal)
    (hsmall : small ≤ delta) (h : uniformEntry model delta) :
    uniformEntry model small := by
  intro x hx
  exact le_trans hsmall (h x hx)

/-- On a finite state space, the existing certified ECRuntime
trajectory theorem converts a uniform target-entry bound directly into a
geometric upper-tail certificate for the *actual first hitting time*.
This is a finite-state bridge only, not Rudolph's general-space theorem. -/
theorem finiteTarget_geometricTail_of_uniformEntry
    {State : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State) (target : Set State)
    [DecidablePred (fun z : State => z ∈ target)]
    (hP : ECRuntime.IsStochastic P) (delta : unitInterval)
    (hentry : ∀ x, x ∉ target →
      (delta : Real) ≤ ECRuntime.finiteEventMass (P x) (fun y => y ∈ target))
    (x : State) (hx : x ∉ target) :
    ECRuntime.HasGeometricTailBound
      (ECRuntime.transitionTrajectoryMeasure P hP x)
      (ECRuntime.transitionTrajectoryFirstHittingTime target x)
      delta := by
  classical
  have hexit : ∀ z, z ∈ targetᶜ →
      (delta : Real) ≤ ECRuntime.finiteEventMass (P z)
        (fun y => y ∉ targetᶜ) := by
    intro z hz
    have heq : (fun y : State => y ∉ targetᶜ) =
        (fun y : State => y ∈ target) := by
      funext y
      apply propext
      simp
    rw [heq]
    exact hentry z hz
  have htail := ECRuntime.hasGeometricTailBound_transitionTrajectoryLevelExit
    P targetᶜ hP delta hexit x hx
  -- Pointwise extensionality avoids transporting a dependent decidability
  -- instance by a set equality (the failing 476--480 rewrite).
  have htime :
      ECRuntime.transitionTrajectoryFirstHittingTime ((targetᶜ)ᶜ) x =
        ECRuntime.transitionTrajectoryFirstHittingTime target x := by
    -- Work pointwise after unfolding: the resulting existential membership
    -- propositions simplify by double-negation, without rewriting a set
    -- beneath its dependent `DecidablePred` argument.
    funext path
    unfold ECRuntime.transitionTrajectoryFirstHittingTime
    simp only [Set.mem_compl_iff, not_not]
  exact htime ▸ htail

/-- If a real nonnegative-state survival function obeys a uniform
one-step failure contraction, it has a geometric upper tail.
This is a numerical reduction, *not* a claim that arbitrary unnormalized
transition families satisfy its premises. -/
theorem abstractSurvival_le_geometric
    (survival : Nat → Real) (delta : Real)
    (hdelta : delta ≤ 1)
    (hstart : survival 0 ≤ 1)
    (hstep : ∀ t, survival (t + 1) ≤ (1 - delta) * survival t)
    (t : Nat) :
    survival t ≤ (1 - delta) ^ t := by
  induction t with
  | zero => simpa using hstart
  | succ t ih =>
      calc
        survival (t + 1) ≤ (1 - delta) * survival t := hstep t
        _ ≤ (1 - delta) * (1 - delta) ^ t :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hdelta)
        _ = (1 - delta) ^ (t + 1) := by rw [pow_succ]; ring

/-- Algebraic finite geometric-series identity (no infinite summation). -/
theorem geometricFiniteSum_identity (q : Real) (N : Nat) :
    (1 - q) * (∑ t ∈ Finset.range N, q ^ t) = 1 - q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- Every finite truncation of the expected waiting-time tail sum obeys
a reciprocal-success bound, conditional on its genuine survival recursion. -/
theorem abstractSurvival_finite_sum_bound
    (survival : Nat → Real) (delta : Real)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1)
    (hstart : survival 0 ≤ 1)
    (hstep : ∀ t, survival (t + 1) ≤ (1 - delta) * survival t)
    (N : Nat) :
    delta * (∑ t ∈ Finset.range N, survival t) ≤ 1 := by
  have hsum : (∑ t ∈ Finset.range N, survival t) ≤
      ∑ t ∈ Finset.range N, (1 - delta) ^ t := by
    apply Finset.sum_le_sum
    intro t ht
    exact abstractSurvival_le_geometric survival delta hdelta_le hstart hstep t
  have hgeo := geometricFiniteSum_identity (1 - delta) N
  have heq : 1 - (1 - delta) = delta := by ring
  rw [heq] at hgeo
  calc
    delta * (∑ t ∈ Finset.range N, survival t) ≤
        delta * (∑ t ∈ Finset.range N, (1 - delta) ^ t) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hdelta_pos)
    _ = 1 - (1 - delta) ^ N := hgeo
    _ ≤ 1 := by
      have hpow : 0 ≤ (1 - delta) ^ N :=
        pow_nonneg (sub_nonneg.mpr hdelta_le) N
      linarith

end ECRuntimeMOCO
