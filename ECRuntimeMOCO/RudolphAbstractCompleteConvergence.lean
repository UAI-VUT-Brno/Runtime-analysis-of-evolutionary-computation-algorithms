import ECRuntimeMOCO.RudolphSurvivalConvergence

/-!
# C1, Stage 499: abstract hitting probability convergence

This is the final scalar implication in the classic uniform-entry proof:
a properly defined hitting probability tends to one when its complement
is a nonnegative survival sequence contracting at every time step.
The premise is an actual recurrence for the survival law; the construction
of a measurable-path Markov process from a general state-space kernel
remains a separate obligation.
-/

open Filter

namespace ECRuntimeMOCO

/-- A uniform geometric bound on failure probability gives the matching
finite-time lower bound on the success (ever-hit) probability. -/
theorem abstractHitProbability_ge_geometric
    (hit : Nat → Real) (delta : Real)
    (hdelta_le : delta ≤ 1)
    (hstart : 1 - hit 0 ≤ 1)
    (hstep : ∀ t, 1 - hit (t + 1) ≤
      (1 - delta) * (1 - hit t)) (t : Nat) :
    1 - (1 - delta) ^ t ≤ hit t := by
  have h := abstractSurvival_le_geometric
    (fun j => 1 - hit j) delta hdelta_le hstart hstep t
  linarith

/-- The probability of having visited the target converges to one as soon
as the actual survival probabilities satisfy a uniform positive contraction. -/
theorem abstractHitProbability_tendsto_one
    (hit : Nat → Real) (delta : Real)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ 1)
    (hnonneg : ∀ t, 0 ≤ 1 - hit t)
    (hstart : 1 - hit 0 ≤ 1)
    (hstep : ∀ t, 1 - hit (t + 1) ≤
      (1 - delta) * (1 - hit t)) :
    Tendsto hit atTop (nhds (1 : Real)) := by
  have hzero : Tendsto (fun t : Nat => 1 - hit t)
      atTop (nhds (0 : Real)) :=
    abstractSurvival_tendsto_zero (fun t => 1 - hit t)
      delta hdelta_pos hdelta_le hnonneg hstart hstep
  have hsub : Tendsto (fun t : Nat => 1 - (1 - hit t))
      atTop (nhds (1 - (0 : Real))) :=
    tendsto_const_nhds.sub hzero
  have heq : (fun t : Nat => 1 - (1 - hit t)) = hit := by
    funext t
    ring
  rw [heq] at hsub
  simpa using hsub

end ECRuntimeMOCO
