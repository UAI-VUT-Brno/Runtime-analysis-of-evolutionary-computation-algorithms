import ECRuntimeMOCO.RudolphHistoryLastRowExact
import ECRuntimeMOCO.HomogeneousTrajInitialMarginal
import ECRuntimeMOCO.RudolphIteratedKernelLaw

/-!
# C1-B2 -- all-time marginal of the actual homogeneous path

Pass A: The original homogeneous Ionescu--Tulcea trajectory has a Dirac
initial state.  The already certified general-measurable-state one-step
recursion transports its marginal by `model.kernel`, without any finite
state space or independently restarted process.  Induction thus yields
exactly the source model's previously defined `iteratedLaw`.

This mathematical obligation is distinct from conditional survival and
almost-sure pathwise absorption, which are still open after this candidate.
-/
open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Every time coordinate of the *original* homogeneous trajectory is
exactly the recursively propagated law of `model.kernel`. -/
theorem MarkovTargetKernel.homogeneousTrajectoryLaw_marginal_eq_iteratedLaw
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path t)
      (model.homogeneousTrajectoryLaw start) =
      model.iteratedLaw (Measure.dirac start) t := by
  have hzero :
      Measure.map (fun path : Nat → State => path 0)
        (model.homogeneousTrajectoryLaw start) = Measure.dirac start := by
    letI : ∀ k, IsMarkovKernel (model.homogeneousHistoryKernel k) :=
      fun k => model.homogeneousHistoryKernel_markov k
    rw [model.homogeneousTrajectoryLaw_eq_kernelStart start]
    unfold MarkovTargetKernel.homogeneousTrajectoryKernel
    exact homogeneous_traj_start_timeZero
      (fun k => model.homogeneousHistoryKernel k) start
  induction t with
  | zero => simpa only [MarkovTargetKernel.iteratedLaw] using hzero
  | succ t ih =>
      calc
        Measure.map (fun path : Nat → State => path (t + 1))
            (model.homogeneousTrajectoryLaw start) =
          (Measure.map (fun path : Nat → State => path t)
            (model.homogeneousTrajectoryLaw start)).bind model.kernel :=
              model.homogeneousTrajectoryLaw_stateMarginalRecursion start t
        _ = model.iteratedLaw (Measure.dirac start) (t + 1) := by
          rw [ih]
          rfl

end ECRuntimeMOCO
