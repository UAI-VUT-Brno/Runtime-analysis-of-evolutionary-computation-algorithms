import ECRuntimeMOCO.VVHistoryLastRowExact
import ECRuntimeMOCO.HomogeneousTrajInitialMarginal

/-!
# M1-B2 -- all-time kernel marginal of the original VV observation law

Pass A: Mathlib's genuine Ionescu--Tulcea trajectory has the prescribed
Dirac time-zero state.  The previously HPC-audited `vvActual_nextState_
stateMarginalRecursion` propagates its state marginal by the *original*
finite stochastic matrix kernel, for EVERY time.  Induction identifies the
entire coordinate distribution with iterations of that Markov operator.
No stationarity of events, aperiodicity, or independent time blocks are
assumed.  The next obligations are conditional window hitting and archive
convergence, not another surrogate marginal theorem.
-/
open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- The law of the actual VV observation at every time is the iterated
true transition kernel acting on the initial Dirac measure. -/
theorem vvActual_coordinateMarginal_eq_kernelIterate
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path t)
      (vvFiniteObservationPathLaw P hP start) =
    ((fun μ : Measure State => μ.bind (ECRuntime.transitionKernel P hP))^[t])
      (Measure.dirac start) := by
  have hzero :
      Measure.map (fun path : Nat → State => path 0)
        (vvFiniteObservationPathLaw P hP start) = Measure.dirac start := by
    change Measure.map (fun path : Nat → State => path 0)
      ((Kernel.traj (X := fun _ : Nat => State)
        (fun k => ECRuntime.transitionHistoryKernel P hP k) 0)
        (fun _ : Finset.Iic 0 => start)) = Measure.dirac start
    exact homogeneous_traj_start_timeZero
      (fun k => ECRuntime.transitionHistoryKernel P hP k) start
  induction t with
  | zero => simpa only [Function.iterate_zero_apply] using hzero
  | succ t ih =>
      calc
        Measure.map (fun path : Nat → State => path (t + 1))
            (vvFiniteObservationPathLaw P hP start) =
          (Measure.map (fun path : Nat → State => path t)
            (vvFiniteObservationPathLaw P hP start)).bind
              (ECRuntime.transitionKernel P hP) :=
                vvActual_nextState_stateMarginalRecursion P hP start t
        _ = ((fun μ : Measure State =>
            μ.bind (ECRuntime.transitionKernel P hP))^[t + 1])
              (Measure.dirac start) := by
                simpa only [Function.iterate_succ_apply'] using
                  congrArg (fun μ : Measure State =>
                    μ.bind (ECRuntime.transitionKernel P hP)) ih

end ECRuntimeMOCO
