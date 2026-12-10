import ECRuntimeMOCO.VVActualAllTimeMarginal

/-! Frozen statement-type checks for M1-B2. No weaker conditional lemma. -/
namespace ECRuntimeMOCOTest
open MeasureTheory ProbabilityTheory

example {State : Type*} [MeasurableSpace State]
    (step : (t : Nat) → Kernel ((i : Finset.Iic t) → State) State)
    [∀ t, IsMarkovKernel (step t)] (start : State) :
    Measure.map (fun path : Nat → State => path 0)
      ((Kernel.traj (X := fun _ : Nat => State) step 0)
        (fun _ : Finset.Iic 0 => start)) = Measure.dirac start :=
  ECRuntimeMOCO.homogeneous_traj_start_timeZero step start

example {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path t)
      (ECRuntimeMOCO.vvFiniteObservationPathLaw P hP start) =
    ((fun μ : Measure State => μ.bind (ECRuntime.transitionKernel P hP))^[t])
      (Measure.dirac start) :=
  ECRuntimeMOCO.vvActual_coordinateMarginal_eq_kernelIterate P hP start t

end ECRuntimeMOCOTest
