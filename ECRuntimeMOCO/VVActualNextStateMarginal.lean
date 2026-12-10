import ECRuntimeMOCO.VVActualJointSuccessor

/-!
M1-B2 critical path: project the HPC-certified *actual* history/next-state
joint law to its genuine next-state coordinate. This is a non-assumed
marginal law of the original infinite VV observation process, with its
original transition-history kernel. Next obligation: identify this RHS
with the preceding coordinate measure composed with the homogeneous row.
-/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- The genuine time-(t+1) VV marginal is the second marginal of the
certified history/next-state joint transition law. -/
theorem vvActual_nextStateMarginal_joint
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (vvFiniteObservationPathLaw P hP start) =
    Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2)
      (((Kernel.partialTraj (X := fun _ : Nat => State)
         (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
         (ECRuntime.transitionInitialHistory start)).compProd
        (ECRuntime.transitionHistoryKernel P hP t)) := by
  calc
    _ = Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2)
          (Measure.map (fun path : Nat → State =>
            (Preorder.frestrictLe t path, path (t + 1)))
            (vvFiniteObservationPathLaw P hP start)) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          rfl
    _ = _ := congrArg
      (Measure.map (fun pair : ((i : Finset.Iic t) → State) × State => pair.2))
      (vvActual_jointSuccessor P hP start t)

end ECRuntimeMOCO
