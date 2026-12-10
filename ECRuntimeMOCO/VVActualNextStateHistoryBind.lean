import ECRuntimeMOCO.VVActualNextStateMarginal
import ECRuntimeMOCO.HomogeneousNextMarginalBind

/-! M1-B2 next critical mathematical step. On the original VV path law,
the next-state marginal is the bind of the *actual* history measure with
the stochastic transition kernel. The remaining necessary reduction is
that the kernel depends only on the last history coordinate; that yields
the state-space recursion and actual matrix-power marginals. -/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

theorem vvActual_nextStateMarginal_historyBind
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (vvFiniteObservationPathLaw P hP start) =
    ((Kernel.partialTraj (X := fun _ : Nat => State)
       (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
       (ECRuntime.transitionInitialHistory start)).bind
      (ECRuntime.transitionHistoryKernel P hP t) := by
  rw [vvActual_nextStateMarginal_joint]
  exact homogeneous_map_snd_compProd_eq_bind _ _

end ECRuntimeMOCO
