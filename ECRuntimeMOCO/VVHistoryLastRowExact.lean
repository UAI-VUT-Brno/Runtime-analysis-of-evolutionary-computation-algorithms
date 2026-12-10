import ECRuntimeMOCO.VVActualNextStateHistoryBind
import ECRuntimeMOCO.VVTimeZeroPrefixLaw
import ECRuntimeMOCO.HomogeneousBindViaHistoryLast

/-! M1-B2 same-process genuine finite-state marginal recursion.
Pass A: reduce the true history transition to the original row of P.
Pass B: use Mathlib's Measure.bind_map and certified genuine prefix
consistency to eliminate the history variable. This directly targets
the original chain law at every time, not an assumed iterate. -/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

theorem vvActual_historyKernel_row_eq
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (t : Nat)
    (history : (i : Finset.Iic t) → State) :
    (ECRuntime.transitionHistoryKernel P hP t) history =
      (ECRuntime.transitionKernel P hP)
        (ECRuntime.transitionHistoryLast t history) := by
  rw [ECRuntime.transitionHistoryKernel_apply,
    ECRuntime.transitionKernel_apply]

/-- Critical genuine VV state law: the original trajectory's next
coordinate is the current coordinate's law bound through P. -/
theorem vvActual_nextState_stateMarginalRecursion
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    Measure.map (fun path : Nat → State => path (t + 1))
      (vvFiniteObservationPathLaw P hP start) =
    (Measure.map (fun path : Nat → State => path t)
      (vvFiniteObservationPathLaw P hP start)).bind
        (ECRuntime.transitionKernel P hP) := by
  let μhist : Measure ((i : Finset.Iic t) → State) :=
    (Kernel.partialTraj (X := fun _ : Nat => State)
      (fun k => ECRuntime.transitionHistoryKernel P hP k) 0 t)
      (ECRuntime.transitionInitialHistory start)
  let last : ((i : Finset.Iic t) → State) → State :=
    ECRuntime.transitionHistoryLast t
  have hlast : Measurable last := measurable_pi_apply _
  have hrow : ∀ hist, (ECRuntime.transitionHistoryKernel P hP t) hist =
      (ECRuntime.transitionKernel P hP) (last hist) := by
    intro hist
    exact vvActual_historyKernel_row_eq P hP t hist
  have hprefix : Measure.map (Preorder.frestrictLe t)
      (vvFiniteObservationPathLaw P hP start) = μhist :=
    vvFiniteObservationPathLaw_prefix P hP start t
  have hcoord : Measure.map last μhist =
      Measure.map (fun path : Nat → State => path t)
        (vvFiniteObservationPathLaw P hP start) := by
    rw [← hprefix]
    rw [Measure.map_map hlast (by fun_prop)]
    rfl
  calc
    Measure.map (fun path : Nat → State => path (t + 1))
        (vvFiniteObservationPathLaw P hP start) =
        μhist.bind (ECRuntime.transitionHistoryKernel P hP t) :=
          vvActual_nextStateMarginal_historyBind P hP start t
    _ = μhist.bind (fun hist => (ECRuntime.transitionKernel P hP)
          (last hist)) := by
        congr 1
    _ = (μhist.map last).bind (ECRuntime.transitionKernel P hP) :=
        homogeneous_bind_historyLast μhist (ECRuntime.transitionKernel P hP)
          last hlast
    _ = _ := by rw [hcoord]

end ECRuntimeMOCO
