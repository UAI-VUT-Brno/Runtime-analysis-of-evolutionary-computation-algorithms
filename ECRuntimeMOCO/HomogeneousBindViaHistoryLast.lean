import ECRuntimeMOCO.HomogeneousNextMarginalBind
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Shared genuine homogeneous Markov step, for M1 and C1.
A measure-extensionality and lintegral-map argument eliminates the history
argument when the conditional law depends only on the last coordinate.
No independence or restarted process is introduced. -/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Integrating the state kernel over the last history coordinate is
exactly integrating it against the pushed-forward state marginal. -/
theorem homogeneous_bind_historyLast
    {History State : Type*} [MeasurableSpace History]
    [MeasurableSpace State]
    (μ : Measure History) (κ : Kernel State State)
    (last : History → State) (hlast : Measurable last) :
    μ.bind (fun hist => κ (last hist)) =
      (μ.map last).bind κ := by
  apply Measure.ext
  intro event hevent
  have hk : Measurable (fun x : State => κ x event) :=
    Kernel.measurable_coe κ hevent
  have hcomposition : Measurable (fun hist : History => κ (last hist)) :=
    (Kernel.measurable κ).comp hlast
  rw [Measure.bind_apply hevent hcomposition.aemeasurable,
    Measure.bind_apply hevent (Kernel.measurable κ).aemeasurable]
  exact (lintegral_map hk hlast).symm

end ECRuntimeMOCO
