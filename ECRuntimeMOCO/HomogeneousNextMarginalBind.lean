import ECRuntimeMOCO.HomogeneousTrajJointSuccessor
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Shared M1/C1 critical-path dependency: the second marginal of the
*actual* joint measure obtained by composing a state law with a stochastic
kernel is precisely the kernel bind. This allows an Ionescu--Tulcea
history/next-state factorization to become an all-time measure recursion.
No conditional independence or restart is assumed. -/
open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- Projection of the genuine measure/kernel composition product to the
new state is kernel integration, for an arbitrary measurable state space. -/
theorem homogeneous_map_snd_compProd_eq_bind
    {History State : Type*} [MeasurableSpace History]
    [MeasurableSpace State]
    (μ : Measure History) (κ : Kernel History State)
    [SFinite μ] [IsSFiniteKernel κ] :
    Measure.map (fun pair : History × State => pair.2) (μ.compProd κ) =
      μ.bind κ := by
  apply Measure.ext
  intro event hevent
  rw [Measure.map_apply measurable_snd hevent]
  have hpre : ((fun pair : History × State => pair.2) ⁻¹' event) =
      (Set.univ : Set History) ×ˢ event := by
    ext pair
    simp
  rw [hpre, Measure.compProd_apply_prod MeasurableSet.univ hevent]
  rw [Measure.bind_apply hevent (Kernel.measurable κ).aemeasurable]
  simp

end ECRuntimeMOCO
