import ECRuntimeMOCO.RudolphActualPathEventuallyPermanent

open MeasureTheory

namespace ECRuntimeMOCOTest

example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) :
    ∀ᵐ path ∂(model.homogeneousTrajectoryLaw start),
      ∃ N : Nat, ∀ t : Nat, N ≤ t → path t ∈ model.target :=
  model.actual_homogeneous_path_eventually_permanent_ae
    delta hdelta habs hentry start

end ECRuntimeMOCOTest
