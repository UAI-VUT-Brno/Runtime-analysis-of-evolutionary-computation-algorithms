import ECRuntimeMOCO.RudolphActualCompleteConvergence
open MeasureTheory
namespace ECRuntimeMOCOTest
example {State : Type*} [MeasurableSpace State]
    (model : ECRuntimeMOCO.MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) :
    (∑' t : Nat, model.homogeneousTrajectoryLaw start
      {path : Nat → State | path t ∉ model.target}) ≠ ⊤ :=
  model.actual_homogeneous_path_complete_convergence
    delta hdelta habs hentry start
end ECRuntimeMOCOTest
