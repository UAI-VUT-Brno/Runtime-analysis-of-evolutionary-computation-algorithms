import ECRuntimeMOCO.RudolphFiniteWindowGeometricTail
import ECRuntimeMOCO.RudolphAbsorbingPathEvents

/-!
# C1, Stage 604: eventually permanent target membership on actual paths

Strictly positive uniform entry yields almost-sure *ever* hitting by the
certified path-law geometric argument. If the supplied path measure is
also concentrated on genuinely absorbing target trajectories, then the
first target hit is permanent almost everywhere. Unlike a claim about
all arbitrary sequences, the absorption hypothesis is made only almost
surely under the genuine path measure. Constructing that law and deriving
its almost-sure absorption from the kernel remains open.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A positive uniform entry minorant and almost-sure pathwise absorption
imply eventual permanent target residence for almost every full trajectory.
The probability law is required to have the iterated-kernel marginals. -/
theorem MarkovTargetKernel.path_eventually_absorbed_ae
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State)
    (pathLaw : Measure (Nat → State))
    (hprob : IsProbabilityMeasure pathLaw)
    (hmarginal : ∀ t : Nat,
      pathLaw {path | path t ∈ model.target} =
        model.iteratedLaw (Measure.dirac start) t model.target)
    (habsPath : ∀ᵐ path ∂pathLaw,
      IsAbsorbingTargetPath
        (fun (path : Nat → State) (i : Nat) => path i)
        model.target path) :
    ∀ᵐ path ∂pathLaw,
      ∃ N : Nat, ∀ t : Nat, N ≤ t → path t ∈ model.target := by
  letI : IsProbabilityMeasure pathLaw := hprob
  have hhit : pathLaw (EverVisits
      (fun (path : Nat → State) (i : Nat) => path i) model.target) = 1 :=
    model.path_ever_hit_eq_one_of_positive_entry
      delta hdelta habs hentry start pathLaw hprob hmarginal
  have hever : ∀ᵐ path ∂pathLaw,
      path ∈ EverVisits
        (fun (path : Nat → State) (i : Nat) => path i) model.target :=
    (mem_ae_iff_prob_eq_one model.path_ever_hit_measurable).2 hhit
  filter_upwards [hever, habsPath] with path hpath habsorbing
  obtain ⟨N, hN⟩ := hpath
  refine ⟨N, ?_⟩
  intro t hNt
  induction t, hNt using Nat.le_induction with
  | base => exact hN
  | succ j _ ih => exact habsorbing j ih

end ECRuntimeMOCO
