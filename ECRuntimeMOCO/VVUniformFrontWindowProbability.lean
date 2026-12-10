import ECRuntimeMOCO.VVFiniteFrontCommonWindow
import ECRuntimeMOCO.VVUniformFiniteAccess

/-!
# M1, Stage 596: uniform finite-front one-block access

For a finite irreducible observation chain, each Pareto-vector singleton
has positive probability of being visited within a common finite time
window. Finiteness of both initial states and target front points supplies
one strictly positive lower bound on all of these window probabilities.
This is a conditional path-law theorem with *correct kernel marginals*;
it is not yet a proof of joint coverage or a Markov path construction.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A single positive lower bound applies to finite-window access to any
front vector from any starting state. No aperiodicity or simultaneous-hit
assumption is used. The reference measure and target must satisfy exactly
the hypotheses of finite-state kernel irreducibility. -/
theorem finiteIrreducibleKernel_uniform_front_window
    {State Path : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSpace Path]
    (κ : ProbabilityTheory.Kernel State State)
    (reference : Measure State) (front : Finset State)
    (hmeas : ∀ v ∈ front, MeasurableSet ({v} : Set State))
    (hpositive : ∀ v ∈ front, 0 < reference ({v} : Set State))
    [ProbabilityTheory.Kernel.IsIrreducible reference κ]
    (pathLaw : State → Measure Path) (atTime : Path → Nat → State)
    (hmarginal : ∀ (x : State) (k : Nat) (v : State), v ∈ front →
      pathLaw x {ω | atTime ω k = v} = (κ ^ k) x {v}) :
    ∃ N : Nat, ∃ δ : ENNReal, 0 < δ ∧
      ∀ (x : State) (v : State), v ∈ front →
        δ ≤ pathLaw x (VisitsWithin atTime ({v} : Set State) N) := by
  classical
  obtain ⟨N, hN⟩ := finiteIrreducibleKernel_common_front_window
    κ reference front hmeas hpositive pathLaw atTime hmarginal
  let mass : State × {v : State // v ∈ front} → ENNReal :=
    fun z => pathLaw z.1 (VisitsWithin atTime ({z.2.1} : Set State) N)
  have hmass : ∀ z : State × {v : State // v ∈ front}, 0 < mass z := by
    intro z
    exact hN z.1 z.2.1 z.2.2
  obtain ⟨δ, hδ, hlower⟩ := finite_positive_mass_uniform_lower mass hmass
  refine ⟨N, δ, hδ, ?_⟩
  intro x v hv
  exact hlower (x, ⟨v, hv⟩)

end ECRuntimeMOCO
