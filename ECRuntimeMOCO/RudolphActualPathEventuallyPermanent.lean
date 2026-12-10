import ECRuntimeMOCO.RudolphActualAllTimeMarginal
import ECRuntimeMOCO.RudolphPointStartedSurvival
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# C1-B3b: eventual permanent membership on the genuine Markov trajectory

Pass A. With absorbing target and uniform positive one-step target-entry
probability δ > 0, the *actual path's* probability of lying outside the
target at time t is at most (1 - δ)^t. This is an identity of the actual
Ionescu--Tulcea marginals (Proof 97 certified), not a restart/independence
assumption. Since the bound is summable, the FIRST Borel--Cantelli lemma
yields a.s. only finitely many times outside target. Thus a.s. the actual
trajectory permanently resides in the target after some finite time.
No independence of the states or any newly postulated path law is used.
This is stronger than first hitting, conditional on the published model's
uniform-entry and absorbing-target hypotheses. A separate source-paper
audit must justify those assumptions for the original algorithm.

Pass B. Mathlib `MeasureTheory.ae_eventually_notMem`,
`tsum_geometric_lt_top`, and the certified all-time path marginal,
iterated-kernel survival, and measure-map identities. Unverified candidate.
-/

open MeasureTheory Filter

namespace ECRuntimeMOCO

/-- Almost-sure eventual permanent target residence on the *actual*
homogeneous Ionescu--Tulcea process, with no independence hypothesis. -/
theorem MarkovTargetKernel.actual_homogeneous_path_eventually_permanent_ae
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) :
    ∀ᵐ path ∂(model.homogeneousTrajectoryLaw start),
      ∃ N : Nat, ∀ t : Nat, N ≤ t → path t ∈ model.target := by
  let μ : Measure (Nat → State) := model.homogeneousTrajectoryLaw start
  let bad : Nat → Set (Nat → State) :=
    fun t => {path | path t ∈ model.targetᶜ}
  have hbound (t : Nat) : μ (bad t) ≤ (1 - delta) ^ t := by
    calc
      μ (bad t) =
        (Measure.map (fun path : Nat → State => path t) μ)
          model.targetᶜ := by
            rw [Measure.map_apply (measurable_pi_apply t)
              model.target_measurable.compl]
            rfl
      _ = model.iteratedLaw (Measure.dirac start) t model.targetᶜ := by
        exact congrArg (fun ρ : Measure State => ρ model.targetᶜ)
          (model.homogeneousTrajectoryLaw_marginal_eq_iteratedLaw start t)
      _ ≤ (1 - delta) ^ t :=
        model.dirac_survival_le_geometric delta habs hentry start t
  have hcontract : 1 - delta < (1 : ENNReal) :=
    ENNReal.sub_lt_self (by simp) (by norm_num) (ne_of_gt hdelta)
  have hfinite : (∑' t : Nat, μ (bad t)) ≠ ⊤ := by
    have hsum : (∑' t : Nat, μ (bad t)) ≤
        ∑' t : Nat, (1 - delta) ^ t :=
      ENNReal.tsum_le_tsum hbound
    have htop : (∑' t : Nat, (1 - delta) ^ t) ≠ ⊤ :=
      ne_of_lt ((tsum_geometric_lt_top (r := 1 - delta)).mpr hcontract)
    exact ne_top_of_le_ne_top htop hsum
  have hae : ∀ᵐ path ∂μ, ∀ᶠ t : Nat in atTop, path ∉ bad t :=
    MeasureTheory.ae_eventually_notMem hfinite
  filter_upwards [hae] with path hpath
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hpath
  refine ⟨N, ?_⟩
  intro t ht
  have hnot : path ∉ bad t := hN t ht
  simpa only [bad, Set.mem_setOf_eq, Set.mem_compl_iff, not_not] using hnot

end ECRuntimeMOCO
