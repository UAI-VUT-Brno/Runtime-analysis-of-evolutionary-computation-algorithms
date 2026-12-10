import ECRuntimeMOCO.RudolphActualPathEventuallyPermanent

/-!
# C1-B4a: complete convergence on the genuine continuous-state path law

Pass A: the previously certified actual trajectory marginal law and
geometric survival estimate show that the SUM (over all times) of bad
coordinate-event probabilities is finite.  This establishes complete
convergence, stronger than convergence in probability and conceptually
distinct from almost-sure eventual residence.  No independence and no
additional Markov process are postulated. The kernel's uniform-entry and
absorption assumptions must still be justified for Rudolph's original EP.

Pass B: use `ENNReal.tsum_le_tsum`, `tsum_geometric_lt_top`, the certified
actual-path marginal and the genuine iterated-kernel survival inequality.
Unverified until paper-local HPC gates succeed.
-/

open MeasureTheory
namespace ECRuntimeMOCO

/-- Summability of the actual trajectory's failure probabilities under
a genuine uniform-entry absorbing Markov kernel. -/
theorem MarkovTargetKernel.actual_homogeneous_path_complete_convergence
    {State : Type*} [MeasurableSpace State]
    (model : MarkovTargetKernel State)
    (delta : ENNReal) (hdelta : 0 < delta)
    (habs : ∀ x, x ∈ model.target → model.kernel x model.target = 1)
    (hentry : ∀ x, x ∉ model.target →
      delta ≤ model.kernel x model.target)
    (start : State) :
    (∑' t : Nat, model.homogeneousTrajectoryLaw start
      {path : Nat → State | path t ∉ model.target}) ≠ ⊤ := by
  have hbound (t : Nat) :
      model.homogeneousTrajectoryLaw start
        {path : Nat → State | path t ∉ model.target} ≤
        (1 - delta) ^ t := by
    calc
      model.homogeneousTrajectoryLaw start
          {path : Nat → State | path t ∉ model.target} =
        (Measure.map (fun path : Nat → State => path t)
          (model.homogeneousTrajectoryLaw start)) model.targetᶜ := by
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
  have hsum :
      (∑' t : Nat, model.homogeneousTrajectoryLaw start
        {path : Nat → State | path t ∉ model.target}) ≤
      (∑' t : Nat, (1 - delta) ^ t) :=
    ENNReal.tsum_le_tsum hbound
  have htop : (∑' t : Nat, (1 - delta) ^ t) ≠ ⊤ :=
    ne_of_lt ((tsum_geometric_lt_top (r := 1 - delta)).mpr hcontract)
  exact ne_top_of_le_ne_top htop hsum

end ECRuntimeMOCO
