import ECRuntimeMOCO.VVHistoryStartedFiniteBlock

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Under the actual time-zero VV law, the joint prefix through `t + m`,
conditional on the history through `t`, has the original `partialTraj` law
for almost every history. Its continuation uses the same transition matrix. -/
theorem vvActual_condDistrib_finiteBlock_eq_partialTraj_ae
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State] [StandardBorelSpace State] [Nonempty State]
    (P : ECRuntime.TransitionMatrix State) (hP : ECRuntime.IsStochastic P)
    (start : State) (t m : Nat) :
    condDistrib (Preorder.frestrictLe (t + m)) (Preorder.frestrictLe t)
        (vvFiniteObservationPathLaw P hP start) =ᵐ[
      (vvFiniteObservationPathLaw P hP start).map (Preorder.frestrictLe t)]
      Kernel.partialTraj (X := fun _ : Nat => State)
        (fun s => ECRuntime.transitionHistoryKernel P hP s) t (t + m) := by
  let κ : (s : Nat) → Kernel ((i : Finset.Iic s) → State) State :=
    fun s => ECRuntime.transitionHistoryKernel P hP s
  letI : ∀ s, IsMarkovKernel (κ s) := fun s => inferInstanceAs
    (IsMarkovKernel (ECRuntime.transitionHistoryKernel P hP s))
  let initial := ECRuntime.transitionInitialHistory start
  let μ := Kernel.traj (X := fun _ : Nat => State) κ 0 initial
  let past := Preorder.frestrictLe (π := fun _ : Nat => State) t
  let block := Preorder.frestrictLe (π := fun _ : Nat => State) (t + m)
  have hpast : Measurable past := Preorder.measurable_frestrictLe t
  have hblock : Measurable block := Preorder.measurable_frestrictLe (t + m)
  have hprefix : μ.map past = Kernel.partialTraj (X := fun _ : Nat => State) κ 0 t initial :=
    Kernel.traj_map_frestrictLe_apply (X := fun _ : Nat => State) (κ := κ) 0 t initial
  have hjoint : (μ.map past) ⊗ₘ Kernel.traj (X := fun _ : Nat => State) κ t =
      μ.map (fun path => (past path, path)) := by
    rw [hprefix]
    exact Kernel.partialTraj_compProd_traj (X := fun _ : Nat => State) (κ := κ)
      (Nat.zero_le t) initial
  have hblock_kernel : (Kernel.traj (X := fun _ : Nat => State) κ t).map block =
      Kernel.partialTraj (X := fun _ : Nat => State) κ t (t + m) :=
    Kernel.traj_map_frestrictLe (X := fun _ : Nat => State) (κ := κ) t (t + m)
  have hpair : μ.map (fun path => (past path, block path)) =
      (μ.map past) ⊗ₘ Kernel.partialTraj (X := fun _ : Nat => State) κ t (t + m) := by
    calc
      _ = (μ.map (fun path => (past path, path))).map (Prod.map id block) :=
        (Measure.map_map (measurable_id.prodMap hblock) (hpast.prodMk measurable_id)).symm
      _ = _ := by rw [← hjoint, ← Measure.compProd_map hblock, hblock_kernel]
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hpast hblock hpair

end ECRuntimeMOCO
