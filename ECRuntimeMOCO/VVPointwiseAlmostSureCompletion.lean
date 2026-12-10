import ECRuntimeMOCO.VVAlmostSurePermanentCompletion

/-!
# M1, Stage 601: finite-front almost-sure conjunction

Individual almost-sure visits to each member of the finite Pareto front
can be combined into a single almost-sure event. Together with almost-sure
feasibility this yields eventual *permanent* recovery by the actual VV
singleton-observation archive. No independence of target-hitting events is
assumed. Obtaining individual almost-sure visits from the actual observation
kernel's path law remains a separate research obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Finitely many pointwise almost-sure target-visitation properties imply
almost-sure permanent exact recovery of the complete VV Pareto archive.
This theorem uses the almost-everywhere interface so it does not require
an unproved measurability assertion about the terminal archive map. -/
theorem vvRun_eventually_permanent_ae_of_pointwise_ae
    (feasible front start : Finset (Nat × Nat))
    (pathLaw : Measure (Nat → Nat × Nat))
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hfeasible : ∀ᵐ path ∂pathLaw, ∀ t : Nat, path t ∈ feasible)
    (hvisit : ∀ v, v ∈ front →
      ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = v)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    ∀ᵐ path ∂pathLaw, ∃ N : Nat, ∀ M : Nat, N ≤ M →
      vvRun start ((List.range (M + 1)).map
        (fun t => ({path t} : Finset (Nat × Nat)))) = front := by
  classical
  have hfinite : ∀ s : Finset (Nat × Nat),
      (∀ v, v ∈ s → ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = v) →
      ∀ᵐ path ∂pathLaw, ∀ v, v ∈ s → ∃ t : Nat, path t = v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        filter_upwards [] with path
        intro v hv
        simp at hv
    | @insert a s ha ih =>
        intro hs
        have hhead : ∀ᵐ path ∂pathLaw, ∃ t : Nat, path t = a :=
          hs a (Finset.mem_insert_self a s)
        have htail : ∀ᵐ path ∂pathLaw,
            ∀ v, v ∈ s → ∃ t : Nat, path t = v :=
          ih (by
            intro v hv
            exact hs v (Finset.mem_insert_of_mem hv))
        filter_upwards [hhead, htail] with path hp hq
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hp
        · exact hq v hv
  have hfront : ∀ᵐ path ∂pathLaw,
      ∀ v, v ∈ front → ∃ t : Nat, path t = v :=
    hfinite front hvisit
  filter_upwards [hfeasible, hfront] with path hfeas hseen
  exact vvRun_eventually_always_exact_of_visits
    feasible front start path hstart hanti hfeas hseen hpareto hmax

end ECRuntimeMOCO
