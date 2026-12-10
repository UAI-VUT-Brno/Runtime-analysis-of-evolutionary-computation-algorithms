import ECRuntimeMOCO.VVEventuallyPermanentCompletion

/-!
# M1 / Rudolph--Agapie (2000), Stage 591: fixed-horizon VV completion event

A finite-window hitting theorem for a Markov observation process needs a
fixed-horizon event, rather than an existential eventual-completion time.
The theorem below bridges simultaneous visits to every Pareto vector by
horizon N to the *actual* singleton-observation VV archive at horizon N.
It does not assume independence or assert that the marginal-positive
probabilities alone imply simultaneous hitting.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Feasibility and complete-front visits by a specified horizon imply an
exact VV archive at that same horizon. -/
theorem vvRun_exact_of_bounded_visits
    (feasible front start : Finset (Nat × Nat))
    (path : Nat → Nat × Nat) (N : Nat)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hfeasible : ∀ t : Nat, t ≤ N → path t ∈ feasible)
    (hvisits : ∀ v, v ∈ front → ∃ t : Nat, t ≤ N ∧ path t = v)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a) :
    vvRun start ((List.range (N + 1)).map
      (fun t => ({path t} : Finset (Nat × Nat)))) = front := by
  classical
  have harchive :
      vvRun start
        (((List.range (N + 1)).map path).map
          (fun v => ({v} : Finset (Nat × Nat)))) = front := by
    apply vvRun_singletons_eq_front_of_seen
      feasible front start ((List.range (N + 1)).map path)
      hstart hanti
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact hfeasible i (by
        have hlt : i < N + 1 := List.mem_range.mp hi
        omega)
    · intro v hv
      apply Finset.mem_union.mpr
      right
      obtain ⟨t, ht, hpath⟩ := hvisits v hv
      have hvlist : v ∈ (List.range (N + 1)).map path := by
        apply List.mem_map.mpr
        exact ⟨t, List.mem_range.mpr (by omega), hpath⟩
      simpa using hvlist
    · exact hpareto
    · exact hmax
  simpa only [List.map_map, Function.comp_def] using harchive

/-- The joint bounded-visitation event is included in the exact archive
completion event. This is the finite-window path probability interface. -/
theorem vvRun_bounded_visits_probability_le_completion
    (feasible front start : Finset (Nat × Nat))
    (N : Nat)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a)
    (pathLaw : Measure (Nat → Nat × Nat)) :
    pathLaw {path : Nat → Nat × Nat |
      (∀ t : Nat, t ≤ N → path t ∈ feasible) ∧
      (∀ v, v ∈ front → ∃ t : Nat, t ≤ N ∧ path t = v)} ≤
    pathLaw {path : Nat → Nat × Nat |
      vvRun start ((List.range (N + 1)).map
        (fun t => ({path t} : Finset (Nat × Nat)))) = front} := by
  apply measure_mono
  rintro path ⟨hfeasible, hvisits⟩
  exact vvRun_exact_of_bounded_visits feasible front start path N
    hstart hanti hfeasible hvisits hpareto hmax

end ECRuntimeMOCO
