import ECRuntimeMOCO.VVInfiniteObservationCompletion

/-!
# M1 / Rudolph--Agapie (2000), Stage 576: pathwise-to-almost-sure bridge

On the actual path space, probability-one feasibility and eventual visitation
of every Pareto vector imply probability-one finite-time exact VV archive
completion. This does NOT assume irreducibility implies visitation: proving
that input event has probability one for the canonical Mathlib trajectory law
remains the main stochastic obligation.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Any probability measure concentrated on feasible paths visiting each
finite Pareto vector is concentrated on paths whose singleton-observation
VV archive equals the front after some finite prefix. -/
theorem vvRun_eventually_exact_ae_of_visits_ae
    (feasible front start : Finset (Nat × Nat))
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a)
    (pathLaw : Measure (Nat → Nat × Nat))
    (hprob : IsProbabilityMeasure pathLaw)
    (hvisits : pathLaw
      {path : Nat → Nat × Nat |
        (∀ t : Nat, path t ∈ feasible) ∧
        (∀ v, v ∈ front → ∃ t : Nat, path t = v)} = 1) :
    pathLaw
      {path : Nat → Nat × Nat |
        ∃ N : Nat, vvRun start
          ((List.range (N + 1)).map
            (fun t => ({path t} : Finset (Nat × Nat)))) = front} = 1 := by
  letI : IsProbabilityMeasure pathLaw := hprob
  have hsubset :
      {path : Nat → Nat × Nat |
        (∀ t : Nat, path t ∈ feasible) ∧
        (∀ v, v ∈ front → ∃ t : Nat, path t = v)} ⊆
      {path : Nat → Nat × Nat |
        ∃ N : Nat, vvRun start
          ((List.range (N + 1)).map
            (fun t => ({path t} : Finset (Nat × Nat)))) = front} := by
    rintro path ⟨hfeasible, hvisit⟩
    exact vvRun_finite_prefix_eq_front_of_eventual_visits
      feasible front start path hstart hanti hfeasible hvisit
      hpareto hmax
  apply le_antisymm
  · calc
      pathLaw {path : Nat → Nat × Nat |
          ∃ N : Nat, vvRun start
            ((List.range (N + 1)).map
              (fun t => ({path t} : Finset (Nat × Nat)))) = front} ≤
          pathLaw Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  · calc
      (1 : ENNReal) = pathLaw
          {path : Nat → Nat × Nat |
            (∀ t : Nat, path t ∈ feasible) ∧
            (∀ v, v ∈ front → ∃ t : Nat, path t = v)} := hvisits.symm
      _ ≤ pathLaw
          {path : Nat → Nat × Nat |
            ∃ N : Nat, vvRun start
              ((List.range (N + 1)).map
                (fun t => ({path t} : Finset (Nat × Nat)))) = front} :=
        measure_mono hsubset

end ECRuntimeMOCO
