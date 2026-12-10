import ECRuntimeMOCO.VVEventuallyPermanentCompletion
import ECRuntimeMOCO.VVAlmostSureArchiveCompletion

/-!
# M1 / Rudolph--Agapie (2000), Stage 586: almost-sure permanent recovery

This upgrades the probability-one *some-prefix* result to the path event
that every later prefix is the complete VV archive, without treating
separate observations as independent. The genuine Markov path-law
visitation argument is still an explicit hypothesis.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A path law concentrated on feasible trajectories that visit each Pareto
vector eventually also concentrates on trajectories that permanently recover
the exact VV front from some finite time onward. -/
theorem vvRun_eventually_always_exact_ae_of_visits_ae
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
        ∃ N : Nat, ∀ M : Nat, N ≤ M →
          vvRun start ((List.range (M + 1)).map
            (fun t => ({path t} : Finset (Nat × Nat)))) = front} = 1 := by
  letI : IsProbabilityMeasure pathLaw := hprob
  have hsubset :
      {path : Nat → Nat × Nat |
        (∀ t : Nat, path t ∈ feasible) ∧
        (∀ v, v ∈ front → ∃ t : Nat, path t = v)} ⊆
      {path : Nat → Nat × Nat |
        ∃ N : Nat, ∀ M : Nat, N ≤ M →
          vvRun start ((List.range (M + 1)).map
            (fun t => ({path t} : Finset (Nat × Nat)))) = front} := by
    rintro path ⟨hfeasible, hvisit⟩
    exact vvRun_eventually_always_exact_of_visits
      feasible front start path hstart hanti hfeasible hvisit hpareto hmax
  apply le_antisymm
  · calc
      pathLaw {path : Nat → Nat × Nat |
          ∃ N : Nat, ∀ M : Nat, N ≤ M →
            vvRun start ((List.range (M + 1)).map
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
            ∃ N : Nat, ∀ M : Nat, N ≤ M →
              vvRun start ((List.range (M + 1)).map
                (fun t => ({path t} : Finset (Nat × Nat)))) = front} :=
        measure_mono hsubset

end ECRuntimeMOCO
