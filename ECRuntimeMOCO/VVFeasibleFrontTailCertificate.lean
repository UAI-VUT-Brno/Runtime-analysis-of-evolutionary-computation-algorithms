import ECRuntimeMOCO.VVFiniteFrontActualFailureBound

/-!
# M1 / Stage 616: feasible-path quantitative VV completion

The Round-30 finite-front union estimate charges infeasible observations
separately. Here we discharge precisely that term when the observation law
is supported on feasible prefixes. The resulting exponential noncompletion
bound concerns the actual finite-prefix `vvRun`, not an abstract archive.
The remaining paper-level obligation is deriving uniform visit tails from
its irreducible observation kernel (with a correct path-space coupling).
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- If the observation law almost surely stays feasible over the finite
horizon, the actual VV archive misses the exact Pareto front with at most
a finite-front union of geometric nonvisit tails. -/
theorem vvRun_actual_failure_le_front_geometric_of_feasible
    (feasible front start : Finset (Nat × Nat))
    (N : Nat) (pathLaw : Measure (Nat → Nat × Nat)) (q : ENNReal)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a)
    (hfeasible : pathLaw {path : Nat → Nat × Nat |
      ∃ t : Nat, t ≤ N ∧ path t ∉ feasible} = 0)
    (hpoint : ∀ v, v ∈ front →
      pathLaw {path : Nat → Nat × Nat |
        ∀ t : Nat, t ≤ N → path t ≠ v} ≤ q ^ N) :
    pathLaw {path : Nat → Nat × Nat |
      vvRun start ((List.range (N + 1)).map
        (fun t => ({path t} : Finset (Nat × Nat)))) ≠ front} ≤
      (front.card : ENNReal) * q ^ N := by
  have hbound := vvRun_actual_failure_le_finite_front_tails
    feasible front start N pathLaw q hstart hanti hpareto hmax hpoint
  rw [hfeasible, zero_add] at hbound
  exact hbound

end ECRuntimeMOCO
