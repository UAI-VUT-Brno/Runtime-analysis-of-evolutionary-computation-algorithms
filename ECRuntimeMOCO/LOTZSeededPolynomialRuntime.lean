import ECRuntimeMOCO.LOTZSeededReachableInvariant
import ECRuntimeMOCO.OneMinMaxTrueFrontRuntime
import ECRuntime.AdditiveDrift

/-!
# M2 / Stage 622: global polynomial runtime after canonical LOTZ seeding

The Round-31 certified actual-SEMO invariant is closed under every positive
transition and gives a polynomial expected canonical-deficit drift floor.
A guarded nonnegative potential makes the finite-state additive-drift
argument global, while closed-state runtime transport removes the artificial
invalid-state target for a seeded-valid start. This proves a *conditional
actual algorithm runtime theorem*, not the complete Laumanns--Thiele--Zitzler
source-paper result: getting the first canonical LOTZ genotype from an
arbitrary initial population, and exact paper parameter matching, remain open.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- The true target is discovery of all canonical LOTZ Pareto genotypes. -/
def lotzFullCanonicalTarget {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ∀ j : Nat, j ≤ n → canonicalLOTZ n j ∈ population}

/-- To use global additive drift, invalid seeded states are formally added
as targets; closedness ensures that they cannot be reached from valid starts. -/
def lotzSeededResolvedOrInvalid {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ¬ lotzSeededValid population ∨
    population ∈ lotzFullCanonicalTarget}

/-- Real canonical deficit, guarded to vanish outside the valid seeded
state space. Only valid states matter for the actual algorithm runtime. -/
noncomputable def lotzSeededGuardedPotential {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Real :=
  if lotzSeededValid population then
    lotzMissingCanonicalReal population else 0

/-- Complete canonical coverage has zero canonical-deficit potential. -/
theorem lotzMissingCanonicalReal_zero_of_full {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hfull : population ∈ lotzFullCanonicalTarget) :
    lotzMissingCanonicalReal population = 0 := by
  classical
  have hseen : lotzSeenCanonicalIndices population = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    change j ∈ (Finset.univ.filter
      (fun k : Fin (n + 1) => canonicalLOTZ n k.val ∈ population))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ j, ?_⟩
    exact hfull j.val (by omega)
  simp [lotzMissingCanonicalReal, lotzMissingCanonicalCount, hseen]

/-- The globally guarded potential is nonnegative at every finite state. -/
theorem lotzSeededGuardedPotential_nonneg {n : Nat}
    (population : Finset (ECRuntime.BitString n)) :
    0 ≤ lotzSeededGuardedPotential population := by
  classical
  by_cases hv : lotzSeededValid population
  · simp only [lotzSeededGuardedPotential, if_pos hv]
    unfold lotzMissingCanonicalReal
    exact Nat.cast_nonneg _
  · simp [lotzSeededGuardedPotential, hv]

/-- The guarded potential vanishes on both the full front and the
unreachable invalid-state part of the enlarged target. -/
theorem lotzSeededGuardedPotential_zero_on_target {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (htarget : population ∈ lotzSeededResolvedOrInvalid) :
    lotzSeededGuardedPotential population = 0 := by
  classical
  change ¬ lotzSeededValid population ∨
    population ∈ lotzFullCanonicalTarget at htarget
  rcases htarget with hbad | hfull
  · simp [lotzSeededGuardedPotential, hbad]
  · by_cases hv : lotzSeededValid population
    · simp [lotzSeededGuardedPotential, hv,
        lotzMissingCanonicalReal_zero_of_full population hfull]
    · simp [lotzSeededGuardedPotential, hv]

/-- On a valid seeded state, zero-mass invalid successors contribute
nothing to expected drift; the guarded and unguarded drift coincide. -/
theorem lotzSeededGuardedPotential_drift_eq_of_valid {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hvalid : lotzSeededValid population) :
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzSeededGuardedPotential population =
    ECRuntime.driftAt (semoTotalTransition lotz)
      lotzMissingCanonicalReal population := by
  classical
  unfold ECRuntime.driftAt ECRuntime.expectedValueAfter
  rw [show lotzSeededGuardedPotential population =
      lotzMissingCanonicalReal population from
      (by simp [lotzSeededGuardedPotential, hvalid])]
  apply congrArg (fun z : Real => lotzMissingCanonicalReal population - z)
  apply Finset.sum_congr rfl
  intro next _
  by_cases hz : semoTotalTransition lotz population next = 0
  · simp [hz]
  · have hnext : lotzSeededValid next :=
      lotzSeededValid_successor_of_positive_weight
        population next hn hvalid hz
    rw [show lotzSeededGuardedPotential next =
        lotzMissingCanonicalReal next from
        (by simp [lotzSeededGuardedPotential, hnext])]

/-- A genuine seeded SEMO state that has not yet completed the canonical
front has expected guarded-potential decrease at least `1/(n(n+1))`. -/
theorem lotzSeededGuardedPotential_drift_ge_polynomial {n : Nat}
    (hn : 0 < n) (population : Finset (ECRuntime.BitString n))
    (houtside : population ∉ lotzSeededResolvedOrInvalid) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      ECRuntime.driftAt (semoTotalTransition lotz)
        lotzSeededGuardedPotential population := by
  classical
  have hvalid : lotzSeededValid population := by
    by_contra hbad
    exact houtside (Or.inl hbad)
  have hmissing : ∃ j : Nat, j ≤ n ∧
      canonicalLOTZ n j ∉ population := by
    by_contra hnone
    have hfull : population ∈ lotzFullCanonicalTarget := by
      intro j hj
      by_contra hjnot
      exact hnone ⟨j, hj, hjnot⟩
    exact houtside (Or.inr hfull)
  rw [lotzSeededGuardedPotential_drift_eq_of_valid
    population hn hvalid]
  exact lotzSeededValid_polynomial_drift
    population hn hvalid hmissing

/-- Actual LOTZ SEMO reaches the complete canonical Pareto front in
polynomial expected time from every *seeded, LeadingOnes-unique* initial
population. The first-canonical-point access phase is not discharged. -/
theorem lotzSEMO_seeded_runtimeSup_fullCanonical_le_polynomial {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : lotzSeededValid start) :
    ECRuntime.runtimeSup (semoTotalTransition lotz)
      lotzFullCanonicalTarget start ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      lotzMissingCanonicalReal start) := by
  classical
  have hdenom : (0 : Real) <
      (((n + 1 : Nat) : Real) * (n : Real)) := by
    have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
    positivity
  have hpositive : (0 : Real) <
      1 / (((n + 1 : Nat) : Real) * (n : Real)) :=
    one_div_pos.mpr hdenom
  have hbound := ECRuntime.additiveDrift_runtimeSup_le
    (semoTotalTransition lotz) lotzSeededResolvedOrInvalid
    lotzSeededGuardedPotential
    (1 / (((n + 1 : Nat) : Real) * (n : Real)))
    (semoTotalTransition_stochastic lotz)
    hpositive lotzSeededGuardedPotential_nonneg
    lotzSeededGuardedPotential_zero_on_target
    (lotzSeededGuardedPotential_drift_ge_polynomial hn) start
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzSeededValid q}) :
      (p ∈ lotzFullCanonicalTarget ↔
        p ∈ lotzSeededResolvedOrInvalid) := by
    change lotzSeededValid p at hp
    change (p ∈ lotzFullCanonicalTarget) ↔
      (¬ lotzSeededValid p ∨ p ∈ lotzFullCanonicalTarget)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | lotzSeededValid q})
      (next : Finset (ECRuntime.BitString n))
      (hbad : next ∉ {q | lotzSeededValid q}) :
      semoTotalTransition lotz p next = 0 := by
    change lotzSeededValid p at hp
    change ¬ lotzSeededValid next at hbad
    exact lotzSeededValid_bad_successor_mass_zero p next hn hp hbad
  have hsame := runtimeSup_eq_of_closed_invariant
    (semoTotalTransition lotz)
    {p : Finset (ECRuntime.BitString n) | lotzSeededValid p}
    lotzFullCanonicalTarget lotzSeededResolvedOrInvalid
    hagrees hclosed start hstart
  calc
    ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget start =
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzSeededResolvedOrInvalid start := hsame
    _ ≤ ENNReal.ofReal (ECRuntime.additiveDriftRuntime
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))
        lotzSeededGuardedPotential start) := hbound
    _ = ENNReal.ofReal (ECRuntime.additiveDriftRuntime
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))
        lotzMissingCanonicalReal start) := by
      simp [ECRuntime.additiveDriftRuntime,
        lotzSeededGuardedPotential, hstart]

end ECRuntimeMOCO
