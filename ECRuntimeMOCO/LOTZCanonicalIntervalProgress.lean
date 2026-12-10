import ECRuntimeMOCO.LOTZCanonicalExtensionMass

/-!
# M2 / E3, Stage 532: actual SEMO growth from canonical LOTZ intervals

This module replaces an arbitrary canonical population by a *concrete*
contiguous interval indexed by [lo,hi]. Its boundary parent is present,
the neighboring genotype is absent, and the already established SEMO
transition law assigns quantitative mass to extending either boundary.
No claim is made yet that *all* SEMO transitions preserve the interval.
-/

namespace ECRuntimeMOCO

/-- All canonical LOTZ genotypes with first-objective index in [lo,hi]. -/
noncomputable def canonicalLOTZInterval (n lo hi : Nat) :
    Finset (ECRuntime.BitString n) := by
  classical
  exact (Finset.Icc lo hi).image (canonicalLOTZ n)

/-- A canonical interval has no noncanonical member. -/
theorem canonicalLOTZInterval_family (n lo hi : Nat) (hhi : hi ≤ n) :
    ∀ parent ∈ canonicalLOTZInterval n lo hi,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j := by
  classical
  intro parent hp
  obtain ⟨j, hj, hparent⟩ := Finset.mem_image.mp hp
  refine ⟨j, le_trans (Finset.mem_Icc.mp hj).2 hhi, hparent.symm⟩

/-- The right endpoint belongs to a nonempty canonical interval. -/
theorem canonicalLOTZInterval_upper_mem (n lo hi : Nat) (hlo : lo ≤ hi) :
    canonicalLOTZ n hi ∈ canonicalLOTZInterval n lo hi := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨hi, Finset.mem_Icc.mpr ⟨hlo, le_refl hi⟩, rfl⟩

/-- The next canonical point is not already in the interval. -/
theorem canonicalLOTZInterval_upper_fresh (n lo hi : Nat) (hhi : hi < n) :
    canonicalLOTZ n (hi + 1) ∉ canonicalLOTZInterval n lo hi := by
  classical
  intro hmem
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
  have hbound : j ≤ hi := (Finset.mem_Icc.mp hj).2
  have hne : j ≠ hi + 1 := by omega
  exact (canonicalLOTZ_ne_of_ne n j (hi + 1)
    (by omega) (by omega) hne) heq

/-- The left endpoint belongs to a nonempty canonical interval. -/
theorem canonicalLOTZInterval_lower_mem (n lo hi : Nat) (hlo : lo ≤ hi) :
    canonicalLOTZ n lo ∈ canonicalLOTZInterval n lo hi := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨lo, Finset.mem_Icc.mpr ⟨le_refl lo, hlo⟩, rfl⟩

/-- A smaller canonical index cannot already be in the interval. -/
theorem canonicalLOTZInterval_lower_fresh (n lo hi : Nat)
    (hlo : 0 < lo) (hhi : hi ≤ n) :
    canonicalLOTZ n (lo - 1) ∉ canonicalLOTZInterval n lo hi := by
  classical
  intro hmem
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
  have hbound : lo ≤ j := (Finset.mem_Icc.mp hj).1
  have hjhi : j ≤ hi := (Finset.mem_Icc.mp hj).2
  have hjn : j ≤ n := le_trans hjhi hhi
  have hprev : lo - 1 ≤ n := by omega
  have hne : j ≠ lo - 1 := by omega
  exact (canonicalLOTZ_ne_of_ne n j (lo - 1)
    hjn hprev hne) heq

/-- Every proper right boundary has an actual accepted SEMO extension with
one extra genotype and probability at least one uniform parent/bit choice. -/
theorem canonicalLOTZInterval_upper_progress (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi < n) :
    ∃ next : Finset (ECRuntime.BitString n),
      next = insert (canonicalLOTZ n (hi + 1))
        (canonicalLOTZInterval n lo hi) ∧
      next.card = (canonicalLOTZInterval n lo hi).card + 1 ∧
      1 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz (canonicalLOTZInterval n lo hi) next := by
  exact canonicalLOTZ_upper_extension_mass_and_card
    (canonicalLOTZInterval n lo hi) hi hhi
    (canonicalLOTZInterval_upper_mem n lo hi hlo)
    (canonicalLOTZInterval_family n lo hi (by omega))
    (canonicalLOTZInterval_upper_fresh n lo hi hhi)

/-- Symmetric quantitative extension at the left boundary. -/
theorem canonicalLOTZInterval_lower_progress (n lo hi : Nat)
    (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi ≤ n) :
    ∃ next : Finset (ECRuntime.BitString n),
      next = insert (canonicalLOTZ n (lo - 1))
        (canonicalLOTZInterval n lo hi) ∧
      next.card = (canonicalLOTZInterval n lo hi).card + 1 ∧
      1 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz (canonicalLOTZInterval n lo hi) next := by
  have hp : lo - 1 + 1 = lo := by omega
  obtain ⟨next, heq, hcard, hmass⟩ :=
    canonicalLOTZ_lower_extension_mass_and_card
      (canonicalLOTZInterval n lo hi) (lo - 1) (by omega)
      (by simpa only [hp] using
        canonicalLOTZInterval_lower_mem n lo hi hbound)
      (canonicalLOTZInterval_family n lo hi hhi)
      (canonicalLOTZInterval_lower_fresh n lo hi hlo hhi)
  exact ⟨next, by simpa only [hp] using heq, hcard, hmass⟩

end ECRuntimeMOCO
