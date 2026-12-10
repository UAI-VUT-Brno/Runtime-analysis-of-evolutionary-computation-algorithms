import ECRuntimeMOCO.CauchySourceFixedScaleSelectedPopulation

/-!
C2-B4c: faithfully retain genotype identities after source q-tournament.
Pass A: the published CEP/FEP operator retains k contestant INDICES, not a
set of distinct point locations. Equal-location survivors remain distinct
individuals. Thus pushing forward to an ordinary Finset of RealPoint would
silently collapse duplicates and can invalidate k-population assertions.
Keep the index tag with each actual genotype in the full 2k contestant array.
This is indispensable for the pending full selected-genotype Markov kernel.
The present deterministic tagging interface is NOT the full random kernel,
nor an epsilon-optimal absorption claim.
Pass B: use the Proof123-certified genuine batch/selection composition and
Finset.image; no new assumptions, no independence-of-tournaments shortcut.
UNVERIFIED until owner-HPC checks.
-/
namespace ECRuntimeMOCO

/-- Actual survivors with their original contestant identity, preserving
duplicates of continuous genotype values as distinct individuals. -/
noncomputable def epSourceSelectedTaggedIndividuals (k d : Nat)
    (parents offspring : Fin k → RealPoint d)
    (survivors : Finset (Fin (2 * k))) :
    Finset (Fin (2 * k) × RealPoint d) := by
  classical
  exact survivors.image (fun i =>
    (i, epSourceFixedScaleContestants k d parents offspring i))

/-- The tagged genotype map is globally injective, including when two
selected source individuals happen to have identical real coordinates. -/
theorem epSourceSelectedTaggedIndividuals_injective (k d : Nat)
    (parents offspring : Fin k → RealPoint d) :
    Function.Injective (fun i : Fin (2 * k) =>
      (i, epSourceFixedScaleContestants k d parents offspring i)) := by
  intro i j hij
  exact congrArg Prod.fst hij

/-- A given actual source contestant is retained exactly when its original
index is retained. No uniqueness assumption on numerical genotypes. -/
theorem epSourceSelectedTaggedIndividuals_mem_iff (k d : Nat)
    (parents offspring : Fin k → RealPoint d)
    (survivors : Finset (Fin (2 * k))) (i : Fin (2 * k)) :
    (i, epSourceFixedScaleContestants k d parents offspring i) ∈
        epSourceSelectedTaggedIndividuals k d parents offspring survivors ↔
      i ∈ survivors := by
  classical
  constructor
  · intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    have hji : j = i := congrArg Prod.fst heq
    simpa only [hji] using hj
  · intro h
    exact Finset.mem_image.mpr ⟨i, h, rfl⟩

end ECRuntimeMOCO
