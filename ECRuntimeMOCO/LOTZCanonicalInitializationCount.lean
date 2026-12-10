import ECRuntimeMOCO.LOTZCanonicalFrontCoverage
import ECRuntimeMOCO.LOTZCanonicalFamily

/-!
# M2 / Stage 642: exact probability numerator for canonical initial seeding

A uniformly initialized search point is not necessarily a canonical LOTZ
point. The canonical subset has exactly `n+1` members, so its uniform
initialization fraction is positive and known exactly. This provides a
nonvacuous entry event for a two-phase runtime argument, but does not
establish almost-sure entry under subsequent actual SEMO transitions.
-/

namespace ECRuntimeMOCO

/-- Exactly `n+1` bit strings represent the canonical LOTZ Pareto front. -/
theorem canonicalLOTZPopulation_card_eq (n : Nat) :
    (canonicalLOTZPopulation n).card = n + 1 := by
  classical
  unfold canonicalLOTZPopulation
  calc
    ((Finset.univ : Finset (Fin (n + 1))).image
      (fun k => canonicalLOTZ n k.val)).card =
      (Finset.univ : Finset (Fin (n + 1))).card := by
        apply Finset.card_image_of_injOn
        intro a _ha b _hb hab
        exact canonicalLOTZ_injective n hab
    _ = n + 1 := by simp

/-- The fraction of uniform binary search points that immediately seed the
canonical LOTZ front is the exact canonical count divided by search-space
cardinality. This does not alter the algorithm's initialization law. -/
theorem lotz_canonical_uniform_initial_fraction_eq (n : Nat) :
    (canonicalLOTZPopulation n).card / (Fintype.card (ECRuntime.BitString n) : Real) =
      ((n + 1 : Nat) : Real) / (Fintype.card (ECRuntime.BitString n) : Real) := by
  rw [canonicalLOTZPopulation_card_eq]

/-- In particular, direct canonical seeding has strictly positive uniform
initialization fraction in every finite dimension. -/
theorem lotz_canonical_uniform_initial_fraction_pos (n : Nat) :
    0 < (canonicalLOTZPopulation n).card / (Fintype.card (ECRuntime.BitString n) : Real) := by
  rw [canonicalLOTZPopulation_card_eq]
  have hnum : (0 : Real) < ((n + 1 : Nat) : Real) := by positivity
  have hden : (0 : Real) < (Fintype.card (ECRuntime.BitString n) : Real) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ECRuntime.BitString n))
  exact div_pos hnum hden

end ECRuntimeMOCO
