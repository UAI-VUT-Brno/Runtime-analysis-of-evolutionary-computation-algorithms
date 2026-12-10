import ECRuntimeMOCO.LOTZIntervalMissingPotential
import ECRuntimeMOCO.LOTZIntervalTransitionMass

/-!
# M2 / Laumanns--Thiele--Zitzler (2004), Stage 557: no stalled interval

Previously the probability lower bound required a user-supplied choice of
an open interval endpoint. This stage proves that every nonempty *proper*
canonical LOTZ interval has an open endpoint, and supplies a positive
actual-SEMO transition probability for one of its two extensions. It is a
local progress theorem, not yet a runtime theorem for arbitrary populations:
closure under all one-bit offspring remains to be shown.
-/

namespace ECRuntimeMOCO

/-- Missing a canonical Pareto point means at least one interval endpoint
can still be expanded. The only interval without an expandable endpoint is
the complete canonical front `[0,n]`. -/
theorem canonicalLOTZInterval_incomplete_open_boundary (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hmissing : 0 < lotzIntervalMissing n lo hi) :
    hi < n ∨ 0 < lo := by
  by_contra hclosed
  push Not at hclosed
  have hboundlo : lo ≤ n := le_trans hlo hhi
  have hfull_hi : hi = n := by omega
  have hfull_lo : lo = 0 := by omega
  subst hi
  subst lo
  have hcard : (canonicalLOTZInterval n 0 n).card = n + 1 := by
    rw [canonicalLOTZInterval_card_eq_Icc n 0 n (le_refl n)]
    simp
  unfold lotzIntervalMissing at hmissing
  omega

/-- Every incomplete canonical interval has a *concrete* next interval
whose SEMO transition probability is bounded below by `1/(n(n+1))`.
Both the successor's exact index range and its probability are provided. -/
theorem canonicalLOTZInterval_incomplete_has_uniform_extension (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hmissing : 0 < lotzIntervalMissing n lo hi) :
    (hi < n ∧
      1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
        semoTransitionWeight lotz (canonicalLOTZInterval n lo hi)
          (canonicalLOTZInterval n lo (hi + 1))) ∨
    (0 < lo ∧
      1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
        semoTransitionWeight lotz (canonicalLOTZInterval n lo hi)
          (canonicalLOTZInterval n (lo - 1) hi)) := by
  rcases canonicalLOTZInterval_incomplete_open_boundary n lo hi
      hlo hhi hmissing with hright | hleft
  · exact Or.inl ⟨hright,
      canonicalLOTZInterval_upper_uniform_mass n lo hi hlo hright⟩
  · exact Or.inr ⟨hleft,
      canonicalLOTZInterval_lower_uniform_mass n lo hi hleft hlo hhi⟩

end ECRuntimeMOCO
