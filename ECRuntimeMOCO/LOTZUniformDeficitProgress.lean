import ECRuntimeMOCO.LOTZIntervalDeficitNormalForm
import ECRuntimeMOCO.LOTZIncompleteBoundaryProgress

/-!
# M2 / Laumanns--Thiele--Zitzler, Stage 567: real deficit progress

Every incomplete canonical LOTZ interval has a specific reachable next
population which lowers the *true* remaining-front count by exactly one,
with actual SEMO transition probability at least 1/(n(n+1)). Closure of
all other SEMO transitions within this interval family remains open.
-/

namespace ECRuntimeMOCO

/-- A legal, strictly improving endpoint move exists from each nonempty,
proper canonical LOTZ interval with a uniform probability floor. -/
theorem canonicalLOTZInterval_uniform_deficit_progress
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hmissing : 0 < lotzIntervalMissing n lo hi) :
    ∃ next : Finset (ECRuntime.BitString n),
      1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
        semoTransitionWeight lotz (canonicalLOTZInterval n lo hi) next ∧
      ∃ newLo newHi : Nat,
        newLo ≤ newHi ∧ newHi ≤ n ∧
        next = canonicalLOTZInterval n newLo newHi ∧
        lotzIntervalMissing n newLo newHi + 1 =
          lotzIntervalMissing n lo hi := by
  rcases canonicalLOTZInterval_incomplete_open_boundary
      n lo hi hlo hhi hmissing with hup | hdown
  · refine ⟨canonicalLOTZInterval n lo (hi + 1),
      canonicalLOTZInterval_upper_uniform_mass n lo hi hlo hup,
      lo, hi + 1, by omega, by omega, rfl, ?_⟩
    exact lotzIntervalMissing_upper_step n lo hi hlo hup
  · refine ⟨canonicalLOTZInterval n (lo - 1) hi,
      canonicalLOTZInterval_lower_uniform_mass n lo hi hdown hlo hhi,
      lo - 1, hi, by omega, hhi, rfl, ?_⟩
    exact lotzIntervalMissing_lower_step n lo hi hdown hlo hhi

end ECRuntimeMOCO
