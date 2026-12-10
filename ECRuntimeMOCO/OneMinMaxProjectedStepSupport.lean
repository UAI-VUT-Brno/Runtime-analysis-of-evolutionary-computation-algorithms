import ECRuntimeMOCO.OneMinMaxRepresentativeNextWeight
import ECRuntimeMOCO.OneMinMaxOneBitNeighbors

/-!
# M3-B6i: support-level lumpability of the genuine archive selector

Pass A. Previously audited one-bit target multiplicities prove that for
any two objective-tied parents and every actual bit flip of the first,
there exists a bit flip of the second with the SAME resulting objective
weight. The true OneMinMax SEMO selector adds exactly that new weight to
the already represented weights. Hence any one-step *projected archive*
successor reachable from one weight-equivalent archive is also reachable
from the other. This uses the genuine selector, not a projected proxy.

It proves equality of projected supports, NOT equality of transition
PROBABILITIES. The latter additionally requires a weighted bijection or
mass-aggregation argument, and source's residual archive-tie rule remains
a correspondence obligation. The present result is on the direct critical
path to the projected Markov-chain coupling.

Pass B. `Finset.card_pos`, the independently certified per-target bit-flip
count, the certified `oneMinMaxPopulation_weights_step`, and
`Finset.mem_image`; no new hypotheses beyond equal represented weights.
Unverified until HPC source/type/axiom checks.
-/

namespace ECRuntimeMOCO

/-- Every real one-bit mutation from one objective-weight representative
has a matching mutation from any other representative of the same weight. -/
theorem oneMinMax_equalWeight_oneBitSupport {n : Nat}
    (x y : ECRuntime.BitString n)
    (hxy : ECRuntime.oneCount x = ECRuntime.oneCount y)
    (i : Fin n) :
    ∃ j : Fin n, ECRuntime.oneCount (oneBitOffspring x i) =
      ECRuntime.oneCount (oneBitOffspring y j) := by
  classical
  let target := ECRuntime.oneCount (oneBitOffspring x i)
  have hxmem : i ∈ Finset.univ.filter (fun t : Fin n =>
      ECRuntime.oneCount (oneBitOffspring x t) = target) := by
    simp [target]
  have hxpos : 0 < (Finset.univ.filter (fun t : Fin n =>
      ECRuntime.oneCount (oneBitOffspring x t) = target)).card :=
    Finset.card_pos.mpr ⟨i, hxmem⟩
  have hcount := oneMinMax_equalWeight_oneBitTargetCount x y hxy target
  have hypos : 0 < (Finset.univ.filter (fun t : Fin n =>
      ECRuntime.oneCount (oneBitOffspring y t) = target)).card := by
    rw [← hcount]
    exact hxpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hypos
  refine ⟨j, ?_⟩
  have hyw : ECRuntime.oneCount (oneBitOffspring y j) = target := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
  exact hyw.symm

/-- A projected successor of the actual OneMinMax selector can be
matched by a genuine parent/bit choice in any archive representing the
same objective weights. This is support-level, not yet mass lumpability. -/
theorem oneMinMax_projectedStep_support_transfer {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hweights : representedWeights p = representedWeights q)
    (parent : ECRuntime.BitString n) (hparent : parent ∈ p)
    (i : Fin n) :
    ∃ other ∈ q, ∃ j : Fin n,
      representedWeights (semoSelect oneMinMax p (oneBitOffspring parent i)) =
      representedWeights (semoSelect oneMinMax q (oneBitOffspring other j)) := by
  classical
  have hrep : ECRuntime.oneCount parent ∈ representedWeights q := by
    rw [← hweights]
    exact Finset.mem_image.mpr ⟨parent, hparent, rfl⟩
  obtain ⟨other, hother, hotherweight⟩ := Finset.mem_image.mp hrep
  have heq : ECRuntime.oneCount parent = ECRuntime.oneCount other :=
    hotherweight.symm
  obtain ⟨j, hj⟩ := oneMinMax_equalWeight_oneBitSupport parent other heq i
  refine ⟨other, hother, j, ?_⟩
  rw [oneMinMaxPopulation_weights_step,
    oneMinMaxPopulation_weights_step, hj, hweights]

end ECRuntimeMOCO
