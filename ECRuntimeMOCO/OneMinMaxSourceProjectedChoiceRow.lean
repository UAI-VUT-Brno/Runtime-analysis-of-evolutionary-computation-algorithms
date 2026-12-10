import ECRuntimeMOCO.OneMinMaxSourceTieObservationalStep
import ECRuntimeMOCO.OneMinMaxActualProjectedLumpability

/-!
# M3-B6q — source Algorithm 1 stochastic observation row and uniqueness

Pass A (mathematics). For the published OneMinMax Algorithm 1, a proposal
with an objective already present REPLACES its representative: source
rejection checks strict domination, then removes all weakly dominated
incumbents. The certified repository SEMO selector instead rejects such a
proposal. The repaired B6p theorem shows the represented objective weights
are nonetheless updated identically for EACH concrete chosen parent/bit.

For a uniform parent and one-bit coordinate, the objective-weight law is a
finite sum over those actual choices. Therefore the source observable row
and the already certified fully pushed-forward original-model row agree,
INCLUDING the equal-weight replacement mass and rejected self-loops.
The original source selection also preserves one-representative-per-weight
uniqueness. This is not an equality of the genotype kernels and does not
by itself construct/couple the complete source process; that is the next
critical source theorem before transferring the exact H_n runtime.

Pass B. Reuse B6p observational equality, the certified exact actual choice
pushforward B6n and weight lumpability B6o; use Mathlib finite-sum
congruence. Do not modify any certified SEMO source or substitute a proxy
mutation process. All new declarations are UNVERIFIED pending owner HPC.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Source-specific objective-weight transition row, summing the actual
uniform parent/coordinate choices after the literal source tie policy.
The raw row is normalized on nonempty populations and positive dimensions;
invalid rows have mass zero, like `semoTransitionWeight`. -/
noncomputable def oneMinMaxSourceProjectedChoiceRow {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) : Real := by
  classical
  exact ∑ parent ∈ population, ∑ i : Fin n,
    if representedWeights (oneMinMaxSourceStrictSelect population
        (oneBitOffspring parent i)) = nextWeights then
      1 / ((population.card : Real) * (n : Real)) else 0

/-- The actual source Algorithm 1 and the independently certified repository
SEMO process have identical complete ONE-STEP objective-weight rows. -/
theorem oneMinMax_sourceProjectedChoiceRow_eq_actual {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    oneMinMaxSourceProjectedChoiceRow population nextWeights =
      oneMinMaxActualProjectedTransition population nextWeights := by
  classical
  rw [oneMinMax_actualProjectedTransition_eq_choiceMass]
  unfold oneMinMaxSourceProjectedChoiceRow
  apply Finset.sum_congr rfl
  intro parent _
  apply Finset.sum_congr rfl
  intro i _
  rw [oneMinMax_sourceStrictSelect_observationally_eq_semoSelect]

/-- Unlike a genotype-level identity claim, the original strict/weak
replacement policy REALLY preserves weight uniqueness, including duplicate
objective genotypes that replace their former representative. -/
theorem oneMinMax_sourceStrictSelect_preserves_weightUnique {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hunique : oneMinMaxWeightUnique population) :
    oneMinMaxWeightUnique (oneMinMaxSourceStrictSelect population child) := by
  classical
  rw [oneMinMaxSourceStrictSelect_eq_filter_insert]
  change Set.InjOn
    (fun x : ECRuntime.BitString n => ECRuntime.oneCount x)
    (↑(insert child (population.filter
      (fun parent => ¬ weakDominates (oneMinMax child) (oneMinMax parent)))) :
      Set (ECRuntime.BitString n))
  intro a ha b hb heq
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at ha hb
  -- Do not use `rcases ... with rfl` here: it can eliminate the named
  -- parameter `child`, preventing the subsequent domination lemmas from
  -- elaborating. Keep both membership equalities explicitly instead.
  rcases ha with ha | ⟨ha, hna⟩
  · rcases hb with hb | ⟨hb, hnb⟩
    · exact ha.trans hb.symm
    · exact False.elim (hnb
        ((oneMinMax_weakDominates_iff child b).mpr
          (by simpa only [ha] using heq)))
  · rcases hb with hb | ⟨hb, hnb⟩
    · exact False.elim (hna
        ((oneMinMax_weakDominates_iff child a).mpr
          (by simpa only [hb] using heq.symm)))
    · exact hunique ha hb heq

/-- The source weight-observable one-step kernel depends only on the set of
represented objective weights for actual weight-unique archives. -/
theorem oneMinMax_sourceProjectedChoiceRow_lumpable {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hp : oneMinMaxWeightUnique p) (hq : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (nextWeights : Finset Nat) :
    oneMinMaxSourceProjectedChoiceRow p nextWeights =
      oneMinMaxSourceProjectedChoiceRow q nextWeights := by
  rw [oneMinMax_sourceProjectedChoiceRow_eq_actual,
    oneMinMax_sourceProjectedChoiceRow_eq_actual]
  exact oneMinMax_actualProjectedTransition_eq_of_weightUnique
    p q hp hq hweights nextWeights

end ECRuntimeMOCO
