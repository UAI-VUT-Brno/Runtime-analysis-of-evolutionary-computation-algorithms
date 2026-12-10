import ECRuntimeMOCO.OneMinMaxRepresentativeWeightLaw

/-!
# M3-B6g — full projected one-bit mutation law for objective-tied genotypes

Pass A. For a genotype x of Hamming weight w, a uniformly selected single
bit changes the weight to exactly w+1 (at any of n-w zero coordinates)
or w-1 (at any of w one coordinates). No third destination is possible.
Consequently every genotype with objective weight w has the *same number*
of coordinates producing *each possible next objective weight*, not just
the same aggregate upward and downward probabilities. This establishes
the parent-level weight-lumpability input; the genotype archive selector,
source tie policy and archive-level chain coupling remain separate.

Pass B. Reuse the actual `oneBitOffspring`, Mathlib finite-set filtering,
verified one-bit weight change, and verified zero/one multiplicities.
Statements are not promoted until the HPC source, exact-type and transitive
verification checks succeed.
-/

namespace ECRuntimeMOCO

/-- For any target OneMinMax weight, objective-tied parents have exactly
as many genuine one-bit mutation coordinates reaching that weight. This
covers all next weights, not only a preselected up/down event. -/
theorem oneMinMax_equalWeight_oneBitTargetCount
    {n : Nat} (x y : ECRuntime.BitString n)
    (heq : ECRuntime.oneCount x = ECRuntime.oneCount y)
    (targetWeight : Nat) :
    (Finset.univ.filter (fun i : Fin n =>
      ECRuntime.oneCount (oneBitOffspring x i) = targetWeight)).card =
    (Finset.univ.filter (fun i : Fin n =>
      ECRuntime.oneCount (oneBitOffspring y i) = targetWeight)).card := by
  classical
  have hup_count (z : ECRuntime.BitString n)
      (hup : ECRuntime.oneCount z + 1 = targetWeight) :
      Finset.univ.filter (fun i : Fin n =>
        ECRuntime.oneCount (oneBitOffspring z i) = targetWeight) =
        ECRuntime.zeroPositions z := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ECRuntime.mem_zeroPositions]
    constructor
    · intro ht
      cases hb : z i with
      | false => exact rfl
      | true =>
        have hchange : ECRuntime.oneCount (oneBitOffspring z i) + 1 =
            ECRuntime.oneCount z := by
          simpa only [oneBitOffspring] using
            (ECRuntime.oneCount_mutate_single_of_true z i hb)
        omega
    · intro hb
      have hchange := ECRuntime.oneCount_mutate_single_of_false z i hb
      simpa only [oneBitOffspring, hup] using hchange
  have hdown_count (z : ECRuntime.BitString n)
      (hdown : ECRuntime.oneCount z = targetWeight + 1) :
      Finset.univ.filter (fun i : Fin n =>
        ECRuntime.oneCount (oneBitOffspring z i) = targetWeight) =
        oneMinMaxOnePositions z := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      oneMinMaxOnePositions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ht
      cases hb : z i with
      | false =>
        have hchange : ECRuntime.oneCount (oneBitOffspring z i) =
            ECRuntime.oneCount z + 1 := by
          simpa only [oneBitOffspring] using
            (ECRuntime.oneCount_mutate_single_of_false z i hb)
        omega
      | true => exact rfl
    · intro hb
      have hchange := ECRuntime.oneCount_mutate_single_of_true z i hb
      have hchange' : ECRuntime.oneCount (oneBitOffspring z i) + 1 =
          ECRuntime.oneCount z := by
        simpa only [oneBitOffspring] using hchange
      omega
  have hother_count (z : ECRuntime.BitString n)
      (hup : ECRuntime.oneCount z + 1 ≠ targetWeight)
      (hdown : ECRuntime.oneCount z ≠ targetWeight + 1) :
      Finset.univ.filter (fun i : Fin n =>
        ECRuntime.oneCount (oneBitOffspring z i) = targetWeight) = ∅ := by
    apply Finset.filter_false_of_mem
    intro i _ ht
    have hchange := oneCount_oneBitOffspring_neighbor z i
    rcases hchange with hinc | hdec
    · exact hup (by omega)
    · exact hdown (by omega)
  by_cases hup : ECRuntime.oneCount x + 1 = targetWeight
  · have hupY : ECRuntime.oneCount y + 1 = targetWeight := by omega
    rw [hup_count x hup, hup_count y hupY]
    exact (oneMinMax_equalWeight_mutationDirectionMultiplicity x y heq).1
  · have hupY : ECRuntime.oneCount y + 1 ≠ targetWeight := by omega
    by_cases hdown : ECRuntime.oneCount x = targetWeight + 1
    · have hdownY : ECRuntime.oneCount y = targetWeight + 1 := by omega
      rw [hdown_count x hdown, hdown_count y hdownY]
      exact (oneMinMax_equalWeight_mutationDirectionMultiplicity x y heq).2
    · have hdownY : ECRuntime.oneCount y ≠ targetWeight + 1 := by omega
      rw [hother_count x hup hdown, hother_count y hupY hdownY]

end ECRuntimeMOCO
