import ECRuntimeMOCO.OneMinMaxArchiveMutationMassInvariant
import ECRuntimeMOCO.CovantesOsunaEtAl2020Proofs

/-!
# M3-B6k — exactly matching *selected* weight-extension choices

Pass A: the published-style SEMO archive update changes the represented
objective set by inserting the offspring weight, including rejections.
For a weight not already represented, the projected successor equals
`insert targetWeight oldWeights` iff the offspring has exactly that weight.
This is an actual post-selection event, not the raw mutation count alone.
Transport the proven aggregate mutation multiplicity equality through
this iff. Both archives must be weight-unique and represent the same
weights. The remaining stochastic lumpability step is normalization and
reindexing the full next-population kernel, followed by the paper's tie
convention check. Do not infer that correspondence from event counts alone.

Pass B: reuse the certified `oneMinMaxPopulation_weights_step`, Proof102's
full parent/bit multiplicity, and `Finset.filter_congr`; no new axioms.
HPC unverified.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- A new objective weight uniquely determines its insertion into the
current represented set. -/
private theorem insert_eq_insert_new_iff {s : Finset Nat}
    {target : Nat} (htarget : target ∉ s) (w : Nat) :
    insert w s = insert target s ↔ w = target := by
  classical
  constructor
  · intro heq
    have hmem : target ∈ insert w s := by
      rw [heq]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h.symm
    · exact False.elim (htarget h)
  · intro h
    rw [h]

/-- The actual genotype-level selector has the same number of legal
parent/flip choices adding a specified previously missing objective
weight, for any two archives with the same represented weights. -/
theorem oneMinMax_projectedNewWeightChoiceCount_eq {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hp : oneMinMaxWeightUnique p) (hq : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (target : Nat) (hmissing : target ∉ representedWeights p) :
    (∑ x ∈ p, (Finset.univ.filter (fun i : Fin n =>
      representedWeights (semoSelect oneMinMax p (oneBitOffspring x i)) =
        insert target (representedWeights p))).card) =
    (∑ y ∈ q, (Finset.univ.filter (fun j : Fin n =>
      representedWeights (semoSelect oneMinMax q (oneBitOffspring y j)) =
        insert target (representedWeights q))).card) := by
  classical
  have hmissingq : target ∉ representedWeights q := by
    rw [← hweights]
    exact hmissing
  have hfilter (pop : Finset (ECRuntime.BitString n))
      (hmiss : target ∉ representedWeights pop)
      (x : ECRuntime.BitString n) :
      (Finset.univ.filter (fun i : Fin n =>
        representedWeights (semoSelect oneMinMax pop (oneBitOffspring x i)) =
          insert target (representedWeights pop))).card =
      (Finset.univ.filter (fun i : Fin n =>
        ECRuntime.oneCount (oneBitOffspring x i) = target)).card := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [oneMinMaxPopulation_weights_step]
    exact insert_eq_insert_new_iff hmiss _
  calc
    (∑ x ∈ p, (Finset.univ.filter (fun i : Fin n =>
      representedWeights (semoSelect oneMinMax p (oneBitOffspring x i)) =
        insert target (representedWeights p))).card) =
      ∑ x ∈ p, (Finset.univ.filter (fun i : Fin n =>
        ECRuntime.oneCount (oneBitOffspring x i) = target)).card := by
          apply Finset.sum_congr rfl
          intro x _
          exact hfilter p hmissing x
    _ = ∑ y ∈ q, (Finset.univ.filter (fun j : Fin n =>
        ECRuntime.oneCount (oneBitOffspring y j) = target)).card :=
        oneMinMax_archive_oneBitTargetCount_eq p q hp hq hweights target
    _ = ∑ y ∈ q, (Finset.univ.filter (fun j : Fin n =>
      representedWeights (semoSelect oneMinMax q (oneBitOffspring y j)) =
        insert target (representedWeights q))).card := by
          apply Finset.sum_congr rfl
          intro y _
          exact (hfilter q hmissingq y).symm

end ECRuntimeMOCO
