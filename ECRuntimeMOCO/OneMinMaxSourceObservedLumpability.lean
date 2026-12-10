import ECRuntimeMOCO.OneMinMaxSourceObservedRow

/-!
M3-B6u: genuine Algorithm 1 SOURCE genotype matrix is strongly lumpable
under represented objective-weight sets on its actual valid archives.

Pass A. Proof120 certified equality of the SOURCE total stochastic row's
observable pushforward with the model observable row; earlier certified
results show the latter depends only on represented weights for archives
with unique weight representatives. This is the source-specific sufficient
condition for extending one-step equality to all finite observation
cylinders. The all-time cylinder induction and exact hitting-time
expectation transfer remain open: this theorem is NOT itself a published
runtime theorem.

Pass B. Reuse certified Proof120 source-row projection and Proof111
complete weight-lumpability; no genotype-level kernel equality is claimed.
-/
namespace ECRuntimeMOCO

/-- The *source* total genotype Markov row, projected to objective weights,
is invariant under changing representatives while retaining the same
represented-weight set, on nonempty weight-unique populations. -/
theorem oneMinMaxSourceObservedRow_lumpable {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hp : p.Nonempty) (hq : q.Nonempty) (hn : 0 < n)
    (huniqueP : oneMinMaxWeightUnique p)
    (huniqueQ : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (nextWeights : Finset Nat) :
    oneMinMaxSourceObservedRow p nextWeights =
      oneMinMaxSourceObservedRow q nextWeights := by
  rw [oneMinMaxSourceObservedRow_eq_actual p nextWeights hp hn,
    oneMinMaxSourceObservedRow_eq_actual q nextWeights hq hn]
  exact oneMinMax_actualProjectedTransition_eq_of_weightUnique
    p q huniqueP huniqueQ hweights nextWeights

end ECRuntimeMOCO
