import ECRuntimeMOCO.OneMinMaxSourceTrajectoryLaw

/-!
M3-B6w: finite-horizon observation on the LITERAL source genotype paths.
Pass A: the original source and repository genotype trajectories differ under
objective-equal replacement. Their potential observable equivalence must be
stated on *entire finite histories* of represented weights; recording only a
single final marginal would not establish a hitting-time law. This file makes
the observation/restriction compatibility exact and source-specific. It does
NOT yet identify probabilities of these histories between the two chains.
Pass B: reuse the certified source Ionescu--Tulcea path law (Proof123) and
simple dependent-function restriction, with no extra probabilistic axioms.
UNVERIFIED until independent owner-HPC build/type/axiom gates.
-/
namespace ECRuntimeMOCO

/-- The complete weight-set observation of an actual source genotype path. -/
noncomputable def oneMinMaxSourceObservedHistory {n : Nat}
    (path : Nat → Finset (ECRuntime.BitString n)) :
    Nat → Finset Nat :=
  fun t => representedWeights (path t)

/-- The objective-weight observation of an actual finite source prefix. -/
noncomputable def oneMinMaxSourceObservedPrefix {n : Nat} {t : Nat}
    (history : (i : Finset.Iic t) → Finset (ECRuntime.BitString n)) :
    (i : Finset.Iic t) → Finset Nat :=
  fun i => representedWeights (history i)

/-- Observe-then-restrict and restrict-then-observe are identical *at every
history coordinate*, including the initial archive and all holding steps.
This is the measurable-cylinder interface needed for source/model law transfer. -/
theorem oneMinMaxSourceObservedHistory_restrict {n : Nat}
    (path : Nat → Finset (ECRuntime.BitString n)) (t : Nat) :
    Preorder.frestrictLe t (oneMinMaxSourceObservedHistory path) =
      oneMinMaxSourceObservedPrefix (Preorder.frestrictLe t path) := by
  rfl

end ECRuntimeMOCO
