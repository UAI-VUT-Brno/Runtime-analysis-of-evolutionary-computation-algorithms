import ECRuntimeMOCO.CauchyTournamentJointOpponentSupport
import ECRuntimeMOCO.CauchyTournamentFullOpponentMass

/-!
C2-B3, mathematical pass A: the paper's q distinct self-excluding opponents
are drawn separately for every contestant. Given a nonempty legal support for
each contestant, the product of the certified uniform marginals is a genuine
normalized law on the WHOLE finite array of opponent-set draws. This is the
first nontrivial probabilistic joint-law obligation; score computation and
source-faithful randomized top-k survivor selection remain open.

Pass B: reuse the existing per-contestant `...sum_univ` theorem and Mathlib's
finite product-of-sums identity `Fintype.prod_sum` (already used in the verified
ECRuntime.BernoulliWaitingExtraction and MultiLevelCoupledTrajectory).
Neither random mutation nor the source's fitness/tie discrepancy is replaced.
-/
namespace ECRuntimeMOCO

/-- Every contestant has a nonempty legal opponent support: the precise
sampling precondition (in the source, q does not exceed 2k-1). -/
def epTournamentSamplingAdmissible (k q : Nat) : Prop :=
  ∀ a : Fin (2 * k), (epTournamentLegalOpponentSets k q a).Nonempty

/-- The true joint q-distinct opponent-draw weight is normalized on the
entire (finite) draw space. No informal independence between runtime
waiting periods is assumed: this is only independence of the tournament
opponent draws explicitly specified by the algorithm. -/
theorem epTournamentJointOpponentWeight_normalized (k q : Nat)
    (hadmissible : epTournamentSamplingAdmissible k q) :
    (∑ draw : Fin (2 * k) → Finset (Fin (2 * k)),
      epTournamentJointOpponentWeight k q draw) = 1 := by
  classical
  have hfactor :
      (∑ draw : Fin (2 * k) → Finset (Fin (2 * k)),
        ∏ a : Fin (2 * k), epTournamentOpponentUniformWeight k q a (draw a)) =
      ∏ a : Fin (2 * k),
        ∑ s : Finset (Fin (2 * k)), epTournamentOpponentUniformWeight k q a s := by
    symm
    exact Fintype.prod_sum
      (fun a : Fin (2 * k) => fun s : Finset (Fin (2 * k)) =>
        epTournamentOpponentUniformWeight k q a s)
  calc
    (∑ draw : Fin (2 * k) → Finset (Fin (2 * k)),
      epTournamentJointOpponentWeight k q draw) =
        ∑ draw : Fin (2 * k) → Finset (Fin (2 * k)),
          ∏ a : Fin (2 * k), epTournamentOpponentUniformWeight k q a (draw a) := rfl
    _ = ∏ a : Fin (2 * k),
          ∑ s : Finset (Fin (2 * k)), epTournamentOpponentUniformWeight k q a s :=
          hfactor
    _ = ∏ _a : Fin (2 * k), (1 : Real) := by
      apply Finset.prod_congr rfl
      intro a _
      exact epTournamentOpponentUniformWeight_sum_univ k q a (hadmissible a)
    _ = 1 := by simp

end ECRuntimeMOCO
