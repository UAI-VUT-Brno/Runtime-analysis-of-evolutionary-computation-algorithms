import ECRuntimeMOCO.OneMinMaxSourceNonemptyClosure
import ECRuntime.FiniteTrajectory

/-!
M3-B6z / Pass A. To lift source/model observed row equality from one step
to genuine finite-cylinder laws, each *intermediate* source genotype archive
must be within the valid domain: nonempty and with unique representatives
per objective weight. The source matrix's one-step support closure has
already been owner-HPC certified, but a cylinder induction must carry this
invariant through ALL intermediate states, not just endpoints.

Prove it on the actual recursive `ECRuntime.finiteTrajectoryWeight` of the
LITERAL tie-replacing source stochastic matrix. A nonzero length-(t+1)
path weight factors into the first true source row times the remaining
true source path weight; both factors are nonzero. Invoke the certified
one-step nonempty and uniqueness support results, then induct over time.
No equality of source and model genotype kernels is assumed.

Pass B. Reuse certified OneMinMaxSourceNonemptyClosure,
OneMinMaxSourceTotalStochastic and ECRuntime.FiniteTrajectory. This is
necessary source-process support for subsequent full observed-cylinder
law equality, but that equality is still an OPEN critical obligation.
Independent owner-HPC compilation, exact type and axiom checks required.
-/

namespace ECRuntimeMOCO

/-- Every prefix coordinate of a NONZERO-probability finite trajectory of
Algorithm 1's actual source genotype Markov matrix is a valid source
archive, if the initial state is valid. Tied objective representatives
may change without violating uniqueness of represented weights. -/
theorem oneMinMax_sourceFinitePath_preserves_valid {n : Nat} :
    ∀ (t : Nat) (start : Finset (ECRuntime.BitString n)),
      start.Nonempty → oneMinMaxWeightUnique start →
      ∀ (path : ECRuntime.FiniteTrajectory
          (Finset (ECRuntime.BitString n)) t),
        ECRuntime.finiteTrajectoryWeight
          (oneMinMaxSourceTotalTransition (n := n)) t start path ≠ 0 →
        ∀ i : Fin t,
          (path i).Nonempty ∧ oneMinMaxWeightUnique (path i) := by
  intro t
  induction t with
  | zero =>
      intro start hpop hunique path hmass i
      exact i.elim0
  | succ t ih =>
      intro start hpop hunique path hmass i
      have hstep : oneMinMaxSourceTotalTransition start (path 0) ≠ 0 := by
        intro hz
        apply hmass
        simp [ECRuntime.finiteTrajectoryWeight, hz]
      have htail : ECRuntime.finiteTrajectoryWeight
          (oneMinMaxSourceTotalTransition (n := n)) t
          (path 0) (Fin.tail path) ≠ 0 := by
        intro hz
        apply hmass
        simp [ECRuntime.finiteTrajectoryWeight, hz]
      have hnextNonempty : (path 0).Nonempty :=
        oneMinMaxSourceTotalTransition_preserves_nonempty
          start (path 0) hpop hstep
      have hnextUnique : oneMinMaxWeightUnique (path 0) :=
        oneMinMaxSourceTotalTransition_preserves_weightUnique
          start (path 0) hunique hstep
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hnextNonempty, hnextUnique⟩
      · simpa only [Fin.tail] using
          (ih (path 0) hnextNonempty hnextUnique
            (Fin.tail path) htail j)

end ECRuntimeMOCO
