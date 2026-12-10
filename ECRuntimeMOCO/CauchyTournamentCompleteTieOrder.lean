import ECRuntimeMOCO.CauchyTournamentSurvivorNonnegative

/-!
C2-B3 tournament exact-k prerequisite. The published comparison ranks
larger numbers of wins first and larger 'fitness' on equal wins; complete
score ties are not specified in the source. We explicitly break complete
ties by lower contestant index and prove the resulting strict order is
TOTAL on distinct participants. It is not an identification of the
published minimization score, nor an exact-k cardinality proof.
-/
namespace ECRuntimeMOCO

/-- Explicit total-tie completion of the published win-count and fitness
comparison, using lower original index for completely tied scores. -/
def epTournamentIndexOutranks {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N))
    (a b : Fin N) : Prop :=
  epTournamentOutranks fitness draw a b ∨
    (epTournamentWinCount fitness (draw a) a =
       epTournamentWinCount fitness (draw b) b ∧
     fitness a = fitness b ∧ a.val < b.val)

/-- Every two distinct contestants are ranked in one direction by the
source score and the explicitly declared complete-tie rule. -/
theorem epTournamentIndexOutranks_total {N : Nat}
    (fitness : Fin N → Real) (draw : Fin N → Finset (Fin N))
    (a b : Fin N) (hne : a ≠ b) :
    epTournamentIndexOutranks fitness draw a b ∨
      epTournamentIndexOutranks fitness draw b a := by
  let wa := epTournamentWinCount fitness (draw a) a
  let wb := epTournamentWinCount fitness (draw b) b
  rcases lt_trichotomy wa wb with h | h | h
  · right
    exact Or.inl (Or.inl (by dsimp [wa, wb] at h ⊢; omega))
  · rcases lt_trichotomy (fitness a) (fitness b) with hf | hf | hf
    · right
      exact Or.inl (Or.inr ⟨by dsimp [wa, wb] at h ⊢; omega, hf⟩)
    · have hidx : a.val ≠ b.val := by
        intro heq
        exact hne (Fin.ext heq)
      by_cases hab : a.val < b.val
      · left
        exact Or.inr ⟨by dsimp [wa, wb] at h ⊢; omega, hf, hab⟩
      · right
        exact Or.inr ⟨by dsimp [wa, wb] at h ⊢; omega, hf.symm, by omega⟩
    · left
      exact Or.inl (Or.inr ⟨by dsimp [wa, wb] at h ⊢; omega, hf⟩)
  · left
    exact Or.inl (Or.inl (by dsimp [wa, wb] at h ⊢; omega))

end ECRuntimeMOCO
