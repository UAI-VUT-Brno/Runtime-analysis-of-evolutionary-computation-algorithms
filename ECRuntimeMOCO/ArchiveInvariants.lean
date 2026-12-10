import ECRuntimeMOCO.ParetoArchive

/-!
# Shared certified-target candidate: Pareto archive invariants

Elementary order and finite-archive facts needed for M1--M3. This file does
not assert any source paper's convergence or runtime theorem. All proofs use
ordinary Mathlib order/Finset machinery; compiler certification is pending.
-/

namespace ECRuntimeMOCO

/-- Weak Pareto dominance is reflexive. -/
theorem weakDominates_refl (a : Nat × Nat) : weakDominates a a := by
  exact ⟨le_rfl, le_rfl⟩

/-- Weak Pareto dominance is transitive. -/
theorem weakDominates_trans {a b c : Nat × Nat}
    (hab : weakDominates a b) (hbc : weakDominates b c) :
    weakDominates a c := by
  exact ⟨le_trans hbc.1 hab.1, le_trans hbc.2 hab.2⟩

/-- Weak Pareto dominance is antisymmetric on *objective vectors*. -/
theorem weakDominates_antisymm {a b : Nat × Nat}
    (hab : weakDominates a b) (hba : weakDominates b a) : a = b := by
  apply Prod.ext
  · exact Nat.le_antisymm hba.1 hab.1
  · exact Nat.le_antisymm hba.2 hab.2

/-- Strict dominance is irreflexive. -/
theorem not_strictDominates_self (a : Nat × Nat) :
    ¬ strictDominates a a := by
  intro h
  exact h.2 rfl

/-- Strict dominance implies weak dominance. -/
theorem weakDominates_of_strictDominates {a b : Nat × Nat}
    (h : strictDominates a b) : weakDominates a b := h.1

/-- Strict dominance cannot hold in both directions. -/
theorem strictDominates_asymm {a b : Nat × Nat}
    (hab : strictDominates a b) : ¬ strictDominates b a := by
  intro hba
  exact hab.2 (weakDominates_antisymm hab.1 hba.1)

/-- Membership in the nondominated filter is membership in the observed
set together with the absence of a dominating observed objective vector. -/
theorem mem_nondominatedValues_iff (seen : Finset (Nat × Nat))
    (a : Nat × Nat) :
    a ∈ nondominatedValues seen ↔
      a ∈ seen ∧ ∀ b, b ∈ seen → ¬ strictDominates b a := by
  classical
  simp only [nondominatedValues, Finset.mem_filter]

/-- Nondominated filtering never invents an objective vector. -/
theorem nondominatedValues_subset (seen : Finset (Nat × Nat)) :
    nondominatedValues seen ⊆ seen := by
  intro a ha
  exact ((mem_nondominatedValues_iff seen a).mp ha).1

/-- A finite archive is an antichain under strict objective dominance. -/
def IsArchiveAntichain (archive : Finset (Nat × Nat)) : Prop :=
  ∀ a, a ∈ archive → ∀ b, b ∈ archive → ¬ strictDominates b a

/-- Filtering a finite set to its nondominated vectors produces an antichain. -/
theorem nondominatedValues_antichain (seen : Finset (Nat × Nat)) :
    IsArchiveAntichain (nondominatedValues seen) := by
  intro a ha b hb
  have ha' := (mem_nondominatedValues_iff seen a).mp ha
  have hb' := (mem_nondominatedValues_iff seen b).mp hb
  exact ha'.2 b hb'.1

/-- The empty archive admits any candidate objective vector. -/
theorem admissible_empty (child : Nat × Nat) :
    admissible ∅ child := by
  intro a ha
  simp at ha

/-- A rejected candidate leaves the objective archive unchanged. -/
theorem updateArchive_rejected (archive : Finset (Nat × Nat))
    (child : Nat × Nat) (h : ¬ admissible archive child) :
    updateArchive archive child = archive := by
  simp [updateArchive, h]

/-- Every admissible candidate occurs in its updated archive. -/
theorem updateArchive_mem_child (archive : Finset (Nat × Nat))
    (child : Nat × Nat) (h : admissible archive child) :
    child ∈ updateArchive archive child := by
  classical
  simp [updateArchive, h]

/-- No archived vector may weakly dominate an admissible child. -/
theorem admissible_not_weakDominated (archive : Finset (Nat × Nat))
    (child a : Nat × Nat) (h : admissible archive child)
    (ha : a ∈ archive) : ¬ weakDominates a child := h a ha

/-- SEMO's objective archive update preserves the Pareto antichain invariant.
The distinct-vector rejection case is included explicitly. -/
theorem updateArchive_preserves_antichain (archive : Finset (Nat × Nat))
    (child : Nat × Nat) (harchive : IsArchiveAntichain archive) :
    IsArchiveAntichain (updateArchive archive child) := by
  classical
  by_cases h : admissible archive child
  · intro a ha b hb
    have ha' : a = child ∨ (a ∈ archive ∧ ¬ strictDominates child a) := by
      simpa [updateArchive, h] using ha
    have hb' : b = child ∨ (b ∈ archive ∧ ¬ strictDominates child b) := by
      simpa [updateArchive, h] using hb
    rcases ha' with rfl | ⟨ha, hnotca⟩
    · rcases hb' with rfl | ⟨hb, _⟩
      · exact not_strictDominates_self _
      · intro hbad
        exact h b hb hbad.1
    · rcases hb' with rfl | ⟨hb, _⟩
      · exact hnotca
      · exact harchive a ha b hb
  · simpa [updateArchive, h] using harchive

/-- A dominated or duplicate SEMO child is rejected without changing genotypes. -/
theorem semoSelect_rejected {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (h : ∃ parent ∈ population,
      weakDominates (fitness parent) (fitness child)) :
    semoSelect fitness population child = population := by
  simp [semoSelect, h]

/-- An undominated, previously unseen SEMO child is inserted. -/
theorem semoSelect_child_mem {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (h : ¬ ∃ parent ∈ population,
      weakDominates (fitness parent) (fitness child)) :
    child ∈ semoSelect fitness population child := by
  classical
  simp [semoSelect, h]

end ECRuntimeMOCO
