import ECRuntimeMOCO.LOTZAcceptedCanonicalProgress

/-!
# M2 / Laumanns--Thiele--Zitzler (2004), Stage 587

In the *whole binary search space*, the only genotype attaining LOTZ
vector `(k,n-k)` is the canonical `1^k 0^(n-k)` string. A noncanonical
resident therefore cannot weakly dominate a fresh canonical child.
This removes Stage 582's acceptance assumption for arbitrary SEMO states.
-/

namespace ECRuntimeMOCO

/-- The LOTZ coordinates summing to n force the actual genotype to equal
its canonical prefix/suffix representative. This is an objective-to-decision
uniqueness result, not an injectivity assertion on the whole space. -/
theorem lotz_eq_canonical_of_coordinates_sum {n : Nat}
    (x : ECRuntime.BitString n)
    (hsum : (lotz x).1 + (lotz x).2 = n) :
    x = canonicalLOTZ n (lotz x).1 := by
  funext i
  by_cases hi : i.val < (lotz x).1
  · have hbit : x i = true :=
      ECRuntime.bit_eq_true_of_lt_leadingOnes x i (by
        change i.val < (lotz x).1
        exact hi)
    simp [canonicalLOTZ, hi, hbit]
  · have hrev : i.val + i.rev.val + 1 = n := by
      change i.val + (n - (i.val + 1)) + 1 = n
      omega
    have hright : i.rev.val < (lotz x).2 := by omega
    have hright_bit : reversedComplement x i.rev = true :=
      ECRuntime.bit_eq_true_of_lt_leadingOnes
        (reversedComplement x) i.rev (by
          change i.rev.val < (lotz x).2
          exact hright)
    have hbit : x i = false := by
      cases hb : x i with
      | false => rfl
      | true => simp [reversedComplement, hb] at hright_bit
    simp [canonicalLOTZ, hi, hbit]

/-- A genotype weakly dominating canonical LOTZ level k must be precisely
that same genotype. This rules out both strict domination and genotype-
distinct objective ties at a true LOTZ Pareto-front vector. -/
theorem lotz_weak_dominates_canonical_eq (n k : Nat) (hk : k ≤ n)
    (x : ECRuntime.BitString n)
    (hweak : weakDominates (lotz x) (lotz (canonicalLOTZ n k))) :
    x = canonicalLOTZ n k := by
  rw [lotz_canonicalLOTZ n k hk] at hweak
  obtain ⟨hge1, hge2⟩ := hweak
  have hsum_le := lotz_coordinates_sum_le x
  have hfirst : (lotz x).1 = k := by omega
  have hsecond : (lotz x).2 = n - k := by omega
  have hsum : (lotz x).1 + (lotz x).2 = n := by omega
  have hx := lotz_eq_canonical_of_coordinates_sum x hsum
  rwa [hfirst] at hx

/-- Every previously unseen canonical Pareto genotype is accepted by the
actual SEMO environmental selector, regardless of noncanonical residents. -/
theorem canonicalLOTZ_fresh_accepted_any_population {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k ≤ n) (hfresh : canonicalLOTZ n k ∉ population) :
    canonicalLOTZ n k ∈ semoSelect lotz population (canonicalLOTZ n k) := by
  have hreject : ¬ ∃ parent ∈ population,
      weakDominates (lotz parent) (lotz (canonicalLOTZ n k)) := by
    rintro ⟨parent, hp, hdom⟩
    have heq := lotz_weak_dominates_canonical_eq n k hk parent hdom
    rw [heq] at hp
    exact hfresh hp
  exact lotzPopulation_accepts_undominated
    population (canonicalLOTZ n k) hreject

/-- Under *any* actual SEMO population, proposing a missing canonical LOTZ
child is sufficient to decrease canonical missing-level potential strictly.
The acceptance premise of Stage 582 has now been discharged. -/
theorem lotzMissingCanonicalCount_strict_of_fresh {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k ≤ n) (hfresh : canonicalLOTZ n k ∉ population) :
    lotzMissingCanonicalCount (semoSelect lotz population
        (canonicalLOTZ n k)) < lotzMissingCanonicalCount population := by
  apply lotzMissingCanonicalCount_strict_of_accepted_fresh
    population k hk hfresh
  intro parent hp hdom
  have heq := lotz_weak_dominates_canonical_eq n k hk parent hdom
  rw [heq] at hp
  exact hfresh hp


/-- A single legal parent-bit choice at the right canonical frontier has
positive actual transition mass and strictly improves the canonical coverage
potential in an otherwise arbitrary SEMO population. -/
theorem canonicalLOTZ_upper_progress_any_population {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hparent : canonicalLOTZ n k ∈ population)
    (hfresh : canonicalLOTZ n (k + 1) ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      canonicalLOTZ n (k + 1) ∈ next ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next ∧
      lotzMissingCanonicalCount next < lotzMissingCanonicalCount population := by
  let choice : SEMOChoice population :=
    ⟨canonicalLOTZ n k, hparent, ⟨k, hk⟩⟩
  let next := semoSelect lotz population (canonicalLOTZ n (k + 1))
  refine ⟨next, ?_, ?_, ?_⟩
  · exact canonicalLOTZ_fresh_accepted_any_population population (k + 1)
      (Nat.succ_le_of_lt hk) hfresh
  · have hchoice : oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n (k + 1) := by
      simpa [choice] using canonicalLOTZ_flip_upper n k hk
    dsimp [next]
    rw [← hchoice]
    exact semoTransitionWeight_ge_prescribed_choice lotz population choice
  · exact lotzMissingCanonicalCount_strict_of_fresh population (k + 1)
      (Nat.succ_le_of_lt hk) hfresh

/-- Symmetric lower-boundary progress has the same positive mass and
potential-decrease guarantee without a canonical-population invariant. -/
theorem canonicalLOTZ_lower_progress_any_population {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hparent : canonicalLOTZ n (k + 1) ∈ population)
    (hfresh : canonicalLOTZ n k ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      canonicalLOTZ n k ∈ next ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next ∧
      lotzMissingCanonicalCount next < lotzMissingCanonicalCount population := by
  let choice : SEMOChoice population :=
    ⟨canonicalLOTZ n (k + 1), hparent, ⟨k, hk⟩⟩
  let next := semoSelect lotz population (canonicalLOTZ n k)
  refine ⟨next, ?_, ?_, ?_⟩
  · exact canonicalLOTZ_fresh_accepted_any_population population k
      (Nat.le_of_lt hk) hfresh
  · have hchoice : oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n k := by
      simpa [choice] using canonicalLOTZ_flip_lower n k hk
    dsimp [next]
    rw [← hchoice]
    exact semoTransitionWeight_ge_prescribed_choice lotz population choice
  · exact lotzMissingCanonicalCount_strict_of_fresh population k
      (Nat.le_of_lt hk) hfresh

end ECRuntimeMOCO
