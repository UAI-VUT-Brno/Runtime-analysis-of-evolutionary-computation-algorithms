import ECRuntimeMOCO.LOTZMaxLeadingAccessBridge

/-!
# M2 / First-canonical access: a monotone maximal-LeadingOnes witness

Pass 1 (mathematical): In genuine LOTZ environmental selection, every old
resident either remains in the population or is removed because the accepted
child strictly dominates it. In the latter case, the child has at least the
old resident's LeadingOnes value. Thus an old maximum cannot disappear
without being replaced by a representative with at least that value.
This is independent of canonical seeding and of a canonical interval.

Pass 2 (Lean): Split the genuine `semoSelect` rejection/acceptance cases.
In the accepted case split membership in the nondominated filter. Use the
first component of `strictDominates` to compare LeadingOnes values.
The new theorem does not assert a hitting time or reachability alone.
Compiler-pending: not in any promoted facade.
-/

namespace ECRuntimeMOCO

/-- Every resident in an old LOTZ population has a successor representative
with at least its LeadingOnes value, under *actual* environmental selection. -/
theorem lotz_leadingOnes_witness_survives_select {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child old : ECRuntime.BitString n) (hold : old ∈ population) :
    ∃ survivor ∈ semoSelect lotz population child,
      ECRuntime.leadingOnes old ≤ ECRuntime.leadingOnes survivor := by
  classical
  by_cases hreject : ∃ resident ∈ population,
      weakDominates (lotz resident) (lotz child)
  · refine ⟨old, ?_, le_refl (ECRuntime.leadingOnes old)⟩
    simpa [semoSelect, hreject] using hold
  · by_cases hkeep : ¬ strictDominates (lotz child) (lotz old)
    · refine ⟨old, ?_, le_refl (ECRuntime.leadingOnes old)⟩
      simp [semoSelect, hreject, hold, hkeep]
    · have hdom : strictDominates (lotz child) (lotz old) :=
        Classical.not_not.mp hkeep
      refine ⟨child, ?_, ?_⟩
      · simp [semoSelect, hreject]
      · exact hdom.1.1

/-- Any achieved lower bound on the largest LeadingOnes value is preserved
by a single actual LOTZ SEMO environmental-selection step. -/
theorem lotz_leadingOnes_lower_bound_select {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) (bound : Nat)
    (hbound : ∃ old ∈ population, bound ≤ ECRuntime.leadingOnes old) :
    ∃ survivor ∈ semoSelect lotz population child,
      bound ≤ ECRuntime.leadingOnes survivor := by
  obtain ⟨old, hold, hle⟩ := hbound
  obtain ⟨survivor, hsurvivor, hnondec⟩ :=
    lotz_leadingOnes_witness_survives_select population child old hold
  exact ⟨survivor, hsurvivor, hle.trans hnondec⟩

end ECRuntimeMOCO
