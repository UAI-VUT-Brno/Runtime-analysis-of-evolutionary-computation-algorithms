import ECRuntimeMOCO.RudolphAbsorbingPathEvents

/-!
# C1 / Rudolph (1996), Stage 564: countable first-visit event

The event of ever entering a measurable target is the countable union
of finite-horizon first-visit events. On an absorbing path the latter
agree with terminal target occupancy. This is the deterministic event
bridge needed for the eventual probability-one convergence theorem and
does not assume that arbitrary mutation paths are absorbing.
-/

namespace ECRuntimeMOCO

/-- At least one target hit at some finite time. -/
def EverVisits {State Path : Type*}
    (atTime : Path → Nat → State) (target : Set State) : Set Path :=
  {path | ∃ t : Nat, atTime path t ∈ target}

/-- The ever-hit event is the union of finite-window hit events. -/
theorem everVisits_eq_iUnion_windows {State Path : Type*}
    (atTime : Path → Nat → State) (target : Set State) :
    EverVisits atTime target =
      ⋃ N : Nat, VisitsWithin atTime target N := by
  ext path
  simp only [EverVisits, VisitsWithin, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, t, le_rfl, ht⟩
  · rintro ⟨N, t, _hle, ht⟩
    exact ⟨t, ht⟩

/-- Every finite-window hitting event is contained in every later window. -/
theorem visitsWithin_mono {State Path : Type*}
    (atTime : Path → Nat → State) (target : Set State)
    {N M : Nat} (hNM : N ≤ M) :
    VisitsWithin atTime target N ⊆ VisitsWithin atTime target M := by
  rintro path ⟨t, htN, hhit⟩
  exact ⟨t, le_trans htN hNM, hhit⟩

end ECRuntimeMOCO
