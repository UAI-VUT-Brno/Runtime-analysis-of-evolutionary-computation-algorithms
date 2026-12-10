import ECRuntimeMOCO.RudolphPointStartedSurvival
import ECRuntimeMOCO.VVFiniteBlockVisit

/-!
# C1 / Rudolph (1996), Stage 559: first-visit and occupancy events

For any genuinely absorbing path the event of having visited the target
by time N is identical to target occupancy at time N. This deterministic
bridge prevents accidentally treating occupancy as a first-hit event for
nonabsorbing mutation kernels. The next step is to show that the general
Mathlib Markov trajectory is absorbing almost surely when its kernel is
absorbing, and to transfer the iterated-law target mass to path occupancy.
-/

namespace ECRuntimeMOCO

/-- Persistence of a path in a target after its first target-state visit. -/
def IsAbsorbingTargetPath {State Path : Type*}
    (atTime : Path → Nat → State) (target : Set State)
    (path : Path) : Prop :=
  ∀ t : Nat, atTime path t ∈ target → atTime path (t + 1) ∈ target

/-- On an absorbing trajectory, visiting within a finite window is
*equivalent* to being in the target at its final time. -/
theorem visitsWithin_iff_terminal_of_absorbing
    {State Path : Type*}
    (atTime : Path → Nat → State) (target : Set State)
    (N : Nat) (path : Path)
    (habs : IsAbsorbingTargetPath atTime target path) :
    path ∈ VisitsWithin atTime target N ↔ atTime path N ∈ target := by
  constructor
  · rintro ⟨k, hk, hhit⟩
    induction N, hk using Nat.le_induction with
    | base => exact hhit
    | succ j _ ih => exact habs j ih
  · intro hlast
    exact ⟨N, le_rfl, hlast⟩

/-- Without an absorbing hypothesis the inclusion from end occupancy to
having visited still holds; the converse is exactly where absorption matters. -/
theorem terminal_target_subset_visitsWithin
    {State Path : Type*}
    (atTime : Path → Nat → State) (target : Set State) (N : Nat) :
    {path | atTime path N ∈ target} ⊆ VisitsWithin atTime target N := by
  intro path hlast
  exact ⟨N, le_rfl, hlast⟩

end ECRuntimeMOCO
