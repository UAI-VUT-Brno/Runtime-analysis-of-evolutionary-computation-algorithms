import ECRuntimeMOCO.OneMinMaxGuardedRuntime

/-!
# M3 / Covantes Osuna et al. (2020), Stage 563: real front-coverage runtime

Stage 558 bounded expected runtime to a *larger* target containing invalid
populations. This stage removes that qualification for every legal initial
SEMO population. The missing ingredient is a generic finite-state lemma:
if a stochastic matrix cannot leave a closed invariant set, then two
targets agreeing on the invariant have identical truncated and unrestricted
runtimes for starts in that invariant. No independence assumption is used.
The resulting coarse O(n^3) certificate concerns the *actual* OneMinMax SEMO
transition matrix. The paper's tighter Theta(n^2 log n) bound remains open.
-/

attribute [local instance] Classical.propDecidable

namespace ECRuntimeMOCO

/-- Closed-set invariance transports equality of target predicates to
identical expected truncated hitting times inside the invariant. -/
theorem finiteHorizonRuntime_eq_of_closed_invariant
    {State : Type*} [Fintype State]
    (P : ECRuntime.TransitionMatrix State)
    (invariant targetA targetB : Set State)
    [DecidablePred (fun x => x ∈ targetA)]
    [DecidablePred (fun x => x ∈ targetB)]
    (hagrees : ∀ x, x ∈ invariant → (x ∈ targetA ↔ x ∈ targetB))
    (hclosed : ∀ x, x ∈ invariant → ∀ y, y ∉ invariant → P x y = 0) :
    ∀ t x, x ∈ invariant →
      ECRuntime.finiteHorizonRuntime P targetA t x =
      ECRuntime.finiteHorizonRuntime P targetB t x := by
  intro t
  induction t with
  | zero =>
      intro x _hx
      rfl
  | succ t ih =>
      intro x hx
      by_cases hA : x ∈ targetA
      · have hB : x ∈ targetB := (hagrees x hx).mp hA
        rw [ECRuntime.finiteHorizonRuntime_succ_of_mem P targetA t x hA,
            ECRuntime.finiteHorizonRuntime_succ_of_mem P targetB t x hB]
      · have hB : x ∉ targetB := fun hb => hA ((hagrees x hx).mpr hb)
        rw [ECRuntime.finiteHorizonRuntime_succ_of_not_mem P targetA t x hA,
            ECRuntime.finiteHorizonRuntime_succ_of_not_mem P targetB t x hB]
        apply congrArg (fun z : Real => 1 + z)
        unfold ECRuntime.expectedValueAfter
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y ∈ invariant
        · rw [ih y hy]
        · simp [hclosed x hx y hy]

/-- The corresponding unrestricted expected runtime is invariant under
changing the target outside a closed set of reachable states. -/
theorem runtimeSup_eq_of_closed_invariant
    {State : Type*} [Fintype State]
    (P : ECRuntime.TransitionMatrix State)
    (invariant targetA targetB : Set State)
    [DecidablePred (fun x => x ∈ targetA)]
    [DecidablePred (fun x => x ∈ targetB)]
    (hagrees : ∀ x, x ∈ invariant → (x ∈ targetA ↔ x ∈ targetB))
    (hclosed : ∀ x, x ∈ invariant → ∀ y, y ∉ invariant → P x y = 0)
    (start : State) (hstart : start ∈ invariant) :
    ECRuntime.runtimeSup P targetA start =
      ECRuntime.runtimeSup P targetB start := by
  unfold ECRuntime.runtimeSup
  apply iSup_congr
  intro t
  exact congrArg ENNReal.ofReal
    (finiteHorizonRuntime_eq_of_closed_invariant P invariant
      targetA targetB hagrees hclosed t start hstart)

/-- The actual goal: every OneMinMax objective weight is represented. -/
def oneMinMaxCompleteTarget {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | oneMinMaxMissingCount population = 0}

/-- From a nonempty, weight-unique archive, the true full-front expected
runtime is bounded by the additive-drift certificate; invalid states are
not part of the target and cannot be reached with positive probability. -/
theorem oneMinMaxSEMO_runtimeSup_completeFront_le {n : Nat}
    (hn : 0 < n)
    (start : Finset (ECRuntime.BitString n))
    (hstart : oneMinMaxValid start) :
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
      oneMinMaxCompleteTarget start ≤
    ENNReal.ofReal (ECRuntime.additiveDriftRuntime
      (1 / (((n + 1 : Nat) : Real) * (n : Real)))
      oneMinMaxGuardedPotential start) := by
  classical
  have hagrees (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValid q}) :
      (p ∈ oneMinMaxCompleteTarget ↔ p ∈ oneMinMaxResolvedOrInvalid) := by
    change oneMinMaxValid p at hp
    change (oneMinMaxMissingCount p = 0) ↔
      (¬ oneMinMaxValid p ∨ oneMinMaxMissingCount p = 0)
    tauto
  have hclosed (p : Finset (ECRuntime.BitString n))
      (hp : p ∈ {q | oneMinMaxValid q})
      (q : Finset (ECRuntime.BitString n))
      (hq : q ∉ {r | oneMinMaxValid r}) :
      semoTotalTransition oneMinMax p q = 0 := by
    change oneMinMaxValid p at hp
    change ¬ oneMinMaxValid q at hq
    exact oneMinMax_invalid_successor_mass_zero p q hn hp.1 hp.2 hq
  have heq := runtimeSup_eq_of_closed_invariant
      (semoTotalTransition oneMinMax)
      {p : Finset (ECRuntime.BitString n) | oneMinMaxValid p}
      oneMinMaxCompleteTarget oneMinMaxResolvedOrInvalid
      hagrees hclosed start hstart
  calc
    ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxCompleteTarget start =
      ECRuntime.runtimeSup (semoTotalTransition oneMinMax)
        oneMinMaxResolvedOrInvalid start := heq
    _ ≤ ENNReal.ofReal (ECRuntime.additiveDriftRuntime
        (1 / (((n + 1 : Nat) : Real) * (n : Real)))
        oneMinMaxGuardedPotential start) :=
      oneMinMaxSEMO_runtimeSup_resolvedOrInvalid_le hn start

end ECRuntimeMOCO
