import ECRuntimeMOCO.VVFiniteBlockPositivity

/-!
# M1 / Rudolph--Agapie (2000), Stage 546: a common window for every front value

The finite irreducible observation kernel gives a positive *actual path*
visitation probability for one measurable positive-reference-mass target.
Applying this fact separately to finitely many Pareto values and taking a
maximum of the finitely many horizons yields a horizon independent of both
the initial chain state and the chosen front value. This DOES NOT assert
that the whole front is seen in a single window; that requires conditional
block iteration and the joint archive/observation process.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- An individual visit within a shorter window is also a visit in any
longer window, with no independence or stationarity assumptions. -/
theorem visitsWithin_mono_window
    {State Path : Type*} (atTime : Path → Nat → State)
    (target : Set State) {N M : Nat} (hNM : N ≤ M) :
    VisitsWithin atTime target N ⊆ VisitsWithin atTime target M := by
  rintro ω ⟨k, hk, htarget⟩
  exact ⟨k, le_trans hk hNM, htarget⟩

/-- Every member of a finite front is visited with positive probability
within one common time horizon, provided each singleton has positive
reference mass and the path law has the stated kernel-power marginals.
The target value may be visited at a different time for each initial state. -/
theorem finiteIrreducibleKernel_common_front_window
    {State Path : Type*} [Fintype State]
    [MeasurableSpace State] [MeasurableSpace Path]
    (κ : ProbabilityTheory.Kernel State State)
    (reference : Measure State) (front : Finset State)
    (hmeas : ∀ v ∈ front, MeasurableSet ({v} : Set State))
    (hpositive : ∀ v ∈ front, 0 < reference ({v} : Set State))
    [ProbabilityTheory.Kernel.IsIrreducible reference κ]
    (pathLaw : State → Measure Path) (atTime : Path → Nat → State)
    (hmarginal : ∀ (x : State) (k : Nat) (v : State), v ∈ front →
      pathLaw x {ω | atTime ω k = v} = (κ ^ k) x {v}) :
    ∃ N : Nat, ∀ (x : State) (v : State), v ∈ front →
      0 < pathLaw x (VisitsWithin atTime ({v} : Set State) N) := by
  classical
  have hper (v : {v : State // v ∈ front}) :
      ∃ N : Nat, ∀ x : State,
        0 < pathLaw x (VisitsWithin atTime ({v.1} : Set State) N) := by
    apply finiteIrreducibleKernel_window_hit_pos
      κ reference ({v.1} : Set State)
      (hmeas v.1 v.2) (hpositive v.1 v.2) pathLaw atTime
    intro x k
    simpa only [Set.mem_singleton_iff] using hmarginal x k v.1 v.2
  let horizon (v : {v : State // v ∈ front}) : Nat := Classical.choose (hper v)
  refine ⟨front.attach.sup horizon, ?_⟩
  intro x v hv
  let w : {v : State // v ∈ front} := ⟨v, hv⟩
  have hshort : 0 < pathLaw x
      (VisitsWithin atTime ({v} : Set State) (horizon w)) :=
    Classical.choose_spec (hper w) x
  have hle : horizon w ≤ front.attach.sup horizon :=
    Finset.le_sup (by simp [w])
  exact lt_of_lt_of_le hshort
    (measure_mono (visitsWithin_mono_window
      atTime ({v} : Set State) hle))

end ECRuntimeMOCO
