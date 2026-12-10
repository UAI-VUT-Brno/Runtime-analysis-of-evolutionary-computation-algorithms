import ECRuntimeMOCO.OneMinMaxPopulationSize

/-!
# M3-B6h: canonical objective-weight indexing of actual SEMO archives

Pass A: when the original SEMO archive contains at most one genotype
per objective weight (an already certified invariant), mapping its
selected parents to represented weights is BIJECTIVE. Thus swapping tied
genotype representatives admits an explicit weight-preserving parent
bijection. This does not, by itself, identify the full source archive
transition; it is indispensable for a representative-invariant projected
parent/bit mass calculation.

Pass B: `Finset.mem_image`, the certified `oneMinMaxWeightUnique`
invariant, and `Equiv.ofBijective`. Not promoted pending HPC checks.
-/

namespace ECRuntimeMOCO

/-- Weight-unique genuine SEMO archives can be indexed without choices by
their objective weights, one and only one parent for each weight. -/
noncomputable def oneMinMaxRepresentativeWeightEquiv {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hunique : oneMinMaxWeightUnique population) :
    {x : ECRuntime.BitString n // x ∈ population} ≃
      {w : Nat // w ∈ representedWeights population} := by
  classical
  let f : {x : ECRuntime.BitString n // x ∈ population} →
      {w : Nat // w ∈ representedWeights population} :=
    fun x => ⟨ECRuntime.oneCount x.val,
      Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply hunique x.property y.property
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨x, hx, hw⟩ := Finset.mem_image.mp w.property
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact hw
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

end ECRuntimeMOCO
