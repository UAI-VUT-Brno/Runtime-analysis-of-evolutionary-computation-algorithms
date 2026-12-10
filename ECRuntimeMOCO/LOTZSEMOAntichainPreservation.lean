import ECRuntimeMOCO.ArchiveInvariants
import ECRuntimeMOCO.LaumannsThieleZitzler2004Proofs

/-!
# M2-B5e — source SEMO Pareto antichain is an inductive invariant

Pass A. The cubic lower bound requires ruling out simultaneous storage of
comparable noncanonical reverse neighbors of a missing LOTZ Pareto point.
The original `semoSelect` rejects a dominated offspring; if admitted, it
removes all strictly dominated incumbents. Hence the image of any objective
antichain under an exact, *genotype-level* SEMO update remains an antichain.
This holds for arbitrary noncanonical genotypes, without a canonical-only
population assumption. This closes the essential one-step inductive
invariant premise; a later theorem must combine it with the two reverse-
neighbor objective chains and quantify one-step discovery hazards.

Pass B. Reuse the verified `IsArchiveAntichain` and `strictDominates` in
ArchiveInvariants, and the actual `semoSelect` definition. No axioms.
Pending HPC compilation, exact theorem-type pin and transitive audit.
-/

namespace ECRuntimeMOCO

/-- The *actual genotype-level* SEMO selection preserves Pareto
antichains in objective space, including for noncanonical LOTZ parents. -/
theorem lotzSEMO_select_preserves_objectiveAntichain {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    IsArchiveAntichain (populationImage lotz (semoSelect lotz population child)) := by
  classical
  by_cases hreject : ∃ parent ∈ population,
      weakDominates (lotz parent) (lotz child)
  · simpa [semoSelect, hreject] using hanti
  · have hmember (a : Nat × Nat)
        (ha : a ∈ populationImage lotz (semoSelect lotz population child)) :
        a = lotz child ∨
          (a ∈ populationImage lotz population ∧
            ¬ strictDominates (lotz child) a) := by
      change a ∈ (semoSelect lotz population child).image lotz at ha
      obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
      have hx' : x = child ∨
          (x ∈ population ∧ ¬ strictDominates (lotz child) (lotz x)) := by
        simpa [semoSelect, hreject] using hx
      rcases hx' with hchild | ⟨hpop, hndom⟩
      · left
        rw [hchild] at hxa
        exact hxa.symm
      · right
        constructor
        · change a ∈ population.image lotz
          exact Finset.mem_image.mpr ⟨x, hpop, hxa⟩
        · simpa only [hxa] using hndom
    intro a ha b hb hbad
    rcases hmember a ha with hchild | ⟨haold, hanot⟩
    · subst a
      rcases hmember b hb with hchildb | ⟨hbold, _⟩
      · subst b
        exact not_strictDominates_self _ hbad
      · change b ∈ population.image lotz at hbold
        obtain ⟨parent, hp, hpb⟩ := Finset.mem_image.mp hbold
        apply hreject
        refine ⟨parent, hp, ?_⟩
        rw [hpb]
        exact hbad.1
    · rcases hmember b hb with hchildb | ⟨hbold, _⟩
      · subst b
        exact hanot hbad
      · exact hanti a haold b hbold hbad

end ECRuntimeMOCO
