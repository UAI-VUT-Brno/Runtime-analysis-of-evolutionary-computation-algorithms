import ECRuntimeMOCO.CauchyTournamentRankMonotonic

/-!
# C2-B3t: strict-best retention by the *actual* sampled EP tournament

Pass A: if one contestant has strictly larger published tournament fitness
than every other contestant and each actual opponent set is legal, it
beats ALL q opponents. All other contestants can score at most q wins;
in a full-score tie the source's fitness tiebreaker favors the strict
best. Thus no other contestant outranks it, its genuine sampled rank is
zero, and any top-k selector with k>0 must retain it. This is a sharp
operator-specific retention guarantee, not an unjustified assumption that
*every* target-hitting offspring survives. Selection may lose non-best
individuals; the source's higher-fitness-vs-minimization convention remains
unresolved. The q-distinct self-excluding draw restriction is explicit.

Pass B: use certified top-k score/rank and legal-opponent support, finite
filter/count lemmas and irreflexive/transitive total tie order.
Unverified until HPC checks succeed.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- The genuine indexed random-opponent tournament retains its unique
strictly fittest contestant, for any legal opponent draw and k > 0. -/
theorem epTournamentTopK_contains_strictBest (k q : Nat)
    (hk : 0 < k) (fitness : Fin (2 * k) → Real)
    (draw : Fin (2 * k) → Finset (Fin (2 * k)))
    (hlegal : ∀ b, draw b ∈ epTournamentLegalOpponentSets k q b)
    (a : Fin (2 * k))
    (hbest : ∀ b, b ≠ a → fitness b < fitness a) :
    a ∈ epTournamentTopK k fitness draw := by
  classical
  have hcard (b : Fin (2 * k)) : (draw b).card = q :=
    (epTournamentLegalOpponentSets_card_and_no_self k q b (draw b) (hlegal b)).1
  have hself (b : Fin (2 * k)) : b ∉ draw b :=
    (epTournamentLegalOpponentSets_card_and_no_self k q b (draw b) (hlegal b)).2
  have hwina : epTournamentWinCount fitness (draw a) a = q := by
    unfold epTournamentWinCount
    have hfull : (draw a).filter (fun b => fitness b < fitness a) = draw a := by
      apply Finset.filter_true_of_mem
      intro b hb
      exact hbest b (by
        intro heq
        subst b
        exact hself a hb)
    rw [hfull]
    exact hcard a
  have hwinle (b : Fin (2 * k)) :
      epTournamentWinCount fitness (draw b) b ≤ q := by
    unfold epTournamentWinCount
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq (hcard b))
  have htop (b : Fin (2 * k)) (hne : b ≠ a) :
      epTournamentIndexOutranks fitness draw a b := by
    have hle := hwinle b
    by_cases hlt : epTournamentWinCount fitness (draw b) b < q
    · exact Or.inl (Or.inl (by rw [hwina]; omega))
    · exact Or.inl (Or.inr ⟨by rw [hwina]; omega, hbest b hne⟩)
  have hno (b : Fin (2 * k)) :
      ¬ epTournamentIndexOutranks fitness draw b a := by
    intro hba
    by_cases heq : b = a
    · subst b
      exact epTournamentIndexOutranks_irrefl fitness draw a hba
    · have hab := htop b heq
      have haa := epTournamentIndexOutranks_trans fitness draw a b a hab hba
      exact epTournamentIndexOutranks_irrefl fitness draw a haa
  have hrank : epTournamentRank fitness draw a = 0 := by
    unfold epTournamentRank
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro b _
    exact hno b
  -- Membership is a Finset-filter proposition; `change` to its unfolded
  -- score comparison is not definitional. Reduce that membership explicitly.
  simpa only [epTournamentTopK, Finset.mem_filter, Finset.mem_univ,
    true_and, hrank] using hk

end ECRuntimeMOCO
