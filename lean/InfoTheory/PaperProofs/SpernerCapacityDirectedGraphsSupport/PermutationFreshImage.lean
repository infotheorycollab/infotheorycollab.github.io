import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Uniformity of the next image of a permutation after exposing assignments. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- In an exposure history with equally admissible unused labels, the next
image is uniform on those labels. The count form also covers impossible histories. -/
theorem perm_fresh_image_count {V : Type*} [Fintype V] (x : V)
    (S : Finset (Equiv.Perm V)) (R : Finset V) (hR : R.Nonempty)
    (hfree : ∀ π ∈ S, π x ∈ R)
    (hswap : ∀ π ∈ S, ∀ y ∈ R, ∀ z ∈ R, π.trans (Equiv.swap y z) ∈ S)
    (A : Finset V) :
    (S.filter (fun π => π x ∈ A)).card * R.card = (A ∩ R).card * S.card := by
  let F (y : V) := S.filter (fun π => π x = y)
  obtain ⟨y, hy⟩ := hR
  have hcount (z : V) (hz : z ∈ R) : (F z).card = (F y).card := by
    symm
    refine Finset.card_bij (fun π _ => π.trans (Equiv.swap y z)) ?_ ?_ ?_
    · intro π hπ
      have hm := Finset.mem_filter.mp hπ
      exact Finset.mem_filter.mpr ⟨hswap π hm.1 y hy z hz, by
        rw [Equiv.trans_apply, hm.2, Equiv.swap_apply_left]⟩
    · intro π _ σ _ h
      have h' := congrArg (fun τ : Equiv.Perm V => τ.trans (Equiv.swap y z)) h
      simpa only [Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl] using h'
    · intro σ hσ
      have hm := Finset.mem_filter.mp hσ
      refine ⟨σ.trans (Equiv.swap y z), Finset.mem_filter.mpr ⟨hswap σ hm.1 y hy z hz, ?_⟩, ?_⟩
      · rw [Equiv.trans_apply, hm.2, Equiv.swap_apply_right]
      · simp only [Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]
  have hsum : S.card = R.card * (F y).card := by
    calc
      _ = ∑ z ∈ R, (F z).card := Finset.card_eq_sum_card_fiberwise (fun π hπ => hfree π hπ)
      _ = _ := by rw [Finset.sum_congr rfl hcount, Finset.sum_const, Nat.nsmul_eq_mul]
  have hsumA : (S.filter (fun π => π x ∈ A)).card = (A ∩ R).card * (F y).card := by
    have hF : (S.filter (fun π => π x ∈ A)) = S.filter (fun π => π x ∈ A ∩ R) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨h.1, h.2, hfree π h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [hF, ← Finset.sum_card_fiberwise_eq_card_filter S (A ∩ R) (fun π => π x)]
    change (∑ z ∈ A ∩ R, (F z).card) = _
    rw [Finset.sum_congr rfl (fun z hz => hcount z (Finset.mem_inter.mp hz).2), Finset.sum_const, Nat.nsmul_eq_mul]
  rw [hsum, hsumA]
  ac_rfl

/-- Conditioning on fixed assignments leaves every unused image equally
likely at a vertex outside the exposed domain. -/
theorem perm_fresh_image_after_restriction {V : Type*} [Fintype V]
    (base : Equiv.Perm V) (D : Finset V) (x : V) (hx : x ∉ D) (A : Finset V) :
    let S := Finset.univ.filter (fun π : Equiv.Perm V => ∀ u ∈ D, π u = base u)
    let R := Finset.univ \ D.image base
    (S.filter (fun π => π x ∈ A)).card * R.card = (A ∩ R).card * S.card := by
  intro S R
  have hR : ∀ π ∈ S, π x ∈ R := by
    intro π hπ
    apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    have hi := (Finset.mem_filter.mp hπ).2 u hu
    exact hx ((π.injective (hi.trans he)) ▸ hu)
  have hbase : base ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  apply perm_fresh_image_count x S R ⟨base x, hR base hbase⟩ hR
  intro π hπ y hy z hz
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro u hu
  have h := (Finset.mem_filter.mp hπ).2 u hu
  have hmem : base u ∈ D.image base := Finset.mem_image.mpr ⟨u, hu, rfl⟩
  change Equiv.swap y z (π u) = base u
  rw [h, Equiv.swap_apply_of_ne_of_ne]
  · rintro rfl
    exact (Finset.mem_sdiff.mp hy).2 hmem
  · rintro rfl
    exact (Finset.mem_sdiff.mp hz).2 hmem

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
