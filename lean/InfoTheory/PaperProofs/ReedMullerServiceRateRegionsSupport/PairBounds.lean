module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Orbits
import Mathlib.Tactic.Linarith

/-!
# Both outer facets for pairs of objects

Transfer a unit of price from each point of the smaller flat outside the
larger to its translate by a fixed vector of the larger flat. An invariant
dual word has unchanged cost. Otherwise its directional derivative has
twice the minimum weight, so the larger flat can account for at most
half its size in the resulting estimate.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

theorem derivative_degree (j : Fin m) {c : Cube m → ZMod 2} (hc : Degree r c) :
    Degree (r-1) (fun x => c (flip ∅ j x) + c x) := by
  obtain ⟨u,rfl⟩ := (degree_iff c).mp hc
  unfold Word monomial
  simp_rw [← sum_add_distrib, ← mul_add]
  refine degree_sum univ (c := fun I x => u I * (mono I.val (flip ∅ j x) + mono I.val x))
    fun I _ => degree_smul ?_ _
  by_cases hj : j ∈ I.val
  · simp_rw [toggle_monomial ∅ j hj,union_empty,add_comm (mono I.val _),
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
    apply degree_mono
    rw [card_erase_of_mem hj]
    exact Nat.sub_le_sub_right I.property _
  · have he (x : Cube m) : mono I.val (flip ∅ j x) = mono I.val x := by
      simp only [mono, subset_flip hj]
    simp_rw [he,CharTwo.add_self_eq_zero]
    intro K _
    simp [anf]

noncomputable def mark (T : Finset (Cube m)) (x : Cube m) : ℝ := if x ∈ T then 1 else 0

theorem mark_sum (T : Finset (Cube m)) : ∑ x, mark T x = T.card := by
  have h : univ.filter (fun x => x ∈ T) = T := by ext; simp
  unfold mark
  rw [← sum_filter,h]
  simp

theorem mark_pow (I : Cube m) : ∑ x, mark I.powerset x = 2 ^ I.card := by
  rw [mark_sum,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem weight_real (hr : r < m) {D : Finset (Cube m)} (hc : Degree (m-r-1) (bits D))
    (hne : D.Nonempty) : (2:ℝ)^(r+1) ≤ ∑ x, mark D x := by
  obtain ⟨x,hx⟩ := hne
  have h := min_weight hc ⟨x,by simp [bits,hx]⟩
  have he : univ.filter (fun x => bits D x ≠ 0) = D := by ext; simp [bits]
  rw [he,show m - (m-r-1) = r+1 by omega] at h
  rw [mark_sum]
  exact_mod_cast h

theorem derivative_price (hr : r+2 ≤ m) {I J D : Finset (Cube m)}
    (hc : Degree (m-r-1) (bits D)) (hne : D.Nonempty)
    (hs : 2 * (I.card : ℝ) ≤ J.card)
    (j : Fin m) (hj : ∀ x, flip ∅ j x ∈ J ↔ x ∈ J) :
    2^(r+1) - (J.card : ℝ) ≤ ∑ x, mark D x *
      (1 - mark J x - mark I x + mark I (flip ∅ j x)) := by
  let g := change ∅ j (by simp)
  let E := univ.filter (fun x => bits D (g x) + bits D x ≠ 0)
  have hD := weight_real (by omega : r < m) hc hne
  by_cases he : E.Nonempty
  · obtain ⟨x,hx⟩ := he
    have h := min_weight (derivative_degree j hc) ⟨x,(mem_filter.mp hx).2⟩
    rw [show m-(m-r-1-1) = r+1+1 by omega,pow_succ] at h
    have hE : (2:ℝ)^(r+1) * 2 ≤ ∑ x, mark E x := by
      rw [mark_sum]
      exact_mod_cast h
    let f := fun y => mark D y * (1 - mark J y)
    have hstep (y) : mark E y ≤ f y + f (g y) + mark J y := by
      have hgj : g y ∈ J ↔ y ∈ J := hj _
      have hy : y ∈ E ↔ bits D (g y) + bits D y ≠ 0 := mem_filter.trans (and_iff_right (mem_univ _))
      by_cases a : y ∈ D <;> by_cases b : g y ∈ D <;> by_cases c : y ∈ J <;>
        simp [f,mark,hy,bits,a,b,hgj,c,CharTwo.add_self_eq_zero]
    have hsum := hE.trans (sum_le_sum (s := univ) (fun y _ => hstep y))
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp g f,mark_sum] at hsum
    have hstep' (y) : f y - mark I y ≤ mark D y *
        (1 - mark J y - mark I y + mark I (flip ∅ j y)) := by
      unfold f mark
      split_ifs <;> norm_num
    apply le_trans _ (sum_le_sum fun y _ => hstep' y)
    rw [sum_sub_distrib,mark_sum]
    linarith
  · have hinv (y) : mark D (g y) = mark D y := by
      have hn : ¬ bits D (g y) + bits D y ≠ 0 :=
        fun h => he ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      by_cases a : y ∈ D <;> by_cases b : g y ∈ D <;> simp [mark,bits,a,b] at *
    have hs' : ∑ y, mark D y * mark I (flip ∅ j y) = ∑ y, mark D y * mark I y := by
      refine Eq.trans ?_ (Equiv.sum_comp g (fun y => mark D y * mark I y))
      exact sum_congr rfl fun y _ => by rw [hinv]; rfl
    have hj' : ∑ y, mark D y * mark J y ≤ J.card := by
      rw [← mark_sum]
      exact sum_le_sum fun y _ => by unfold mark; split_ifs <;> norm_num
    simp_rw [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,hs']
    linarith

theorem toggle_flat (J : Cube m) {j : Fin m} (hj : j ∈ J) (x : Cube m) :
    flip ∅ j x ∈ J.powerset ↔ x ∈ J.powerset := by
  simp only [mem_powerset,Finset.subset_iff,mem_flip]
  grind

noncomputable def transfer (I J : Cube m) (j : Fin m) (x : Cube m) :=
  1 - mark J.powerset x - mark (I.powerset \ J.powerset) x +
    mark (I.powerset \ J.powerset) (flip ∅ j x)

theorem transfer_zero (I J : Cube m) {j : Fin m} (hj : j ∈ J) (hi : j ∉ I)
    {x : Cube m} (hx : x ∈ I.powerset ∨ x ∈ J.powerset) : transfer I J j x = 0 := by
  by_cases h : x ∈ J.powerset
  · simp [transfer,mark,mem_sdiff,toggle_flat J hj,h]
  · have hx' := hx.resolve_right h
    have hnot : flip ∅ j x ∉ I.powerset := by
      intro hf
      apply hi
      apply mem_powerset.mp hf
      simp [mem_flip,show j ∉ x from fun he => hi (mem_powerset.mp hx' he)]
    simp [transfer,mark,mem_sdiff,h,hx',hnot]

theorem pair_bound {I J : Object r m} (h : I ≠ J) {u v a b : ℝ}
    (hp : PairProjection I J u v) (w : Cube m → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hi : ∀ R, Recover (monomial r m) I R → a ≤ ∑ x ∈ R, w x)
    (hj : ∀ R, Recover (monomial r m) J R → b ≤ ∑ x ∈ R, w x) :
    a * u + b * v ≤ ∑ x, w x := by
  have hd : Dual (monomial r m) w (pairDemand I J a b) := by
    intro K R hR
    unfold pairDemand
    split_ifs with he hf
    · subst K; exact hi _ hR
    · subst K; exact hj _ hR
    · exact sum_nonneg fun x _ => hw _
  have hsum := hd.bound hw ((pair_iff _ _ _ _).mp hp).2
  have eq (K : Object r m) : pairDemand I J a b K * pairDemand I J u v K =
      (if K = I then a * u else 0) + if K = J then b * v else 0 := by
    unfold pairDemand
    split_ifs <;> simp_all only [zero_add,add_zero,mul_zero]; grind
  simpa only [eq,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),mul_one] using hsum

theorem pair_distance (hr : r < m) {I J : Object r m} (hl : I.val.card < J.val.card)
    {u v : ℝ} (hp : PairProjection I J u v) :
    (2^(r+1) - 2^I.val.card) * u + (2^(r+1) - 2^J.val.card) * v ≤
      2^m + 2^(r+1) - 2 * 2^I.val.card := by
  let b : ℝ := 2^(r+1) - 2 * 2^I.val.card
  have hb : 0 ≤ b := by
    have hi := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) I.property
    unfold b
    rw [pow_succ]
    linarith
  have hb' : 2^(r+1) - 2 * 2^J.val.card ≤ b := by
    have hi := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl.le
    unfold b
    linarith
  have h : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  apply le_trans (pair_bound h hp (fun x => 1 + if x = ∅ then b else 0)
    (fun _ => add_nonneg zero_le_one (by split <;> first | assumption | exact le_rfl))
    (fun _ hR => distance_price hr hR le_rfl hb)
    (fun _ hR => distance_price hr hR hb' hb))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_finset,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,sum_ite_eq',ite_eq_left (mem_univ _)]
  unfold b
  linarith

theorem pair_sum (hr : r+2 ≤ m) {I J : Object r m} (hl : I.val.card < J.val.card)
    {u v : ℝ} (hp : PairProjection I J u v) : u + v ≤ intercept r m J.val.card := by
  obtain ⟨j,hj,hi⟩ := not_subset.mp (show ¬ J.val ⊆ I.val from
    fun h => hl.not_ge (card_le_card h))
  let t := transfer I.val J.val j
  let b : ℝ := 2^(r+1) - 2^J.val.card
  let w := fun x => t x + if x = ∅ then b else 0
  have hb : 0 < b := pow_step J.property
  have ht (x) : 0 ≤ t x := by
    unfold t transfer mark
    simp only [mem_sdiff]
    split_ifs <;> norm_num; grind
  have hw (x) : 0 ≤ w x :=
    add_nonneg (ht _) (by split <;> first | exact hb.le | exact le_rfl)
  have charge (K : Object r m) (hk : K = I ∨ K = J) (R) (hR : Recover (monomial r m) K R) :
      b ≤ ∑ x ∈ R, w x := by
    by_cases he : ∅ ∈ R
    · refine le_trans ?_ (single_le_sum (f := w) (fun x _ => hw _) he)
      simpa [w] using ht ∅
    let D := R ∆ K.val.powerset
    have hn : D.Nonempty := ⟨∅,by simp [D,mem_symmDiff,he]⟩
    have hc : Degree (m-r-1) (bits D) := by
      have eq : bits D = fun x => bits R x + bits K.val.powerset x := by
        funext x
        by_cases a : x ∈ R <;> by_cases c : x ∈ K.val.powerset <;>
          simp [D,bits,mem_symmDiff,a,c,CharTwo.add_self_eq_zero]
      rw [eq]
      exact (coset K (by omega)).mp hR
    have hs : 2 * ((I.val.powerset \ J.val.powerset).card : ℝ) ≤ J.val.powerset.card := by
      have h₁ := card_le_card (sdiff_subset (s := I.val.powerset) (t := J.val.powerset))
      have h₂ : 2^I.val.card.succ ≤ (2:ℕ)^J.val.card :=
        Nat.pow_le_pow_right (by decide) hl
      rw [pow_succ] at h₂
      rw [card_powerset] at h₁ ⊢
      exact_mod_cast (show 2 * (I.val.powerset \ J.val.powerset).card ≤ 2^J.val.card by omega)
    have hc' := derivative_price hr hc hn hs j (toggle_flat J.val hj)
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat] at hc'
    apply hc'.trans
    have eq : ∑ x ∈ R, w x = ∑ x, if x ∈ R then w x else 0 := by
      rw [← sum_filter,show univ.filter (fun x => x ∈ R) = R by ext; simp]
    rw [eq]
    apply sum_le_sum
    intro x _
    change mark D x * t x ≤ _
    by_cases h : x ∈ K.val.powerset
    · have hz : t x = 0 := transfer_zero _ _ hj hi (by rcases hk with rfl|rfl <;> simp [h])
      rw [hz,mul_zero]
      split <;> first | exact hw x | exact le_rfl
    · by_cases hx : x ∈ R
      · have hne : x ≠ ∅ := by rintro rfl; contradiction
        simp [mark,D,mem_symmDiff,h,hx,w,hne]
      simp [mark,D,mem_symmDiff,h,hx]
  have h : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have hf := pair_bound h hp w hw (charge I (.inl rfl)) (charge J (.inr rfl))
  let g := change ∅ j (by simp)
  have hsum : ∑ x, t x = 2^m - 2^J.val.card := by
    unfold t transfer
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
      show ∑ x, mark (I.val.powerset \ J.val.powerset) (flip ∅ j x) =
        ∑ x, mark (I.val.powerset \ J.val.powerset) x from Equiv.sum_comp g _,
      sub_add_cancel,mark_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,
      Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  unfold w at hf
  rw [sum_add_distrib,hsum,sum_ite_eq',ite_eq_left (mem_univ _)] at hf
  unfold intercept
  rw [← sub_le_iff_le_add', le_div_iff₀ hb]
  change (u + v - 1) * b ≤ _
  linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
