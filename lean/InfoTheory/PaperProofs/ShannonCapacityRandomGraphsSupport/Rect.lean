import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Density
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform density bound for unions of rectangles
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

/-- Binary entropy in bits. -/
noncomputable def h2 (d : ℝ) : ℝ := Real.binEntropy d / Real.log 2

lemma h2_zero : h2 0 = 0 := by simp [h2]

section rect
variable {V : Type*} [DecidableEq V]

/-- The rectangle of unordered pairs `{u,w}`, `u ∈ X`, `w ∈ Y`, `u ≠ w`. -/
def rect (X Y : Finset V) : Finset (Sym2 V) :=
  ((X ×ˢ Y).filter fun a => a.1 ≠ a.2).image fun a => s(a.1, a.2)

lemma mem_rect {X Y : Finset V} {u v : V} :
    s(u, v) ∈ rect X Y ↔ u ≠ v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y)) := by
  simp only [rect, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨hab.symm, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨h, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨u, v, ⟨⟨hu, hv⟩, h⟩, rfl⟩
    · exact ⟨v, u, ⟨⟨hv, hu⟩, h.symm⟩, Sym2.eq_swap⟩

lemma rect_subset {X Y S : Finset V} (hX : X ⊆ S) (hY : Y ⊆ S) : rect X Y ⊆ pairsIn S := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨h, h1 | h1⟩ := mem_rect.1 he
    · exact mem_pairsIn.2 ⟨hX h1.1, hY h1.2, h⟩
    · exact mem_pairsIn.2 ⟨hY h1.2, hX h1.1, h⟩

/-- Number of edges of `G` in a set `F` of vertex pairs. -/
noncomputable def eIn (G : SimpleGraph V) (F : Finset (Sym2 V)) : ℕ := by
  classical exact (F.filter fun e => e ∈ G.edgeSet).card

lemma eIn_graphOf [Fintype V] (X : Finset (Sym2 V)) {F : Finset (Sym2 V)} (hF : F ⊆ pairs V) :
    eIn (graphOf X) F = (F ∩ X).card := by
  classical
  unfold eIn
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_edgeSet, graphOf_adj]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      have := hF h.1
      exact ⟨h.1, h.2, by simpa [pairs] using this⟩

lemma eIn_mono {G : SimpleGraph V} {F F' : Finset (Sym2 V)} (h : F ⊆ F') : eIn G F ≤ eIn G F' := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma eIn_eq_zero {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (h : ∀ u v, s(u, v) ∈ F → ¬ G.Adj u v) : eIn G F = 0 := by
  classical
  unfold eIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact h u v he

end rect

/-- Lower tail of `Bin(m,1/2)` in entropy form. -/
lemma Pr_entropy_tail {ι : Type*} [DecidableEq ι] {g F : Finset ι} (hF : F ⊆ g) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d < 1 / 2) :
    Pr (1 / 2) g (fun X => ((F ∩ X).card : ℝ) ≤ d * F.card) ≤
      Real.exp (-((Real.log 2 - Real.binEntropy d) * F.card)) := by
  rcases hd0.eq_or_lt with rfl | hd0
  · refine (Pr_mono (Q' := fun X => F ∩ X = ∅) (by norm_num) (by norm_num) ?_).trans ?_
    · intro X _ h
      rw [zero_mul] at h
      have : (F ∩ X).card ≤ 0 := by exact_mod_cast h
      exact Finset.card_eq_zero.1 (by omega)
    · rw [Pr_disjoint hF, Real.binEntropy_zero, sub_zero, show (1 - 1 / 2 : ℝ) = Real.exp (-Real.log 2)
        by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_nat_mul]
      exact le_of_eq (by congr 1; ring)
  · have h1d : 0 < 1 - d := by linarith
    set l := d / (1 - d) with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one h1d]; linarith
    have h1 : Pr (1 / 2) g (fun X => ((F ∩ X).card : ℝ) ≤ d * F.card) ≤
        Ex (1 / 2) g (fun X => l ^ (-(d * F.card)) * ∏ e ∈ F, if e ∈ X then l else 1) := by
      refine Ex_mono (by norm_num) (by norm_num) fun X _ => ?_
      rw [prod_ite_eq_pow]
      by_cases hX : ((F ∩ X).card : ℝ) ≤ d * F.card
      · rw [ind_true hX, ← Real.rpow_natCast, ← Real.rpow_add hl0]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl0 hl1 (by linarith)
      · rw [ind_false hX]; positivity
    refine h1.trans (le_of_eq ?_)
    rw [Ex_const_mul, Ex_prod_ite hF, show 1 / 2 * l + (1 - 1 / 2) * 1 =
        Real.exp (-Real.log 2 - Real.log (1 - d)) by
          rw [Real.exp_sub, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log h1d, hl]
          field_simp; ring,
      Real.rpow_def_of_pos hl0, ← Real.exp_nat_mul, ← Real.exp_add, hl,
      Real.log_div hd0.ne' h1d.ne', Real.binEntropy, Real.log_inv, Real.log_inv]
    congr 1; ring

/-- The event of Lemma 3. -/
def RectEvent (D : ℝ) (T : ℕ) (d : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), (S.card : ℝ) ≤ D * lg n → ∀ X Y : Fin T → Finset (Fin n),
    (∀ r, X r ⊆ S ∧ Y r ⊆ S) →
    (eIn G (Finset.univ.biUnion fun r => rect (X r) (Y r)) : ℝ) ≤
        d * (Finset.univ.biUnion fun r => rect (X r) (Y r)).card →
      (1 - h2 d) * ((Finset.univ.biUnion fun r => rect (X r) (Y r)).card : ℝ) ≤
        S.card * lg n + lg n ^ (3 / 2 : ℝ)

/-- **Lemma 3.** Uniform density bound for unions of at most `T` rectangles. -/
theorem rect_whp {D : ℝ} (hD : 0 < D) (T : ℕ) {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1 / 2) :
    Whp half (fun n G => RectEvent D T d n G) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun n : ℕ => 4 * Real.exp (-(Real.log 2 *
      (lg n ^ (3 / 2 : ℝ) - 2 * T * D * lg n)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ) - 2 * T * D * x) atTop atTop := by
      have h2 : Tendsto (fun x : ℝ => x * (x ^ (1 / 2 : ℝ) - 2 * T * D)) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀
          (tendsto_atTop_add_const_right _ _ (tendsto_rpow_atTop (by norm_num)))
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]; ring
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((h1.comp tendsto_lg).const_mul_atTop hl2)).const_mul 4
    simpa using h3
  refine whp_of_le _ hlim ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  classical
  have hL := one_le_lg hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhalf : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
  let Fu : (Fin T → Finset (Fin n) × Finset (Fin n)) → Finset (Sym2 (Fin n)) := fun Z =>
    Finset.univ.biUnion fun r => rect (Z r).1 (Z r).2
  let fam : Finset (Fin n) → Finset (Fin T → Finset (Fin n) × Finset (Fin n)) := fun S =>
    Fintype.piFinset fun _ => S.powerset ×ˢ S.powerset
  set 𝒮 : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun S => (S.card : ℝ) ≤ D * lg n with h𝒮
  let bad : Finset (Fin n) → (Fin T → Finset (Fin n) × Finset (Fin n)) →
      SimpleGraph (Fin n) → Prop := fun S Z G =>
    (eIn G (Fu Z) : ℝ) ≤ d * (Fu Z).card ∧
      (S.card : ℝ) * lg n + lg n ^ (3 / 2 : ℝ) < (1 - h2 d) * (Fu Z).card
  have h1 : GP (Fin n) half (fun G => ¬ RectEvent D T d n G) ≤
      GP (Fin n) half (fun G => ∃ S ∈ 𝒮, ∃ Z ∈ fam S, bad S Z G) := by
    refine GP_mono _ fun G hG => ?_
    unfold RectEvent at hG
    push Not at hG
    obtain ⟨S, hS, X, Y, hXY, he, hlt⟩ := hG
    refine ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hS⟩,
      fun r => (X r, Y r), ?_, he, hlt⟩
    exact Fintype.mem_piFinset.2 fun r => Finset.mem_product.2
      ⟨Finset.mem_powerset.2 (hXY r).1, Finset.mem_powerset.2 (hXY r).2⟩
  refine h1.trans ((GP_exists_le _ _ _).trans ?_)
  have h2' : ∀ S ∈ 𝒮, GP (Fin n) half (fun G => ∃ Z ∈ fam S, bad S Z G) ≤
      Real.exp (-(Real.log 2 * (lg n ^ (3 / 2 : ℝ) - 2 * T * D * lg n))) *
        ((n : ℝ)⁻¹ ^ S.card * 1 ^ ((Finset.univ : Finset (Fin n)).card - S.card)) := by
    intro S hS
    have hSc := (Finset.mem_filter.1 hS).2
    have h3 : ∀ Z ∈ fam S, GP (Fin n) half (bad S Z) ≤
        Real.exp (-(Real.log 2 * (S.card * lg n + lg n ^ (3 / 2 : ℝ)))) := by
      intro Z hZ
      have hsub : Fu Z ⊆ pairs (Fin n) := by
        refine Finset.biUnion_subset.2 fun r _ => ?_
        have := Finset.mem_product.1 (Fintype.mem_piFinset.1 hZ r)
        exact (rect_subset (Finset.mem_powerset.1 this.1) (Finset.mem_powerset.1 this.2)).trans
          (pairsIn_subset_pairs S)
      by_cases hv : (S.card : ℝ) * lg n + lg n ^ (3 / 2 : ℝ) < (1 - h2 d) * (Fu Z).card
      · rw [GP_eq, hhalf]
        refine (Pr_mono (Q' := fun X => ((Fu Z ∩ X).card : ℝ) ≤ d * (Fu Z).card)
          (by norm_num) (by norm_num) ?_).trans ((Pr_entropy_tail hsub hd0 hd).trans ?_)
        · intro X _ hX
          have := hX.1
          rwa [eIn_graphOf X hsub] at this
        · refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h4 : (Real.log 2 - Real.binEntropy d) = Real.log 2 * (1 - h2 d) := by
            unfold h2; field_simp
          rw [h4, mul_assoc]
          exact mul_le_mul_of_nonneg_left hv.le hl2.le
      · have : GP (Fin n) half (bad S Z) = 0 := by
          rw [GP_eq]
          unfold Pr
          rw [Ex_congr (f' := fun _ => 0) fun X _ => ind_false fun h => hv h.2, Ex_const]
        rw [this]; positivity
    refine (GP_exists_le _ _ _).trans ((Finset.sum_le_sum h3).trans ?_)
    have hcard : ((fam S).card : ℝ) = Real.exp (Real.log 2 * (2 * T * S.card)) := by
      rw [Fintype.card_piFinset]
      simp only [Finset.card_product, Finset.card_powerset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← Real.rpow_def_of_pos (by norm_num), ← pow_add, ← pow_mul,
        show (2 * T * S.card : ℝ) = (((S.card + S.card) * T : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      push_cast; rfl
    have hninv : (n : ℝ)⁻¹ ^ S.card = Real.exp (-(Real.log 2 * (S.card * lg n))) := by
      rw [inv_pow, Real.exp_neg]
      congr 1
      calc (n : ℝ) ^ S.card = Real.exp (Real.log 2 * lg n) ^ S.card := by
            rw [exp_lg (by omega : 0 < n)]
        _ = Real.exp (S.card * (Real.log 2 * lg n)) := (Real.exp_nat_mul _ _).symm
        _ = _ := by congr 1; ring
    rw [Finset.sum_const, nsmul_eq_mul, hcard, one_pow, mul_one, hninv, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : 2 * T * (S.card : ℝ) ≤ 2 * T * (D * lg n) := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h5 hl2.le
    linarith
  refine (Finset.sum_le_sum h2').trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (n : ℝ)⁻¹ ^ S.card * 1 ^ ((Finset.univ : Finset (Fin n)).card - S.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = ((n : ℝ)⁻¹ + 1) ^ n := by
        rw [Finset.sum_pow_mul_eq_add_pow, Finset.card_univ, Fintype.card_fin]
    _ ≤ Real.exp (n : ℝ)⁻¹ ^ n := by gcongr; exact Real.add_one_le_exp _
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hn0.ne']
    _ ≤ 4 := by have := Real.exp_one_lt_d9; linarith

/-- Lemma 3 for a finite family of at most `T` rectangles. -/
lemma RectEvent.apply {D : ℝ} {T : ℕ} {d : ℝ} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : RectEvent D T d n G) {S : Finset (Fin n)} (hS : (S.card : ℝ) ≤ D * lg n)
    {ι : Type*} (I : Finset ι) (hI : I.card ≤ T) (X Y : ι → Finset (Fin n))
    (hXY : ∀ i ∈ I, X i ⊆ S ∧ Y i ⊆ S)
    (he : (eIn G (I.biUnion fun i => rect (X i) (Y i)) : ℝ) ≤
      d * (I.biUnion fun i => rect (X i) (Y i)).card) :
    (1 - h2 d) * ((I.biUnion fun i => rect (X i) (Y i)).card : ℝ) ≤
      S.card * lg n + lg n ^ (3 / 2 : ℝ) := by
  classical
  let X' : Fin T → Finset (Fin n) := fun r =>
    if hr : r.1 < I.card then X (I.equivFin.symm ⟨r.1, hr⟩) else ∅
  let Y' : Fin T → Finset (Fin n) := fun r =>
    if hr : r.1 < I.card then Y (I.equivFin.symm ⟨r.1, hr⟩) else ∅
  have hU : (Finset.univ.biUnion fun r => rect (X' r) (Y' r)) =
      I.biUnion fun i => rect (X i) (Y i) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩
      by_cases h1 : r.1 < I.card
      · simp only [X', Y', dite_eq_left h1] at hr
        exact ⟨_, (I.equivFin.symm ⟨r.1, h1⟩).2, hr⟩
      · simp only [X', Y', dite_eq_right h1] at hr
        simp [rect] at hr
    · rintro ⟨i, hi, he⟩
      refine ⟨⟨(I.equivFin ⟨i, hi⟩).1, (I.equivFin ⟨i, hi⟩).2.trans_le hI⟩, ?_⟩
      simp only [X', Y', dite_eq_left (I.equivFin ⟨i, hi⟩).2, Fin.eta, Equiv.symm_apply_apply]
      exact he
  have := h S hS X' Y' (fun r => by
    by_cases h1 : r.1 < I.card
    · simp only [X', Y', dite_eq_left h1]
      exact hXY _ (I.equivFin.symm ⟨r.1, h1⟩).2
    · simp only [X', Y', dite_eq_right h1]
      exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩)
  rw [hU] at this
  exact this he

/-- `c √x ≤ ε x` eventually. -/
lemma ev_sqrt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, c * x ^ (1 / 2 : ℝ) ≤ ε * x := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (c / ε),
    eventually_gt_atTop 0] with x hx hx0
  rw [div_le_iff₀ hε] at hx
  have h1 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  calc c * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * ε * x ^ (1 / 2 : ℝ) := by gcongr
    _ = ε * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [h1]

/-- Independence number of a random graph: `α(G(n,1/2)) ≤ (2+ε) log₂ n` with high probability. -/
theorem indep_whp {ε : ℝ} (hε : 0 < ε) : Whp half (fun n G => ∀ A : Finset (Fin n),
    IsIndepSet G A → (A.card : ℝ) ≤ (2 + ε) * lg n) := by
  refine (rect_whp (by positivity : 0 < 3 + ε) 1 (le_refl 0) (by norm_num)).mono ?_
  have h1 : ∀ᶠ x : ℝ in atTop, 1 + 2 * x ^ (1 / 2 : ℝ) < ε * x := by
    filter_upwards [ev_sqrt 2 (by positivity : 0 < ε / 2), eventually_gt_atTop (2 / ε)]
      with x hx hx1
    rw [div_lt_iff₀ hε] at hx1
    linarith
  filter_upwards [tendsto_lg.eventually h1, eventually_ge_atTop 2] with n hn hn2 G hG A hA
  classical
  have hL := one_le_lg hn2
  have hL0 : 0 < lg n := by linarith
  by_contra! hcon
  set t := ⌊(2 + ε) * lg n⌋₊ + 1 with ht
  have ht1 : (2 + ε) * lg n < t := by rw [ht]; push_cast; exact Nat.lt_floor_add_one _
  have ht2 : (t : ℝ) ≤ (2 + ε) * lg n + 1 := by
    rw [ht]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (2 + ε) * lg n)]
  obtain ⟨A', hA', hAc⟩ := Finset.exists_subset_card_eq
    (show t ≤ A.card from (Nat.floor_lt (by positivity)).2 hcon)
  have hrect : rect A' A' = pairsIn A' := by
    ext e
    induction e using Sym2.ind with
    | _ u v => rw [mem_rect, mem_pairsIn]; tauto
  have h3 := hG.apply (S := A') (by rw [hAc]; linarith) ({()} : Finset Unit) (by simp)
    (fun _ => A') (fun _ => A') (fun _ _ => ⟨le_refl _, le_refl _⟩) (by
      rw [eIn_eq_zero]
      · simp
      · intro u v huv
        rw [Finset.singleton_biUnion, hrect, mem_pairsIn] at huv
        exact hA u (hA' huv.1) v (hA' huv.2.1))
  rw [Finset.singleton_biUnion, hrect, card_pairsIn, h2_zero, hAc, sub_zero, one_mul] at h3
  have h4 : lg n ^ (3 / 2 : ℝ) = lg n * lg n ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have h5 : lg n * lg n ^ (1 / 2 : ℝ) ≤ t * lg n ^ (1 / 2 : ℝ) := by
    have : lg n ≤ t := by nlinarith
    gcongr
  have ht0 : (0 : ℝ) < t := by rw [ht]; positivity
  have h6 : (t : ℝ) * ((t - 1) / 2) ≤ t * (lg n + lg n ^ (1 / 2 : ℝ)) := by
    rw [h4] at h3; linarith
  have h7 := le_of_mul_le_mul_left h6 ht0
  linarith

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
