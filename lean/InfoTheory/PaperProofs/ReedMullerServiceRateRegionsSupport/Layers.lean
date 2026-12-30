module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Peaks
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The order projection, recovery profiles and weight-layer prices

Each order has a designated representative chosen arbitrarily. Coordinate
permutations ensure that the choice makes no difference. Both primal and
dual programs use exactly the binomial layer capacities.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {r m : ℕ}

def permObject (r : ℕ) (g : Equiv.Perm (Fin m)) : Equiv.Perm (Object r m) where
  toFun := fun I => ⟨g.finsetCongr I.val, by simpa using I.property⟩
  invFun := fun I => ⟨g.symm.finsetCongr I.val, by simpa using I.property⟩
  left_inv := fun _ => Subtype.ext (g.finsetCongr.symm_apply_apply _)
  right_inv := fun _ => Subtype.ext (g.finsetCongr.apply_symm_apply _)

theorem permObject_card (g : Equiv.Perm (Fin m)) (I : Object r m) :
    (permObject r g I).val.card = I.val.card := card_map _

theorem permObject_recover (g : Equiv.Perm (Fin m)) {I : Object r m} {R : Finset (Cube m)}
    (hR : Recover (monomial r m) I R) :
    Recover (monomial r m) (permObject r g I) (R.image g.finsetCongr) := by
  intro J
  obtain ⟨K,rfl⟩ := (permObject r g).surjective J
  rw [sum_image g.finsetCongr.injective.injOn]
  have he (x : Cube m) :
      monomial r m (permObject r g K) (g.finsetCongr x) = monomial r m K x := by
    change mono (K.val.map g.toEmbedding) (x.map g.toEmbedding) = _
    simp only [monomial,mono,map_subset_map]
  simp only [he,(permObject r g).injective.eq_iff,hR K]

theorem coord_perm {x y : Cube m} (h : x.card = y.card) :
    ∃ g : Equiv.Perm (Fin m), g.finsetCongr x = y := by
  let e : {i // i ∈ x} ≃ {i // i ∈ y} := Fintype.equivOfCardEq (by simpa using h)
  let f : {i // i ∉ x} ≃ {i // i ∉ y} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    simp [h])
  let g := Equiv.subtypeCongr e f
  refine ⟨g,eq_of_subset_of_card_le ?_ (by simpa using h.ge)⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  have he : g i = (e ⟨i,hi⟩).val := by simp [g,Equiv.subtypeCongr,hi]
  exact (show g i ∈ y by rw [he]; exact (e ⟨i,hi⟩).property)

theorem price_transfer {w : Cube m → ℝ} (hw : ∀ x y : Cube m, x.card = y.card → w x = w y)
    {I J : Object r m} (h : I.val.card = J.val.card) {R : Finset (Cube m)}
    (hr : Recover (monomial r m) I R) :
    ∃ T, Recover (monomial r m) J T ∧ ∑ x ∈ T, w x = ∑ x ∈ R, w x := by
  obtain ⟨g,hg⟩ := coord_perm h
  have he : permObject r g I = J := Subtype.ext hg
  refine ⟨_,he ▸ permObject_recover g hr,?_⟩
  rw [sum_image g.finsetCongr.injective.injOn]
  exact sum_congr rfl fun x _ => hw _ _ (card_map _)

def layer (m l : ℕ) : Finset (Cube m) := univ.filter (fun x => x.card = l)

theorem layer_card (m l : ℕ) : (layer m l).card = m.choose l := by
  have h : layer m l = powersetCard l univ := by ext; simp [layer]
  rw [h,card_powersetCard,card_univ,Fintype.card_fin]

def orders (r m l : ℕ) : Finset (Object r m) := univ.filter (fun I => I.val.card = l)

theorem orders_card (m : ℕ) {l : ℕ} (h : l ≤ r) : (orders r m l).card = m.choose l := by
  have he : (orders r m l).image Subtype.val = layer m l := by
    ext x
    constructor
    · intro hx
      obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro hx
      have he := (mem_filter.mp hx).2
      exact mem_image.mpr ⟨⟨x,he.le.trans h⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  rw [← layer_card,← he,card_image_of_injective _ Subtype.val_injective]

theorem sum_orders {Y : Type} [AddCommMonoid Y] (f : Object r m → Y) :
    ∑ l ∈ range (r+1), ∑ I ∈ orders r m l, f I = ∑ I, f I :=
  sum_fiberwise_of_maps_to (g := fun I : Object r m => I.val.card)
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le i.property)) f

theorem layer_sum (R : Finset (Cube m)) (w : ℕ → ℝ) :
    ∑ x ∈ R, w x.card = ∑ l ∈ range (m+1), ((R ∩ layer m l).card : ℝ) * w l := by
  have he (l : ℕ) : R ∩ layer m l = R.filter (fun x => x.card = l) := by
    ext; simp [layer]
  simp_rw [he,← nsmul_eq_mul,← sum_const]
  exact (sum_fiberwise_of_maps_to' (g := fun x : Cube m => x.card)
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ i))) w).symm

theorem budget_sum (m : ℕ) (w : ℕ → ℝ) :
    ∑ x : Cube m, w x.card = ∑ l ∈ range (m+1), (m.choose l : ℝ) * w l := by
  simp [layer_sum,layer_card]

def OrderProjection (r m : ℕ) (b : ℕ → ℝ) : Prop :=
  ∃ a, Serves (monomial r m) (fun _ => 1) a ∧ ∀ l ≤ r, ∑ I ∈ orders r m l, a I = b l

def Profiles (r m : ℕ) (b : ℕ → ℝ) : Prop :=
  ∃ f : Object r m → Finset (Cube m) → ℝ, (∀ I R, 0 ≤ f I R) ∧
    (∀ I R, ¬Recover (monomial r m) I R → f I R = 0) ∧
    (∀ l ≤ r, ∑ I ∈ orders r m l, ∑ R, f I R = b l) ∧
    ∀ l ≤ m, ∑ I, ∑ R, f I R * (R ∩ layer m l).card ≤ (m.choose l : ℝ)

theorem projection_profiles {b : ℕ → ℝ} (ha : OrderProjection r m b) : Profiles r m b := by
  obtain ⟨a,⟨f,hf,hz,hr,hc⟩,ha⟩ := ha
  refine ⟨f,hf,hz,by simpa only [hr] using ha,?_⟩
  intro l _
  have h := sum_le_sum (s := layer m l) (fun x _ => hc x)
  unfold Load at h
  rw [sum_comm] at h
  rw [sum_const,nsmul_eq_mul,mul_one,layer_card] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro I _
  rw [sum_comm (s := layer m l)]
  refine sum_congr rfl fun R _ => ?_
  have he : (layer m l).filter (fun x => x ∈ R) = R ∩ layer m l := by ext; simp [and_comm]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

/-- Each p(l) may range up to the cheapest recovery of the representative
of order l. The minimum is attained since the recovery family is finite. -/
def LayerDual (rep : ℕ → Object r m) (b : ℕ → ℝ) : Prop :=
  ∀ w p : ℕ → ℝ, (∀ l ≤ m, 0 ≤ w l) →
    (∀ l ≤ r, ∀ R, Recover (monomial r m) (rep l) R →
      p l ≤ ∑ t ∈ range (m+1), ((R ∩ layer m t).card : ℝ) * w t) →
    ∑ l ∈ range (r+1), p l * b l ≤ ∑ t ∈ range (m+1), (m.choose t : ℝ) * w t

theorem profiles_dual {b : ℕ → ℝ} {rep : ℕ → Object r m} (hrep : ∀ l ≤ r, (rep l).val.card = l)
    (hf : Profiles r m b) : LayerDual rep b := by
  obtain ⟨f,hn,hz,hr,hc⟩ := hf
  intro w p hw hp
  have hs : ∑ l ∈ range (r+1), p l * b l =
      ∑ I : Object r m, ∑ R, f I R * p I.val.card := by
    rw [← sum_orders]
    refine sum_congr rfl fun l hl => ?_
    rw [← hr l (Nat.le_of_lt_succ (mem_range.mp hl)),mul_comm,sum_mul]
    refine sum_congr rfl fun I hI => ?_
    rw [(mem_filter.mp hI).2,sum_mul]
  rw [hs]
  calc
    _ ≤ ∑ I, ∑ R, ∑ t ∈ range (m+1), (f I R * (R ∩ layer m t).card) * w t := by
      refine sum_le_sum fun I _ => sum_le_sum fun R _ => ?_
      by_cases h : Recover (monomial r m) I R
      · obtain ⟨T,hT,hcost⟩ := price_transfer (w := fun x => w x.card)
          (fun _ _ hh => congrArg w hh) (hrep _ I.property).symm h
        have hh := hp _ I.property _ hT
        rw [← layer_sum,hcost,layer_sum] at hh
        simpa only [mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left hh (hn I R)
      · simp [hz I R h]
    _ ≤ _ := by
      rw [sum_comm_cycle]
      refine sum_le_sum fun t ht => ?_
      simp only [← sum_mul]
      have h := Nat.le_of_lt_succ (mem_range.mp ht)
      exact mul_le_mul_of_nonneg_right (hc t h) (hw t h)

noncomputable def balanced (r m : ℕ) (b : ℕ → ℝ) (I : Object r m) :=
  b I.val.card / m.choose I.val.card

theorem balanced_sum (hr : r ≤ m) (b : ℕ → ℝ) (l : ℕ) (hl : l ≤ r) :
    ∑ I ∈ orders r m l, balanced r m b I = b l := by
  have hp : (0 : ℝ) < m.choose l := Nat.cast_pos.mpr (Nat.choose_pos (hl.trans hr))
  refine (sum_congr rfl (g := fun _ => b l / (m.choose l : ℝ)) ?_).trans ?_
  · intro I hi
    rw [balanced,(mem_filter.mp hi).2]
  · rw [sum_const,nsmul_eq_mul,orders_card m hl,mul_div_cancel₀ _ hp.ne']

theorem invariant_layers {b : ℕ → ℝ} {W : Cube m → ℝ}
    (hw : Invariant (monomial r m) (balanced r m b) W) :
    ∃ w : ℕ → ℝ, ∀ x, W x = w x.card := by
  have h (l : ℕ) : ∃ z, ∀ x : Cube m, x.card = l → W x = z := by
    by_cases hl : ∃ x : Cube m, x.card = l
    · obtain ⟨x,rfl⟩ := hl
      refine ⟨W x,?_⟩
      intro y hy
      obtain ⟨g,rfl⟩ := coord_perm hy.symm
      exact hw (permObject r g,g.finsetCongr)
        ⟨fun I => by simp [balanced,permObject_card],fun _ _ _ => permObject_recover g⟩ x
    · exact ⟨0,fun x hx => (hl ⟨x,hx⟩).elim⟩
  choose w hw' using h
  exact ⟨w,fun x => hw' _ x rfl⟩

theorem dual_balanced (hr : r ≤ m) {b : ℕ → ℝ} (hb : ∀ l ≤ r, 0 ≤ b l)
    {rep : ℕ → Object r m} (hrep : ∀ l ≤ r, (rep l).val.card = l) (h : LayerDual rep b) :
    Serves (monomial r m) (fun _ => 1) (balanced r m b) := by
  have hg : Recoverable (monomial r m) := fun i => ⟨_,standard_recovery i⟩
  have hn (I : Object r m) : 0 ≤ balanced r m b I :=
    div_nonneg (hb _ I.property) (Nat.cast_nonneg _)
  apply (symmetric_duality hg hn).mpr
  intro W P hW hi hP
  obtain ⟨w,hw⟩ := invariant_layers hi
  obtain ⟨R,hR,hmin⟩ := minimum_prices hg W
  let p (l : ℕ) := ∑ x ∈ R (rep l), W x
  have hnw (l : ℕ) (hl : l ≤ m) : 0 ≤ w l := by
    obtain ⟨x,_,hx⟩ := exists_subset_card_eq (show l ≤ (univ : Cube m).card by simpa)
    rw [← hx,← hw]
    exact hW x
  have hprice (l : ℕ) (_ : l ≤ r) (T) (hT : Recover (monomial r m) (rep l) T) :
      p l ≤ ∑ t ∈ range (m+1), ((T ∩ layer m t).card : ℝ) * w t := by
    rw [← layer_sum]
    simp_rw [← hw]
    exact hmin _ _ hT
  have hp (I : Object r m) : P I ≤ p I.val.card := by
    obtain ⟨T,hT,he⟩ := price_transfer (w := W) (fun x y he => by rw [hw,hw,he])
      (J := I) (hrep _ I.property) (hR _)
    exact (hP _ _ hT).trans_eq he
  have hle := h w p hnw hprice
  rw [← budget_sum] at hle
  simp_rw [← hw] at hle
  refine le_trans (sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hp I) (hn I))
    (le_trans (le_of_eq ?_) hle)
  rw [← sum_orders]
  refine sum_congr rfl fun l hl => ?_
  rw [← balanced_sum hr b l (Nat.le_of_lt_succ (mem_range.mp hl)),mul_sum]
  exact sum_congr rfl fun I hi => by rw [(mem_filter.mp hi).2]

theorem layer_reduction (hr : r ≤ m) {b : ℕ → ℝ} (hb : ∀ l ≤ r, 0 ≤ b l)
    {rep : ℕ → Object r m} (hrep : ∀ l ≤ r, (rep l).val.card = l) :
    (OrderProjection r m b ↔ LayerDual rep b) ∧
    (OrderProjection r m b ↔ Profiles r m b) ∧
    (OrderProjection r m b ↔ Serves (monomial r m) (fun _ => 1) (balanced r m b)) := by
  have mk : Serves (monomial r m) (fun _ => 1) (balanced r m b) → OrderProjection r m b :=
    fun h => ⟨_,h,balanced_sum hr b⟩
  have d := dual_balanced hr hb hrep
  have p := profiles_dual (b := b) hrep
  exact ⟨⟨p ∘ projection_profiles,mk ∘ d⟩,⟨projection_profiles,mk ∘ d ∘ p⟩,
    ⟨d ∘ p ∘ projection_profiles,mk⟩⟩

theorem representatives (hr : r ≤ m) :
    ∃ rep : ℕ → Object r m, ∀ l ≤ r, (rep l).val.card = l := by
  have h (l : ℕ) : ∃ I : Object r m, l ≤ r → I.val.card = l := by
    by_cases hl : l ≤ r
    · obtain ⟨J,_,hj⟩ := exists_subset_card_eq (show l ≤ (univ : Cube m).card by
        simpa using hl.trans hr)
      exact ⟨⟨J,hj.le.trans hl⟩,fun _ => hj⟩
    · exact ⟨⟨∅,by simp⟩,fun h => (hl h).elim⟩
  choose rep hrep using h
  exact ⟨rep,hrep⟩
end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
