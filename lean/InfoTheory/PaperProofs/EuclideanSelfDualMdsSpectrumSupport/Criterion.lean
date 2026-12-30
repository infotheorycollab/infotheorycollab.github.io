module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Polynomial
variable {K : Type*} [Field K] [DecidableEq K] {T : Finset K} {k : ℕ} {v : K → K}

/-- Values outside T do not index coordinates. Quantifying over functions on
K is equivalent to quantifying over all words on T by extension by zero. -/
def SelfDualGRS (T : Finset K) (k : ℕ) (v : K → K) : Prop :=
  ∀ w : K → K, (∃ f : K[X], f.degree < k ∧ ∀ a ∈ T, w a = v a * f.eval a) ↔
    ∀ g : K[X], g.degree < k → ∑ a ∈ T, w a * (v a * g.eval a) = 0

def lagProd (T : Finset K) (a : K) := ∏ b ∈ T.erase a, (a - b)

theorem lag_ne (T : Finset K) (a : K) : lagProd T a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hb => sub_ne_zero.mpr (mem_erase.mp hb).1.symm

def OrthGRS (T : Finset K) (k : ℕ) (v : K → K) : Prop :=
  ∀ f : K[X], f.degree < k → ∀ g : K[X], g.degree < k →
    ∑ a ∈ T, v a * f.eval a * (v a * g.eval a) = 0

theorem selfDual_iff_orth (hT : T.card = 2 * k) (hv : ∀ a ∈ T, v a ≠ 0) :
    SelfDualGRS T k v ↔ OrthGRS T k v := by
  constructor
  · intro h f hf
    exact (h _).mp ⟨f,hf,fun _ _ => rfl⟩
  intro h w
  constructor
  · rintro ⟨f,hf,hw⟩ g hg
    exact (sum_congr rfl (fun a ha => by rw [hw a ha])).trans (h f hf g hg)
  intro hw
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
  let f := Lagrange.interpolate U id (fun a => w a / v a)
  have hf : f.degree < k := hu ▸ Lagrange.degree_interpolate_lt _ ((Set.injOn_id _))
  have hwu (a) (ha : a ∈ U) : w a = v a * f.eval a := by
    have he : f.eval a = w a / v a := Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ha
    rw [he, mul_div_cancel₀ _ (hv a (hU ha))]
  refine ⟨f,hf,?_⟩
  intro a ha
  by_cases hau : a ∈ U
  · exact hwu a hau
  have hmem := mem_sdiff.mpr ⟨ha,hau⟩
  let R := (T \ U).erase a
  let g := Lagrange.nodal R id
  have hg : g.degree < k := by
    unfold g
    rw [Lagrange.degree_nodal]
    exact_mod_cast (show R.card < k by
      unfold R
      rw [card_erase_of_mem hmem, card_sdiff_of_subset hU]
      have := card_pos.mpr (show (T \ U).Nonempty from ⟨a,hmem⟩)
      rw [card_sdiff_of_subset hU] at this
      omega)
  have hga : g.eval a ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun _ hb => (mem_erase.mp hb).1.symm
  have hs : ∑ b ∈ T, (w b - v b * f.eval b) * (v b * g.eval b) = 0 := by
    simp_rw [sub_mul, sum_sub_distrib, hw g hg, h f hf g hg, sub_zero]
  rw [sum_eq_single_of_mem a ha (fun b hb hba => ?_)] at hs
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (mul_ne_zero (hv a ha) hga))
  by_cases hbU : b ∈ U
  · rw [hwu b hbU, sub_self, zero_mul]
  have he : g.eval b = 0 := Lagrange.eval_nodal_at_node (v := id) (mem_erase.mpr ⟨hba,mem_sdiff.mpr ⟨hb,hbU⟩⟩)
  rw [he, mul_zero, mul_zero]


theorem scaled_orth (hT : T.card = 2 * k) (c : K)
    (hs : ∀ a ∈ T, v a ^ 2 * lagProd T a = c) : OrthGRS T k v := by
  intro f hf g hg
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  have hd : (f * g).natDegree < T.card - 1 := by
    have hf' := (natDegree_lt_iff_degree_lt hf0).mpr hf
    have hg' := (natDegree_lt_iff_degree_lt hg0).mpr hg
    exact natDegree_mul_le.trans_lt (by omega)
  have hd' := (natDegree_lt_iff_degree_lt (mul_ne_zero hf0 hg0)).mp hd
  have hL := Lagrange.coeff_eq_sum (v := id) (s := T) (Set.injOn_id _)
    ((natDegree_lt_iff_degree_lt (mul_ne_zero hf0 hg0)).mp
      (hd.trans_le (Nat.sub_le _ _)))
  rw [coeff_eq_zero_of_degree_lt hd'] at hL
  rw [← mul_zero c, hL, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  change _ = c * ((f * g).eval a / lagProd T a)
  rw [← hs a ha, eval_mul]
  have := lag_ne T a
  field_simp

theorem orth_scaled (hT : T.card = 2 * k) (ho : OrthGRS T k v)
    {a b : K} (ha : a ∈ T) (hb : b ∈ T) :
    v a ^ 2 * lagProd T a = v b ^ 2 * lagProd T b := by
  by_cases hab : a = b
  · rw [hab]
  let R := (T.erase a).erase b
  have hb' : b ∈ T.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hr : R.card = 2 * k - 2 := by
    unfold R
    rw [card_erase_of_mem hb', card_erase_of_mem ha]
    omega
  have hk : 0 < k := by have := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩); omega
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (show k - 1 ≤ R.card by omega)
  have hh := ho (Lagrange.nodal A id) (by rw [Lagrange.degree_nodal]; exact_mod_cast
    (show A.card < k by omega)) (Lagrange.nodal (R \ A) id)
    (by rw [Lagrange.degree_nodal, card_sdiff_of_subset hA]; exact_mod_cast
      (show R.card - A.card < k by omega))
  let F (x : K) := v x ^ 2 * ∏ y ∈ R, (x - y)
  have hs : ∑ x ∈ T, F x = 0 := by
    refine (sum_congr rfl (fun x _ => ?_)).trans hh
    unfold F
    nth_rw 1 [← sdiff_union_of_subset hA]
    rw [prod_union sdiff_disjoint, Lagrange.eval_nodal,
      Lagrange.eval_nodal]
    simp only [id_eq]
    ring
  rw [← add_sum_erase _ _ ha, ← add_sum_erase _ _ hb'] at hs
  have hz : ∑ x ∈ R, F x = 0 := by
    refine sum_eq_zero fun x hx => ?_
    unfold F
    rw [prod_eq_zero hx (sub_self x), mul_zero]
  change F a + (F b + ∑ x ∈ R, F x) = 0 at hs
  rw [hz, add_zero] at hs
  unfold lagProd
  rw [← mul_prod_erase _ _ hb', ← mul_prod_erase (T.erase b) _ (mem_erase.mpr ⟨hab,ha⟩),
    erase_right_comm (a := b) (b := a)]
  unfold F R at hs
  linear_combination (a-b) * hs


/-- Proposition 1. The argument works also in characteristic two. -/
theorem grs_criterion [Fintype K] (hT : T.card = 2 * k) :
    (∃ v : K → K, (∀ a ∈ T, v a ≠ 0) ∧ SelfDualGRS T k v) ↔
    ∀ a ∈ T, ∀ b ∈ T, quadraticChar K (lagProd T a) = quadraticChar K (lagProd T b) := by
  constructor
  · rintro ⟨v,hv,h⟩ a ha b hb
    have he := congrArg (quadraticChar K) (orth_scaled hT ((selfDual_iff_orth hT hv).mp h) ha hb)
    rwa [map_mul, map_mul, quadraticChar_sq_one' (hv a ha), quadraticChar_sq_one' (hv b hb),
      one_mul, one_mul] at he
  intro h
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨b,hb⟩
  · refine ⟨fun _ => 1, by simp, (selfDual_iff_orth hT (by simp)).mpr ?_⟩
    intro f hf g hg
    simp
  have hex (a : K) : ∃ z : K, z ≠ 0 ∧ (a ∈ T → z ^ 2 * lagProd T a = lagProd T b) := by
    by_cases ha : a ∈ T
    · have hn := mul_ne_zero (lag_ne T a) (lag_ne T b)
      obtain ⟨y,hy⟩ := (quadraticChar_one_iff_isSquare hn).mp (by
        rw [map_mul, h a ha b hb, ← sq, quadraticChar_sq_one (lag_ne T b)])
      have hy0 : y ≠ 0 := by intro he; rw [he,zero_mul] at hy; exact hn hy
      refine ⟨y / lagProd T a,div_ne_zero hy0 (lag_ne T a),fun _ => ?_⟩
      have := lag_ne T a
      field_simp
      linear_combination -hy
    · exact ⟨1,one_ne_zero,fun h' => (ha h').elim⟩
  choose v hv he using hex
  exact ⟨v,fun a _ => hv a,(selfDual_iff_orth hT (fun a _ => hv a)).mpr
    (scaled_orth hT _ he)⟩

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
