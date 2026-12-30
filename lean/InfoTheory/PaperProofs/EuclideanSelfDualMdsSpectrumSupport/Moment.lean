module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Cuts
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Pairing

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts

open Finset Real
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {r t : ℕ}

def discrepancySum (A : Finset K) := ∑ y : K, population A y

def wordSign (X : Fin (2*t) → K) (a : K) := ∏ i, chi (X i-a)

/-- The classical multiplicative character bound specialized to a product
of 2t linear factors whose root multiplicities are not all even. This is an
external hypothesis. -/
def TupleWeil (K : Type*) [Field K] [DecidableEq K] [Fintype K] :=
  ∀ (t : ℕ) (X : Fin (2*t) → K), X ∉ paired K univ →
    |∑ a, wordSign X a| ≤ 2*t*√(Fintype.card K)

theorem expansion (t : ℕ) (A : Finset K) :
    discrepancySum A ^ (2*t) = ∑ X : Fin (2*t) → K, ∏ a ∈ A, wordSign X a := by
  unfold discrepancySum population wordSign
  rw [Fintype.sum_pow]
  exact sum_congr rfl fun _ _ => prod_comm

theorem zero_sign (X : Fin (2*t) → K) {a : K} (ha : a ∈ univ.image X) :
    wordSign X a = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact prod_eq_zero hi (by simp [chi])

theorem nonzero_sign (X : Fin (2*t) → K) {a : K} (ha : a ∉ univ.image X) :
    wordSign X a ^ 2 = 1 := by
  unfold wordSign
  rw [← prod_pow]
  exact prod_eq_one fun i hi => chi_sq (sub_ne_zero.mpr fun h => ha (mem_image.mpr ⟨i,hi,h⟩))

theorem cutoff (r : ℕ) (X : Fin (2*t) → K) :
    |avg (univ.powersetCard r) (fun A => ∏ a ∈ A, wordSign X a)| ≤
      |sample (univ \ univ.image X) (wordSign X) r| := by
  let U := univ \ univ.image X
  have hs : U.powersetCard r ⊆ univ.powersetCard r := fun A hA =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hA).2⟩
  have he : rawProduct U (wordSign X) r = rawProduct univ (wordSign X) r := by
    refine sum_subset hs ?_
    intro A hA hn
    by_contra hu
    apply hn
    refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp hA).2⟩
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hu (prod_eq_zero ha (zero_sign X h))⟩
  unfold avg sample
  rw [card_powersetCard,abs_div,abs_div]
  change |rawProduct univ (wordSign X) r| / _ ≤ |rawProduct U (wordSign X) r| / _
  rw [← he,abs_of_nonneg (by positivity : 0 ≤ ((univ : Finset K).card.choose r:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (U.card.choose r:ℝ))]
  by_cases h : r ≤ U.card
  · exact div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast Nat.choose_pos h)
      (by exact_mod_cast Nat.choose_le_choose _ (card_le_univ U))
  simp [rawProduct,powersetCard_eq_empty.mpr (by omega : U.card < r)]

def momentBase (q t r : ℕ) : ℝ :=
  2*t*√q / (q-2*t-r+1:ℝ) + √(r/(q-2*t-r+1:ℝ))

theorem nonsquare (hw : TupleWeil K) (hr : 1 ≤ r) (hq : 2*t+r < Fintype.card K)
    {X : Fin (2*t) → K} (hx : X ∉ paired K univ) :
    |avg (univ.powersetCard r) (fun A => ∏ a ∈ A, wordSign X a)| ≤
      momentBase (Fintype.card K) t r ^ r := by
  let U := univ \ univ.image X
  have hcard : Fintype.card K ≤ U.card + 2*t := by
    have hl : (univ.image X).card ≤ 2*t := by simpa using card_image_le (s := univ) (f := X)
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have he : |∑ a ∈ U, wordSign X a| ≤ 2*t*√(Fintype.card K) := by
    have h := hw t X hx
    rw [← sum_sdiff (subset_univ (univ.image X)),
      sum_eq_zero (s := univ.image X) (fun _ ha => zero_sign X ha),add_zero] at h
    exact h
  have hb := sample_bound (T := U) (z := wordSign X)
    (fun _ ha => nonzero_sign X (mem_sdiff.mp ha).2) hr (by omega)
  have h1 : 2*(t:ℝ)+r < Fintype.card K := by exact_mod_cast hq
  have h2 : (Fintype.card K:ℝ) ≤ U.card + 2*t := by exact_mod_cast hcard
  have hp : 0 < (Fintype.card K:ℝ)-2*t-r+1 := by linarith
  have hh : 0 < (U.card:ℝ)-r+1 := by linarith
  refine (cutoff r X).trans ((hb.trans (min_le_right _ _)).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  unfold momentBase
  exact add_le_add (div_le_div₀ (by positivity) he hp (by linarith))
    (Real.sqrt_le_sqrt (div_le_div₀ (by positivity) (by linarith) hp (by linarith)))


theorem moment (hw : TupleWeil K) (hr : 1 ≤ r) (hq : 2*t+r < Fintype.card K) :
    avg (univ.powersetCard r : Finset (Finset K)) (fun A => discrepancySum A ^ (2*t)) ≤
      (2*t*(Fintype.card K:ℝ))^t + (Fintype.card K:ℝ)^(2*t)*momentBase (Fintype.card K) t r ^ r := by
  let M := momentBase (Fintype.card K) t r ^ r
  have hp : 0 ≤ M := by
    have h1 : 2*(t:ℝ)+r < Fintype.card K := by exact_mod_cast hq
    have hh : 0 < (Fintype.card K:ℝ)-2*t-r+1 := by linarith
    unfold M momentBase
    positivity
  let V := paired K (univ : Finset (Fin (2*t)))
  have h (X : Fin (2*t) → K) :
      avg (univ.powersetCard r) (fun A => ∏ a ∈ A, wordSign X a) ≤
        (if X ∈ V then (1:ℝ) else 0) + M := by
    by_cases hx : X ∈ V
    · rw [ite_eq_left hx]
      exact (le_abs_self _).trans ((cutoff r X).trans ((sample_unit
        (fun _ ha => nonzero_sign X (mem_sdiff.mp ha).2) r).trans (le_add_of_nonneg_right hp)))
    rw [ite_eq_right hx,zero_add]
    exact (le_abs_self _).trans (nonsquare hw hr hq hx)
  unfold avg
  simp_rw [expansion]
  rw [sum_comm,sum_div]
  refine (sum_le_sum (fun X _ => h X)).trans ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact add_le_add (by exact_mod_cast pair_count K t (univ : Finset (Fin (2*t))) (by simp)) le_rfl

/-- Lemma 3, conditional only on the nonsquare tuple character estimate. -/
theorem tail (hw : TupleWeil K) (hr : 1 ≤ r) (hq : 2*t+r < Fintype.card K)
    {δ : ℝ} (hδ : 0 < δ) :
    avg univ (fun a : Fin r ↪ K =>
      if δ*Fintype.card K < |discrepancySum (univ.map a)| then 1 else 0) ≤
      (2*t / (δ^2 * Fintype.card K))^t + (δ^(2*t))⁻¹ * momentBase (Fintype.card K) t r ^ r := by
  let q := (Fintype.card K : ℝ)
  have hq' : 0 < q := by unfold q; exact_mod_cast Fintype.card_pos
  rw [tuple_avg (by omega : r ≤ Fintype.card K) (fun A =>
      if δ*Fintype.card K < |discrepancySum A| then 1 else 0)]
  apply le_of_mul_le_mul_right _ (show 0 < (δ*q)^(2*t) by positivity)
  refine le_trans ?_ ((moment hw hr hq).trans (le_of_eq ?_))
  · unfold avg
    rw [div_mul_eq_mul_div,sum_mul]
    refine div_le_div_of_nonneg_right (sum_le_sum fun A _ => ?_) (by positivity)
    split
    · rename_i ha
      rw [one_mul]
      exact (pow_le_pow_left₀ (by positivity) ha.le (2*t)).trans_eq
        ((even_two_mul t).pow_abs (discrepancySum A))
    rw [zero_mul]
    exact (even_two_mul t).pow_nonneg _
  change (2*t*q)^t + q^(2*t)*_ = ( (2*t/(δ^2*q))^t + _)*_
  rw [add_mul]
  congr 1
  · rw [pow_mul,← mul_pow]
    congr 1
    field_simp
  rw [mul_pow]
  field_simp

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts
