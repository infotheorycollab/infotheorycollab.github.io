module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Hankel
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Parabola

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Real

/-- Theorem 3(a), exact integer obstruction for every subset-sum family. -/
theorem group_obstruction {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {T : Finset G} {k : ℕ} (ht : 0 < T.card) (hk : k ≤ T.card)
    {g : G} (ha : ∀ S ∈ T.powersetCard k, ∑ x ∈ S, x ≠ g) :
    let M := Fintype.card G
    let N := T.card
    (N.choose k)^2 * N^N ≤ (M-1)^2 * (2*M)^N := by
  intro M N
  have hM : 1 ≤ M := Fintype.card_pos
  have ht' : 0 < (N:ℝ) := by exact_mod_cast ht
  have hz : count T k g = 0 := by
    unfold count
    rw [card_eq_zero]
    ext S
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun ⟨hs,h⟩ => ha _ hs h
  have hh := count_lower T ht k hk g
  rw [hz,Nat.cast_zero,mul_zero] at hh
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (sub_nonpos.mp hh) 2)
    (show 0 ≤ (N:ℝ)^N by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast,
    mul_assoc,← mul_pow,div_mul_cancel₀ _ ht'.ne'] at hb
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hM] at hb
  exact_mod_cast hb

/-- Affine tangent estimates suffice, avoiding numerical derivatives. -/
theorem classical_gap (q : ℝ) (hq : 59 ≤ q) :
    q/2 + 4*log q + 2 < q-√q ∧
    (q-1)/2 + 4*log (q-1) + 2 + 2*log 2 < q-√q := by
  have hq' : 0 < q := by linarith
  have hs : √q ≤ q/7 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hq'.le]
    nlinarith
  have hh := log_le_sub_one_of_pos (show 0 < q/2^6 by positivity)
  rw [log_div hq'.ne' (by norm_num),log_pow] at hh
  norm_num at hh
  have hl := Real.log_le_log (show 0 < q-1 by linarith) (show q-1 ≤ q by linarith)
  constructor <;> linarith [log_two_lt_d9]

theorem elliptic_gap (q : ℝ) (hq : 150 ≤ q) :
    (q+1+2*√q)/2 + 4*log (q+1+2*√q) < q-√q := by
  have hq' : 0 < q := by linarith
  have hs : √q ≤ q/12 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hq'.le]
    nlinarith
  have hh := log_le_sub_one_of_pos (show 0 < (q+1+2*√q)/2^7 by positivity)
  rw [log_div (by positivity) (by norm_num),log_pow] at hh
  norm_num at hh
  linarith [log_two_lt_d9]

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
open Polynomial

/-- Theorem 3(b), large q, for a nondegenerate hyperplane. -/
theorem codim_gap (Φ : K[X] →ₗ[K] K) {T : Finset K} {k m : ℕ}
    {v : K → K} {extra : K[X] → Fin m → K} (hm : m ≤ 1)
    (hk : 2 ≤ k) (h2 : (2 : K) ≠ 0) (hq : 174 ≤ Fintype.card K)
    (ho : Odd (Fintype.card K)) (hnq : 2*k < Fintype.card K + 1)
    (hc : RateHalfMDS T k (fun f => f.natDegree ≤ k ∧ Φ f = 0) v extra) (hd : Nondegenerate Φ k) :
    (2*k:ℝ) < Fintype.card K - √(Fintype.card K) := by
  have hn := hc.1
  have h := codim_log Φ hk h2 (by omega) ho (by omega) (by omega) hc.columns hd
  obtain ⟨r,hr⟩ := ho
  exact codim_large_real _ _ (by exact_mod_cast hq)
    (by exact_mod_cast show 2 ≤ 2*k by omega)
    (by exact_mod_cast show 2*k+1 ≤ Fintype.card K by omega) h

/-- Theorem 3(b), finite arithmetic obstruction. The pure multiplicative
branch is excluded already by the analytic estimate for q ≥ 59. -/
theorem codim_certificate (Φ : K[X] →ₗ[K] K) {T : Finset K} {k p : ℕ}
    (hk : 2 ≤ k) (h2 : (2 : K) ≠ 0) (hq : 59 ≤ Fintype.card K)
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card+1)
    (hp : 2*p + Fintype.card K + 3 ≤ 2*T.card)
    (hc : FiniteColumns T k (fun f => f.natDegree ≤ k ∧ Φ f = 0)) (hd : Nondegenerate Φ k)
    (hg : (Fintype.card K : ℝ) - √(Fintype.card K) < 2*k) :
    (T.card-2).choose (k-2) ≤ (Fintype.card K)^2 * H T.card p (k-2) := by
  rcases hankel_dichotomy Φ hk hd with h | ⟨η,hη,he⟩
  · exact hankel_exact Φ hk h2 hp hc h
  have hb := multiplicative_bound (by omega) hn hl hη (fun f hf => hc f ⟨hf.1,he f hf⟩)
  exact (not_lt_of_ge hg.le (hb.trans (classical_gap _ (by exact_mod_cast hq)).2)).elim

/- Connect the second Roth–Lempel parity test to the exact MDS weight
condition. The first parity coordinate is arbitrary. -/
omit [Fintype K] in
theorem roth_parity {T : Finset K} {k : ℕ} {v : K → K}
    (δ : K) (a : K[X] → K)
    (hc : RateHalfMDS T k (fun f => f.degree < k) v
      (fun f (i : Fin 2) => if i = 0 then a f else f.coeff (k-2) + δ * f.coeff (k-1))) :
    ∀ f : K[X], f.degree < k → f ≠ 0 →
      f.coeff (k-2) + δ * f.coeff (k-1) = 0 →
      (T.filter fun x => f.eval x = 0).card + 1 < k := by
  intro f hf hne hz
  have hw := hc.2 f hf hne
  simp only [hz] at hw
  have hm : (univ.filter fun i : Fin 2 => (if i = 0 then a f else 0) ≠ 0).card ≤ 1 := by
    refine le_trans ?_ (card_singleton (0 : Fin 2)).le
    exact card_le_card fun i hi => mem_singleton.mpr (by
      by_contra hh
      exact (mem_filter.mp hi).2 (ite_eq_right hh))
  have hl : (T.filter fun x => v x * f.eval x ≠ 0).card ≤
      (T.filter fun x => f.eval x ≠ 0).card := by
    apply card_le_card
    intro x hx
    obtain ⟨ht,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ht,fun he => hx (by rw [he,mul_zero])⟩
  have hs := card_filter_add_card_filter_not (s := T) (fun x => f.eval x = 0)
  change (T.filter fun x => f.eval x = 0).card +
    (T.filter fun x => f.eval x ≠ 0).card = T.card at hs
  have ht := hc.1
  omega

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
