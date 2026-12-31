module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Maximum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Filter Topology
variable {F : Type*} [Field F] [Fintype F] {k n q m s c : ℕ}

theorem squeeze_at (hq : 3 ≤ q) (hk : q+1 ≤ k) (hn : 2*k ≤ n)
    (hm : m*q ≤ k+s+2*q) (ha : Attains F q (k-1) n (k-c*(m*m))) :
    (k:ℝ)/n - ((k:ℝ)/n + (s:ℝ)/n + 2*((q:ℝ)/n))^2 * (c*((n:ℝ)/(q*q))) ≤
      (maximum F q k n : ℝ)/n ∧
    (maximum F q k n : ℝ)/n ≤
      (k:ℝ)/n * (1-(k:ℝ)/n) + 2*((q:ℝ)/n) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · have hlow := ha.le_max
    have hlow' : (k:ℝ) ≤ maximum F q k n + c*((m:ℝ)*m) := by
      exact_mod_cast (show k ≤ maximum F q k n + c*(m*m) by omega)
    have he : (m:ℝ)*q ≤ k+s+2*(q:ℝ) := by exact_mod_cast hm
    have hc' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
      (Nat.cast_nonneg (α := ℝ) c)
    have hs := mul_le_mul_of_nonneg_right hlow' (sq_nonneg (q:ℝ))
    field_simp
    linarith only [hc',hs]
  · have hu := max_upper ha hq hk hn
    have hu' : 2*(n:ℝ)*maximum F q k n < 2*(k:ℝ)*↑(n-k)+3*(n:ℝ)*q := by exact_mod_cast hu
    rw [Nat.cast_sub (by omega : k ≤ n)] at hu'
    field_simp
    linarith only [hu',mul_pos hn' hq']

section limit
variable {Q N S : ℕ → ℕ} {α : ℝ}

theorem scale_limit (hc : 0 < c) (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (S i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 0))
    (δ : ℕ) (hl : ∀ i, c*(N i+S i) = Q i*Q i+δ) :
    Tendsto (fun i => (N i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 (1/(c:ℝ))) := by
  have hq' : Tendsto (fun i => (Q i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have hi := (tendsto_const_nhds (x := (δ:ℝ))).div_atTop
    (hq'.atTop_mul_atTop₀ hq')
  have he := (((tendsto_const_nhds (x := (1:ℝ))).add hi).div_const (c:ℝ)).sub hs
  rw [add_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [hq.eventually (eventually_ge_atTop 1)] with i hi'
  have h : (c:ℝ)*(N i+(S i:ℝ)) = Q i*(Q i:ℝ)+δ := by exact_mod_cast hl i
  have hq0 : 0 < Q i := hi'
  field_simp
  linarith only [h]

theorem ratios (hc : 0 < c) (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (S i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 0))
    (hn : Tendsto (fun i => (N i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 (1/(c:ℝ)))) :
    Tendsto (fun i => (Q i:ℝ)/N i) atTop (𝓝 0) ∧
    Tendsto (fun i => (S i:ℝ)/N i) atTop (𝓝 0) ∧
    Tendsto (fun i => (N i:ℝ)) atTop atTop := by
  have hq' : Tendsto (fun i => (Q i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have hpos : 0 < 1/(c:ℝ) := by positivity
  have ht := hq.eventually (eventually_ge_atTop 1)
  refine ⟨?_,?_,?_⟩
  · have h := hq'.inv_tendsto_atTop.div hn hpos.ne'
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [ht] with i hi
    have : 0 < Q i := hi
    dsimp
    rw [div_div_eq_mul_div]
    congr 1
    field_simp
  · have h := hs.div hn hpos.ne'
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [ht] with i hi
    have : 0 < Q i := hi
    dsimp
    rw [div_div_div_cancel_right₀ (by positivity)]
  · have h := (hq'.atTop_mul_atTop₀ hq').atTop_mul_pos hpos hn
    apply h.congr'
    filter_upwards [ht] with i hi
    have : 0 < Q i := hi
    field_simp
end limit
end InfoTheory.PaperProofs.MaximalHermitianHullMds
