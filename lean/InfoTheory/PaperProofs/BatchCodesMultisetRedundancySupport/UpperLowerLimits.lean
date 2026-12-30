import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerQuantitative
import InfoTheory.Known.Certificates.BatchCodesOptimalRedundancy
import Mathlib.Topology.Instances.EReal.Lemmas

open InfoTheory.Problems.BatchCodesOptimalRedundancy
open InfoTheory.Known.Certificates.BatchCodesOptimalRedundancy
open Real Filter Lean
open scoped Topology
noncomputable section
namespace InfoTheory.PaperProofs.BatchLower

/-- The frozen optimum is attained. Decoder locality implies the
fiber-constancy formulation used for the characteristic-two lower bound. -/
theorem optimum {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ E : Enc (ZMod 2) (Fin n) (Fin (n + minBatchRedundancy n k)), Batch E k := by
  have h : IsLinearBinaryBatchCode n (n + minBatchRedundancy n k) k :=
    Nat.sInf_mem (s := {r | IsLinearBinaryBatchCode n (n + r) k})
      ⟨_,repetition_isBatchCode hn k⟩
  obtain ⟨E,hE⟩ := h
  refine ⟨E,fun q => ?_⟩
  obtain ⟨R,d,hd,hr,hq⟩ := hE q
  refine ⟨R,fun i j hij => Finset.disjoint_left.mpr (fun x hx hy => hd i j hij x ⟨hx,hy⟩),?_⟩
  intro i u v huv
  exact (hq u i).symm.trans ((hr i _ _ huv).trans (hq v i))

/-- Use the extended-real liminf so a divergent sequence is admissible.
An a priori boundedness assumption on the normalized optimum would
presuppose the square-root upper bound under investigation. -/
theorem fixed_lower {k : ℕ} (hk : 3 ≤ k) :
    (leading (k/3) : EReal) ≤ liminf (fun n : ℕ =>
      (((minBatchRedundancy n k : ℝ) / √(n:ℝ) : ℝ) : EReal)) atTop ∧
    2 / √(exp 1) * √((k/3:ℕ):ℝ) < leading (k/3) := by
  let t := k/3
  have ht : 0 < t := by unfold t; omega
  refine ⟨?_,leading_gt ht⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => leading t * √(1 + (1-(t:ℝ))/n)) atTop (𝓝 (leading t)) := by
    simpa using (((hn.const_div_atTop (1-(t:ℝ))).const_add 1).sqrt.const_mul (leading t))
  apply (EReal.tendsto_coe.mpr hc).liminf_eq.ge.trans
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop t] with n h
  have hn' : 0 < n := by omega
  obtain ⟨E,b⟩ := optimum hn' k
  have hr := ((quantitative b hn' hk (show t = k / 3 from rfl)).1 h).1
  have eq : 1 + (1-(t:ℝ))/n = ((n+1-t:ℕ):ℝ) / n := by
    rw [Nat.cast_sub (by omega : t ≤ n+1)]
    push_cast
    field_simp
    ring
  apply EReal.coe_le_coe
  rw [eq, sqrt_div (by positivity), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hr (sqrt_nonneg _)

def scale (n k : ℕ) : ℝ :=
  2 / √(exp 1) * √((1/3 - 1/(k:ℝ)) * (1 - (k:ℝ)/n))

theorem scale_bound {n k r : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    {F : Type*} [Field F] [CharP F 2] {E : Enc F (Fin n) (Fin (n+r))}
    (b : Batch E k) :
    scale n k * √((n:ℝ)*k) ≤ (r:ℝ) := by
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkr : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hnr : (k:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1,h2,_⟩ := (quantitative b (by omega) hk rfl).1 (by omega)
  apply le_trans _ (h2.le.trans h1)
  unfold scale
  rw [mul_assoc, ← sqrt_mul (mul_nonneg (sub_nonneg.mpr (by
    rw [div_le_div_iff₀ hkp (by norm_num)]
    linarith)) (sub_nonneg.mpr ((div_le_iff₀ hnp).mpr (by linarith))))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sqrt_le_sqrt
  rw [show (1/3 - 1/(k:ℝ)) * (1 - (k:ℝ)/n) * ((n:ℝ)*k) =
    ((k:ℝ)/3-1)*((n:ℝ)-k) by field_simp]
  have ht : (k:ℝ) ≤ 3 * ((k/3:ℕ):ℝ) + 2 := by
    exact_mod_cast (by omega : k ≤ 3*(k/3)+2)
  apply mul_le_mul (by linarith) _ (by linarith) (by positivity)
  rw [Nat.cast_sub (by omega : k/3 ≤ n+1)]
  push_cast
  linarith [show ((k/3 : ℕ):ℝ) ≤ k by exact_mod_cast (by omega : k/3 ≤ k)]

/-- The vanishing error is independent of the field and encoder.
The hypothesis k=o(n) is written in quotient form. -/
theorem growing_lower (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    0.7003 < 2 / √(3 * exp 1) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ {F : Type*} [Field F] [CharP F 2] {r : ℕ}
        {E : Enc F (Fin n) (Fin (n+r))}, Batch E (k n) →
        (2 / √(3 * exp 1) - δ n) * √((n:ℝ)*k n) ≤ (r:ℝ) := by
  have ht : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hscale : Tendsto (fun n => scale n (k n)) atTop (𝓝 (2 / √(3 * exp 1))) := by
    have H := (((ht.const_div_atTop 1).const_sub (1/3)).mul
      (hs.const_sub 1)).sqrt.const_mul (2 / √(exp 1))
    have he : 2 / √(3 * exp 1) = 2 / √(exp 1) * √((1/3 - 0) * (1 - 0)) := by
      simp only [sub_zero, mul_one, sqrt_div (by norm_num : (0:ℝ) ≤ 1),
        sqrt_one, sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
      ring
    rw [he]
    exact H
  refine ⟨constants.2.1,fun n => 2 / √(3 * exp 1) - scale n (k n),
    by simpa using hscale.const_sub (2 / √(3 * exp 1)),?_⟩
  filter_upwards [hk.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1,
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hkn hn hlt
  intro F _ _ r E hE
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkn' : (k n:ℝ) ≤ n := ((div_lt_one hn').mp hlt).le
  rw [sub_sub_cancel]
  exact scale_bound hkn (by exact_mod_cast hkn') hE

run_cmd do
  for result in [``optimum, ``fixed_lower, ``scale_bound, ``growing_lower] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchLower
