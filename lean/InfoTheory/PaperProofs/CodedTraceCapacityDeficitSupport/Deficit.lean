import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.MaskPairs
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TracePairs

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open Filter Topology Real

private theorem scale_diverges (q : ℝ) (hq : 0 < q) :
    Tendsto (fun T : ℕ => log T / log (q^3 * log T)) atTop atTop := by
  have hL : Tendsto (fun T : ℕ => log T) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY := hL.const_mul_atTop (show 0 < q^3 by positivity)
  have hv := tendsto_log_atTop.comp hY
  have h0 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 := (h0.comp hY).const_mul (q^3)
  rw [mul_zero] at h1
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hL.eventually_gt_atTop 0, hv.eventually_gt_atTop 0,
    (h1.const_mul b).eventually (gt_mem_nhds (show b * 0 < 1 by simp))] with T hl hv' hh
  change b * (q^3 * (log (q^3 * log T) / (q^3 * log T))) < 1 at hh
  rw [show q^3 * (log (q^3 * log T) / (q^3 * log T)) =
    log (q^3 * log T) / log T by field_simp, ← mul_div_assoc, div_lt_iff₀ hl, one_mul] at hh
  exact (le_div_iff₀ hv').mpr hh.le

private theorem ceil_bounds (x b d : ℝ) (hx : 0 < x) (hb : 0 < b)
    (hd : log 4 < (d-b)*x) :
    let m := ⌈exp (b*x)⌉₊
    b*x ≤ log m ∧ exp (-exp (d*x)) < 1/((m:ℝ) * 2^m) := by
  intro m
  have hlo : exp (b*x) ≤ m := Nat.le_ceil _
  have hp : 0 < (m:ℝ) := (exp_pos _).trans_le hlo
  refine ⟨by simpa using log_le_log (exp_pos _) hlo, ?_⟩
  have hu : (m:ℝ) < 2 * exp (b*x) := by
    have he : 1 ≤ exp (b*x) := one_le_exp_iff.mpr (by positivity)
    exact (Nat.ceil_lt_add_one (exp_pos (b*x)).le).trans_le (by linarith)
  have hh : 4 * exp (b*x) < exp (d*x) := by
    rw [show d*x = (d-b)*x + b*x by ring, exp_add]
    exact mul_lt_mul_of_pos_right ((log_lt_iff_lt_exp (by norm_num)).mp hd) (exp_pos _)
  rw [one_div, exp_neg, inv_lt_inv₀ (exp_pos _) (by positivity)]
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_mul hp.ne' (by positivity),log_pow]
  nlinarith [log_le_sub_one_of_pos hp, log_two_lt_d9]

private theorem budget_bound {t q a b m : ℝ} (ht₀ : 1 < t) (hq : 0 < q)
    (ha : 0 < a) (hb : 1 ≤ b) (hm : 0 < m)
    (hv : 0 < log (q^3 * log t))
    (hu : log (log (q^3 * log t)) ≤ (1 - a/b) * log (q^3 * log t))
    (hl : b * (log t / log (q^3 * log t)) ≤ log m) :
    t ≤ m ^ ((1/a) * log (q^3 * log m)) := by
  let Y := q^3 * log t
  let V := log Y
  have ht : 0 < t := by linarith
  have ht' : 0 < log t := log_pos ht₀
  have hY : 0 < Y := by unfold Y; positivity
  have hb' : 0 < b := by linarith
  have hv' : 0 < V := hv
  have hlow : (a/b)*V ≤ log (q^3 * log m) := by
    calc
      _ ≤ V - log V := by change log V ≤ (1-a/b)*V at hu; linarith
      _ = log (Y/V) := (log_div hY.ne' hv'.ne').symm
      _ ≤ _ := by
        apply log_le_log (by positivity)
        dsimp only [Y]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left
          (div_pos ht' hv').le hb).trans hl) (by positivity)
  rw [rpow_def_of_pos hm, ← log_le_iff_le_exp ht]
  calc
    _ = (b * (log t / V)) * (1/a * (a/b * V)) := by field_simp
    _ ≤ _ := mul_le_mul hl (mul_le_mul_of_nonneg_left hlow (by positivity))
      (by positivity) ((by positivity : 0 ≤ b * (log t / V)).trans hl)

/-- Fixed-deletion-rate inversion in Corollary 1(b)(ii). -/
theorem quantitative_deficit (h : QuantitativePairs) (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop,
      exp (-(T:ℝ) ^ ((4 * log 2 + η) / log (q^3 * log T))) <
        1 - traceCapacity q hq.le hq'.le T := by
  let a := 4 * log 2 + η/2
  let b := 4 * log 2 + 3*η/4
  let d := 4 * log 2 + η
  have hl := log_two_gt_d9
  have ha : 0 < a := by unfold a; linarith
  have hb : 1 ≤ b := by unfold b; linarith
  have hb' : 0 < b := by linarith
  have hab : a < b := by unfold a b; linarith
  have hbd : 0 < d-b := by unfold d b; linarith
  let V := fun T : ℕ => log (q^3 * log T)
  let X := fun T : ℕ => log T / V T
  let m := fun T : ℕ => ⌈exp (b * X T)⌉₊
  have hT : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hV : Tendsto V atTop atTop :=
    tendsto_log_atTop.comp ((tendsto_log_atTop.comp hT).const_mul_atTop
      (show 0 < q^3 by positivity))
  have hX : Tendsto X atTop atTop := scale_diverges q hq
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [(tendsto_exp_atTop.comp (hX.const_mul_atTop hb')).eventually_ge_atTop
      (n:ℝ)] with T hn
    exact_mod_cast (hn.trans (Nat.le_ceil (exp (b * X T))))
  have hm' := (tendsto_log_atTop.comp (hT.comp hm)).const_mul_atTop
    (show 0 < q^3 by positivity)
  have hc : 1/a ∈ Set.Ioo 0 (1 / (4 * log 2)) :=
    ⟨by positivity, one_div_lt_one_div_of_lt (by linarith) (by unfold a; linarith)⟩
  have hp := h (1/a) hc m (fun _ => q) (fun _ => ⟨hq,hq'⟩) hm hm'
  have hs : 0 < 1 - a/b := sub_pos.mpr ((div_lt_one hb').mpr hab)
  have hu := hV.eventually (isLittleO_log_id_atTop.def hs)
  filter_upwards [hp,hm.eventually_gt_atTop 0,hX.eventually_gt_atTop 0,
    (hX.const_mul_atTop hbd).eventually_gt_atTop (log 4),
    hV.eventually_gt_atTop 1,hu,hT.eventually_gt_atTop 1] with T hp' hm₀ hx hd hv hu' ht
  obtain ⟨u,v,hne,hpair⟩ := hp'
  obtain ⟨hlo,hhi⟩ := ceil_bounds (X T) b d hx hb' hd
  simp only [Real.norm_eq_abs,id_eq,abs_of_pos (log_pos hv),abs_of_pos (zero_lt_one.trans hv)] at hu'
  have hbudget := budget_bound ht hq ha hb (by exact_mod_cast hm₀ : 0 < (m T:ℝ))
    (zero_lt_one.trans hv) hu' hlo
  obtain ⟨hg,hg'⟩ := trace_tv_threshold q hq.le hq'.le T hm₀ hne (hpair T hbudget)
  rw [rpow_def_of_pos (zero_lt_one.trans ht), show log T * ((4 * log 2 + η) /
    log (q^3 * log T)) = d * X T by unfold d X V; ring]
  exact hhi.trans (hg'.trans_le hg)

theorem deficit_exponent_tends_to_zero {q : ℝ} (hq : 0 < q) (η : ℝ) :
    Tendsto (fun T : ℕ => (4 * log 2 + η) / log (q^3 * log T)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (show 0 < q^3 by positivity)))

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``quantitative_deficit, ``deficit_exponent_tends_to_zero] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
