import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Quantitative
import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Arcs
import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Balls
import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Density
import Lean.Util.CollectAxioms

/-! Lee-weight function-correcting codes.

The proof separates the analytic claims from the explicitly finite witnesses
`LP.SevenPotentials` and `LP.BinaryCertificates`. The growing-alphabet theorem
takes the published Linnik bound as input. The two three-dimensional packing
estimates take the published density inequalities as inputs. -/
noncomputable section
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Filter Real
open scoped Topology
variable {q : ℕ} [NeZero q] {Q : ℕ → ℕ} [∀ t, NeZero (Q t)] {L ε : ℝ}

def shortfall (q t : ℕ) [NeZero q] := 2*(t:ℝ)/delta q-red .wt q 1 t
def improvement (q t : ℕ) [NeZero q] := (regular q t:ℝ)-red .wt q 1 t

theorem normalize (hq : 2 ≤ q) (t : ℕ) :
    normSaving .wt q 1 t / 2 = delta q*shortfall q t/sqrt t := by
  have hp := delta_pos hq
  rw [normSaving,Nat.cast_one,mul_one,shortfall,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

theorem universal (hq : 2 ≤ q) :
    Tendsto (fun t => delta q*shortfall q t/sqrt t) atTop (𝓝 (dStar/2)) :=
  ((Ach.unit_limit hq).div_const 2).congr (fun t => normalize hq t)

theorem universal_even (hQ : ∀ t, 2 ≤ Q t) (he : ∀ t, 2 ∣ Q t) (hε : 0 < ε)
    (hg : Ach.Growth Q (1/10-ε)) :
    Tendsto (fun t => delta (Q t)*shortfall (Q t) t/sqrt t) atTop (𝓝 (dStar/2)) ∧
    Tendsto (fun t => delta (Q t)*improvement (Q t) t/sqrt t) atTop (𝓝 (dStar/2)) :=
  ⟨((Ach.growing_even hQ he hε hg).div_const 2).congr (fun t => normalize (hQ t) t),
    Ach.even_saving hQ he hε hg⟩

theorem universal_growing (hQ : ∀ t, 2 ≤ Q t) (hL : 1 < L) (hl : Ach.Linnik L) (hε : 0 < ε)
    (hg : Ach.Growth Q (1/(4*L+22)-ε)) :
    Tendsto (fun t => delta (Q t)*shortfall (Q t) t/sqrt t) atTop (𝓝 (dStar/2)) :=
  ((Ach.growing hQ hL hl hε hg).div_const 2).congr (fun t => normalize (hQ t) t)

theorem linnik_specialization (hQ : ∀ t, 2 ≤ Q t) (hl : Ach.Linnik 5.18) (hε : 0 < ε)
    (hg : Ach.Growth Q (1/42.72-ε)) :
    Tendsto (fun t => delta (Q t)*shortfall (Q t) t/sqrt t) atTop (𝓝 (dStar/2)) := by
  apply universal_growing hQ (by norm_num) hl hε
  rwa [show (4:ℝ)*5.18+22=42.72 by norm_num]

/-! Explicit rounding and extremum consequences. -/
omit [NeZero q] in
theorem plateau_rounding {t : ℕ} (hq : 5 ≤ q) :
    (2*t-base q t)/2+1 = (2*t-base q t+2)/2 ∧
    (2*t-base 5 t)/2+1 = t/2+1 ∧
    (2*t-base q t)/2+1 ≤ ⌈(1-1/(half q:ℝ))*t⌉₊+1 := by
  have hh : 2 ≤ half q := by unfold half;omega
  have hp : (0:ℝ) < half q := by positivity
  refine ⟨by omega,by unfold base;rw [show half 5=2 by decide];omega,?_⟩
  obtain ⟨hl,hu⟩ := base_spec (show 2 ≤ q by omega) t
  have hb : base q t ≤ 2*t := by
    by_contra! h
    have := Nat.mul_le_mul_right (half q) (show 2*t+1 ≤ base q t by omega)
    nlinarith
  apply Nat.add_le_add_right
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  have hg := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_div_le (2*t-base q t) 2)
  rw [Nat.cast_sub hb] at hg
  have ht := Nat.cast_le (α := ℝ) |>.mpr hl
  push_cast at hg ht
  field_simp
  linarith [mul_le_mul_of_nonneg_right hg hp.le]

theorem octahedral_ceiling {t : ℕ} (ht : 1 ≤ t) :
    ⌈sqrt ((2*t+1:ℝ)^3/(6*Joint.density 2))⌉₊ ≤ threshold 2 t := by
  have hp := Joint.density_pos 2
  rw [Nat.ceil_le,sqrt_le_iff]
  exact ⟨by positivity,(div_le_iff₀' (by positivity)).mpr (Joint.continuous_two ht)⟩

namespace LP

theorem bridge_strict {α : ℝ} (h : SevenPotentials) (hl : 75/374 < α) (hr : α < 15/71) :
    let m := max (46/49-25/49*α) (206/213-415/639*α)
    m ≤ curve 7 .sep α ∧ surface 7 α < m := by
  refine ⟨sliver h (by linarith),?_⟩
  rw [env_7_4 (by linarith) hr.le]
  exact lt_max_of_lt_left (by linarith)

theorem ternary_turns :
    StrictMonoOn gap3 (Set.Icc (1/8) (2/11)) ∧
    StrictAntiOn gap3 (Set.Icc (2/11) (1/5)) ∧
    StrictMonoOn gap3 (Set.Icc (1/5) (1/3)) ∧
    StrictAntiOn gap3 (Set.Icc (1/3) (2/5)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ternary_shape
  refine ⟨?_,?_,?_,?_⟩ <;> intro x hx y hy hxy
  · rw [h₁ x hx.1 hx.2,h₁ y hy.1 hy.2];linarith
  · rw [h₂ x hx.1 hx.2,h₂ y hy.1 hy.2];linarith
  · rw [h₃ x hx.1 hx.2,h₃ y hy.1 hy.2];linarith
  · rw [h₄ x hx.1 hx.2,h₄ y hy.1 hy.2];linarith

theorem peak_strict (hq : 7 ≤ q) (ho : q%2=1) {α : ℝ}
    (ha : 1/2 ≤ α) (hb : α ≤ sepThreshold q) (hne : α ≠ wtThreshold q) :
    curve q .sep α - curve q .wt α <
      ((half q:ℝ)-1)/((half q:ℝ)^2*q) := by
  have hh : (2:ℝ) ≤ half q := by exact_mod_cast (show 2 ≤ half q by unfold half;omega)
  have hp : (0:ℝ) < half q := by linarith
  have hs : 0 < sepSlope q := div_pos (by linarith) (by positivity)
  rw [triangle_gap hq ho ha hb]
  split
  · rw [← triangle_peak hq ho]
    obtain ⟨hl,hu,_⟩ := odd_thresholds (show 5 ≤ q by omega) ho
    rw [triangle_gap hq ho hl hu.le,ite_eq_left le_rfl]
    exact div_lt_div_of_pos_right (lt_of_le_of_ne (by assumption) hne) (by positivity)
  · refine (mul_lt_mul_of_pos_left (show sepThreshold q-α < sepThreshold q-wtThreshold q
      by linarith) hs).trans_eq ?_
    unfold sepSlope sepThreshold wtThreshold
    have h : 0 < 2*(half q:ℝ)-1 := by linarith
    field_simp
    ring
end LP

run_cmd do
  let env ← Lean.getEnv
  for (result, info) in env.constants.toList do
    if (`InfoTheory.PaperProofs.LeeWeightFCLC).isPrefixOf result && info.isTheorem then
      let axioms ← Lean.collectAxioms result
      let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
      unless extra.isEmpty do
        throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LeeWeightFCLC
