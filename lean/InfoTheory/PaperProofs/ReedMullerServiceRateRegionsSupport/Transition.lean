module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.StirlingGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Location and size of the optimal correction

A common quadratic controls both the sign of the numerator and
its first difference. Since the denominator is decreasing, the
first difference also excludes all orders far below the transition.
-/

@[expose] public section
open Real
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r d l : ℕ}

noncomputable def turning (d x : ℝ) :=
  d^2*(d+1) + d*x*(x+1) - 2*(3*d^2-2*d+1)*(x+1)

theorem turning_mono {x y D : ℝ} (hd : 64 ≤ D) (h : x ≤ y) (hy : y ≤ D) :
    turning D y ≤ turning D x := by
  have h₀ : 0 ≤ 2*(3*D^2-2*D+1) - D*(x+y+1) := by nlinarith
  unfold turning
  linarith only [mul_nonneg (sub_nonneg.mpr h) h₀]

theorem turning_window {D : ℝ} (hd : 64 ≤ D) :
    turning D ((slope-1)*D) < 0 ∧
    D*(D+1) < turning D ((slope-1)*D-1) ∧
    turning D ((slope-1)*D-5) ≤ 40*D^2 := by
  let x := slope-1
  obtain ⟨h₁,h₂,h₃⟩ := slope_properties
  have hu : x*D^2 ≤ D^2/5 := by linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg D)]
  have hl : D^2/6 ≤ x*D^2 := by linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg D)]
  have ht := congrArg (fun t => t*D^3) h₃
  have hx := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ D by linarith)
  have hy := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ D by linarith)
  have hb : 64*D ≤ D^2 := by nlinarith
  unfold turning
  unfold x at hu hl
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem numerator_identity (hl : d ≤ l) (hd : 1 ≤ d) :
    ((l:ℝ)-d+1)*numer d l = turning d ((l:ℝ)-d)*l.choose d := by
  have h := Nat.choose_succ_right_eq l (d-1)
  rw [Nat.sub_add_cancel hd,show l-(d-1)=l-d+1 by omega] at h
  have h₁ : (l.choose d:ℝ)*d = (l.choose (d-1):ℝ)*((l:ℝ)-d+1) := by
    rw [← Nat.cast_sub hl]
    exact_mod_cast h
  have h₂ : (l.choose (d+1):ℝ)*(d+1:ℝ) = (l.choose d:ℝ)*((l:ℝ)-d) := by
    rw [← Nat.cast_sub hl]
    exact_mod_cast Nat.choose_succ_right_eq l d
  unfold numer side turning
  linarith only [congrArg (fun x => x*(d:ℝ)*(d+1:ℝ)) h₁,
    congrArg (fun x => x*(d:ℝ)*((l:ℝ)-d+1)) h₂]

theorem numerator_step (hl : d-1 ≤ l) (hd : 2 ≤ d) :
    ((l:ℝ)-d+2)*(numer d (l+1) - numer d l) =
      (turning d ((l:ℝ)-d+1) - d*(d+1:ℝ) + ((l:ℝ)-d+1)*((l:ℝ)-d+2))*l.choose (d-1) := by
  have h (i : ℕ) (hi : 1 ≤ i) : (l+1).choose i = l.choose (i-1)+l.choose i := by
    simpa only [Nat.sub_add_cancel hi] using Nat.choose_succ_succ' l (i-1)
  have hs (i : ℕ) (hi : i ≤ l) :
      (l.choose (i+1):ℝ)*(i+1:ℝ) = (l.choose i:ℝ)*((l:ℝ)-i) := by
    rw [← Nat.cast_sub hi]
    exact_mod_cast Nat.choose_succ_right_eq l i
  have h₁ := hs (d-1) hl
  have h₂ := hs (d-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d),Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h₁
  rw [show d-2+1=d-1 by omega,Nat.cast_sub hd,Nat.cast_ofNat] at h₂
  unfold numer side turning
  rw [h (d-1) (by omega),h d (by omega),Nat.choose_succ_succ' l d,show d-1-1=d-2 by omega]
  push_cast
  linarith only [congrArg (fun x => x*(d+1:ℝ)*((l:ℝ)-d+2)) h₁,
    congrArg (fun x => x*(d:ℝ)*(d+1:ℝ)) h₂]

theorem location (hm : r+2=m) (hn : m+1=2*d) (hd : 64 ≤ d)
    (hl : l ≤ r) (hl' : d-1 ≤ l)
    (hmax : ∀ i, d-1 ≤ i → i ≤ r → gain m d i ≤ gain m d l) :
    slope*d-2 < l ∧ (l:ℝ) < slope*d := by
  obtain ⟨h₁,h₂,_⟩ := slope_properties
  have hd' : (64:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hu,hv,_⟩ := turning_window hd'
  have hd₀ := (denom_bound hm hn (by omega) hl).2
  have hg := (positive_gain hm hn (by omega)).1.trans_le (hmax _ le_rfl (by omega))
  have hp : 0 < numer d l := by
    rw [gain,lt_div_iff₀ (mul_pos (by positivity) hd₀),zero_mul] at hg
    exact hg
  have hr : (r:ℝ)+3=2*d := by exact_mod_cast (show r+3=2*d by omega)
  have h₃ : (l:ℝ)+1 ≥ d := by exact_mod_cast (show l+1≥d by omega)
  constructor
  · by_contra! h
    have hl₁ : l+1 ≤ r := by
      have h' : (l:ℝ)+1 ≤ r := by nlinarith
      exact_mod_cast h'
    have h₄ : 0 < numer d (l+1)-numer d l := by
      have hq := turning_mono hd' (show (l:ℝ)-d+1 ≤ (slope-1)*d-1 by linarith)
        (by nlinarith)
      have hr' : 0 ≤ ((l:ℝ)-d+1)*((l:ℝ)-d+2) := by nlinarith
      apply pos_of_mul_pos_right _ (show 0 ≤ (l:ℝ)-d+2 by linarith)
      rw [numerator_step hl' (by omega)]
      exact mul_pos (by linarith) (Nat.cast_pos.mpr (Nat.choose_pos hl'))
    have he : denom m d (l+1) ≤ denom m d l := by
      have hx (k) : (l.choose k:ℝ) ≤ (l+1).choose k := by
        exact_mod_cast Nat.choose_le_choose k (Nat.le_succ l)
      unfold denom side
      exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (add_le_add (hx _) (hx _)) (by positivity)) _)
        (mul_le_mul_of_nonneg_left (hx _) (by nlinarith))
    have he' := hmax _ (by omega : d-1 ≤ l+1) hl₁
    rw [gain,gain,div_le_div_iff₀
      (mul_pos (by positivity) (denom_bound hm hn (by omega) hl₁).2)
      (mul_pos (by positivity) hd₀)] at he'
    exact (not_lt_of_ge he') (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hp.le)
      (mul_lt_mul_of_pos_right (by linarith) (mul_pos (by positivity) hd₀)))
  by_contra! h
  have h₄ : (d:ℝ) ≤ l := by nlinarith
  have hl₁ : d ≤ l := by exact_mod_cast h₄
  have hl₂ : (l:ℝ) ≤ r := by exact_mod_cast hl
  have hq := turning_mono hd' (show (slope-1)*d ≤ (l:ℝ)-d by linarith) (by linarith)
  have hx := numerator_identity hl₁ (by omega)
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (hq.trans hu.le)
    (Nat.cast_nonneg (l.choose d)))) (hx ▸ mul_pos (show 0 < (l:ℝ)-d+1 by linarith) hp)

theorem gain_scale (hm : r+2=m) (hn : m+1=2*d) (hd : 64 ≤ d)
    (hl : l ≤ r) (hl' : d-1 ≤ l)
    (hmax : ∀ i, d-1 ≤ i → i ≤ r → gain m d i ≤ gain m d l) :
    (exp (-301)/2)*(gainBase^d/(d:ℝ)^3) ≤ gain m d l ∧
    gain m d l ≤ (320*exp 301)*(gainBase^d/(d:ℝ)^3) := by
  obtain ⟨h₁,h₂,_⟩ := slope_properties
  have hd' : (64:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have hp : (0:ℝ) < m.choose d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨hu,hv⟩ := location hm hn hd hl hl' hmax
  have h₃ : (d:ℝ)+1 ≤ l := by nlinarith
  have hl₃ : d+1 ≤ l := by exact_mod_cast h₃
  obtain ⟨_,h₄,h₅⟩ := turning_window hd'
  have hx := gainBase_pos
  constructor
  · let i := l-1
    have hi : d ≤ i := by unfold i; omega
    have hi' : (i:ℝ) = l-1 := by unfold i; rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hcount := (transition_count (l := i) hn hd (by linarith) (by linarith)).1
    have hc : (d:ℝ)*i.choose d ≤ numer d i := by
      have hq := turning_mono hd' (show (i:ℝ)-d ≤ (slope-1)*d-1 by linarith)
        (by nlinarith)
      apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ)-d+1 by linarith)
      rw [numerator_identity hi (by omega),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (i:ℝ)-d+1 ≤ d := by nlinarith
      nlinarith
    have hden : denom m d i ≤ 2*d^2*(m.choose d:ℝ) := by
      unfold denom
      have hs : 0 ≤ side d i := by unfold side; positivity
      linarith [show 0 ≤ d*(d+1:ℝ)*side d i by positivity,
        mul_nonneg (show 0 ≤ 2*(d^2-1:ℝ) by nlinarith) (Nat.cast_nonneg (i.choose d))]
    have ih : i ≤ r := by unfold i; omega
    apply le_trans _ (hmax i (by omega) ih)
    rw [gain,← mul_div_assoc,div_le_div_iff₀ (by positivity)
      (mul_pos (by positivity) (denom_bound hm hn (by omega) ih).2)]
    linarith only [mul_le_mul_of_nonneg_left hcount (show 0 ≤ (d:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_left hc (show 0 ≤ (d:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left hden (show 0 ≤ exp (-301)*gainBase^d*(d:ℝ)^2 by positivity)]
  have hcount := (transition_count (l := l) hn hd (by linarith) hv.le).2
  have hc : numer d l ≤ 320*d*(l.choose d:ℝ) := by
    have hq := turning_mono hd' (show (slope-1)*d-5 ≤ (l:ℝ)-d by linarith)
      (by nlinarith)
    apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)-d+1 by linarith)
    rw [numerator_identity (by omega) (by omega),← mul_assoc _ _ (l.choose d:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (d:ℝ)/8 ≤ (l:ℝ)-d+1 := by nlinarith
    nlinarith
  obtain ⟨hden,hden'⟩ := denom_bound hm hn (by omega) hl
  rw [gain,← mul_div_assoc,div_le_div_iff₀ (mul_pos (by positivity) hden') (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hcount (show 0 ≤ (d:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (d:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_left hden (show 0 ≤ exp 301*gainBase^d*(d:ℝ)^2 by positivity)]

theorem benchmark_scale (hm : r+2=m) (hn : m+1=2*d) (hd : 64 ≤ d)
    (hl : l ≤ r) (hl' : d-1 ≤ l)
    (hmax : ∀ i, d-1 ≤ i → i ≤ r → gain m d i ≤ gain m d l) :
    let rate := (4*gainBase)^d / ((d:ℝ)*√(d:ℝ))
    (exp (-301)*exp (-151)/2)*rate ≤ gain m d l/gain m d (d-1) ∧
    gain m d l/gain m d (d-1) ≤ (640*exp 301*exp 151)*rate := by
  have hd' : (64:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  let M : ℝ := m.choose d
  have hp : 1 ≤ M := by
    unfold M; exact_mod_cast (show 1 ≤ m.choose d from Nat.choose_pos (by omega))
  have hp' : 0 < M := by linarith
  have hh : (2*d).choose d = 2*m.choose d := by
    rw [← hn]
    have hx := Nat.choose_succ_succ' m (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d),(middle_counts hn (by omega)).1] at hx
    omega
  let S := (d:ℝ)*(2*M/(d+1:ℝ))-1
  have hS : M ≤ S := by
    unfold S
    rw [le_sub_iff_add_le,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hM : 2 ≤ M := by
      have h₁ : d+1 ≤ m := by omega
      have h₂ := Nat.choose_le_choose d h₁
      rw [Nat.choose_succ_self_right] at h₂
      unfold M
      exact_mod_cast (show 2 ≤ m.choose d by omega)
    nlinarith
  have hS' : S ≤ 2*M := by
    unfold S
    rw [sub_le_iff_le_add,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hgain := (positive_gain hm hn (by omega)).2
  rw [hh,Nat.cast_mul,Nat.cast_ofNat] at hgain
  change gain m d (d-1) = 1/((d:ℝ)^2*S) at hgain
  obtain ⟨h₁,h₂⟩ := gain_scale hm hn hd hl hl' hmax
  obtain ⟨h₃,h₄⟩ := catalan_count hn hd
  have hc := gainBase_pos
  dsimp only
  rw [hgain,div_div_eq_mul_div,div_one]
  constructor
  · apply le_trans _ (mul_le_mul h₁
      (mul_le_mul_of_nonneg_left (h₃.trans hS) (by positivity))
      (by positivity) (le_trans (by positivity) h₁))
    apply le_of_eq
    rw [mul_pow]
    field_simp
  apply le_trans (mul_le_mul h₂ (mul_le_mul_of_nonneg_left
    (hS'.trans (mul_le_mul_of_nonneg_left h₄ (by norm_num))) (by positivity))
    (mul_nonneg (by positivity) (hp'.le.trans hS)) (by positivity))
  apply le_of_eq
  rw [mul_pow]
  field_simp
  ring

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
