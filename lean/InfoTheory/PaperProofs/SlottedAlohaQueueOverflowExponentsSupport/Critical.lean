import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.GammaMeanField
import Mathlib.Analysis.Asymptotics.Defs

/-! Theorem 9(1). Quantitative expansion of the unique radical balance root.
The normalized equation gives N s² = 1 - γ s (1-s²)/2 exactly. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Critical
open Real Filter Topology Set Asymptotics

lemma log_error {x : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |log (1-x)+x| ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  rw [abs_le]
  constructor
  · have h : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
      rw [← one_div,div_le_iff₀ hp]
      linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
    linarith [one_sub_inv_le_log_of_pos hp]
  linarith [log_le_sub_one_of_pos hp,sq_nonneg x]

lemma log_bounds {n : ℝ} (hn : 64 ≤ n) :
    1 ≤ log n ∧ log n ≤ 2*sqrt n ∧ 4*log n ≤ n := by
  have hp : 0 < n := by linarith
  have hs : (8:ℝ) ≤ sqrt n := by
    exact (le_sqrt (by norm_num) hp.le).mpr (by norm_num; linarith)
  have hs' : 0 < sqrt n := by linarith
  have ht : (sqrt n)⁻¹ ≤ 1/2 := by
    rw [← one_div,div_le_div_iff₀ hs' (by norm_num)]
    linarith
  have h1 := one_sub_inv_le_log_of_pos hs'
  have h2 := log_le_sub_one_of_pos hs'
  rw [log_sqrt hp.le] at h1 h2
  exact ⟨by linarith,by linarith,by linarith [sq_sqrt hp.le,mul_nonneg (sub_nonneg.mpr hs) hs'.le]⟩

variable {N : ℕ} {γ : ℝ}

lemma silence_bound (hN : 2 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N) :
    γ * Balance.s N γ ≤ 1 := by
  have hn := hg.1.trans hg.2
  have hd := sub_pos.mpr hg.2
  have hp : 0 < 1-γ/N := sub_pos.mpr ((div_lt_one hn).mpr hg.2)
  have h := one_add_mul_le_pow
    (show -2 ≤ γ/((N:ℝ)-γ) by linarith [div_pos hg.1 hd]) (N-1)
  rw [show 1+γ/((N:ℝ)-γ) = (1-γ/N)⁻¹ by field_simp; ring,inv_pow,
    Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at h
  have he : γ ≤ 1+((N:ℝ)-1)*(γ/(N-γ)) := by
    field_simp
    have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
    nlinarith [sq_nonneg (γ-1)]
  rw [← one_div] at h
  exact (le_div_iff₀ (pow_pos hp _)).mp (he.trans h)

lemma log_silence (hN : 64 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N) (hs : 1/2 ≤ N*(Balance.s N γ)^2) :
    γ ≤ 2*log N ∧ |log (Balance.s N γ)+γ| ≤ 10*(log N)^2/N := by
  have hn := hg.1.trans hg.2
  have hn' : 64 ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hL,_,hsmall⟩ := log_bounds hn'
  have hp : 0 < 1-γ/N := sub_pos.mpr ((div_lt_one hn).mpr hg.2)
  have hs₀ := (Balance.box (by omega : 2 ≤ N) hg).1
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hs
  rw [Real.log_mul hn.ne' (pow_pos hs₀ _).ne',Real.log_pow,one_div,Real.log_inv] at he
  push_cast at he
  have hlog : log (Balance.s N γ) = ((N:ℝ)-1)*log (1-γ/N) := by
    unfold Balance.s
    rw [Real.log_pow,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have hu : γ ≤ 2*log N := by
    have hk : log (Balance.s N γ) ≤ -γ/2 := by
      rw [hlog]
      have h : ((N:ℝ)-1)*(γ/N) ≥ γ/2 := by
        field_simp
        nlinarith [hg.1]
      linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
        (show 0 ≤ (N:ℝ)-1 by linarith)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hu,?_⟩
  have hg' := div_pos hg.1 hn
  have hlep : γ/N ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  have hb : |log (Balance.s N γ)+γ| ≤ ((N:ℝ)-1)*(2*(γ/N)^2)+γ/N := by
    have heq : log (Balance.s N γ)+γ = ((N:ℝ)-1)*(log (1-γ/N)+γ/N)+γ/N := by
      rw [hlog]; field_simp; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    have hn₂ : 0 ≤ (N:ℝ)-1 := by linarith
    rw [abs_mul,abs_of_nonneg hn₂,abs_of_pos hg']
    exact add_le_add_left (mul_le_mul_of_nonneg_left (log_error hg'.le hlep) hn₂) _
  refine hb.trans ?_
  calc
    _ ≤ N*(2*(γ/N)^2)+γ/N := by linarith [sq_nonneg (γ/N)]
    _ = (2*γ^2+γ)/N := by field_simp
    _ ≤ 10*log N^2/N := by
      apply div_le_div_of_nonneg_right _ hn.le
      nlinarith [hg.1,sq_le_sq₀ hg.1.le (show 0 ≤ 2*log N by linarith) |>.mpr hu]

lemma perturb {L s t w g : ℝ} (hL : 1 ≤ L) (hs : 0 < s) (ht : 0 < t)
    (ht' : t ≤ 1) (hs' : s ≤ t) (ha : L*t ≤ 2)
    (hw : 0 ≤ w) (hw' : w ≤ L*t) (hgap : t-s ≤ t*w)
    (hg : 0 < g) (hg' : g ≤ 2*L)
    (he : w = g*s*(1-s^2)/2) (he' : |g-L/2-w/2| ≤ 11*L^2*t^2) :
    |g-L/2-L*t/8| ≤ 18*L^2*t^2 := by
  have hL' : 0 < L := by linarith
  have h₁ : |g-L/2| ≤ 23*L*t := by
    rw [abs_le] at he' ⊢
    have h₂ := mul_le_mul_of_nonneg_right ha (mul_pos hL' ht).le
    constructor <;> linarith only [he'.1,he'.2,hw,hw',h₂,mul_pos hL' ht]
  have h₂ : 0 ≤ t-s*(1-s^2) := by linarith [pow_pos hs 3]
  have h₃ : t-s*(1-s^2) ≤ 2*L*t^2 := by
    have hsq := pow_le_pow_left₀ hs.le hs' 3
    linarith only [hgap,hsq,mul_le_mul_of_nonneg_left hw' ht.le,
      mul_le_mul_of_nonneg_right (ht'.trans hL) (sq_nonneg t)]
  have h₄ : |w/2-L*t/8| ≤ 7*L^2*t^2 := by
    have hl : 23*L*t*t ≤ 23*L^2*t^2 := by
      linarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ L*t^2 by positivity)]
    have hu := mul_le_mul hg' h₃ h₂ (by positivity)
    have hj := mul_nonneg hg.le h₂
    rw [abs_le] at h₁ ⊢
    rw [he]
    constructor <;> linarith only [hl,hu,hj,mul_le_mul_of_nonneg_right h₁.1 ht.le,
      mul_le_mul_of_nonneg_right h₁.2 ht.le,show 0 ≤ L^2*t^2 by positivity]
  rw [abs_le] at h₄ he' ⊢
  constructor <;> linarith

theorem quantitative {N : ℕ} {γ : ℝ} (hN : 64 ≤ N) (hg : γ ∈ Ioo (0:ℝ) N)
    (he : wStarN N γ = RN N γ) :
    |γ - log N/2 - log N/(8*sqrt N)| ≤ 18*log N^2/N := by
  have hn := hg.1.trans hg.2
  have hn' : 64 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn₂ : 2 ≤ N := by omega
  let s := Balance.s N γ
  let L := log N
  let t := (sqrt N)⁻¹
  let w := γ*s*(1-s^2)/2
  have he' : (N:ℝ)*s^2 = 1-w := by
    have h := (Balance.original hn₂ hg).mpr he
    unfold Balance.residual at h
    unfold w s
    linarith
  obtain ⟨hs,hsl⟩ := Balance.box hn₂ hg
  change 0 < s at hs
  change s < 1 at hsl
  have hgs : γ*s ≤ 1 := silence_bound hn₂ hg
  have hw : 0 ≤ w := by
    unfold w
    have : 0 ≤ 1-s^2 := by nlinarith
    have := hg.1
    positivity
  have hw₀ : w ≤ 1/2 := by
    unfold w
    linarith [mul_nonneg (mul_pos hg.1 hs).le (sq_nonneg s)]
  obtain ⟨hg',hl⟩ := log_silence hN hg (show 1/2 ≤ N*s^2 by linarith)
  obtain ⟨hL,hL',_⟩ := log_bounds hn'
  have hr := sqrt_pos.mpr hn
  have ht : 0 < t := inv_pos.mpr hr
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (by
    rw [le_sqrt (by norm_num) hn.le]; linarith)
  have ha : L*t ≤ 2 := by
    unfold L t
    rwa [← div_eq_mul_inv,div_le_iff₀ hr]
  have ht₂ : t^2 = 1/(N:ℝ) := by
    unfold t; rw [inv_pow,sq_sqrt hn.le,one_div]
  have ht₃ : s^2 = t^2*(1-w) := by rw [ht₂,← he']; field_simp
  have hs' : s ≤ t := by nlinarith [mul_nonneg (sq_nonneg t) hw]
  have hgap : t-s ≤ t*w := by
    have h' := mul_le_mul_of_nonneg_right hs' hs.le
    exact le_of_mul_le_mul_left (by nlinarith only [h',ht₃]) ht
  have hwt : w ≤ L*t := by
    have hu := mul_le_mul hg' hs' hs.le (by linarith)
    unfold w L
    linarith only [hu,mul_nonneg (mul_pos hg.1 hs).le (sq_nonneg s)]
  have hlog : L + 2*log s = log (1-w) := by
    rw [← he',Real.log_mul hn.ne' (pow_pos hs _).ne',Real.log_pow]
    norm_num [L]
  have herr : |γ-L/2-w/2| ≤ 11*L^2*t^2 := by
    change |log s+γ| ≤ 10*L^2/N at hl
    rw [show 10*L^2/N = 10*L^2*t^2 by rw [ht₂]; ring] at hl
    have hb := log_error hw hw₀
    have hc : w^2 ≤ L^2*t^2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hw hwt _
    rw [abs_le] at hb hl ⊢
    constructor <;> linarith
  have h := perturb hL hs ht ht' hs' ha hw hwt hgap hg.1 hg' rfl herr
  rw [ht₂] at h
  unfold t at h
  convert h using 1 <;> ring_nf

theorem expansion (g : ℕ → ℝ)
    (hg : ∀ N : ℕ, 2 ≤ N → g N ∈ Ioo (0:ℝ) N ∧ wStarN N (g N) = RN N (g N)) :
    (fun N : ℕ => g N - log N/2 - log N/(8*sqrt N)) =O[atTop]
      (fun N : ℕ => log N^2/N) := by
  apply isBigO_iff.mpr
  refine ⟨18,?_⟩
  filter_upwards [eventually_ge_atTop 64] with N hN
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (by positivity : (0:ℝ) ≤ log N^2/N),← mul_div_assoc]
  exact quantitative hN (hg N (by omega)).1 (hg N (by omega)).2


theorem remainder (g : ℕ → ℝ)
    (hg : ∀ N : ℕ, 2 ≤ N → g N ∈ Ioo (0:ℝ) N ∧ wStarN N (g N) = RN N (g N)) :
    Tendsto (fun N : ℕ => g N - log N/2) atTop (𝓝 0) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ : Tendsto (fun N : ℕ => log N^2/N) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hn
  have h₁ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_sqrt_atTop.comp hn)
  have ht := ((expansion g hg).trans_tendsto h₂).add (h₁.div_const 4)
  rw [zero_div,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards with N
  change g N-log N/2-log N/(8*sqrt N) + log (sqrt N)/sqrt N/4 = _
  rw [log_sqrt (Nat.cast_nonneg _)]
  ring

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Critical
