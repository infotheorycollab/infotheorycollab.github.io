module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.ErrorBudget

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete

open Finset Real Filter Topology
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open scoped Classical

variable {M n k : ℕ} {P : Fin M → ℝ}

theorem large_log : ∀ᶠ n : ℕ in atTop, 1 ≤ log n :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop _)

theorem log_suppression {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-c) * log (n+1) ≤ 2 := by
  have ht := (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 2]
    with n h hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : log n / (n:ℝ)^c < 1 := h
  have he : log ((n:ℝ)+1) ≤ 2*log n := by
    have ht := log_le_log (by positivity) (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
    rw [log_pow, Nat.cast_ofNat] at ht
    exact ht
  rw [rpow_neg (by positivity), ← div_eq_inv_mul]
  rw [div_lt_iff₀ (by positivity)] at hh
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem payload {H α W : ℝ} (hH : 0 < H) (ha : 0 ≤ α)
    (M : ℕ) (d : ℕ → ℝ) (hd : ∀ᶠ n : ℕ in atTop, d n ≤ W*√(n*log n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
      k + slack M α * logb 2 n ≤ n*H-d n ∧ |n*H-k-d n| ≤ K*log n := by
  let B := slack M α / log 2
  have hB : 0 ≤ B := by unfold B slack; positivity
  refine ⟨B+1,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (ht.sqrt.const_mul W).add (ht.const_mul B)
  filter_upwards [hd, large_log, eventually_gt_atTop 0,
      hu.eventually (gt_mem_nhds (by simpa using hH : W*√0+B*0 < H))] with n h hlog hn he
  have hn' : (0:ℝ) < n := by positivity
  change W*√(log n/n) + B*(log n/n) < H at he
  have hs : √(n*log n) = √(log n/n)*n := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    have : 0 ≤ log n := by linarith
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    field_simp
  rw [hs] at h
  have hx := mul_lt_mul_of_pos_right he hn'
  rw [add_mul,mul_assoc B,div_mul_cancel₀ _ hn'.ne'] at hx
  have hp : 0 ≤ n*H-d n-B*log n := by linarith
  let v := n*H-d n-B*log n
  have hi : (⌊v⌋₊:ℝ) ≤ v := Nat.floor_le hp
  have hj := Nat.lt_floor_add_one v
  unfold v at hi hj
  refine ⟨⌊v⌋₊, ?_, ?_⟩
  · rw [show slack M α * logb 2 n = B*log n by unfold B logb; ring]
    linarith
  · rw [abs_le]
    constructor <;> linarith [mul_nonneg hB (show 0 ≤ log n by linarith)]

theorem vanishing_charge {c B C : ℝ} (hc : 0 < c) (hb : 0 < B) (hu : 0 < C) (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n → ∀ w : ℝ, 0 ≤ w →
      w ≤ (n:ℝ)^(-c) →
      charge M m (1-B*(n:ℝ)^(-c)) (C*w) 2 ≤ K*(n:ℝ)^(-c) := by
  let L := C+2*B
  have hl : 0 < L := by unfold L; positivity
  refine ⟨(L+(B+C)^2*(L+2*M))/log 2, by positivity, ?_⟩
  have ht := (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [log_suppression hc, eventually_ge_atTop 1,
    (ht.const_mul B).eventually (gt_mem_nhds (by norm_num : B*0 < 1/2))]
    with n hlog hn h
  let r := (n:ℝ)^(-c)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  intro m hm w hw hs
  have hlog' : r * log (m+1) ≤ 2 := by
    apply le_trans _ hlog
    apply mul_le_mul_of_nonneg_left _ hr
    exact log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hh := log_recip (mul_nonneg hb.le hr) (show B*r < 1/2 from h).le
  have hz : C*w-log (1-B*r) ≤ L*r := by
    unfold L
    linarith [mul_le_mul_of_nonneg_left hs hu.le]
  have hp : 0 ≤ 1-(1-B*r)+C*w := by
    linarith [mul_nonneg hb.le hr,show 0 ≤ C*w by positivity]
  have hf := pow_le_pow_left₀ hp (show 1-(1-B*r)+C*w ≤ (B+C)*r by
    linarith [mul_le_mul_of_nonneg_left hs hu.le]) 2
  have hl' := log_nonneg (show 1 ≤ (m:ℝ)+1 by simp)
  unfold charge
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num)).le
  rw [add_mul L]
  refine add_le_add hz ?_
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hz _)
    (sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right hf (by positivity))
  have h' : r * (L*r + M*log (m+1)) ≤ L+2*M := by
    have h₁ := mul_le_of_le_one_right hr hr'
    linarith [mul_le_mul_of_nonneg_left (h₁.trans hr') hl.le,
      mul_le_mul_of_nonneg_left (show r*log (m+1) ≤ 2 from hlog') (Nat.cast_nonneg M)]
  convert mul_le_mul_of_nonneg_left h' (show 0 ≤ (B+C)^2*r by positivity) using 1 <;> ring

/-- Statistical part of Theorem 8(b), vanishing tolerance. The error and
message length hold simultaneously with two candidate batches. -/
theorem vanishing_rate (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    (hv : 0 < dispersion P) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (R : (Fin n → Fin M) → ℝ),
      BitLaw R k ∧ (∀ x, 0 ≤ R x) ∧ ∑ x, R x = 1 ∧
      kl R (joint P n) ≤ K*(n:ℝ)^(-c) ∧
      |n*entropy P-k-√(2*c*dispersion P*n*log n)| ≤ K*log n := by
  obtain ⟨C,hC,hspec⟩ := spectral hp hs (show 0 < c+1 by positivity)
  obtain ⟨B,hB,htail⟩ := Frontier.lower_tail hp hs hv hc
  let b := B+2*M+1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨K,hK,hkl⟩ := vanishing_charge hc hb hC M
  obtain ⟨J,hJ,hk⟩ := payload (entropy_pos hp hs hv) (by positivity : 0 ≤ c+1)
    (W := √(2*c*dispersion P)) M (fun n => √(2*c*dispersion P*n*log n))
    (Eventually.of_forall fun n => by rw [mul_assoc _ (n:ℝ),sqrt_mul (by positivity)])
  have ht := (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨max K J,lt_of_lt_of_le hK (le_max_left _ _),?_⟩
  filter_upwards [hkl,hk,hspec,htail,eventually_ge_atTop 1,
    (ht.const_mul b).eventually (gt_mem_nhds (by norm_num : b*0 < 1))] with n hl h₁ h₂ h₃ hn ha
  obtain ⟨k,hk₁,hk₂⟩ := h₁
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : (n:ℝ)^(-(c+1)) ≤ (n:ℝ)^(-c) :=
    rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have h := h₂ _ (1-b*(n:ℝ)^(-c)) k 2 hk₁ (sub_pos.mpr ha) (by
    unfold b lowProb
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℝ)*M+1 by positivity)])
  obtain ⟨R,hd,hp',hs',hkl',_⟩ := h
  exact ⟨k,R,hd,hp',hs',(hkl'.trans (hl n le_rfl _ (by positivity) hr)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hk₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (log_nonneg hn₁))⟩

theorem batches {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hn : 1 ≤ n) :
    (1-p/2)^⌈2*log n/(-log (1-p/2))⌉₊ ≤ (n:ℝ)^(-(2:ℝ)) := by
  have h : 0 < 1-p/2 := by linarith
  have hl := log_neg h (show 1-p/2 < 1 by linarith)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_rpow hn']
  have hc := Nat.le_ceil (2*log n / (-log (1-p/2)))
  rw [div_le_iff₀ (by linarith)] at hc
  linarith

set_option maxHeartbeats 800000 in
theorem fixed_charge {p C : ℝ} (hp : 0 < p) (hp' : p < 1) (hC : 0 < C) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, p+1/√n ≤ A → A ≤ 1 →
      let t := ⌈2*log n/(-log (1-p/2))⌉₊
      let u := C*(n:ℝ)^(-(2:ℝ))
      charge M n A u t ≤ -logb 2 p ∧ 1-A+u+(1-A+u)^t ≤ 1-p := by
  let D := C+2-log p+M
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp ht).const_mul C
  filter_upwards [hu.eventually (gt_mem_nhds (by linarith : C*0 < p/2)),
    (tendsto_sqrt_atTop.comp ht).eventually (eventually_ge_atTop D),eventually_ge_atTop 1]
      with n h₀ h₁ hn
  intro A hA hA' t u
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have h₀' : u < p/2 := h₀
  have hu' : 0 ≤ u := by unfold u; positivity
  have hpA : p ≤ A := by linarith [show 0 ≤ 1/√(n:ℝ) by positivity]
  have hA₀ := hp.trans_le hpA
  have hf : (1-A+u)^t ≤ (n:ℝ)^(-(2:ℝ)) :=
    (pow_le_pow_left₀ (by linarith) (by linarith : 1-A+u ≤ 1-p/2) t).trans (batches hp hp' hn)
  have hlog := log_neg hp hp'
  have hlog₁ := log_le_log hp hpA
  have hlog₂ := log_nonpos hA₀.le hA'
  have hj := log_nonneg (show (1:ℝ) ≤ n+1 by simp)
  have hj' := log_le_sub_one_of_pos (show (0:ℝ) < n+1 by positivity)
  have hD : D ≤ √n := h₁
  have hs : D*(n:ℝ)*(n:ℝ)^(-(2:ℝ)) ≤ 1/√n := by
    rw [rpow_neg hn₀.le,rpow_two,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ √n*n*√n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD hn₀.le) (sqrt_nonneg _)
      _ = _ := by rw [mul_comm (√n),mul_assoc,mul_self_sqrt hn₀.le];ring
  have hx : C+1+(u-log A+M*log (n+1)) ≤ D*n := by
    unfold D
    have h₃ := mul_le_mul_of_nonneg_left (show log ((n:ℝ)+1) ≤ n by linarith)
      (Nat.cast_nonneg M)
    nlinarith [mul_le_mul_of_nonneg_left hn₁ (show 0 ≤ C+2-log p by linarith)]
  have he : u+(1-A+u)^t*(1+(u-log A+M*log (n+1))) ≤ 1/√n := by
    have hp₀ : 0 ≤ 1+(u-log A+M*log (n+1)) := by
      linarith [mul_nonneg (Nat.cast_nonneg M) hj]
    have h₂ := mul_le_mul_of_nonneg_right hf hp₀
    have h₃ := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (n:ℝ)^(-(2:ℝ)))
    unfold u at *
    linarith
  have hgap : 1/√n ≤ log A-log p := by
    have h := log_le_sub_one_of_pos (div_pos hp hA₀)
    rw [log_div hp.ne' hA₀.ne'] at h
    have hg : p/A ≤ 1-1/√n := by
      rw [div_le_iff₀ hA₀]
      nlinarith [mul_le_of_le_one_right (show 0 ≤ 1/√(n:ℝ) by positivity) hA']
    linarith
  have hf₀ : 0 ≤ (1-A+u)^t := pow_nonneg (by linarith) _
  constructor
  · rw [charge,logb,← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) (log_pos (by norm_num)).le
  · have := mul_nonneg hf₀ (show 0 ≤ u-log A+M*log (n+1) by
      linarith [mul_nonneg (Nat.cast_nonneg M) hj])
    linarith

def SpectralCDF (P : Fin M → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (k : ℝ), 0 < n →
    |lowProb P n k - gaussian ((k-n*entropy P)/√(n*dispersion P))| ≤ B/√(n:ℝ)

set_option maxHeartbeats 1800000 in
theorem fixed_rate_aux (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    (hv : 0 < dispersion P) (hCDF : SpectralCDF P) (hphi : ∀ x, Phi x = gaussian x)
    (β : ℝ) (hp₀ : 0 < Phi β) (hp₁ : Phi β < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
      Achieves P n k (-logb 2 (Phi β)) (1-Phi β) ∧
      |n*entropy P-k-β*√(n*dispersion P)| ≤ K*log n := by
  obtain ⟨B,hB,h⟩ := hCDF
  obtain ⟨c,hc,hc'⟩ := gaussian_step β
  obtain ⟨C,hC,hspec⟩ := spectral hp hs (show (0:ℝ)<2 by norm_num)
  let u := (2*M+B+2)/c
  have hu : 0 < u := by unfold u;positivity
  let d (n : ℕ) := β*√(n*dispersion P)+u*√(dispersion P)
  have hD : ∀ᶠ n : ℕ in atTop,
      d n ≤ (|β|+u)*√(dispersion P)*√(n*log n) := by
    filter_upwards [large_log, eventually_ge_atTop 1] with n hl hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hh := le_mul_of_one_le_right (Nat.cast_nonneg n) hl
    have h₁ := sqrt_le_sqrt hh
    have h₂ := one_le_sqrt.mpr (hn'.trans hh)
    unfold d
    rw [sqrt_mul (by positivity)]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self β) h₁ (sqrt_nonneg _) (abs_nonneg _))
      (sqrt_nonneg (dispersion P)),
      le_mul_of_one_le_right (show 0 ≤ u*√(dispersion P) by positivity) h₂]
  obtain ⟨K,hK,hk⟩ := payload (entropy_pos hp hs hv) (by norm_num : (0:ℝ) ≤ 2) M d hD
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨K+u*√(dispersion P),by positivity,?_⟩
  filter_upwards [hk, hspec, fixed_charge hp₀ hp₁ hC M,large_log,
    ht.eventually (eventually_ge_atTop u),eventually_ge_atTop 1] with n hk' hw hz hl h₀ hn
  obtain ⟨k,hk₁,hk₂⟩ := hk'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hns : 0 < √(n:ℝ) := by positivity
  let T := n*entropy P-d n
  have hs' := hc' (β+u/√n) (by linarith [div_pos hu hns])
  rw [add_sub_cancel_left,min_eq_left ((div_le_one hns).mpr h₀),
    ←mul_div_assoc,show c*u=2*M+B+2 by unfold u;field_simp] at hs'
  have hh := (abs_le.mp (h n T hn)).2
  have hq : (T-n*entropy P)/√(n*dispersion P) = -(β+u/√n) := by
    unfold T d
    rw [div_eq_iff (by positivity),sqrt_mul (by positivity)]
    field_simp
    ring
  rw [hq,reflection,hphi] at hh
  rw [← hphi,add_div,add_div] at hs'
  have he : (n:ℝ)^(-(2:ℝ)) ≤ 1/√n := by
    rw [rpow_neg (by positivity),rpow_two,← one_div]
    exact one_div_le_one_div_of_le hns
      ((sqrt_le_self_iff.mpr (Or.inr hn')).trans (by nlinarith))
  let A := Phi β+1/√n
  have hA : A + lowProb P n T + (2*M+1)*(n:ℝ)^(-(2:ℝ)) ≤ 1 := by
    unfold A
    have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)*M+1 by positivity)
    rw [←mul_div_assoc, mul_one, add_div] at hx
    linarith! only [hs',hh,hx, show 2/√(n:ℝ) = 1/√n + 1/√n by ring]
  have ha : A ≤ 1 := by
    have ht : 0 ≤ lowProb P n T := sum_nonneg fun x _ => (joint_pos hp _ x).le
    linarith [show 0 ≤ (2*M+1)*(n:ℝ)^(-(2:ℝ)) by positivity]
  obtain ⟨hkl,htv⟩ := hz A le_rfl ha
  refine ⟨k,(hw T A k _ hk₁ (by unfold A;positivity) hA).mono hkl htv,?_⟩
  unfold d at hk₂
  rw [abs_le] at hk₂ ⊢
  constructor <;> linarith [le_mul_of_one_le_right
    (show 0 ≤ u*√(dispersion P) by positivity) hl, show 0 ≤ u*√(dispersion P) by positivity]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete
