module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.BitLaw

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Assembly
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Frontier

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete

open Finset Real Finite.HSPM FP FP.Shell Filter Topology
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open scoped Classical

variable {M n k : ℕ}

theorem log_recip {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    -log (1-x) ≤ 2*x := by
  have hn : 0 < 1-x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hn)
  rw [log_inv] at h
  apply h.trans
  rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hn]
  nlinarith

theorem normalizer_loss {x u : ℝ} (hx : 1 ≤ x) (hu : log x ≤ u) :
    1-u ≤ x⁻¹ := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < x by linarith))
  rw [log_inv] at h
  linarith

theorem retain_loss (M : ℕ) {n : ℕ} (hn : 0 < n) {α : ℝ} (ha : 0 ≤ α) :
    log (denom M n α) ≤ M * (n:ℝ)^(-α) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := one_le_rpow hn' ha
  have h₁ : 1 / (5*(n:ℝ)^α) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h₂ : -log (retained n α) ≤ (n:ℝ)^(-α) := by
    apply le_trans (neg_le_neg (log_le_log (by linarith : 0 < 1-1/(5*(n:ℝ)^α))
      (le_max_right _ _)))
    apply (log_recip (by positivity) h₁).trans
    rw [rpow_neg (by positivity),inv_eq_one_div]
    field_simp
    norm_num
  rw [denom,log_inv,log_pow,← mul_neg]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ((M-1:ℕ):ℝ))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) (by positivity))

set_option maxHeartbeats 800000 in
/-- Propagate the actual two-sided proposal ratio and integer high-rank
error. The fallback is chosen inside the admitted set; its mass is charged
using only a lower bound A on the total admitted probability. -/
theorem losses {a b A C L u p J K V : ℝ} {t : ℕ}
    (hA : 0 < A) (ha : A ≤ a) (ha' : a ≤ 1) (hb : b ≤ 1) (hL : 1 ≤ L)
    (hab : a ≤ L*b) (hC : 1 ≤ C) (hu : log C + 2*log L ≤ u)
    (hJ : 1 ≤ J) (hp : A ≤ J*p)
    (hk : K ≤ logb 2 (C*L^2/a) + (1-b)^t*logb 2 (C/p))
    (hv : V ≤ 1-(1-(1-b)^t)/(C*L^2/a)) :
    K ≤ (u-log A + (1-A+u)^t*(u-log A + log J))/log 2 ∧
    V ≤ 1-A+u+(1-A+u)^t := by
  have hL₀ : 0 < L := by linarith
  have hC₀ : 0 < C := by linarith
  have ha₀ := hA.trans_le ha
  have hJ₀ : 0 < J := by linarith
  have hp₀ : 0 < p := pos_of_mul_pos_right (hA.trans_le hp) hJ₀.le
  have hl := log_nonneg hL
  have hc := log_nonneg hC
  have hu₀ : 0 ≤ u := by linarith
  have hA' := ha.trans ha'
  have hlog := log_nonpos hA.le hA'
  have hu' : log (C*L^2) ≤ u := by
    rw [log_mul hC₀.ne' (by positivity),log_pow]
    norm_num
    exact hu
  have h₁ : A-u ≤ b := by
    calc
      A-u ≤ A*(1-u) := by nlinarith
      _ ≤ A*L⁻¹ := mul_le_mul_of_nonneg_left (normalizer_loss hL (by linarith)) hA.le
      _ ≤ b := by rw [← div_eq_mul_inv, div_le_iff₀ hL₀,mul_comm]; exact ha.trans hab
  have hf : (1-b)^t ≤ (1-A+u)^t := pow_le_pow_left₀ (by linarith) (by linarith) t
  have hf₀ : 0 ≤ (1-b)^t := pow_nonneg (by linarith) _
  constructor
  · apply hk.trans
    rw [logb,logb,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (log_pos (by norm_num)).le
    rw [log_div (by positivity) ha₀.ne', log_div hC₀.ne' hp₀.ne']
    have h₂ := log_le_log hA hp
    rw [log_mul hJ₀.ne' hp₀.ne'] at h₂
    have h₃ := log_nonneg hJ
    exact add_le_add (sub_le_sub hu' (log_le_log hA ha))
      ((mul_le_mul_of_nonneg_left (by linarith : log C-log p ≤ u-log A+log J) hf₀).trans
        (mul_le_mul_of_nonneg_right hf (by linarith)))
  · have he : 1 ≤ C*L^2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
    have hl' := normalizer_loss he hu'
    have h₄ : A-u ≤ a/(C*L^2) := by
      rw [div_eq_mul_inv]
      exact (show A-u ≤ a*(1-u) by nlinarith).trans
        (mul_le_mul_of_nonneg_left hl' ha₀.le)
    have h₅ : a/(C*L^2) ≤ 1 := (div_le_one (by positivity)).mpr (ha'.trans he)
    apply hv.trans
    rw [div_div_eq_mul_div, mul_div_assoc]
    nlinarith [mul_le_of_le_one_right hf₀ h₅]

def Achieves (P : Fin M → ℝ) (n k : ℕ) (K V : ℝ) : Prop :=
  ∃ R : (Fin n → Fin M) → ℝ, BitLaw R k ∧ (∀ x, 0 ≤ R x) ∧ ∑ x, R x = 1 ∧
    kl R (joint P n) ≤ K ∧ tv R (joint P n) ≤ V

theorem Achieves.mono {P : Fin M → ℝ} {K V K' V' : ℝ} (h : Achieves P n k K V)
    (hk : K ≤ K') (hv : V ≤ V') : Achieves P n k K' V' := by
  obtain ⟨R,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨R,h₁,h₂,h₃,h₄.trans hk,h₅.trans hv⟩

theorem heavy_type (p : Hist M n → ℝ) {G : Finset (Hist M n)} {A : ℝ}
    (hA : 0 < A) (ha : A ≤ ∑ i ∈ G, p i) :
    ∃ i ∈ G, A ≤ ((n:ℝ)+1)^M * p i := by
  have hG : G.Nonempty := by
    by_contra! h
    simp [h] at ha
    linarith
  obtain ⟨i,hi,hm⟩ := G.exists_max_image p hG
  have h : A ≤ G.card * p i := by
    refine ha.trans ((sum_le_sum (fun j hj => hm j hj)).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have hp := pos_of_mul_pos_right (hA.trans_le h) (Nat.cast_nonneg _)
  refine ⟨i,hi,h.trans (mul_le_mul_of_nonneg_right ?_ hp.le)⟩
  have hc := card_le_univ G
  simp [Hist] at hc
  exact_mod_cast hc

def charge (M n : ℕ) (A u : ℝ) (t : ℕ) :=
  (u-log A+(1-A+u)^t*(u-log A+M*log (n+1)))/log 2

set_option maxHeartbeats 1400000 in
theorem deliver {P Q : Fin M → ℝ} (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    (hq : ∀ a, 0 ≤ Q a) (hqs : ∑ a, Q a = 1) (hbin : ∀ a,BinaryMass (Q a))
    {L : ℝ} (hL : 1 ≤ L) (h₁ : ∀ a, Q a ≤ L*P a) (h₂ : ∀ a, P a ≤ L*Q a)
    {α : ℝ} {G : Finset (Hist M n)} {b e : Hist M n → ℕ}
    (hr : ∀ j ∈ G, Row α j (b j) (e j)) (hk : ∀ j ∈ G, k ≤ e j)
    {A u : ℝ} (hA : 0 < A) (ha : A ≤ ∑ i ∈ G, bucket typeOf (joint P n) i)
    (d t : ℕ)
    (hu : log (denom M n α * (1+(2:ℝ)^budget M n α/2^d)) + 2*log (L^n) ≤ u) :
    Achieves P n k (charge M n A u t) (1-A+u+(1-A+u)^t) := by
  obtain ⟨i,hi,hm⟩ := heavy_type _ hA ha
  obtain ⟨s,hsp⟩ := packs hr hi (hk i hi) d
  rw [filter_true_of_mem hk] at hsp
  have h := output hp hs hq hqs hL h₁ h₂ hi s (denom_ge M n α)
      (fun j hj => (hsp j hj).1) (fun j hj => (hsp j hj).2.1)
      (by positivity) (fun j hj => (hsp j hj).2.2) t
  obtain ⟨hd,hp',hs',hkl,htv⟩ := h
  have hab : (∑ i ∈ G, bucket typeOf (joint P n) i) ≤
      L^n * ∑ i ∈ G, bucket typeOf (joint Q n) i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => ratio_bucket typeOf
      (joint_compare hL (fun a => (hp a).le) h₂) i
  have hC : 1 ≤ denom M n α * (1+(2:ℝ)^budget M n α/2^d) :=
    one_le_mul_of_one_le_of_one_le (denom_ge M n α) (le_add_of_nonneg_right (by positivity))
  have hJ : 1 ≤ ((n:ℝ)+1)^M :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hx := losses hA ha
    (bucket_le typeOf (fun x => (joint_pos hp _ x).le) (joint_sum hs _) G)
    (bucket_le typeOf (fun _ => prod_nonneg fun _ _ => hq _) (joint_sum hqs _) G)
    (one_le_pow₀ hL) hab hC hu hJ hm hkl htv
  rw [log_pow] at hx
  exact ⟨_,⟨hd,BinaryMass.emitted G typeOf Q hbin s i t⟩,hp',hs',hx⟩

theorem fits {p α : ℝ} (hp : 0 < p)
    (hn : 0 < n) (ha : 0 ≤ α)
    (bQ : ℕ) (hb : (n:ℝ)^(α+1) ≤ (2:ℝ)^bQ) :
    log (denom M n α * (1+(2:ℝ)^budget M n α/2^(budget M n α+bQ))) +
    2*log (exp (2*M*(2:ℝ)^(-(bQ:ℤ))/p)^n) ≤
      (M+1+4*M/p)*(n:ℝ)^(-α) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 0 < denom M n α := lt_of_lt_of_le zero_lt_one (denom_ge _ _ _)
  rw [log_mul h₁.ne' (by positivity),log_pow,log_exp,zpow_neg,zpow_natCast,pow_add,
    div_mul_eq_div_div,div_self (by positivity)]
  have hc : (n:ℝ) * ((2:ℝ)^bQ)⁻¹ ≤ (n:ℝ)^(-α) := by
    rw [rpow_add_one (by positivity)] at hb
    rw [rpow_neg (by positivity),← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact hb
  have hd : 1/(2:ℝ)^bQ ≤ (n:ℝ)^(-α) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hn' (by positivity)).trans hc
  have he := log_le_sub_one_of_pos (by positivity : 0 < 1+1/(2:ℝ)^bQ)
  have hf := retain_loss M hn ha
  have hg := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 4*M/p by positivity)
  rw [show 2*((n:ℝ)*(2*M*((2:ℝ)^bQ)⁻¹/p)) = 4*M/p*((n:ℝ)*((2:ℝ)^bQ)⁻¹) by ring]
  linarith

def slack (M : ℕ) (α : ℝ) := (α+10)*M+2*α+2

set_option maxHeartbeats 800000 in
theorem overhead {α T : ℝ} (ha : 0 ≤ α) (hn : 4 ≤ n)
    (hk : k + slack M α * logb 2 n ≤ T) :
    ((n:ℝ)+1)^M * (denom M n α * 2^budget M n α * 2^(k+Parameters.bits n (α+1))) *
      (2:ℝ)^(-T) ≤ (n:ℝ)^(-α) := by
  let B := Parameters.bits n (α+1)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hn₁ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (1:ℝ) ≤ n := by linarith
  have hl : 1 ≤ logb 2 n := by
    rw [logb, le_div_iff₀ h₂, one_mul]
    exact log_le_log (by norm_num) (by linarith)
  have hw : (B:ℝ) ≤ (α+2)*logb 2 n := by
    have hh : (B:ℝ) < (α+1)*logb 2 n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith))
    linarith
  have hb : (budget M n α : ℝ) ≤ (α+6)*logb 2 n*M := by
    rw [budget,width,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    apply mul_le_mul (show (B:ℝ)+4 ≤ (α+6)*logb 2 n by linarith)
      (by exact_mod_cast Nat.sub_le M 1) (by positivity) (by positivity)
  have hd : 0 < denom M n α := lt_of_lt_of_le zero_lt_one (denom_ge _ _ _)
  have hu : logb 2 (denom M n α) ≤ 2 * M * logb 2 n := by
    have hh := (retain_loss M (by omega : 0 < n) ha).trans
      (mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr ha))
        (Nat.cast_nonneg _))
    rw [logb,div_le_iff₀ h₂]
    apply hh.trans
    rw [mul_one, mul_assoc, mul_comm (2:ℝ) _, mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    nlinarith [log_two_gt_d9]
  have ht : logb 2 ((n:ℝ)+1) ≤ 2*logb 2 n := by
    have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
      (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
    rw [logb_pow, Nat.cast_ofNat] at h
    exact h
  apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_pow, logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one, mul_one,
      logb_rpow (by norm_num) (by norm_num), logb_rpow_eq_mul_logb_of_pos (by positivity),
      Nat.cast_add]
  unfold slack at hk
  unfold B at hw
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)]

def window (P : Fin M → ℝ) (n : ℕ) (D : ℝ) : Finset (Hist M n) :=
  univ.filter fun j => Valid j ∧ ∀ a, |(weights j a:ℝ)-n*P a| ≤ 4*√(n*D)

theorem window_spec {P : Fin M → ℝ} {D : ℝ}
    (h : ∀ a, 4*√(n*D) < n*P a) (x : Fin n → Fin M)
    (hx : ∀ a, |(counts x a:ℝ)-n*P a| ≤ 4*√(n*D)) :
    typeOf x ∈ window P n D := by
  refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩, hx⟩
  · have he : (univ : Finset (Fin n)).card =
        ∑ i : Fin M, (univ.filter fun u => x u = i).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    rw [card_univ,Fintype.card_fin] at he
    have eqdi (f : Fin n → Prop) (d e : DecidablePred f) :
        (@Finset.filter _ f d univ) = (@Finset.filter _ f e univ) := by
      rw [Subsingleton.elim d e]
    refine Eq.trans ?_ he.symm
    exact sum_congr rfl fun i _ => congrArg Finset.card (eqdi (fun u => x u = i)
      (fun _ => Classical.propDecidable _) _)
  · intro i
    exact Nat.cast_pos (α := ℝ) |>.mp
      (show 0 < (counts x i : ℝ) by linarith [(abs_le.mp (hx i)).1, h i])

def lowProb (P : Fin M → ℝ) (n : ℕ) (T : ℝ) :=
  ∑ x ∈ univ.filter (fun x => total (info P) n x < T), joint P n x

set_option maxHeartbeats 1800000 in
/-- Uniform spectral achievability with positive compositions, a logarithmic
mantissa per binary layer, a logarithmic number of random high bits, and a
guard of ceil((α+1) log₂ n) extra exponent bits. -/
theorem spectral_uniform {P : Fin M → ℝ} (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ (n : ℕ) (α : ℝ), 0 < α →
      4*α*(log n/n) < p^2 → α*(log n/n) < 1 → 2*M/p ≤ (n:ℝ) → 4 ≤ n →
      ∀ (T A : ℝ) (k t : ℕ),
      k + slack M α * logb 2 n ≤ T → 0 < A →
      A + lowProb P n T + (2*M+1)*(n:ℝ)^(-α) ≤ 1 →
      Achieves P n k (charge M n A (C*(n:ℝ)^(-α)) t)
        (1-A+C*(n:ℝ)^(-α)+(1-A+C*(n:ℝ)^(-α))^t) := by
  have hM : 0 < M := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hs
  obtain ⟨i,_,hmin⟩ := (univ : Finset (Fin M)).exists_min_image P
    ⟨⟨0,hM⟩,mem_univ _⟩
  have hfloor : ∀ a, P i ≤ P a := fun a => hmin a (mem_univ _)
  have hp₀ := hp i
  refine ⟨M+1+4*M/P i, P i,by positivity,hp₀,?_⟩
  intro n α ha h₀ h₁ h₂ hn T A k t hk hA htail
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hl := log_nonneg hn₁
  let D := α*log n/4
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : 4*D ≤ n := by
    change α * (log n/n) < 1 at h₁
    rw [← mul_div_assoc, div_lt_iff₀ hn'] at h₁
    unfold D
    linarith
  have hsmall (a) : 4*√(n*D) < n*P a := by
    change 4*α*(log n/n) < P i ^2 at h₀
    rw [← mul_div_assoc, div_lt_iff₀ hn'] at h₀
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hfloor a) hn'.le)
    have hh : (4*√(n*D))^2 < (n*P i)^2 := by
      rw [mul_pow,sq_sqrt (by positivity)]
      unfold D
      linarith [mul_lt_mul_of_pos_left h₀ hn']
    nlinarith [mul_pos hn' hp₀]
  let B := Parameters.bits n (α+1)
  have hb : (n:ℝ)^(α+1) ≤ (2:ℝ)^B := Parameters.bits_le _ hn
  have hb' : (M:ℝ)*(2:ℝ)^(-(B:ℤ)) ≤ P i / 2 := by
    have h₃ : (n:ℝ) ≤ (2:ℝ)^B :=
      (show (n:ℝ) ≤ (n:ℝ)^(α+1) by
        rw [rpow_add_one hn'.ne']
        exact le_mul_of_one_le_left hn'.le (one_le_rpow hn₁ ha.le)).trans hb
    change 2*M/P i ≤ (n:ℝ) at h₂
    rw [div_le_iff₀ hp₀] at h₂
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₃ hp₀.le]
  obtain ⟨q,hqs,hqp,_,hL,hq₁,hq₂,_⟩ := dyadic_proposal_exists hM hp hs hp₀ hfloor B hb'
  let W := window P n D
  obtain ⟨b,e,hr⟩ := bank hn hM ha.le
    (show ∀ j ∈ W, Valid j from fun _ h => (mem_filter.mp h).2.1)
  let G := W.filter fun j => k+B ≤ e j
  have hG : A ≤ ∑ j ∈ G, bucket typeOf (joint P n) j := by
    have hg := gate hp hs hD (by omega) hD' W b e (window_spec hsmall)
      (denom_ge M n α) (fun j hj => (hr j hj).2.1) (fun j hj => (hr j hj).2.2.1) (k+B) T
    have he : exp (-4*D) = (n:ℝ)^(-α) := by
      rw [rpow_def_of_pos hn']
      unfold D
      congr 1
      ring
    rw [Fintype.card_fin,he] at hg
    have ho := overhead ha.le hn hk
    unfold G B
    unfold B at hg
    unfold lowProb at htail
    linarith
  have hbin (a) : BinaryMass ((q a : ℝ)*(2:ℝ)^(-(B:ℤ))) := by
    refine ⟨B,(q a:ℤ),?_⟩
    rw [zpow_neg,zpow_natCast,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one,Int.cast_natCast]
  apply deliver hp hs (fun a => (hqp a).le) hqs hbin hL hq₁ hq₂
    (b := b) (e := e) (fun j hj => hr j (mem_filter.mp hj).1) _ hA hG
    (budget M n α + B) t (fits hp₀ (by omega) ha.le B hb)
  intro j hj
  exact (Nat.le_add_right k B).trans (mem_filter.mp hj).2

theorem spectral {P : Fin M → ℝ} (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1)
    {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (T A : ℝ) (k t : ℕ),
      k + slack M α * logb 2 n ≤ T → 0 < A →
      A + lowProb P n T + (2*M+1)*(n:ℝ)^(-α) ≤ 1 →
      Achieves P n k (charge M n A (C*(n:ℝ)^(-α)) t)
        (1-A+C*(n:ℝ)^(-α)+(1-A+C*(n:ℝ)^(-α))^t) := by
  obtain ⟨C,p,hC,hp₀,h⟩ := spectral_uniform hp hs
  refine ⟨C,hC,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have hr := (ht.const_mul (4*α)).eventually
    (gt_mem_nhds (by rw [mul_zero]; positivity : 4*α*0 < p ^ 2))
  have hd := (ht.const_mul α).eventually (gt_mem_nhds (by norm_num : α*0 < 1))
  filter_upwards [hr,hd,hnat.eventually (eventually_ge_atTop (2*M/p)),
    eventually_ge_atTop 4] with n h₀ h₁ h₂ hn
  exact h n α ha h₀ h₁ h₂ hn

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete
