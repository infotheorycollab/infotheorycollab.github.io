module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Masks
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Mix

/-! Attainment for fixed, growing and binned alphabets. -/
@[expose] public section
noncomputable section

/-! ## Quantitative -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real
variable {q Q p t B K m n u v r H N : ℕ} {a s d D z y x : ℝ}

theorem approx_scale (hB : 0 < B) (hs : 0 < s) (hz : 1000 ≤ z)
    (ha : 0 < a) (ha' : a ≤ 1/10) (hz' : 1000 ≤ a^2*z)
    (hn : n*(B:ℝ) ≤ a*s) (hn' : (a*s-n*B)*z^2 ≤ s)
    (hn'' : a*s ≤ 2*(n:ℝ)*B)
    (hu : D*u*B ≤ 2*s^2) (hu' : (2*s^2-D*u*B)*z^2 ≤ 14*s^2) :
    |scale D s u n-4/a| ≤ 1/z := by
  have hnp : (0:ℝ) < n := by
    by_contra! he
    linarith [mul_pos ha hs,mul_nonpos_of_nonpos_of_nonneg he (Nat.cast_nonneg B)]
  have hz₀ : 0 < z := by linarith
  have hr : 500*s^2 ≤ a*s*n*B*z := by
    linarith only [mul_le_mul_of_nonneg_right hn'' (show 0 ≤ a*s*z by positivity),
      mul_le_mul_of_nonneg_right hz' (sq_nonneg s)]
  rw [scale,abs_le]
  constructor <;> field_simp <;>
    apply le_of_mul_le_mul_right _ (show 0 < (B:ℝ)*z by positivity)
  · linarith only [hr,mul_le_mul_of_nonneg_right hu' ha.le,
      mul_le_mul_of_nonneg_right hn (show 0 ≤ s*z^2 by positivity),
      mul_le_mul_of_nonneg_right ha' (sq_nonneg s),sq_nonneg s]
  · linarith only [hr,mul_le_mul_of_nonneg_right hu (show 0 ≤ a*z^2 by positivity),
      mul_le_mul_of_nonneg_right hn' hs.le,sq_nonneg s]

theorem small_log (hy : 2 ≤ y) (hz : log y ≤ z) (hx : 0 ≤ x) (hx' : x ≤ y^7) :
    log (x+1) ≤ 8*z := by
  have h₁ : 1 ≤ y^7 := one_le_pow₀ (by linarith)
  have h₂ : x+1 ≤ y^8 := by
    rw [pow_succ]
    nlinarith
  have hh := log_le_log (by positivity) h₂
  rw [log_pow] at hh
  norm_num at hh
  linarith

theorem conc (hs : 0 < s) (hz : 1000 ≤ z) (hz' : 1000 ≤ a^2*z)
    (hy : 2 ≤ y) (hzl : log y ≤ z) (hr : r*D^2*z^2 ≤ 14*s^2)
    (hp : (H:ℝ) ≤ y^3) : Concentrates H r D (a*s) := by
  have h₁ : (H:ℝ)^2 ≤ y^7 := calc
    _ ≤ (y^3)^2 := by gcongr
    _ = y^6 := by ring
    _ ≤ y^7 := by gcongr <;> linarith
  have h₂ := small_log hy hzl (sq_nonneg (H:ℝ)) h₁
  unfold Concentrates
  apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ r*D^2*z^2 by positivity)
  linarith only [h₃,mul_le_mul_of_nonneg_right hr (show 0 ≤ z by linarith),
    mul_le_mul_of_nonneg_right hz' (show 0 ≤ z*s^2 by positivity),
    show 0 ≤ z*s^2 by positivity]
set_option maxHeartbeats 640000 in
theorem quantitative (hN : 10 ≤ N) (hd : SDP N d) :
    ∃ L : ℝ, ∀ (t Q q p : ℕ) [NeZero Q] [NeZero q] (z : ℝ),
    1 ≤ t → 2 ≤ Q → 2 ≤ q → Embed q Q → p.Prime → p ≡ 1 [MOD q] →
    L ≤ z → log (2*t:ℝ) ≤ z → (2*delta Q)^5*q^6*p^2*z^10 ≤ sqrt t →
    d-17*(1/N:ℝ) ≤ normSaving .wt Q 1 t := by
  obtain ⟨L,hl⟩ := uniform_design hN hd
  let a := 1/(N:ℝ)
  let m := N^2
  have hNr : (10:ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := by unfold a;positivity
  have ha' : a ≤ 1/10 := by unfold a;gcongr
  have hm : 0 < m := by unfold m;positivity
  have hw : (m:ℝ)*a^2=1 := by unfold m a;push_cast;field_simp
  refine ⟨max L (1000*(m:ℝ)),?_⟩
  intro t Q q p _ _ z ht hQ hq hE hp hpq hL hzl hs₀
  let D := delta Q
  let W := 2*D
  let s := sqrt (t:ℝ)
  let y := 2*(t:ℝ)
  let H := 2*t+1
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hs : 0 < s := by unfold s;positivity
  have hs' : s^2=t := sq_sqrt (Nat.cast_nonneg _)
  have hy : 2 ≤ y := by unfold y;linarith
  have hH : (H:ℝ) ≤ y^2 := by unfold H y;push_cast;nlinarith
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hzL,hzm⟩ := max_le_iff.mp hL
  have hz : 1000 ≤ z := by linarith
  have hz₁ : 1 ≤ z := by linarith
  have hz' : 1000 ≤ a^2*z := by linarith [mul_le_mul_of_nonneg_right hzm (sq_nonneg a)]
  have hD : 0 < D := delta_pos hQ
  have hW : 1 ≤ W := by unfold W D;linarith [delta_half hQ]
  have hDW : D ≤ W := by unfold W;linarith
  obtain ⟨B,K,hB,hK,hb,hk,h₁,h₂,h₃,h₄,h₅⟩ := orders hW hq hz hp hpq hs₀
  obtain ⟨b,hbq,hn,hn',he,hn''⟩ := divisions hq hB hz ha (by linarith) hz' hw h₂
  let n := b*q
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hBs : B*z^2 ≤ s := h₂.trans' (by gcongr;exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hqr))
  have hzs : z^2 ≤ s := (le_mul_of_one_le_left (sq_nonneg z) hBr).trans hBs
  have has : 1 ≤ a*s := by nlinarith [mul_le_mul_of_nonneg_left (show z ≤ s by nlinarith) ha.le,
    mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) (show 0 ≤ z by linarith)]
  have hv : 0 < unitSize q B K := by unfold unitSize;positivity
  have hv' : unitSize q B K*W^2*z^2 ≤ 2*s^2 := by
    unfold unitSize;push_cast
    linarith only [h₄,mul_le_mul_of_nonneg_right hKr (show 0 ≤ (q:ℝ)^3*B*W^2*z^2 by positivity)]
  obtain ⟨l,r,u,v,hr,hr₁,hu,huB,hr₂,hr₃,hu',hcu,hcv⟩ :=
    lengths hD hW hDW hz ha ha' hz' hd.1.1 hd.1.2 h₁ hBs hv hv'
  have des := hl q b _ z hq hzL hbq (approx_scale hB hs hz ha ha' hz' hn hn' hn'' huB hu')
  have hKy : (K:ℝ) ≤ y := by
    have hh : (K:ℝ) ≤ K*(B:ℝ)*W^2*q^3*z^2 := by
      rw [mul_assoc, mul_assoc, mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hBr (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ hW) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hqr) (one_le_pow₀ hz₁))))
    unfold y;linarith
  have hqy : (q:ℝ) ≤ y := by
    have hh : (q:ℝ)^2 ≤ B*(q:ℝ)^2*z^2 :=
      (le_mul_of_one_le_left (sq_nonneg _) hBr).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz₁))
    unfold y;nlinarith only [hh,h₂,hs',hqr,ht',hzs,hz₁,sq_nonneg (s-1),sq_nonneg ((q:ℝ)-1)]
  have hc : 32*t*D*q^2*log (((H:ℝ)*K)^2*q+1) ≤ (K:ℝ)^2*B := by
    have hx : ((H:ℝ)*K)^2*q ≤ y^7 := calc
      _ ≤ (y^2*y)^2*y := by gcongr
      _ = y^7 := by ring
    rw [← hs']
    apply le_trans _ h₅
    exact mul_le_mul (by gcongr) (small_log hy hzl (by positivity) hx)
      (Real.log_nonneg (by linarith [show 0 ≤ ((H:ℝ)*K)^2*q by positivity])) (by positivity)
  have hper : ((B*(n*(m*H)):ℕ):ℝ) ≤ y^3 := by
    have hh : (n:ℝ)*B ≤ s := hn.trans (by nlinarith)
    have hh' : (m:ℝ) ≤ s := by nlinarith
    push_cast
    calc
      _ = (n:ℝ)*B*m*H := by ring
      _ ≤ s*s*y^2 := by gcongr
      _ ≤ y^3 := by rw [← sq,hs'];unfold y;nlinarith [show 0 ≤ (t:ℝ)^3 by positivity]
  have hf : 2*a*s*m ≤ K*B := by
    have hh : 2*(m:ℝ) ≤ z^4 := by
      have hh : z ≤ z^4 := by exact le_self_pow₀ hz₁ (by decide)
      linarith
    linarith only [h₃,mul_le_mul_of_nonneg_left hh hs.le,
      mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (show 0 ≤ s*m by positivity)]
  have hc₂ := conc hs hz hz' hy hzl hcu hper
  have hc₃ := conc hs hz hz' hy hzl hcv (hH.trans (show y^2 ≤ y^3 by gcongr <;> linarith))
  rw [hs'] at hr₁ hr₂ hr₃
  have hH' : 2*t+m ≤ H*m := by unfold H; nlinarith
  have hred := assemble hq hQ hE rfl hm hK hB (show 2*t < H by unfold H;omega)
    hH' hk hb hc hr hr₁ ha ha' hs has hw hd.1.2 des hc₂ hc₃ hn he hf hu hr₂
  unfold normSaving
  rw [Nat.cast_one,mul_one,le_div_iff₀ hs]
  change (d-17*a)*s ≤ 4*t-2*D*red .wt Q 1 t
  linarith only [hr₃,mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hred) hD.le]


end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Growing -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real Filter
open scoped Topology
variable {Q : ℕ → ℕ} [∀ t, NeZero (Q t)] {C b L ε : ℝ}

theorem absorption (hC : 0 < C) (hb : b < 1/2) :
    ∀ᶠ t : ℕ in atTop, C*(t:ℝ)^b*(2*log t)^10 ≤ sqrt t := by
  have h := (isLittleO_log_rpow_rpow_atTop (10:ℝ) (sub_pos.mpr hb)).def
    (show 0 < 1/(C*2^10) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 2] with t ht ht'
  have ht₀ : (0:ℝ) < t := by positivity
  have hl := log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))
  change ‖(log (t:ℝ))^(10:ℝ)‖ ≤ 1/(C*2^10)*‖(t:ℝ)^(1/2-b:ℝ)‖ at ht
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    show (log (t:ℝ))^(10:ℝ)=(log (t:ℝ))^10 by norm_cast,Real.rpow_sub ht₀] at ht
  rw [Real.sqrt_eq_rpow,mul_pow]
  field_simp at ht
  linarith only [ht]

theorem eventually_design (hQ : ∀ t, 2 ≤ Q t) (hC : 0 < C) (hb : b < 1/2)
    (hg : ∀ᶠ t : ℕ in atTop, ∃ q p : ℕ, 2 ≤ q ∧ Embed q (Q t) ∧
      p.Prime ∧ p ≡ 1 [MOD q] ∧ (2*delta (Q t))^5*q^6*p^2 ≤ C*(t:ℝ)^b) :
    Tendsto (fun t => normSaving .wt (Q t) 1 t) atTop (𝓝 dStar) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    have h₀ := sdp_limit.sub ((tendsto_const_nhds (x := (17:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h₀
    obtain ⟨N,hN,hxN⟩ := (eventually_ge_atTop 10 |>.and (h₀.eventually (lt_mem_nhds hx))).exists
    obtain ⟨d,hd,hxd⟩ := exists_lt_of_lt_csSup (s := {d | SDP N d})
      ⟨0,sdp_zero N⟩ (show x+17/N < D N by change x < D N-17/N at hxN;linarith)
    obtain ⟨A,hA⟩ := quantitative hN hd
    have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (A/2)
    filter_upwards [absorption hC hb,hg,hl,eventually_ge_atTop 2] with t ht he hl' ht'
    obtain ⟨q,p,hq,hE,hp,hpq,hh⟩ := he
    let : NeZero q := ⟨by omega⟩
    have ht₁ : (2:ℝ) ≤ t := by exact_mod_cast ht'
    change A/2 ≤ log t at hl'
    have hh' : log (2*t:ℝ) ≤ 2*log t := by
      rw [log_mul (by norm_num) (by positivity)]
      linarith [log_le_log (by norm_num) ht₁]
    exact lt_of_lt_of_le (show x < d-17*(1/N:ℝ) by rw [← mul_div_assoc,mul_one];linarith)
      (hA t (Q t) q p _ (by omega) (hQ t) hq hE hp hpq (by linarith) hh'
        ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ht))
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    have hw := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [converse (m := .wt) (W := fun _ => 1) (fun _ _ => le_rfl)
      (by simpa using hw) y hy] with t ht
    exact lt_of_le_of_lt (ht (Q t) (hQ t)) hy'
theorem unit_limit {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Tendsto (fun t => normSaving .wt q 1 t) atTop (𝓝 dStar) := by
  obtain ⟨p,hp,_,he⟩ := Nat.exists_prime_gt_modEq_one 0 (show q ≠ 0 by omega)
  have hd := delta_pos hq
  apply eventually_design (Q := fun _ => q) (fun _ => hq)
    (show 0 < (2*delta q)^5*q^6*p^2 by have := hp.pos;positivity) (show (0:ℝ) < 1/2 by norm_num)
  exact Eventually.of_forall fun t => ⟨q,p,hq,embed_self hq,hp,he,by simp⟩

def Growth (Q : ℕ → ℕ) (b : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, (Q t:ℝ) ≤ C*(t:ℝ)^b

def Linnik (L : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ (p:ℝ) ≤ C*q^L

theorem width {q : ℕ} (hq : 2 ≤ q) : 2*delta q ≤ q := by
  have hh : 2*(half q:ℝ) ≤ q := by exact_mod_cast (show 2*half q ≤ q by unfold half;omega)
  unfold delta
  linarith [show 0 ≤ (half q:ℝ)*((half q:ℝ)/q) by positivity]

theorem growing_even (hQ : ∀ t, 2 ≤ Q t) (he : ∀ t, 2 ∣ Q t) (hε : 0 < ε)
    (hg : Growth Q (1/10-ε)) :
    Tendsto (fun t => normSaving .wt (Q t) 1 t) atTop (𝓝 dStar) := by
  obtain ⟨C,hC,hg⟩ := hg
  apply eventually_design hQ (show 0 < C^5*2^6*3^2 by positivity)
    (show (1/10-ε)*5 < 1/2 by linarith)
  filter_upwards [hg] with t ht
  refine ⟨2,3,by decide,embed_even (hQ t) (he t),by decide,by decide,?_⟩
  have hd := delta_pos (hQ t)
  push_cast
  calc
    _ ≤ (C*(t:ℝ)^(1/10-ε))^5*2^6*3^2 := by gcongr ?_^5*_*_;exact (width (hQ t)).trans ht
    _ = _ := by rw [rpow_mul (by positivity)];norm_num;ring

theorem growing (hQ : ∀ t, 2 ≤ Q t) (hL : 1 < L) (hl : Linnik L) (hε : 0 < ε)
    (hg : Growth Q (1/(4*L+22)-ε)) :
    Tendsto (fun t => normSaving .wt (Q t) 1 t) atTop (𝓝 dStar) := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨R,hR,hp⟩ := hl
  let b := 1/(4*L+22)-ε
  let E := 11+2*L
  have hE : 0 < E := by unfold E;linarith
  have hb : b*E < 1/2 := by
    unfold b
    have hh : 1/(4*L+22)*E = 1/2 := by unfold E;field_simp;ring
    linarith [mul_pos hε hE]
  apply eventually_design hQ (show 0 < R^2*C^E by positivity) hb
  filter_upwards [hg] with t ht
  obtain ⟨p,hp',he,hr⟩ := hp _ (hQ t)
  refine ⟨Q t,p,hQ t,embed_self (hQ t),hp',he,?_⟩
  have hd := delta_pos (hQ t)
  have hq := hQ t
  calc
    _ ≤ (Q t:ℝ)^5*(Q t:ℝ)^6*(R*(Q t:ℝ)^L)^2 := by gcongr;exact width hq
    _ = R^2*(Q t:ℝ)^E := by
      unfold E
      rw [rpow_add (by positivity),mul_comm 2 L,rpow_mul (by positivity)]
      norm_num;ring
    _ ≤ R^2*(C*(t:ℝ)^b)^E := by gcongr
    _ = _ := by rw [mul_rpow hC.le (by positivity),rpow_mul (by positivity),mul_assoc]


end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Saving -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Filter Real
open scoped Topology
variable {Q : ℕ → ℕ} {ε L b : ℝ}

def LogBound (Q : ℕ → ℕ) (ε : ℝ) :=
  ∀ᶠ t : ℕ in atTop, (Q t:ℝ) ≤ (1/6-ε)*log t/log 2

theorem log_growth (he : 0 < ε) (hq : LogBound Q ε) :
    ∀ᶠ t : ℕ in atTop, (Q t:ℝ) ≤ log t ∧ (2:ℝ)^Q t ≤ (t:ℝ)^(1/6-ε) := by
  have hl : 1/2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at this
    linarith
  filter_upwards [hq,eventually_ge_atTop 1] with t ht ht'
  have ht₀ : (0:ℝ)<t := by positivity
  have ht₁ := log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht')
  rw [le_div_iff₀ (by linarith)] at ht
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Q t))]
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow ht₀]
    exact ht

theorem log_suffices (he : 0 < ε) (hq : LogBound Q ε) (hb : 0 < b) : Growth Q b := by
  refine ⟨1,one_pos,?_⟩
  have h := (isLittleO_log_rpow_atTop hb).def one_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,log_growth he hq] with t ht hl
  change ‖log (t:ℝ)‖ ≤ 1*‖(t:ℝ)^b‖ at ht
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (t:ℝ)^b)] at ht
  exact hl.1.trans ((le_abs_self _).trans ht)

variable [∀ t, NeZero (Q t)]

theorem power_reg (hQ : ∀ t, 2 ≤ Q t)
    (hg : Tendsto (fun t => delta (Q t) * growth (stride (Q t)) (LeeWeightFCLC.factor (Q t)) *
      (rateError t / sqrt t)) atTop (𝓝 0)) :
    Tendsto (fun t => (delta (Q t)*regular (Q t) t-2*t)/sqrt t) atTop (𝓝 0) := by
  have hl := tendsto_const_nhds (x := (-1:ℝ)) |>.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hg ?_ ?_
  · filter_upwards with t
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := reg_lower (hQ t) t
    rw [← sub_div,div_le_iff₀ (delta_pos (hQ t))] at h
    linarith
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hp := delta_pos (hQ t)
    have h := mul_le_mul_of_nonneg_left (reg_upper (hQ t) ht) hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h
    linarith

theorem err_form (t : ℕ) (ht : 2 ≤ t) :
    rateError t / sqrt t ≤ 2*log t / (t:ℝ)^((1:ℝ)/6) := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by positivity
  rw [rateError,Real.sqrt_eq_rpow,show (1:ℝ)/2 = 1/3+1/6 by norm_num,Real.rpow_add hp,
    log_mul (by norm_num) hp.ne',mul_div_mul_left _ _ (by positivity : (t:ℝ)^((1:ℝ)/3) ≠ 0)]
  gcongr
  linarith [log_le_log (by norm_num) ht']

theorem reg_growth (hQ : ∀ t, 2 ≤ Q t) (hε : 0 < ε)
    {C : ℝ} (hC : 0 < C)
    (hu : ∀ᶠ t in atTop, delta (Q t)*growth (stride (Q t)) (LeeWeightFCLC.factor (Q t))
      ≤ C * (t:ℝ)^(1/6-ε)*(log t)^3) :
    Tendsto (fun t => (delta (Q t)*regular (Q t) t-2*t)/sqrt t) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop 4 hε).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (2*C)
  rw [mul_zero] at ht
  apply power_reg hQ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht'
    have hh := delta_pos (hQ t)
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    have hm := log_nonneg (show (1:ℝ) ≤ 2*t by exact_mod_cast (show 1 ≤ 2*t by omega))
    unfold rateError growth
    positivity
  · filter_upwards [hu,eventually_ge_atTop 2] with t hh ht'
    have hp : (0:ℝ) < t := by positivity
    have hl := log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))
    have hm := log_nonneg (show (1:ℝ) ≤ 2*t by exact_mod_cast (show 1 ≤ 2*t by omega))
    have hi := mul_le_mul hh (err_form t ht') (by unfold rateError;positivity) (by positivity)
    refine hi.trans (le_of_eq ?_)
    change _ = 2*C*((log (t:ℝ))^(4:ℝ)/(t:ℝ)^ε)
    rw [rpow_sub hp,show (log (t:ℝ))^(4:ℝ)=(log (t:ℝ))^4 by norm_cast]
    field_simp

theorem regular_saving (h : Tendsto (fun t => normSaving .wt (Q t) 1 t) atTop (𝓝 dStar))
    (hr : Tendsto (fun t => (delta (Q t)*regular (Q t) t-2*t)/sqrt t) atTop (𝓝 0)) :
    Tendsto (fun t => delta (Q t)*((regular (Q t) t:ℝ)-red .wt (Q t) 1 t)/sqrt t)
      atTop (𝓝 (dStar/2)) := by
  have hh := hr.add (h.div_const 2)
  rw [zero_add] at hh
  apply hh.congr
  intro t
  simp only [normSaving,Nat.cast_one,mul_one]
  ring

theorem fixed_saving {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Tendsto (fun t => delta q*((regular q t:ℝ)-red .wt q 1 t)/sqrt t)
      atTop (𝓝 (dStar/2)) :=
  regular_saving (Q := fun _ => q) (unit_limit hq) (reg_limit hq)

theorem even_saving (hQ : ∀ t, 2 ≤ Q t) (he : ∀ t, 2 ∣ Q t) (hε : 0 < ε)
    (hg : Growth Q (1/10-ε)) :
    Tendsto (fun t => delta (Q t)*((regular (Q t) t:ℝ)-red .wt (Q t) 1 t)/sqrt t)
      atTop (𝓝 (dStar/2)) := by
  apply regular_saving (growing_even hQ he hε hg)
  obtain ⟨C,hC,hg⟩ := hg
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  have hp : 0 < growth 1 1 := by unfold growth;positivity
  apply reg_growth hQ (show 0 < 1/6-(1/10-ε) by linarith) (mul_pos hC hp)
  filter_upwards [hg,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with t ht ht'
  have hd := delta_pos (hQ t)
  have hδ := width (hQ t)
  simp only [stride,LeeWeightFCLC.factor,ite_eq_left (he t),sub_sub_cancel]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht'))
  rw [mul_right_comm C]
  gcongr
  linarith

theorem logarithmic_saving (hQ : ∀ t, 2 ≤ Q t) (hL : 1 < L) (hl : Linnik L)
    (hε : 0 < ε) (hg : LogBound Q ε) :
    Tendsto (fun t => delta (Q t)*((regular (Q t) t:ℝ)-red .wt (Q t) 1 t)/sqrt t)
      atTop (𝓝 (dStar/2)) := by
  have hx : 0 < 1/(4*L+22:ℝ) := by positivity
  apply regular_saving (growing hQ hL hl (half_pos hx)
    (log_suffices hε hg (by linarith)))
  have hp := log_pos (show (1:ℝ)<2 by norm_num)
  apply reg_growth hQ hε (show 0 < 84/log 2 by positivity)
  filter_upwards [log_growth hε hg] with t ht
  have hq := hQ t
  have hqr : (2:ℝ) ≤ Q t := by exact_mod_cast hq
  have hf : (LeeWeightFCLC.factor (Q t):ℝ) ≤ Q t := by
    unfold LeeWeightFCLC.factor
    split <;> simp; linarith
  have hs : stride (Q t) ≤ Q t := by
    unfold stride
    split
    · omega
    · exact Nat.totient_le _
  have hu : 4*(stride (Q t):ℝ)+17 ≤ 21*log t := by
    linarith [Nat.cast_le (α := ℝ) |>.mpr hs,ht.1]
  have hd := delta_pos (hQ t)
  have hv : delta (Q t) ≤ log t := by linarith [ht.1,width hq]
  have h₂ : (2:ℝ)^stride (Q t) ≤ (t:ℝ)^(1/6-ε) :=
    (pow_le_pow_right₀ (by norm_num) hs).trans ht.2
  unfold growth
  rw [pow_add]
  calc
    _ ≤ log t * (21*log t/log 2*log t*((t:ℝ)^(1/6-ε)*2^2)) := by
      have hh := hf.trans ht.1
      have : 0 ≤ log t := hd.le.trans hv
      gcongr
    _ = _ := by ring


end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Sublinear -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Filter LP Real
open scoped Topology
variable {q : ℕ} [NeZero q] (hq : 2 ≤ q)
include hq

theorem bound_below (c : Mode) {x : ℝ} (hx : x < dStar) :
    ∀ᶠ s : ℝ in atTop, ∀ t T : ℕ, 0 < T → s^2*T = (t:ℝ) →
      x < normSaving c q T t := by
  obtain ⟨b,hb,hb'⟩ := exists_between hx
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((unit_limit hq).eventually (lt_mem_nhds hb'))
  filter_upwards [eventually_gt_atTop ((4+|b|)/(b-x)),eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (n:ℝ)] with s hs hs' hs''
  intro t T hT he
  let u := (t+(T-1))/T
  have h₁ : t ≤ T*u ∧ T*u < t+T := by
    have := Nat.mod_add_div (t+(T-1)) T
    have := Nat.mod_lt (t+(T-1)) hT
    unfold u
    omega
  have h₂ : (t:ℝ) ≤ T*(u:ℝ) := by exact_mod_cast h₁.1
  have h₃ : T*(u:ℝ) < (t:ℝ)+T := by exact_mod_cast h₁.2
  have hT' : (0:ℝ) < T := by positivity
  have hu : s^2 ≤ u := by apply le_of_mul_le_mul_right _ hT';linarith
  have hu' : (u:ℝ) < s^2+1 := by apply lt_of_mul_lt_mul_right _ hT'.le;linarith
  have hu₀ : (0:ℝ) < u := by nlinarith
  have hh := hn u (Nat.cast_le (α := ℝ) |>.mp (by nlinarith))
  change b < normSaving .wt q 1 u at hh
  rw [normSaving,Nat.cast_one,mul_one,lt_div_iff₀ (by positivity)] at hh
  have hf : b*s-|b| ≤ b*sqrt u := by
    have h : s ≤ sqrt u := (Real.le_sqrt (by linarith) hu₀.le).mpr hu
    have h' : sqrt u ≤ s+1 := by nlinarith [sq_sqrt hu₀.le]
    linarith [mul_le_mul_of_nonneg_left (show sqrt u-s ≤ 1 by linarith) (abs_nonneg b),
      mul_le_mul_of_nonneg_right (neg_le_abs b) (sub_nonneg.mpr h)]
  have hb'' : 2*delta q*red .wt q 1 u < 4*s^2-x*s := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hb)).mp hs]
  obtain ⟨hw,hsep,hbin⟩ := bin_transfer (t := t) hq hT
  have hr : red c q T t ≤ T*red .wt q 1 u := by cases c <;> unfold u <;> omega
  have hr' : (red c q T t:ℝ) ≤ T*(red .wt q 1 u:ℝ) := by exact_mod_cast hr
  have hsq : sqrt ((t:ℝ)*T) = T*s := by
    rw [← he,show s^2*T*T = (T*s)^2 by ring,sqrt_sq (by positivity)]
  rw [normSaving,hsq,lt_div_iff₀ (by positivity)]
  linarith only [he,mul_lt_mul_of_pos_left hb'' hT',mul_le_mul_of_nonneg_left hr' (delta_pos hq).le]

theorem simultaneous (c : Mode) {b e : ℝ} (hb : b < dStar) (he : dStar < e) :
    ∀ᶠ s : ℝ in atTop, ∀ t T : ℕ, 0 < T → 0 < t → s^2*T = (t:ℝ) →
      b < normSaving c q T t ∧ normSaving c q T t < e := by
  have hl := sdp_limit.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hl
  obtain ⟨N,hN,hn⟩ := ((eventually_ge_atTop 16).and (hl.eventually (gt_mem_nhds he))).exists
  change D N + 2/N < e at hn
  filter_upwards [bound_below hq c hb,eventually_gt_atTop ((N:ℝ)^2),
    eventually_gt_atTop (4*N/(e-(D N+2/N)))] with s hh hs hs'
  intro t T hT ht hu
  refine ⟨hh t T hT hu,?_⟩
  have hs₀ : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
  have hw : sqrt ((T:ℝ)/t) = 1/s := by
    rw [← hu,show (T:ℝ)/(s^2*T) = (1/s)^2 by field_simp,sqrt_sq (by positivity)]
  refine lt_of_le_of_lt (finite_sdp hq ht hT hN (by rw [hw];gcongr)) ?_
  rw [hw,← mul_div_assoc,mul_one]
  have hx : 4*N/s < e-(D N+2/N) := by
    rw [div_lt_iff₀ hs₀]
    linarith [(div_lt_iff₀ (sub_pos.mpr hn)).mp hs']
  linarith
theorem sublinear (c : Mode) (T : ℕ → ℕ)
    (hT : ∀ t, 0 < T t) (ht : Tendsto (fun t => (T t:ℝ)/t) atTop (𝓝 0)) :
    Tendsto (fun t => normSaving c q (T t) t) atTop (𝓝 dStar) := by
  have ha : Tendsto (fun t => (T t:ℝ)/t) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    filter_upwards [eventually_gt_atTop 0] with t hp
    have := hT t
    exact show (0:ℝ) < T t/(t:ℝ) by positivity
  have hs := tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.comp ha)
  have h (b e : ℝ) (hb : b < dStar) (he : dStar < e) :
      ∀ᶠ t in atTop, b < normSaving c q (T t) t ∧ normSaving c q (T t) t < e := by
    filter_upwards [hs.eventually (simultaneous hq c hb he),eventually_gt_atTop 0] with t hi hp
    apply hi _ _ (hT t) hp
    have hh : (0:ℝ) < T t := by exact_mod_cast hT t
    simp only [Function.comp_def,inv_div,Real.sq_sqrt (show 0 ≤ (t:ℝ)/T t by positivity),
      div_mul_cancel₀ _ hh.ne']
  exact tendsto_order.mpr ⟨fun b hb => (h b (dStar+1) hb (by linarith)).mono fun _ h => h.1,
    fun e he => (h (dStar-1) e (by linarith) he).mono fun _ h => h.2⟩

def cusp (q : ℕ) [NeZero q] (c : Mode) (a : ℝ) := (4-2*delta q*curve q c a)/sqrt a

theorem proportional (c : Mode) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℕ => normSaving c q ⌊a*t⌋₊ t) atTop (𝓝 (cusp q c a)) := by
  have hh : Tendsto (fun t : ℕ => (⌊a*t⌋₊:ℝ)/t) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  apply ((((curve_limit hq c ha).const_mul (2*delta q)).const_sub 4).div hh.sqrt (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp : (0:ℝ) < t := by positivity
  have he : √((t:ℝ)*⌊a*t⌋₊) = t * √((⌊a*t⌋₊:ℝ)/t) := by
    rw [show (t:ℝ)*⌊a*t⌋₊ = (t:ℝ)^2*((⌊a*t⌋₊:ℝ)/t) by field_simp,
      Real.sqrt_mul (by positivity),Real.sqrt_sq hp.le]
  simp only [normSaving,he,scaledRate,Pi.div_apply]
  rw [show 4-2*delta q*((red c q ⌊a*t⌋₊ t:ℝ)/t) =
    (4*t-2*delta q*(red c q ⌊a*t⌋₊ t:ℝ))/t by field_simp,div_div]

theorem small_alpha (c : Mode) :
    Tendsto (fun a => (2/delta q-curve q c a)/sqrt a) (𝓝[>] 0)
      (𝓝 (dStar/(2*delta q))) := by
  have h (b e : ℝ) (hb : b < dStar) (he : dStar < e) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), b < cusp q c a ∧ cusp q c a < e := by
    obtain ⟨l,hbl,hl⟩ := exists_between hb
    obtain ⟨u,hu,hue⟩ := exists_between he
    obtain ⟨M,hM⟩ := eventually_atTop.1 (simultaneous hq c hl hu)
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero).eventually
        (eventually_ge_atTop M)] with a ha hx
    change 0 < a at ha
    change M ≤ √(a⁻¹) at hx
    have hu' : ∀ᶠ t : ℕ in atTop, l < normSaving c q ⌊a*t⌋₊ t ∧ normSaving c q ⌊a*t⌋₊ t < u := by
      filter_upwards [eventually_gt_atTop 0,horizon_eventually (H := ⌈2/a⌉₊+1) ha
        (by push_cast;linarith [Nat.le_ceil (2/a)])] with t ht hT
      have hp : 0 < ⌊a*t⌋₊ := by omega
      have hp' : (0:ℝ) < ⌊a*t⌋₊ := by positivity
      have hq' : a⁻¹ ≤ (t:ℝ)/⌊a*t⌋₊ := by
        rw [← one_div,div_le_div_iff₀ ha hp',one_mul,mul_comm]
        exact Nat.floor_le (by positivity)
      apply hM _ (hx.trans (Real.sqrt_le_sqrt hq')) _ _ hp ht
      rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp'.ne']
    have hx' := proportional hq c ha
    exact ⟨hbl.trans_le (ge_of_tendsto hx' (hu'.mono fun _ he => he.1.le)),
      lt_of_le_of_lt (le_of_tendsto hx' (hu'.mono fun _ he => he.2.le)) hue⟩
  have hs : Tendsto (cusp q c) (𝓝[>] 0) (𝓝 dStar) := tendsto_order.mpr
    ⟨fun b hb => (h b (dStar+1) hb (by linarith)).mono fun _ h => h.1,
    fun e he => (h (dStar-1) e (by linarith) he).mono fun _ h => h.2⟩
  apply (hs.div_const (2*delta q)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  change 0 < a at ha
  have hd := delta_pos hq
  unfold cusp
  field_simp
  ring


end InfoTheory.PaperProofs.LeeWeightFCLC.Ach
