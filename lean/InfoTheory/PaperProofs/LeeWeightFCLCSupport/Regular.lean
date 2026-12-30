module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Characters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! Regular benchmark and the common semidefinite converse. -/
@[expose] public section
noncomputable section

/-! ## Regular -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset Filter
open scoped Topology
variable {q t u L A c w M D : ℕ} [NeZero q]

def regular (q t : ℕ) [NeZero q] := regMin q (2*t+1) (2*t)
def rateError (t : ℕ) := (t:ℝ)^((1:ℝ)/3) * Real.log (2*t)
def factor (q : ℕ) := if 2 ∣ q then 1 else q
def stride (q : ℕ) := if 2 ∣ q then 1 else Nat.totient q

omit [NeZero q] in
theorem delta_half (hq : 2 ≤ q) : 1/2 ≤ delta q := by
  have hl : (1:ℝ) ≤ half q := by exact_mod_cast (show 1 ≤ half q by unfold half;omega)
  have h : 2*(half q:ℝ) ≤ q := by exact_mod_cast (show 2*half q ≤ q by unfold half;omega)
  have hp : (0:ℝ) < q := by linarith
  have he : (half q:ℝ)/q ≤ 1/2 := by rw [div_le_div_iff₀ hp (by norm_num)];linarith
  unfold delta
  nlinarith

theorem total_flat (M : ℕ) (d : ℝ) :
    total (fun _ _ : Fin M => d) = (M:ℝ)*(M-1)*d/2 := by
  induction M with
  | zero => simp [total]
  | succ M ih =>
    unfold total at *
    rw [Fin.sum_univ_castSucc]
    have hn (j : Fin (M+1)) : ¬ Fin.last M < j := (Fin.le_last j).not_gt
    simp only [hn,ite_false,sum_const_zero,add_zero]
    have h (i : Fin M) :
        (∑ j : Fin (M+1), if i.castSucc < j then d else 0) =
        (∑ j : Fin M, if i < j then d else 0) + d := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_true]
    simp only [h,sum_add_distrib,ih,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    ring

theorem reg_plotkin (hq : 2 ≤ q) (hm : 0 < M) (D : ℕ) :
    ((M:ℝ)-1)*D ≤ M * delta q * regMin q M D := by
  obtain ⟨p,hp⟩ := (regular_spec hq M D).1
  have hl : total (fun _ _ : Fin M => (D:ℝ)) ≤
      total (fun i j => (leeDist (p i) (p j):ℝ)) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact Nat.cast_le.mpr (hp i j (ne_of_lt ‹_›))
    · exact le_rfl
  have hu := hl.trans (total_upper p)
  rw [total_flat] at hu
  have hs : optimumSum q M ≤ (M:ℝ)^2 * delta q/2 := by
    have h : (↑(M*half q%q):ℝ) ≤ q := Nat.cast_le.mpr (Nat.mod_lt _ (NeZero.pos q)).le
    unfold optimumSum
    exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)) (by positivity))
  have hx := hu.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M from Nat.cast_pos.mpr hm)
  linarith

theorem reg_lower (hq : 2 ≤ q) (t : ℕ) :
    2*(t:ℝ)/delta q - 1/delta q ≤ regular q t := by
  rw [← sub_div,div_le_iff₀ (delta_pos hq)]
  have h := reg_plotkin hq (show 0 < 2*t+1 by omega) (2*t)
  push_cast at h
  unfold regular
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*t+1 by positivity)
  linarith

omit [NeZero q] in
theorem stride_pos (hq : 2 ≤ q) : 0 < stride q := by
  unfold stride
  split
  · decide
  · exact Nat.totient_pos.mpr (by omega)

omit [NeZero q] in
theorem choose_power (hw : 1 ≤ w) (ht : 1 ≤ t) :
    ∃ u : ℕ, 2 ≤ u ∧ w ∣ u ∧ 4*t+1 ≤ (2^u)^3 ∧
      (2^u)^3 ≤ (2^(w+2))^3*t := by
  let k := if w=1 then 2 else 1
  have hk : 2 ≤ w*k ∧ w*k ≤ w+2 := by
    unfold k
    split <;> simp_all; omega
  have hex : ∃ j : ℕ, 4*t+1 ≤ (2^(w*(j+k)))^3 := by
    refine ⟨4*t+1,?_⟩
    have hm := Nat.mul_le_mul_right (4*t+1+k) hw
    rw [one_mul] at hm
    rw [← pow_mul]
    exact (Nat.lt_two_pow_self (n := 4*t+1)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let j := Nat.find hex
  refine ⟨w*(j+k),?_,dvd_mul_right _ _,Nat.find_spec hex,?_⟩
  · rw [Nat.mul_add]
    omega
  · by_cases hz : j=0
    · rw [hz,zero_add]
      exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w*k ≤ w+2)) 3).trans
        (Nat.le_mul_of_pos_right _ ht)
    · have hl : (2^(w*(j-1+k)))^3 ≤ 4*t := by
        have hx := Nat.find_min hex (m := j-1) (show j-1 < j by omega)
        omega
      rw [show w*(j+k) = w*(j-1+k)+w by rw [← Nat.mul_succ,show (j-1+k).succ = j+k by omega],
        pow_add,mul_pow]
      have ha : 4*(2^w)^3 ≤ (2^(w+2))^3 := by
        rw [← pow_mul,← pow_mul,show 4=2^2 by decide,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc
        _ ≤ 4*t*(2^w)^3 := Nat.mul_le_mul_right _ hl
        _ = (4*(2^w)^3)*t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ha

theorem choose_inner (hq : 2 ≤ q) (hu : 2 ≤ u) (hd : stride q ∣ u)
    (hL : L = 2^u) (hc : factor q = c) :
    ∃ A : ℕ, L ≤ A ∧ A ≤ c*(L+1) ∧ InnerCode (GaloisField 2 u) q A c := by
  classical
  let F := GaloisField 2 u
  let _ := Fintype.ofFinite F
  have hF : Fintype.card F = L := by
    rw [← Nat.card_eq_fintype_card,hL]
    exact GaloisField.card _ _ (by omega)
  by_cases he : 2 ∣ q
  · have hc' : c = 1 := hc.symm.trans (ite_eq_left he)
    rw [hc']
    refine ⟨L,le_rfl,by omega,?_⟩
    rw [← hF]
    exact inner_even (F := F) hq he
  · have hc' : c = q := hc.symm.trans (ite_eq_right he)
    rw [hc']
    have hd' : Nat.totient q ∣ u := by simpa [stride,he] using hd
    have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (by
      exact ⟨q/2,by omega⟩)
    have hg : q ∣ Fintype.card F - 1 := by
      obtain ⟨v,hv⟩ := hd'
      rw [hF,hL,hv,pow_mul]
      have hm := (Nat.ModEq.pow v (Nat.ModEq.pow_totient hcop)).symm.dvd'
      rwa [one_pow] at hm
    refine ⟨q*(L+1),?_,le_rfl,?_⟩
    · exact (Nat.le_succ L).trans (Nat.le_mul_of_pos_left _ (by omega))
    · rw [← hF]
      exact inner_odd hg

theorem reg_finite (hq : 2 ≤ q) (ht : 1 ≤ t) (hu : 2 ≤ u) (hd : stride q ∣ u)
    (hL : L = 2^u) (hc : factor q = c) (hsize : 4*t+1 ≤ L^3) :
    (regular q t:ℝ) ≤ 2*t/delta q + (2*(u:ℝ)+11)*c*L := by
  classical
  let F := GaloisField 2 u
  let _ := Fintype.ofFinite F
  have hF : Fintype.card F = L := by
    rw [← Nat.card_eq_fintype_card,hL]
    exact GaloisField.card _ _ (by omega)
  obtain ⟨A,ha,hA,hI⟩ := choose_inner hq hu hd hL hc
  have hl : 1 ≤ L := by rw [hL];exact Nat.one_le_pow _ _ (by omega)
  have hp := delta_pos hq
  have hpA : (0:ℝ) < A := Nat.cast_pos.mpr (hl.trans ha)
  let d := ⌈(2*(t:ℝ)/delta q)/A⌉₊
  have hh : d ≤ L^2 := by
    rw [show d = _ from rfl,Nat.ceil_le,div_le_iff₀ hpA,div_le_iff₀ hp]
    push_cast
    have hx : 4*(t:ℝ)+1 ≤ (L:ℝ)^3 := by exact_mod_cast hsize
    have hm : (L:ℝ)^3 ≤ (L:ℝ)^2*A := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by positivity)
    have := mul_le_mul_of_nonneg_left (delta_half hq) (show 0 ≤ (L:ℝ)^2*A by positivity)
    linarith
  obtain ⟨n,⟨p,hp'⟩,hn⟩ := block_budget hq hF hL hu (M := 2*t+1) (by omega) hI hA hh
  have hreg : Regular q (2*t+1) (2*t) n := by
    refine ⟨p,fun i j hij => Nat.cast_le (α := ℝ) |>.mp ?_⟩
    refine le_trans ?_ (hp' i j hij)
    push_cast
    rw [← div_le_iff₀ hp,← div_le_iff₀ hpA]
    exact Nat.le_ceil _
  have hr : regular q t ≤ n := (regular_spec hq _ _).2 hreg
  have hceil : (d:ℝ) < (2*(t:ℝ)/delta q)/A+1 := Nat.ceil_lt_add_one (by positivity)
  have hda : (d:ℝ)*A < 2*t/delta q + A := by
    have := mul_lt_mul_of_pos_right hceil hpA
    rwa [add_mul,div_mul_cancel₀ _ hpA.ne',one_mul] at this
  have he : (regular q t:ℝ) ≤ (d:ℝ)*A+(2*(u:ℝ)+1)*(c:ℝ)*L+4*A := by
    have h : regular q t ≤ d*A+((2*u+1)*(c*L)+4*A) := hr.trans hn
    exact_mod_cast (show regular q t ≤ d*A+(2*u+1)*c*L+4*A by rw [mul_assoc,add_assoc];exact h)
  have hb : (A:ℝ) ≤ 2*(c:ℝ)*L := by
    exact_mod_cast (hA.trans (show c*(L+1) ≤ 2*c*L by nlinarith))
  linarith


def growth (w c : ℕ) : ℝ :=
  ((4*(w:ℝ)+17)/Real.log 2)*c*2^(w+2)

theorem growth_bound (ht : 1 ≤ t) (hL : L = 2^u)
    (hu : L^3 ≤ (2^(w+2))^3*t) (c : ℕ) :
    (2*(u:ℝ)+11)*c*L ≤ growth w c * rateError t := by
  have hl : 1 ≤ L := by rw [hL]; exact Nat.one_le_pow _ _ (by decide)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hh : Real.log 2 ≤ Real.log (2*t) := Real.log_le_log (by norm_num) (by linarith)
  have hpow : (L:ℝ) ≤ 2^(w+2) * (t:ℝ)^((1:ℝ)/3) := by
    have h : (L:ℝ)^3 ≤ (2^(w+2):ℝ)^3 * t := by exact_mod_cast hu
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [mul_pow,one_div,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    exact h
  have hlinear : (2:ℝ)^u ≤ 2^(w+2)*(2*t:ℝ) := by
    rw [← Nat.cast_ofNat (n := 2) (R := ℝ),← Nat.cast_pow,← hL]
    refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Real.rpow_le_self_of_one_le ht' (by norm_num : (1:ℝ)/3 ≤ 1)).trans (by push_cast;linarith)
  have hlog := Real.log_le_log (by positivity) hlinear
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  push_cast at hlog
  have hbound : 2*(u:ℝ)+11 ≤ ((4*(w:ℝ)+17)/Real.log 2)*Real.log (2*t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg w)]
  calc
    _ ≤ (((4*(w:ℝ)+17)/Real.log 2)*Real.log (2*t))*c*(2^(w+2)*(t:ℝ)^((1:ℝ)/3)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)) hpow (Nat.cast_nonneg _)
        (mul_nonneg ((show 0 ≤ 2*(u:ℝ)+11 by positivity).trans hbound) (Nat.cast_nonneg _))
    _ = _ := by unfold growth rateError;ring

theorem reg_upper (hq : 2 ≤ q) (ht : 1 ≤ t) :
    (regular q t:ℝ) ≤ 2*t/delta q + growth (stride q) (factor q) * rateError t := by
  obtain ⟨u,hu,hd,hsize,hg⟩ := choose_power (stride_pos hq) ht
  exact (reg_finite hq ht hu hd rfl rfl hsize).trans
    (add_le_add_right (growth_bound ht rfl hg _) _)

theorem reg_even (hq : 2 ≤ q) (he : 2 ∣ q) (ht : 1 ≤ t) :
    (regular q t:ℝ) ≤ 2*t/delta q + growth 1 1 * rateError t := by
  simpa [stride,factor,he] using reg_upper hq ht

theorem err_small :
    Tendsto (fun t : ℕ => rateError t/Real.sqrt t) atTop (𝓝 0) := by
  have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
  have hc := tendsto_const_nhds (x := Real.log 2) |>.div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop)
  have h := hc.add hl
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hp : (0:ℝ) < t := by positivity
  change Real.log 2/(t:ℝ)^((1:ℝ)/6) + Real.log t/(t:ℝ)^((1:ℝ)/6) = _
  rw [← add_div,← Real.log_mul (by norm_num) hp.ne',rateError,Real.sqrt_eq_rpow,
    show (1:ℝ)/2 = 1/3+1/6 by norm_num,Real.rpow_add hp]
  field_simp

theorem reg_limit (hq : 2 ≤ q) :
    Tendsto (fun t : ℕ => (delta q * regular q t - 2*t)/Real.sqrt t) atTop (𝓝 0) := by
  have hp := delta_pos hq
  have hl := tendsto_const_nhds (x := (-1:ℝ)) |>.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu := err_small.const_mul (delta q * growth (stride q) (factor q))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards with t
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := reg_lower hq t
    rw [← sub_div,div_le_iff₀ hp] at h
    linarith
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := mul_le_mul_of_nonneg_left (reg_upper hq ht) hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h
    linarith

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## SDP -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset Filter
open scoped Topology Matrix
variable {N M m : ℕ} {d a : ℝ}

def SDP (N : ℕ) (d : ℝ) :=
  d ∈ Set.Icc (0:ℝ) 4 ∧ ∃ C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ, C.PosSemidef ∧
  ∀ i j, C i j ≤ if i=j then 1+(1/(N:ℝ))*(2/N-d)/4
    else (1/(N:ℝ))*(2/N*|(i.val:ℝ)-j.val|-d)/4
def D (N : ℕ) := sSup {d | SDP N d}
def dStar := limUnder atTop D

def envelope (a d : ℝ) (i j : ℕ) := (if i=j then 1 else 0) +
    a*(2*a*(if i=j then 1 else |(i:ℝ)-j|)-d)/4

theorem sdp_iff : SDP N d ↔
    d ∈ Set.Icc (0:ℝ) 4 ∧ ∃ C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ, C.PosSemidef ∧
      ∀ i j, C i j ≤ envelope (1/N) d i.val j.val := by
  have he (i j : Fin (N^2)) :
      (if i=j then 1+(1/(N:ℝ))*(2/N-d)/4
      else (1/(N:ℝ))*(2/N*|(i.val:ℝ)-j.val|-d)/4) = envelope (1/N) d i.val j.val := by
    unfold envelope
    simp only [Fin.val_inj]
    split <;> ring
  simp only [SDP,he]

theorem sdp_zero (N : ℕ) : SDP N 0 := by
  refine ⟨⟨le_rfl,by norm_num⟩,0,Matrix.PosSemidef.zero,fun i j => ?_⟩
  simp only [Matrix.zero_apply,sub_zero]
  split <;> positivity

theorem sdp_bdd (N : ℕ) : BddAbove {d | SDP N d} :=
  ⟨4,fun _ hd => hd.1.2⟩

theorem sdp_le (h : SDP N d) : d ≤ D N := le_csSup (sdp_bdd N) h
theorem D_nonneg (N : ℕ) : 0 ≤ D N := sdp_le (sdp_zero N)

theorem abs_sum (m : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, |(i.val:ℝ)-j.val|) = (m:ℝ)*(m^2-1)/3 := by
  let f (i j : Fin m) := (0:ℝ)+i.val-j.val
  have h : (∑ i : Fin m, ∑ j : Fin m, |(i.val:ℝ)-j.val|) = -(total f + total f) := by
    unfold total
    conv_rhs => arg 1;rhs;rw [sum_comm]
    rw [← sum_add_distrib,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hl|hl|hl
    · have hh : (i.val:ℝ) ≤ j.val := Nat.cast_le.mpr hl.le
      simp only [abs_of_nonpos (sub_nonpos.mpr hh),hl,hl.not_gt,ite_true,ite_false,f]
      ring
    · subst j; simp
    · have hh : (j.val:ℝ) ≤ i.val := Nat.cast_le.mpr hl.le
      simp only [abs_of_nonneg (sub_nonneg.mpr hh),hl,hl.not_gt,ite_true,ite_false,f]
      ring
  rw [h]
  unfold f
  rw [total_cost]
  ring

theorem env_sum (m : ℕ) (a d : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, envelope a d i.val j.val) =
      m*(1+a^2/2) + a^2/2*((m:ℝ)*(m^2-1)/3) - (m:ℝ)^2*a*d/4 := by
  have he (i j : Fin m) : envelope a d i.val j.val =
      (if i=j then 1+a^2/2 else 0) + a^2/2*|(i.val:ℝ)-j.val| - a*d/4 := by
    unfold envelope
    simp only [Fin.val_inj]
    split
    · subst j;rw [sub_self,abs_zero];ring
    · ring
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,abs_sum]
  ring

theorem sdp_upper (hN : 10 ≤ N) : D N ≤ 7/2 := by
  apply csSup_le (show {d | SDP N d}.Nonempty from ⟨_,sdp_zero N⟩)
  intro d hd
  obtain ⟨_,C,hC,h⟩ := sdp_iff.mp hd
  let f (i : Fin (2*N)) : Fin (N^2) := ⟨i.val,by have := i.isLt;nlinarith⟩
  have hg := (hC.submatrix f).dotProduct_mulVec_nonneg (fun _ => (1:ℝ))
  simp only [dotProduct,Pi.star_apply,star_trivial,Matrix.mulVec,Matrix.submatrix_apply,
    mul_one,one_mul] at hg
  have hu := hg.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => h (f i) (f j))
  change 0 ≤ ∑ i : Fin (2*N), ∑ j : Fin (2*N), envelope (1/N) d i.val j.val at hu
  rw [env_sum] at hu
  push_cast at hu
  have hn : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  field_simp at hu
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (N:ℝ)^2 by positivity)
  nlinarith [show (100:ℝ) ≤ (N:ℝ)^2 by nlinarith]

/-- Congruence by an incidence matrix gives the grouped Gram matrix. -/
theorem sum_psd {ι : Type} [Fintype ι] (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (f : Fin M → Fin m → ι) :
    (Matrix.of (fun i j => (∑ x, ∑ y, C (f i x) (f j y)) / m)).PosSemidef := by
  let g (p : Fin M × Fin m) := f p.1 p.2
  let B : Matrix (Fin M) (Fin M × Fin m) ℝ := Matrix.of (fun i p => if i=p.1 then 1 else 0)
  have h := ((hC.submatrix g).mul_mul_conjTranspose_same B).smul
    (show (0:ℝ) ≤ (m:ℝ)⁻¹ by positivity)
  convert h using 1
  ext i j
  simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.conjTranspose_apply,B,g,Matrix.submatrix_apply,
    star_trivial,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    ← ite_sum_zero,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm,div_eq_mul_inv,mul_comm]

theorem cell_envelope (ha : 0 < a) (hm : 0 < m) (i j : ℕ) (x y : Fin m) :
    envelope a d (i*m+x.val) (j*m+y.val) ≤
      (if i=j ∧ x=y then 1 else 0) +
      a*(2*a*m*(|(i:ℝ)-j|+1)-d)/4 := by
  have he : i*m+x.val=j*m+y.val ↔ i=j ∧ x=y := by
    constructor
    · intro h
      have hi : i=j := by
        rcases lt_trichotomy i j with hl|hl|hl
        · have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hl)
          rw [Nat.succ_mul] at this;omega
        · exact hl
        · have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hl)
          rw [Nat.succ_mul] at this;omega
      subst j
      exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩
    · rintro ⟨rfl,rfl⟩;rfl
  unfold envelope
  simp only [he]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub ?_ le_rfl) ha.le) (by norm_num))
  rw [mul_assoc (2*a)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [abs_nonneg ((i:ℝ)-j)]
  · push_cast
    have hx : (x.val:ℝ) < m := Nat.cast_lt.mpr x.isLt
    have hy : (y.val:ℝ) < m := Nat.cast_lt.mpr y.isLt
    rw [show (i:ℝ)*m+x.val-(j*m+y.val) = ((i:ℝ)-j)*m+(x.val-y.val) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    have hh : |(x.val:ℝ)-y.val| ≤ m := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) x.val],
      by linarith [Nat.cast_nonneg (α := ℝ) y.val]⟩
    linarith


theorem sdp_group (hN : 0 < N) (ha : 0 < a) (hm : 0 < m)
    (hm₁ : m*a ≤ 1/(N:ℝ)) (hm₂ : 1/(N:ℝ) ≤ (m+1)*a)
    (hd : d ≤ 4) {ι : Type} [Fintype ι] (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (f : Fin (N^2) → Fin m → ι)
    (he : ∀ i j x y, C (f i x) (f j y) ≤
      envelope a d (i.val*m+x.val) (j.val*m+y.val)) :
    d ≤ D N + 2/N + 4*N*a := by
  let d' := d-2/N-4*N*a
  by_cases hn : d' ≤ 0
  · unfold d' at hn
    linarith [D_nonneg N]
  have hp : (0:ℝ) < N := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have hd' : d' ≤ 4 := by
    unfold d'
    linarith [show 0 ≤ 2/(N:ℝ) by positivity,show 0 ≤ 4*N*a by positivity]
  suffices h : SDP N d' by
    have hh := sdp_le h
    unfold d' at hh;linarith
  refine sdp_iff.mpr ⟨⟨(not_le.mp hn).le,hd'⟩,_,sum_psd C hC f,fun i j => ?_⟩
  rw [Matrix.of_apply]
  let B := a*(2*a*m*(|(i.val:ℝ)-j.val|+1)-d)/4
  have hu := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
    (fun y _ => (he i j x y).trans (cell_envelope ha hm _ _ x y)))
  have hs : (∑ x : Fin m, ∑ y : Fin m, ((if i.val=j.val ∧ x=y then (1:ℝ) else 0) + B)) =
      m * (if i.val=j.val then 1 else 0) + (m:ℝ)^2 * B := by
    by_cases h : i.val=j.val <;> simp [h,sum_add_distrib,sq,mul_assoc]
  rw [hs] at hu
  refine (div_le_div_of_nonneg_right hu hm'.le).trans ?_
  rw [div_le_iff₀ hm',envelope,add_mul,mul_comm _ (m:ℝ)]
  refine add_le_add le_rfl ?_
  rw [sq,mul_assoc,mul_comm _ (m:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hm'.le
  let b := 1/(N:ℝ)
  have hgap : 0 ≤ b-(m:ℝ)*a := sub_nonneg.mpr hm₁
  have hgap' : b-(m:ℝ)*a ≤ a := by unfold b; linarith
  have hlin : b*d' ≤ m*a*d-2*b^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hd hgap
    have h₂ : b*d' = b*d-2*b^2-4*a := by unfold b d'; field_simp
    linarith
  have hu' : ((m:ℝ)*a)^2 ≤ b^2 := pow_le_pow_left₀ (by positivity) hm₁ 2
  have ht : |(i.val:ℝ)-j.val| ≤ if i.val=j.val then (1:ℝ) else |(i.val:ℝ)-j.val| := by
    split
    · simp [‹i.val = j.val›]
    · exact le_rfl
  have hmul := mul_le_mul_of_nonneg_right hu' (show 0 ≤ |(i.val:ℝ)-j.val| by positivity)
  have hmul' := mul_le_mul_of_nonneg_left ht (sq_nonneg b)
  change m*B ≤ b*(2*b*_ - d')/4
  unfold B
  linarith

theorem sdp_compare (hN : 10 ≤ N) (hM : N ≤ M) :
    D M ≤ D N + 2/N + 4*N/M := by
  apply csSup_le (show {d | SDP M d}.Nonempty from ⟨_,sdp_zero M⟩)
  intro d hd
  obtain ⟨h,C,hC,he⟩ := sdp_iff.mp hd
  let m := M/N
  have hn : 0 < N := by omega
  have hp : 0 < M := by omega
  have hm : 0 < m := Nat.div_pos hM hn
  have hmul : m*N ≤ M := Nat.div_mul_le_self _ _
  have hm₂ : M ≤ (m+1)*N := ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (M/N))).le
  have hsize : N^2*m ≤ M^2 := by
    rw [sq,sq,show N*N*m=N*(m*N) by ring]
    exact Nat.mul_le_mul hM hmul
  let f (i : Fin (N^2)) (x : Fin m) : Fin (M^2) := ⟨i.val*m+x.val,by
    have := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at this
    omega⟩
  rw [div_eq_mul_one_div (4*(N:ℝ))]
  refine sdp_group hn (by positivity : 0 < 1/(M:ℝ)) hm ?_ ?_ h.2 C hC f
    (fun i j x y => he _ _)
  · rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hmul
  · rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hm₂


def relaxed : Set ℝ := {x | ∃ n : ℕ, 10 ≤ n ∧ x = D n + 2/n}

theorem relaxed_limit : Tendsto D atTop (𝓝 (sInf relaxed)) := by
  have hne : relaxed.Nonempty := ⟨_,10,le_rfl,rfl⟩
  have hb : BddBelow relaxed := by
    refine ⟨0,?_⟩
    rintro x ⟨n,_,rfl⟩
    exact add_nonneg (D_nonneg n) (by positivity)
  rw [tendsto_order]
  constructor
  · intro x hx
    have h := (tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr hx)),eventually_ge_atTop 10] with n hk hn
    have hl := csInf_le hb (show D n+2/n ∈ relaxed from ⟨_,hn,rfl⟩)
    change 2/(n:ℝ) < _ at hk
    linarith
  · intro x hx
    obtain ⟨_,⟨n,hn,rfl⟩,hxn⟩ := exists_lt_of_csInf_lt hne hx
    have h := (tendsto_const_nhds (x := 4*(n:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr hxn)),eventually_ge_atTop n] with m hk hm
    change 4*(n:ℝ)/m < _ at hk
    linarith [sdp_compare hn hm]

theorem sdp_limit : Tendsto D atTop (𝓝 dStar) := by
  rw [dStar,relaxed_limit.limUnder_eq]
  exact relaxed_limit

theorem dStar_nonneg : 0 ≤ dStar := ge_of_tendsto sdp_limit (Eventually.of_forall D_nonneg)

theorem dStar_le : dStar ≤ 7/2 := le_of_tendsto sdp_limit
  ((eventually_ge_atTop 10).mono fun _ h => sdp_upper h)

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Universal -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Filter Finset
open scoped Topology Matrix
variable {q t T N r : ℕ} [NeZero q] {m : Mode}

def normSaving (m : Mode) (q T t : ℕ) [NeZero q] :=
  (4*(t:ℝ)-2*delta q*red m q T t)/Real.sqrt (t*T)
def savings (t : ℕ) := {x : ℝ | ∃ q : ℕ, ∃ _ : NeZero q, 2 ≤ q ∧ x = normSaving .wt q 1 t}

theorem gap_cast (i j : ℕ) : (gap i j:ℝ) = |(i:ℝ)-j| := by
  unfold gap
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem start_bound (ht : 1 ≤ t) (hT : 1 ≤ T)
    {p : ℕ → Word q (red m q T t)} (hp : Chain T t p) (i j : ℕ) :
    ((red m q T t:ℝ)*delta q - leeDist (p (T*i)) (p (T*j))) / (2*t) ≤
      envelope (Real.sqrt ((T:ℝ)/t)) (min 4 (normSaving m q T t)) i j := by
  let a := Real.sqrt ((T:ℝ)/t)
  have ht' : (0:ℝ) < t := by positivity
  have hT' : (0:ℝ) < T := by positivity
  have ha : 0 < a := by unfold a; positivity
  have hs : a*normSaving m q T t = (4*(t:ℝ)-2*delta q*red m q T t)/t := by
    unfold a normSaving
    rw [Real.sqrt_div hT'.le,Real.sqrt_mul ht'.le]
    field_simp
    rw [Real.sq_sqrt ht'.le]
  have he : a^2=(T:ℝ)/t := Real.sq_sqrt (by positivity)
  have hh : a*min 4 (normSaving m q T t) ≤ (4*(t:ℝ)-2*delta q*red m q T t)/t :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans_eq hs
  let k := if i=j then (1:ℝ) else |(i:ℝ)-j|
  have henv : (if i=j then (1:ℝ) else 0) + (T:ℝ)/t*k/2 -
      ((4*(t:ℝ)-2*delta q*red m q T t)/t)/4 ≤
      envelope a (min 4 (normSaving m q T t)) i j := by
    rw [← he]
    unfold envelope k
    linarith
  refine le_trans ?_ henv
  by_cases hij : i=j
  · subst j
    simp only [k,ite_true,self_dist,Nat.cast_zero]
    field_simp
    linarith
  · have h := hp (T*i) (T*j) (by rwa [Nat.mul_div_cancel_left _ hT,Nat.mul_div_cancel_left _ hT])
    have hg : gap (T*i) (T*j) = T*gap i j := by
      unfold gap;rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]
    rw [hg] at h
    have hr : 2*(t:ℝ)+1 ≤ T*(gap i j:ℝ)+leeDist (p (T*i)) (p (T*j)) := by exact_mod_cast h
    rw [gap_cast] at hr
    simp only [k,hij,ite_false]
    field_simp
    linarith

theorem group_chain (ht : 1 ≤ t) (hT : 1 ≤ T) (hN : 16 ≤ N)
    (h : Real.sqrt ((T:ℝ)/t) ≤ 1/(N:ℝ)^2)
    {p : ℕ → Word q (red m q T t)} (hp : Chain T t p) :
    min 4 (normSaving m q T t) ≤ D N + 2/N + 4*N*Real.sqrt ((T:ℝ)/t) := by
  let a := Real.sqrt ((T:ℝ)/t)
  have ha : 0 < a := by unfold a; positivity
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let k := ⌊(1/(N:ℝ))/a⌋₊
  have hh : a ≤ 1/(N:ℝ) := h.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hk : 0 < k := Nat.le_floor ((le_div_iff₀ ha).mpr (by simpa using hh))
  have hk₁ : k*a ≤ 1/(N:ℝ) := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hk₂ : 1/(N:ℝ) ≤ (k+1)*a := ((div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)).le
  let idx (i : Fin (N^2)) (x : Fin k) := i.val*k+x.val
  let B : Matrix (Fin (N^2) × Fin k) (Fin (red m q T t) × ZMod q) ℝ :=
    Matrix.of (fun v w => phi (p (T*idx v.1 v.2) w.1) w.2)
  let C := (2*(t:ℝ))⁻¹ • (B * Bᴴ)
  have hC : C.PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose B).smul (by positivity)
  refine sdp_group (by omega) ha hk hk₁ hk₂ (min_le_left _ _) C hC (fun i x => (i,x)) ?_
  intro i j x y
  simp only [C,B,Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.of_apply,star_trivial,Fintype.sum_prod_type,word_gram,Fintype.card_fin,smul_eq_mul]
  rw [mul_comm,← div_eq_mul_inv]
  exact start_bound ht hT hp _ _

theorem finite_sdp (hq : 2 ≤ q) (ht : 1 ≤ t) (hT : 1 ≤ T) (hN : 16 ≤ N)
    (h : Real.sqrt ((T:ℝ)/t) ≤ 1/(N:ℝ)^2) :
    normSaving m q T t ≤ D N + 2/N + 4*N*Real.sqrt ((T:ℝ)/t) := by
  obtain ⟨p,_,hp⟩ := (red_spec (m := m) (t := t) hq hT).1
  have hh := group_chain (m := m) ht hT hN h hp
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hs : 4*N*Real.sqrt ((T:ℝ)/t) ≤ 4/(N:ℝ) := by
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(N:ℝ) by positivity)).trans_eq ?_
    field_simp
  have hd : D N + 2/N + 4*N*Real.sqrt ((T:ℝ)/t) < 4 := by
    have hc : 2/(N:ℝ)+4/N < 1/2 := by field_simp;linarith
    linarith [sdp_upper (show 10 ≤ N by omega)]
  exact (min_le_iff.mp hh).resolve_left hd.not_ge

theorem converse {W : ℕ → ℕ} (hW : ∀ t ≥ 1, 1 ≤ W t)
    (hw : Tendsto (fun t : ℕ => (W t:ℝ)/t) atTop (𝓝 0)) :
    ∀ x > dStar, ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, ∀ [NeZero q],
      2 ≤ q → normSaving m q (W t) t ≤ x := by
  intro x hx
  have hd := sdp_limit.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hd
  obtain ⟨N,hN,h⟩ := ((eventually_ge_atTop 16).and (hd.eventually (gt_mem_nhds hx))).exists
  change D N + 2/N < x at h
  have hs := hw.sqrt
  rw [Real.sqrt_zero] at hs
  have hv := hs.const_mul (4*(N:ℝ))
  rw [mul_zero] at hv
  filter_upwards [hs.eventually (gt_mem_nhds (by positivity : 0 < 1/(N:ℝ)^2)),
    hv.eventually (gt_mem_nhds (sub_pos.mpr h)),eventually_ge_atTop 1] with t h₁ h₂ ht q inst hq
  refine (finite_sdp (m := m) hq ht (hW t ht) hN (le_of_lt h₁)).trans ?_
  change 4*N*Real.sqrt ((W t:ℝ)/t) < _ at h₂
  linarith

theorem uniform_converse :
    limsup (fun t : ℕ => sSup (savings t)) atTop ≤ dStar := by
  have upper (x : ℝ) (hx : dStar < x) : ∀ᶠ t in atTop, x ∈ upperBounds (savings t) := by
    have hw := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have h := converse (m := .wt) (W := fun _ => 1) (fun _ _ => le_rfl)
      (by simpa using hw) x hx
    filter_upwards [h] with t ht
    rintro _ ⟨q,inst,hq,rfl⟩
    exact ht q hq
  have mem (t : ℕ) : normSaving .wt 2 1 t ∈ savings t := ⟨2,inferInstance,le_rfl,rfl⟩
  have hb : IsCoboundedUnder (· ≤ ·) atTop (fun t => sSup (savings t)) := by
    refine isCoboundedUnder_le_of_eventually_le _ (x := (-2:ℝ)) ?_
    filter_upwards [upper 4 (by linarith [dStar_le]),eventually_ge_atTop 1,
      (reg_limit (q := 2) le_rfl).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with t h ht hu
    refine le_trans ?_ (le_csSup ⟨_,h⟩ (mem t))
    have hs : (0:ℝ) < Real.sqrt t := by positivity
    change (delta 2 * regular 2 t-2*t)/Real.sqrt t < 1 at hu
    rw [div_lt_iff₀ hs] at hu
    have hr : (red .wt 2 1 t:ℝ) ≤ regular 2 t := Nat.cast_le.mpr (regular_upper le_rfl)
    rw [normSaving,Nat.cast_one,mul_one,le_div_iff₀ hs]
    linarith [mul_le_mul_of_nonneg_left hr (delta_pos le_rfl).le]
  apply le_of_forall_gt_imp_ge_of_dense
  intro x hx
  apply limsup_le_of_le hb
  filter_upwards [upper x hx] with t ht
  exact csSup_le ⟨_,mem t⟩ ht

end InfoTheory.PaperProofs.LeeWeightFCLC
