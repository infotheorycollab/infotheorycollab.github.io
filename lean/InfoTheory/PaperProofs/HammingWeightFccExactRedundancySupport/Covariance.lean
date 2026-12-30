module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Exchangeable
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.SDP
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Realizing the SDP covariance by a finite sign alphabet -/
@[expose] public section
noncomputable section
open Finset Filter Matrix
open scoped Topology MatrixOrder
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Signs
open Line
variable {m n N r : ℕ} {d : ℝ}

def subs (r : ℕ) := 4*r^2
def roundX (r : ℕ) (x : ℝ) := (2:ℝ)*⌊(r:ℝ)*x⌋

def entry (r : ℕ) (δ : ℝ) (x y : ℝ) :=
  (roundX r x * roundX r y - subs r * δ)/((subs r:ℝ)-δ)

structure Design (m n : ℕ) (a d : ℝ) where
  v : Fin m → Fin m → Fin n → ℝ
  good : ∀ k i x, Sign (v k i x)
  hn : 1 < n
  bound : ∀ (i j : Fin m) (x y : Fin n), (i=j → x ≠ y) →
    (4*n/a-4)*avg (fun k => prodAvg (v k) i j x y) <
      2*max a |lag a i j| - d + a

theorem realize (hN : 10 ≤ N) {C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ} (hc : C.PosSemidef) :
    ∃ X : Fin (N^2) → Fin (N^2) → ℝ, ∀ i j, avg (fun k => X k i * X k j) = C i j := by
  obtain ⟨B,hb,_,he⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hc.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hc.nonneg)
  have h' : Bᴴ * B = C := by rw [← Matrix.star_eq_conjTranspose,hb.star_eq,he]
  refine ⟨fun k i => N * B k i,fun i j => ?_⟩
  rw [← h',Matrix.mul_apply,avg,Fintype.card_fin,Nat.cast_pow]
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_eq_iff (by positivity),sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Matrix.conjTranspose_apply,star_trivial]
  ring

theorem round_limit (x : ℝ) :
    Tendsto (fun r : ℕ => (⌊(r:ℝ)*x⌋:ℝ)/r) atTop (𝓝 x) := by
  have hi : Tendsto (fun r : ℕ => (1:ℝ)/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun r : ℕ => x - 1/r) atTop (𝓝 x) by simpa using hi.const_sub x)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [Int.lt_floor_add_one ((r:ℝ)*x)]
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [div_le_iff₀ (by positivity)]
    linarith [Int.floor_le ((r:ℝ)*x)]

theorem entry_limit (δ x y : ℝ) :
    Tendsto (fun r => entry r δ x y) atTop (𝓝 (x*y-δ)) := by
  have ht : Tendsto (fun r : ℕ => (subs r:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun r => show r ≤ subs r by unfold subs;nlinarith) tendsto_id
  have hz : Tendsto (fun r : ℕ => δ/(subs r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hh := (((round_limit x).mul (round_limit y)).sub_const δ).div
    (hz.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  unfold entry roundX subs
  push_cast
  have hp : (0:ℝ) < r := by positivity
  rw [Pi.div_apply,← div_div_div_cancel_right₀ (show (4:ℝ)*r^2 ≠ 0 by positivity)
    (2*⌊(r:ℝ)*x⌋ * (2*⌊(r:ℝ)*y⌋) - 4*(r:ℝ)^2*δ) (4*(r:ℝ)^2-δ)]
  congr 1 <;> field_simp; ring

theorem binarize (x : ℝ) : ∀ᶠ r : ℕ in atTop,
    ∃ v : Fin (subs r) → ℝ, (∀ c, Sign (v c)) ∧ ∑ c, v c = roundX r x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|x|+1))]
    with r hr
  have hh : -(2*(r:ℤ)^2) ≤ ⌊(r:ℝ)*x⌋ ∧ ⌊(r:ℝ)*x⌋ ≤ 2*(r:ℤ)^2 := by
    have h : |x|+1 ≤ r := hr
    have hb := abs_le.mp (show |x| ≤ r-1 by linarith)
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;>
      nlinarith [Int.floor_le ((r:ℝ)*x),Int.lt_floor_add_one ((r:ℝ)*x)]
  let w := (2*(r:ℤ)^2 + ⌊(r:ℝ)*x⌋).toNat
  have hw : w ≤ subs r := by
    unfold w subs
    rw [Int.toNat_le]
    push_cast;linarith
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show w ≤ (univ : Finset (Fin (subs r))).card by simpa using hw)
  refine ⟨fun c => (if c ∈ S then 2 else 0) - 1,fun c => ?_,?_⟩
  · dsimp only; split <;> norm_num [Sign]
  · rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,hs,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    have he : (w:ℤ) = 2*(r:ℤ)^2 + ⌊(r:ℝ)*x⌋ := Int.toNat_of_nonneg (by linarith)
    have he' := congrArg (Int.cast (R := ℝ)) he
    unfold subs roundX
    push_cast at *
    linarith only [he']

theorem tendsto_avg {ι : Type} [Fintype ι] {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => avg (f n)) atTop (𝓝 (avg g)) :=
  (tendsto_finsetSum _ fun i _ => h i).div_const _

theorem avg_sub_const {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
    avg (fun i => f i - c) = avg f - c := by
  have h := avg_const (ι := ι) c
  simp only [avg,sum_sub_distrib,sub_div] at *
  rw [h]

theorem design (hN : 10 ≤ N) (hd : SDP N d) :
    ∃ n, Nonempty (Design (N^2) n (1/N) d) := by
  obtain ⟨_,C,hC,hu⟩ := sdp_iff.mp hd
  obtain ⟨X,hX⟩ := realize hN hC
  have hp : 0 < N^2 := by have : 0 < N := (by omega); positivity
  let : NeZero (N^2) := ⟨hp.ne'⟩
  let a := (1:ℝ)/N
  have ha : 0 < a := by have hn : 0 < N := (by omega); unfold a; positivity
  let δ (i j : Fin (N^2)) : ℝ := if i=j then 1 else 0
  have ht : Tendsto (fun r : ℕ => (subs r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun r => show r ≤ subs r by unfold subs;nlinarith) tendsto_id)
  let W (r : ℕ) (i j : Fin (N^2)) :=
    avg fun k => entry r (δ i j) (X k i) (X k j)
  have hW (i j : Fin (N^2)) :
      Tendsto (fun r => (4/a-4/(subs r:ℝ))*W r i j) atTop (𝓝 (4/a*(C i j-δ i j))) := by
    have hh : Tendsto (fun r => W r i j) atTop (𝓝 (C i j-δ i j)) := by
      rw [← hX,← avg_sub_const]
      exact tendsto_avg (fun k => entry_limit _ _ _)
    simpa only [sub_zero] using!
      (((show Tendsto (fun r : ℕ => (4:ℝ)/subs r) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop ht).const_sub (4/a)).mul hh)
  have hB (i j : Fin (N^2)) : ∀ᶠ r in atTop,
      (4/a-4/(subs r:ℝ))*W r i j < 2*max a |lag a i j| - d+a := by
    apply (hW i j).eventually (gt_mem_nhds _)
    have hh : C i j ≤ δ i j + a*(2*max a |lag a i j| - d)/4 := hu i j
    rw [div_mul_eq_mul_div,div_lt_iff₀ ha]
    nlinarith
  have hb (k i : Fin (N^2)) := binarize (X k i)
  obtain ⟨r,⟨hU,hV⟩,hr⟩ := (((eventually_all.mpr (fun i => eventually_all.mpr (hb i))).and
    (eventually_all.mpr (fun i => eventually_all.mpr (hB i)))).and (eventually_gt_atTop 0)).exists
  choose v hv hs using hU
  have hn : 1 < subs r := by unfold subs; nlinarith
  refine ⟨subs r,⟨v,hv,hn,?_⟩⟩
  intro i j x y h
  have he (k : Fin (N^2)) :
      (subs r:ℝ) * prodAvg (v k) i j x y = entry r (δ i j) (X k i) (X k j) := by
    rw [exchangeable hn (hv k) (hs k) i j x y h]
    simp only [entry,δ]
    split <;> simp
  have hh := hV i j
  unfold W at hh
  simp_rw [← he,mul_avg] at hh
  change (4*subs r/a-4)*_ < _
  rw [← mul_assoc,show (4/a-4/(subs r:ℝ))*subs r = 4*subs r/a-4 by
    have hp' : 0 < (subs r:ℝ) := by exact_mod_cast (show 0 < subs r by omega)
    field_simp] at hh
  exact hh
