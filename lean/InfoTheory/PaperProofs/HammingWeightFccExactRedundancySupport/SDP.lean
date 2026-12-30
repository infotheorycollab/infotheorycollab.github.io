module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Kernels
public import Mathlib.Topology.Instances.Matrix

/-! # Finite SDP and its entrywise upper envelope

The definitions match the companion Lee-weight SDP. We use an explicit
finite summation by induction for the trial-vector bound.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Finset Matrix
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def SDP (N : ℕ) (d : ℝ) :=
  d ∈ Set.Icc (0:ℝ) 4 ∧ ∃ C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ, C.PosSemidef ∧
  ∀ i j, C i j ≤ if i=j then 1+(1/(N:ℝ))*(2/N-d)/4
    else (1/(N:ℝ))*(2/N*|(i.val:ℝ)-j.val|-d)/4
def D (N : ℕ) := sSup {d | SDP N d}
def dStar := limUnder atTop D
def ceiling (a d : ℝ) {m : ℕ} (i j : Fin m) : ℝ :=
  (if i = j then 1 else 0) + a*(2*max a |lag a i j| - d)/4

variable {N m : ℕ} {a d : ℝ}

theorem lag_lower (ha : 0 ≤ a) (i j : Fin m) (h : i ≠ j) : a ≤ |lag a i j| := by
  rw [lag,abs_mul,abs_of_nonneg ha]
  apply le_mul_of_one_le_right ha
  have hh : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hh with h|h
  · have hj : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have hj : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

theorem ceiling_eq (ha : 0 ≤ a) (d : ℝ) (i j : Fin m) :
    ceiling a d i j = (if i=j then 1+a^2/2 else 0) + a^2/2*|(i.val:ℝ)-j.val| - a*d/4 := by
  unfold ceiling
  split
  · subst j
    simp [lag,ha]
    ring
  · rw [max_eq_right (lag_lower ha _ _ ‹_›),lag,abs_mul,abs_of_nonneg ha]
    ring

theorem sdp_iff : SDP N d ↔
    d ∈ Set.Icc (0:ℝ) 4 ∧ ∃ C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ, C.PosSemidef ∧
      ∀ i j, C i j ≤ ceiling (1/N) d i j := by
  have h (i j : Fin (N^2)) : ceiling (1/N) d i j =
      if i=j then 1+(1/(N:ℝ))*(2/N-d)/4
      else (1/(N:ℝ))*(2/N*|(i.val:ℝ)-j.val|-d)/4 := by
    rw [ceiling_eq (by positivity)]
    split
    · subst j;rw [sub_self,abs_zero];ring
    · ring
  simp only [SDP,h]

theorem sdp_zero (N : ℕ) : SDP N 0 := by
  refine ⟨⟨le_rfl,by norm_num⟩,0,Matrix.PosSemidef.zero,fun i j => ?_⟩
  simp only [Matrix.zero_apply,sub_zero]
  split <;> positivity

theorem sdp_le (h : SDP N d) : d ≤ D N :=
  le_csSup (show BddAbove {d | SDP N d} from ⟨4,fun _ hd => hd.1.2⟩) h
theorem D_nonneg (N : ℕ) : 0 ≤ D N := sdp_le (sdp_zero N)

theorem indices (m : ℕ) : (∑ i : Fin m, (i.val:ℝ)) = (m:ℝ)*(m-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp [ih]
    ring

theorem abs_sum (m : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, |(i.val:ℝ)-j.val|) = (m:ℝ)*(m^2-1)/3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h (i : Fin m) : |(i.val:ℝ)-m| = m-(i.val:ℝ) := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr i.isLt.le))]
    have h' (i : Fin m) : |(m:ℝ)-i.val| = m-(i.val:ℝ) := by rw [abs_sub_comm,h]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc (n := m),Fin.val_castSucc,Fin.val_last,h,h',
      sub_self,abs_zero,add_zero,sum_add_distrib,ih,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,indices,Nat.cast_succ]
    ring

theorem ceiling_sum (m : ℕ) (ha : 0 ≤ a) (d : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ceiling a d i j) =
      m*(1+a^2/2) + a^2/2*((m:ℝ)*(m^2-1)/3) - (m:ℝ)^2*a*d/4 := by
  simp only [ceiling_eq ha,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,abs_sum]
  ring

theorem above_four (hN : 10 ≤ N) {C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ}
    (hc : C.PosSemidef) (h : ∀ i j, C i j ≤ ceiling (1/N) d i j) : d ≤ 7/2 := by
  let f (i : Fin (2*N)) : Fin (N^2) := ⟨i.val,by have := i.isLt;nlinarith⟩
  have hg := (hc.submatrix f).dotProduct_mulVec_nonneg (fun _ => (1:ℝ))
  simp only [dotProduct,Pi.star_apply,star_trivial,Matrix.mulVec,Matrix.submatrix_apply,
    mul_one,one_mul] at hg
  have hu := hg.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => h (f i) (f j))
  have he (i j : Fin (2*N)) : ceiling (1/N) d (f i) (f j) = ceiling (1/N) d i j := by
    simp [ceiling,lag,f,Fin.val_inj]
  simp only [he] at hu
  rw [ceiling_sum _ (by positivity)] at hu
  push_cast at hu
  have hn : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  field_simp at hu
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (N:ℝ)^2 by positivity)
  nlinarith [show (100:ℝ) ≤ (N:ℝ)^2 by nlinarith]

theorem sdp_upper (hN : 10 ≤ N) : D N ≤ 7/2 := by
  apply csSup_le (show {d | SDP N d}.Nonempty from ⟨_,sdp_zero N⟩)
  intro d hd
  obtain ⟨_,C,hC,h⟩ := sdp_iff.mp hd
  exact above_four hN hC h

theorem gram_bdd {C : Matrix (Fin m) (Fin m) ℝ} (hc : C.PosSemidef)
    (hd : ∀ i, C i i ≤ 2) (i j : Fin m) : C i j ∈ Set.Icc (-2:ℝ) 2 := by
  have hh := hc.isHermitian.apply i j
  simp only [star_trivial] at hh
  have hp := hc.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hc.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial,Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,
    single_dotProduct,Matrix.mulVec_single_one,Pi.add_apply,Pi.sub_apply,col_apply,one_mul] at hp hm
  constructor <;> linarith [hd i,hd j]

theorem sdp_max (hN : 10 ≤ N) : SDP N (D N) := by
  obtain ⟨d,_,ht,hd⟩ := exists_seq_tendsto_sSup
    (show {d | SDP N d}.Nonempty from ⟨_,sdp_zero N⟩)
    (show BddAbove {d | SDP N d} from ⟨4,fun _ hd => hd.1.2⟩)
  choose C hc he using fun n => (sdp_iff.mp (hd n)).2
  let A : Set (Fin (N^2) → Fin (N^2) → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-2:ℝ) 2
  have ha : IsCompact A := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hA (n : ℕ) : (fun i j => C n i j) ∈ A := by
    intro i _ j _
    apply gram_bdd (hc n) _ i j
    intro k
    apply (he n k k).trans
    rw [ceiling_eq (by positivity),ite_eq_left rfl,sub_self,abs_zero,mul_zero,add_zero]
    have hp : (10:ℝ) ≤ N := by exact_mod_cast hN
    have hu : 1/(N:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hn := (sdp_iff.mp (hd n)).1.1
    nlinarith [show 0 ≤ 1/(N:ℝ) by positivity]
  obtain ⟨B,_,ψ,hψ,hlim⟩ := ha.tendsto_subseq hA
  have hh (i j : Fin (N^2)) : Tendsto (fun n => C (ψ n) i j) atTop (𝓝 (B i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j
  have hm : Tendsto (fun n => C (ψ n)) atTop (𝓝 (Matrix.of B)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hh i j
  apply sdp_iff.mpr
  refine ⟨⟨D_nonneg _,(sdp_upper hN).trans (by norm_num)⟩,Matrix.of B,
    isClosed_setOfPred_posSemidef.mem_of_tendsto hm
      (Eventually.of_forall fun n => hc _),fun i j => ?_⟩
  refine le_of_tendsto_of_tendsto (hh i j) ?_ (Eventually.of_forall fun n => he (ψ n) i j)
  have ht' : Tendsto (fun n => d (ψ n)) atTop (𝓝 (D N)) := ht.comp hψ.tendsto_atTop
  unfold ceiling
  exact ((((ht'.const_sub _).const_mul _).div_const _).const_add _)

theorem profile_le (ha : 0 < a) (d : ℝ) (i j : Fin m) :
    cost (profile a (lag a i j)) ≤ 4*a*ceiling a d i j + a^2*d := by
  have he : profile a (lag a i j) 0 = a * (if i = j then 1 else 0) := by
    rw [profile_zero]
    split
    · subst j; simp [lag,ha.le]
    · rw [max_eq_right (sub_nonpos.mpr (lag_lower ha.le _ _ ‹_›)),mul_zero]
  rw [cost,he,ceiling]
  linarith only [profile_moment ha.le (lag a i j)]

theorem Witness.mix_bound {Y : Fin m → Fin m → ℝ} (ha : 0 < a)
    (h : Witness (ceiling a d) Y) : cost (mix a Y) ≤ (∑ i, ∑ j, Y i j) * a^2*d := by
  have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*a by positivity) h.bound
  apply le_trans _ (add_le_of_nonpos_left hm)
  rw [cost,mix_moment]
  simp only [mix,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hh := mul_le_mul_of_nonneg_left (profile_le ha d i j) (h.pos i j)
  unfold cost at hh
  linarith only [hh]

theorem Witness.toDual {Y : Fin m → Fin m → ℝ} (ha : 0 < a)
    (h : Witness (ceiling a d) Y) : ∃ c, dualC c ∧ c ≤ d := by
  let b := (∑ i, ∑ j, Y i j) * a^2
  have hb : 0 < b := mul_pos h.mass (by positivity)
  have hf := mix_kernel a Y
  have hk := hf.scale b⁻¹
  refine ⟨_,⟨_,_,⟨hk.toPair,?_,?_,?_,moment_compact hk.cont hk.supp⟩,rfl,hk.supp⟩,?_⟩
  · intro x
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (h.pos i j) (profile_pos _ _ _))
  · intro w
    exact mul_nonneg (by positivity) (trigon_pos h.quad _ _)
  · rw [integral_const_mul,mix_mass ha.le]
    exact inv_mul_cancel₀ hb.ne'
  · have he : cost (fun x => b⁻¹ * mix a Y x) = b⁻¹ * cost (mix a Y) := by
      unfold cost moment
      simp_rw [mul_left_comm (abs _) b⁻¹,integral_const_mul]
      ring
    rw [he,inv_mul_le_iff₀ hb]
    exact h.mix_bound ha

theorem dualC_lower : BddBelow {d | dualC d} := by
  apply dual_lower.mono
  rintro _ ⟨f,F,h,rfl,_⟩
  exact ⟨f,F,h,rfl⟩

theorem dual_upper (hN : 10 ≤ N) : sInf {d | dualC d} ≤ D N := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  have h : ceiling (m := N^2) (1/N) d ∉ strictCone _ := by
    rintro ⟨C,hC,h⟩
    have hh := fun i j => (h i j).le
    have hu := above_four hN hC hh
    exact hd.not_ge (sdp_le (sdp_iff.mpr ⟨⟨(D_nonneg _).trans hd.le,by linarith⟩,C,hC,hh⟩))
  obtain ⟨Y,hY⟩ := separate h
  have hpos : 0 < N := by omega
  obtain ⟨c,hc,h⟩ := hY.toDual (by positivity)
  exact (csInf_le dualC_lower hc).trans h
