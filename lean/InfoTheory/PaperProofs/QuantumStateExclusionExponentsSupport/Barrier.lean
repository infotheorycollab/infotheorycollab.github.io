module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Local

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] {n : ℕ}
variable {M : X → Op J}

def repeatMeasure (n : ℕ) (M : X → Op J) (y : Fin n → X) := multi (M ∘ y)

omit [Fintype J] [DecidableEq J] in
theorem repeat_mix (n : ℕ) (M : X → Op J) (s : X → ℝ) :
    mixOp (mass s) (repeatMeasure n M) = tensor n (mixOp s M) := by
  ext i j
  simp only [mixOp,mass,repeatMeasure,multi,Function.comp_apply,tensor,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,of_apply,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => X)
    fun k x => (s x : ℂ) * M x (i k) (j k)).symm

theorem repeat_measure (h : M ∈ fullPOVM X J) (n : ℕ) :
    repeatMeasure n M ∈ fullPOVM (Fin n → X) (Fin n → J) := by
  constructor
  · intro y
    let F k := CFC.sqrt (M (y k))
    have he : repeatMeasure n M y = (multi F)ᴴ * multi F := by
      have hk : (multi F)ᴴ = multi F := by
        ext j l
        simp only [multi,conjTranspose_apply,of_apply,star_prod]
        exact prod_congr rfl fun k _ => congrArg (fun B : Op J => B (j k) (l k))
          (sqrt_adj (M (y k)))
      rw [hk,multi_mul]
      exact congrArg multi (funext fun k => (CFC.sqrt_mul_sqrt_self _ (h.1 (y k)).nonneg).symm)
    rw [he]
    exact posSemidef_conjTranspose_mul_self _
  · simpa [mixOp,mass,h.2,tensor_one] using repeat_mix n M (fun _ => 1)

def failTest [DecidableEq X] (a : X) (x : X) : ℝ := if x = a then 2 else -1
def failure [DecidableEq X] (a : X) (y : Fin n → X) : ℝ :=
  if total (failTest a) y ≤ 0 then 1 else 0

theorem failure_cover (y : Fin n → Fin 3) : 1 ≤ ∑ a, failure a y := by
  have hz : ∑ a, total (failTest a) y = 0 := by
    rw [show ∑ a, total (failTest a) y = ∑ k, ∑ a, failTest a (y k) from sum_comm]
    exact sum_eq_zero fun k _ => by generalize y k = i; fin_cases i <;> norm_num [Fin.sum_univ_succ,failTest]
  obtain ⟨a,ha⟩ : ∃ a, total (failTest a) y ≤ 0 := by
    by_contra! hf
    exact (sum_pos (fun a _ => hf a) univ_nonempty).ne' hz
  exact (show 1 = failure a y by simp [failure,ha]).le.trans
    (single_le_sum (f := fun b => failure b y) (fun b _ => by unfold failure; split <;> norm_num) (mem_univ a))

variable [DecidableEq X]
theorem failure_bound (h : M ∈ fullPOVM X J) (a : X) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    mixOp (failure a) (repeatMeasure n M) ≤
      tensor n (mixOp (fun x => exp (-t * failTest a x)) M) := by
  rw [← repeat_mix]
  refine sum_le_sum fun y _ => Matrix.le_iff.mpr ?_
  rw [← sub_smul,← Complex.ofReal_sub]
  refine ((repeat_measure h n).1 y).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
  rw [mass,← Real.exp_sum,← Finset.mul_sum]
  unfold failure
  split
  · exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by assumption))
  · exact (exp_pos _).le

theorem failure_floor {M : Fin 3 → Op J} (h : M ∈ fullPOVM (Fin 3) J)
    (v : (Fin n → J) → ℂ) :
    sizeSq v ≤ ∑ a, Q (mixOp (failure a) (repeatMeasure n M)) v := by
  simp_rw [mixQ]
  rw [sum_comm,sizeSq,← (repeat_measure h n).2,Q_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  exact le_mul_of_one_le_left (Q_nonneg ((repeat_measure h n).1 y) _) (failure_cover y)

theorem failure_effect (h : M ∈ fullPOVM X J) (a : X) (n : ℕ) :
    (mixOp (failure a) (repeatMeasure n M)).PosSemidef ∧
    mixOp (failure a) (repeatMeasure n M) ≤ 1 := by
  have hm := repeat_measure h n
  constructor
  · exact (sum_nonneg fun y _ => ((hm.1 y).smul (Complex.zero_le_real.mpr (by
      unfold failure; split <;> norm_num))).nonneg).posSemidef
  · conv_rhs => rw [← hm.2]
    exact sum_le_sum fun y _ => by
      unfold failure
      split <;> simp [(hm.1 y).nonneg]

theorem pairing_sq (v u : J → ℂ) : (pairing v u)^2 ≤ sizeSq v * sizeSq u := by
  have h := ket_cauchy v u
  rw [Q,ket_quad,Complex.ofReal_re] at h
  exact (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))).trans h

theorem score_leakage {F : Op J} (hf : F.PosSemidef) (hle : F ≤ 1) {v u : J → ℂ}
    (hv : sizeSq v = 1) {ε : ℝ} (hp : 0 ≤ ε) (hu : Q F u ≤ ε^2) :
    Q F v ≤ sizeSq (v-u) + 2*ε := by
  have he := square_expand hf.isHermitian v u 1
  simp only [Complex.ofReal_one,one_smul] at he
  have h := pairing_sq v (F *ᵥ u)
  rw [hv,one_mul] at h
  have h' := h.trans ((effect_square hf hle u).trans hu)
  have h'' := (le_abs_self _).trans ((sq_le_sq.mp h').trans_eq (abs_of_nonneg hp))
  have hh : Q F (v-u) ≤ sizeSq (v-u) := Q_mono hle _
  linarith [Q_nonneg hf u]

theorem observed_barrier {M : Fin 3 → Op J} (h : M ∈ fullPOVM (Fin 3) J)
    {v : (Fin n → J) → ℂ} (hv : sizeSq v = 1)
    {t ε r : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ ε)
    (hw : ∀ a : Fin 3, ∃ u, sizeSq (v-u) = 1-r ∧
      Q (tensor n (mixOp (fun x => exp (-t * failTest a x)) M)) u ≤ ε^2) :
    r ≤ 2/3 + 2*ε := by
  have H := failure_floor h v
  rw [hv] at H
  have le : 1 ≤ ∑ _ : Fin 3, (1-r+2*ε) := by
    refine H.trans (sum_le_sum fun a _ => ?_)
    obtain ⟨u,hu,he⟩ := hw a
    rw [← hu]
    exact score_leakage (failure_effect h a n).1 (failure_effect h a n).2 hv hp
      ((Q_mono (failure_bound h a ht n) u).trans he)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at le
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
