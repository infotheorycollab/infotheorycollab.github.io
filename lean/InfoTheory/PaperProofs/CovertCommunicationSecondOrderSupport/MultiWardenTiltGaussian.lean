import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenTiltLimit

/-! Theorem 1, Step 3, Case A. The characteristic function of the
normalized warden score under the tilted product law. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem projection_bound (G : Z → E) (t : E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ProbDist Z) (z : Z),
      |⟪t,G z - ∑ a, R.pmf a • G a⟫_ℝ| ≤ B := by
  let f := fun z => |⟪t,G z⟫_ℝ|
  let B := ∑ z, f z
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hf (z) : f z ≤ B := single_le_sum (f := f) (fun _ _ => abs_nonneg _) (mem_univ z)
  refine ⟨B+B,add_nonneg hb hb,?_⟩
  intro R z
  rw [inner_sub_right,inner_sum]
  refine (abs_sub _ _).trans (add_le_add (hf z) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, R.pmf a * B := by
      refine sum_le_sum fun a _ => ?_
      rw [real_inner_smul_right,abs_mul,abs_of_nonneg (R.nonneg a)]
      exact mul_le_mul_of_nonneg_left (hf a) (R.nonneg a)
    _ = B := by rw [← sum_mul,R.sum_one,one_mul]

theorem multiWarden_iid_char (R : ℕ → ProbDist Z) (G : Z → E) (t : E)
    {m v : ℝ} (hm : Tendsto (fun n : ℕ => √(n:ℝ) * finiteMean (R n) (fun z => ⟪t,G z⟫_ℝ))
      atTop (𝓝 m)) (hv : Tendsto (fun n => multiWardenCov (R n) G t t) atTop (𝓝 v)) :
    Tendsto (fun n => multiWardenCF (iidDist (R n) n) (multiWardenScore G) t) atTop
      (𝓝 (Complex.exp ((-(v/2) : ℝ) : ℂ) * Complex.exp ((m:ℂ) * Complex.I))) := by
  obtain ⟨B,hB,hb⟩ := projection_bound G t
  let N := fun n => iidDist (R n) n
  let S := fun n => (multiWardenScore G : (Fin n → Z) → E)
  let M := fun n => ⟪t,∑ z, (N n).pmf z • S n z⟫_ℝ
  let V := fun n => multiWardenCov (R n) G t t
  let φ := fun y : ℝ => Complex.exp ((-(y/2) : ℝ) : ℂ)
  let ψ := fun y : ℝ => Complex.exp ((y:ℂ) * Complex.I)
  have hM : Tendsto M atTop (𝓝 m) := by
    apply hm.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he := (multiWardenScore_moments (fun _ : Fin n => R n) G hn (B := ∑ z, ‖G z‖^2)
      (fun z => single_le_sum (f := fun a => ‖G a‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ z))).1
    change _ = ⟪t,∑ z, (trueWordLaw (fun _ : Fin n => R n)).pmf z • multiWardenScore G z⟫_ℝ
    rw [he,real_inner_smul_right,inner_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      inner_sum]
    simp only [real_inner_smul_right,finiteMean]
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hs := Real.sqrt_pos.mpr hp
    rw [← mul_assoc,inv_mul_eq_div,show (n:ℝ)/√(n:ℝ) = √(n:ℝ) by
      rw [div_eq_iff hs.ne',← sq,Real.sq_sqrt hp.le]]
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hφ : Tendsto (fun n => φ (V n)) atTop (𝓝 (φ v)) :=
    (show ContinuousAt φ v by unfold φ; fun_prop).tendsto.comp hv
  have hC : Tendsto (fun n => multiWardenChar (N n) (S n) t) atTop (𝓝 (φ v)) := by
    apply hφ.congr_dist
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := 2*B^3)).div_atTop ht) (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop B)] with n hn hbn
    have h := multiWardenScore_char (fun _ : Fin n => R n) G t hn hB hbn (fun _ => hb (R n))
    have he : multiWardenCov (N n) (S n) t t = V n := by
      change multiWardenCov (trueWordLaw (fun _ : Fin n => R n)) (multiWardenScore G) t t = _
      rw [multiWardenScore_cov _ _ hn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by positivity)]
    rw [dist_comm,dist_eq_norm]
    unfold φ
    rw [← he]
    exact h
  have hψ : Tendsto (fun n => ψ (M n)) atTop (𝓝 (ψ m)) :=
    (show ContinuousAt ψ m by unfold ψ; fun_prop).tendsto.comp hM
  exact (hC.mul hψ).congr fun n => (multiWardenCF_factor (N n) (S n) t).symm

theorem multiWardenTilt_gaussian [DecidableEq Z] (Q : ProbDist Z)
    (g t : EuclideanSpace ℝ Z) (s : ℝ) :
    let G := multiWardenEval Q
    let T := fun n => iidDist (multiWardenTilt Q (multiWardenTiltScore Q g s n)) n
    Tendsto (fun n => multiWardenCF (T n) (multiWardenScore G) t) atTop
      (𝓝 (Complex.exp ((-(multiWardenCov Q G t t/2) : ℝ) : ℂ) *
        Complex.exp (((s * multiWardenCov Q G t g : ℝ) : ℂ) * Complex.I))) := by
  intro G T
  exact multiWarden_iid_char (fun n => multiWardenTilt Q (multiWardenTiltScore Q g s n)) G t
    (multiWardenTilt_projected Q g t s)
    (multiWardenTilt_cov_limit Q (fun z => s * ⟪g,G z⟫_ℝ) G t)

end

open Lean in
run_cmd do
  for decl in [``projection_bound, ``multiWarden_iid_char, ``multiWardenTilt_gaussian] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
