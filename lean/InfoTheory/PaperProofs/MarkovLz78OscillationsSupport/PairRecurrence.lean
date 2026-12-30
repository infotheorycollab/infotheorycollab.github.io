module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

/-! Extraction of a largest exponential amplitude from a common
integer recurrence. Factor the shift polynomial into distinct roots
and peel off the linear factors one by one. -/

public noncomputable section

open Filter Polynomial
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations.PairRecurrence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def shift : Module.End ℂ (ℕ → E) where
  toFun x n := x (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_pow (k : ℕ) (x : ℕ → E) (n : ℕ) :
    (shift^k) x n = x (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (shift^k) x (n+1) = _
    rw [ih];congr 1;omega

private def annihilator (R : Finset ℂ) := ∏ a ∈ R, (X - C a)

private theorem decompose (R : Finset ℂ) (x : ℕ → E)
    (h : aeval shift (annihilator R) x = 0) :
    ∃ v : ℂ → E, ∀ n : ℕ, x n = ∑ a ∈ R, a^n • v a := by
  classical
  induction R using Finset.induction_on generalizing x with
  | empty =>
    simp [annihilator] at h
    exact ⟨0,by simp [h]⟩
  | @insert a R ha ih =>
    have he : annihilator (insert a R) = annihilator R * (X - C a) := by
      rw [annihilator,Finset.prod_insert ha,mul_comm];rfl
    let y := fun n => x (n+1) - a • x n
    have hy : aeval shift (annihilator R) y = 0 := by
      rw [he,map_mul,map_sub,aeval_X,aeval_C,mul_apply_eq_comp] at h
      exact h
    obtain ⟨v,hv⟩ := ih y hy
    let w := fun b => (b-a)⁻¹ • v b
    let f (n : ℕ) := ∑ b ∈ R, b^n • w b
    have hf (n) : f (n+1) - a • f n = y n := by
      rw [hv]
      unfold f
      rw [Finset.smul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b - a ≠ 0 := sub_ne_zero.mpr fun h => ha (h ▸ hb)
      rw [pow_succ,mul_smul,smul_comm a,← smul_sub,← sub_smul]
      simp [w,smul_inv_smul₀ hne]
    let c := x 0 - f 0
    have hh (n : ℕ) : x n - f n = a^n • c := by
      induction n with
      | zero => simp [c]
      | succ n ih =>
        rw [pow_succ',mul_smul,← ih,smul_sub]
        have he := hf n
        unfold y at he
        exact sub_eq_sub_iff_sub_eq_sub.mp he.symm
    refine ⟨fun b => if b = a then c else w b, fun n => ?_⟩
    simp only [Finset.sum_insert ha,ite_true]
    have hs : (∑ b ∈ R, b^n • (if b = a then c else w b)) = f n :=
      Finset.sum_congr rfl fun b hb => by simp [show b ≠ a from fun h => ha (h ▸ hb)]
    rw [hs,← hh,sub_add_cancel]


/-- Clear the denominators once. On mapping to the complex numbers this
polynomial has distinct roots, so no polynomial prefactors occur. -/
private theorem exists_annihilator {Q : ℝ} (hQ : IsAlgebraic ℚ Q) :
    ∃ P : ℤ[X], aeval Q P = 0 ∧ ∃ (a : ℂ) (R : Finset ℂ), a ≠ 0 ∧
      P.map (algebraMap ℤ ℂ) = C a * annihilator R := by
  classical
  let p := minpoly ℚ Q
  have hi := hQ.isIntegral
  let q := p.map (algebraMap ℚ ℂ)
  have hm : q.Monic := (minpoly.monic hi).map _
  have hs : q.Separable := (separable_map _).mpr (minpoly.irreducible hi).separable
  let R : Finset ℂ := ⟨q.roots,nodup_roots hs⟩
  have he : q = annihilator R := (IsAlgClosed.splits q).eq_prod_roots_of_monic hm
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  have hh : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine ⟨_,IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) p
    (minpoly.aeval _ _),(b : ℂ),R,by exact_mod_cast hh,?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← Polynomial.map_map,h,← IsScalarTower.algebraMap_smul ℚ b p,
    Polynomial.map_smul,Polynomial.smul_eq_C_mul,← he]
  simp [q]

private theorem recurrence_decomposition {P : ℤ[X]} {a : ℂ} {R : Finset ℂ} (ha : a ≠ 0)
    (he : P.map (algebraMap ℤ ℂ) = C a * annihilator R)
    {x : ℕ → E} (h : ∀ n : ℕ, ∑ j ∈ Finset.range (P.natDegree+1),
      (P.coeff j : ℂ) • x (n+j) = 0) :
    ∃ v : ℂ → E, ∀ n : ℕ, x n = ∑ a ∈ R, a^n • v a := by
  have hz : aeval shift (P.map (algebraMap ℤ ℂ)) x = 0 := by
    rw [aeval_eq_sum_range,natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    funext n
    simpa only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
      shift_pow,coeff_map,algebraMap_int_eq,eq_intCast,Pi.zero_apply] using h n
  rw [he,map_mul,aeval_C,mul_apply_eq_comp] at hz
  exact decompose R x ((smul_eq_zero.mp (show a • aeval shift (annihilator R) x = 0 from hz)).resolve_left ha)

private theorem active_lt (R : Finset ℂ) (v : ℂ → E) (A : ℝ) (hA : 0 < A)
    (hx : Tendsto (fun n : ℕ => ∑ a ∈ R, (a / (A : ℂ))^n • v a) atTop (𝓝 0))
    (a : ℂ) (ha : a ∈ R) (hv : v a ≠ 0) : ‖a‖ < A := by
  classical
  induction h : R.card using Nat.strong_induction_on generalizing R v with
  | ind d ih =>
    by_cases hne : ∃ b ∈ R, b ≠ a
    · obtain ⟨b,hb,hba⟩ := hne
      let f := fun n : ℕ => ∑ c ∈ R, (c / (A : ℂ))^n • v c
      let w := fun c => (c/(A : ℂ)-b/(A : ℂ)) • v c
      have hw (n : ℕ) : f (n+1) - (b/(A : ℂ)) • f n =
          ∑ c ∈ R.erase b, (c / (A : ℂ))^n • w c := by
        unfold f
        rw [Finset.smul_sum,← Finset.sum_sub_distrib,← Finset.add_sum_erase R _ hb]
        rw [pow_succ',mul_smul,sub_self,zero_add]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pow_succ,mul_smul,smul_comm (b/(A : ℂ)),← smul_sub,← sub_smul]
      have ht := (hx.comp (tendsto_add_atTop_nat 1)).sub (hx.const_smul (b/(A : ℂ)))
      rw [smul_zero,sub_zero] at ht
      refine ih (R.erase b).card (h ▸ Finset.card_erase_lt_of_mem hb) (R.erase b) w
        (ht.congr' (Eventually.of_forall hw)) (Finset.mem_erase.mpr ⟨hba.symm,ha⟩) ?_ rfl
      have ha' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
      exact smul_ne_zero (sub_ne_zero.mpr fun he => hba (div_left_inj₀ ha' |>.mp he.symm)) hv
    · have he : R = {a} := by
        ext b
        simp only [Finset.mem_singleton]
        exact ⟨fun hb => Classical.byContradiction fun h => hne ⟨b,hb,h⟩,fun h => h ▸ ha⟩
      rw [he] at hx
      simp only [Finset.sum_singleton] at hx
      by_contra! hge
      have hl : 1 ≤ ‖a / (A : ℂ)‖ := by
        rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hA.le]
        exact (one_le_div hA).mpr hge
      have hn : ‖v a‖ ≤ ‖(0 : E)‖ := ge_of_tendsto' hx.norm fun n => by
        rw [norm_smul,norm_pow];exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hl)
      exact (norm_pos_iff.mpr hv).not_ge (by simpa using hn)

private theorem grouped_lt {R : Finset ℂ} {v : ℂ → E} {A : ℝ} (hA : 0 < A)
    {x : ℕ → E} (he : ∀ n : ℕ, x n = ∑ a ∈ R, a^n • v a)
    (hx : Tendsto (fun n : ℕ => (((A^n)⁻¹ : ℝ) : ℂ) • x n) atTop (𝓝 0))
    (a : ℂ) (ha : a ∈ R) (hv : v a ≠ 0) : ‖a‖ < A := by
  refine active_lt R v A hA (hx.congr' ?_) a ha hv
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [he,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul,Complex.ofReal_inv,Complex.ofReal_pow,div_pow,div_eq_mul_inv,mul_comm]

/-- A bounded sequence tending to zero and annihilated by a squarefree
polynomial has either finite support or a largest surviving modulus. -/
private theorem amplitude {R : Finset ℂ} {v : ℂ → E} {x : ℕ → E}
    (he : ∀ n : ℕ, x n = ∑ a ∈ R, a^n • v a)
    (hx : Tendsto x atTop (𝓝 0)) (hn : ¬ ∀ᶠ n in atTop, x n = 0) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ B ∧ (∀ n : ℕ, ‖x n‖ ≤ B*ρ^n) ∧
      ¬ Tendsto (fun n : ℕ => (((ρ^n)⁻¹ : ℝ) : ℂ) • x n) atTop (𝓝 0) := by
  classical
  let S := R.filter fun a => v a ≠ 0
  have hs : ∃ a ∈ S, a ≠ 0 := by
    by_contra! h
    apply hn
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [he]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases hv : v a = 0
    · simp [hv]
    · rw [h a (Finset.mem_filter.mpr ⟨ha,hv⟩),zero_pow hn.ne',zero_smul]
  obtain ⟨z,hz,hz'⟩ := hs
  obtain ⟨a,ha,hm⟩ := S.exists_max_image (fun b => ‖b‖) ⟨z,hz⟩
  have hp : 0 < ‖a‖ := (norm_pos_iff.mpr hz').trans_le (hm z hz)
  obtain ⟨hr,hv⟩ := Finset.mem_filter.mp ha
  refine ⟨‖a‖,∑ b ∈ R, ‖v b‖,hp,grouped_lt one_pos he (by simpa using hx) a hr hv,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_,fun hh => (lt_irrefl _) (grouped_lt hp he hh a hr hv)⟩
  intro n
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [norm_smul,norm_pow,mul_comm]
  by_cases h : v b = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hm b (Finset.mem_filter.mpr ⟨hb,h⟩)) _)
    (norm_nonneg _)


/-- Any vanishing error sequence satisfying the eventual integer shift
relations at Q has an optimal geometric bound unless eventually zero. -/
theorem exists_optimal_rate {Q : ℝ} (hQ : IsAlgebraic ℚ Q)
    {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0)) (hn : ¬ ∀ᶠ n in atTop, x n = 0)
    (hrec : ∀ P : ℤ[X], aeval Q P = 0 → ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.range (P.natDegree+1), (P.coeff j : ℂ) • x (n+j) = 0) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ B ∧ (∀ᶠ n : ℕ in atTop, ‖x n‖ ≤ B*ρ^n) ∧
      ¬ Tendsto (fun n : ℕ => (((ρ^n)⁻¹ : ℝ) : ℂ) • x n) atTop (𝓝 0) := by
  obtain ⟨P,hP,a,R,ha,he⟩ := exists_annihilator hQ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hrec P hP)
  let y := fun n => x (N+n)
  have ht : Tendsto (fun n => N+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left _ _) tendsto_id
  obtain ⟨v,hv⟩ := recurrence_decomposition ha he (x := y) (by
    intro n
    simpa only [y,add_assoc] using hN (N+n) (Nat.le_add_right _ _))
  have hn' : ¬ ∀ᶠ n in atTop, y n = 0 := by
    intro hh
    obtain ⟨M,hM⟩ := eventually_atTop.1 hh
    apply hn
    filter_upwards [eventually_ge_atTop (N+M)] with n h
    simpa only [y,Nat.add_sub_of_le (show N ≤ n by omega)] using hM (n-N) (by omega)
  obtain ⟨ρ,B,hρ,hρ',hB,hb,hnot⟩ := amplitude hv (hx.comp ht) hn'
  refine ⟨ρ,B / ρ^N,hρ,hρ',by positivity,?_,?_⟩
  · filter_upwards [eventually_ge_atTop N] with n h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,← mul_assoc,div_mul_cancel₀ _ (pow_pos hρ N).ne']
    exact hb j
  · intro hh
    apply hnot
    have hlim := (hh.comp ht).const_smul ((ρ^N : ℝ) : ℂ)
    rw [smul_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,pow_add,Complex.ofReal_inv,Complex.ofReal_mul,smul_smul,y]
    have hz := Complex.ofReal_ne_zero.mpr (pow_pos hρ N).ne'
    rw [mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hz,mul_one]


/-! ## Rationality of the ratios after exact cancellation -/

open Matrix

variable {s : ℕ}

private theorem rational_kernel (A : Matrix (Fin s) (Fin s) ℚ)
    {r : Fin s → ℝ} (hr : r ≠ 0) (he : ∀ i, r i = ∑ j, (A i j : ℝ) * r j) :
    ∃ v : Fin s → ℚ, v ≠ 0 ∧ ∀ i, (v i : ℝ) = ∑ j, (A i j : ℝ) * (v j : ℝ) := by
  let f := Rat.castHom ℝ
  have h : (1-A).det = 0 := by
    apply f.injective
    rw [f.map_det,map_zero,map_sub,map_one]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨r,hr,?_⟩
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
    exact funext he
  obtain ⟨v,hv,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hh
  refine ⟨v,hv,fun i => ?_⟩
  simpa [Matrix.mulVec,dotProduct] using congrArg (fun y : Fin s → ℚ => (y i : ℝ)) hh

private theorem proportional (A : Matrix (Fin s) (Fin s) ℚ)
    (ha : ∀ i j, 0 < (A i j : ℝ))
    {r : Fin s → ℝ} (hr : ∀ i, 0 < r i) (he : ∀ i, r i = ∑ j, (A i j : ℝ) * r j)
    {v : Fin s → ℚ} (hv : v ≠ 0) (hh : ∀ i, (v i : ℝ) = ∑ j, (A i j : ℝ) * (v j : ℝ)) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ i, (v i : ℝ) = a * r i := by
  obtain ⟨l,hl⟩ : ∃ l, v l ≠ 0 := by by_contra! hn; exact hv (funext hn)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => (v j : ℝ)/r j)
    ⟨l,Finset.mem_univ _⟩
  let a := (v i : ℝ) / r i
  have hle (j) : (v j : ℝ) ≤ a * r j := (div_le_iff₀ (hr j)).mp (hi j (Finset.mem_univ _))
  have hEq (j) : (v j : ℝ) = a*r j := by
    by_contra hn
    have hlt : ∑ k, (A i k : ℝ) * (v k : ℝ) < ∑ k, (A i k : ℝ) * (a*r k) :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (ha i k).le)
        ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left ((hle j).lt_of_ne hn) (ha i j)⟩
    simp_rw [mul_left_comm _ a] at hlt
    rw [← Finset.mul_sum,← he i,← hh i] at hlt
    exact hlt.ne (div_mul_cancel₀ _ (hr i).ne').symm
  refine ⟨a,?_,hEq⟩
  intro ha
  exact hl (Rat.cast_eq_zero.mp ((hEq l).trans (by rw [ha,zero_mul])))

/-- A positive real eigenvector of a positive rational matrix at eigenvalue
one is a scalar multiple of a strictly positive integral eigenvector. -/
theorem positive_integral_ray {A : Matrix (Fin s) (Fin s) ℚ}
    (ha : ∀ i j, 0 < (A i j : ℝ)) (hs : 0 < s)
    {r : Fin s → ℝ} (hr : ∀ i, 0 < r i) (he : ∀ i, r i = ∑ j, (A i j : ℝ) * r j) :
    ∃ u : Fin s → ℕ, (∀ i, 0 < u i) ∧ (∀ i, (u i : ℚ) = ∑ j, A i j * (u j : ℚ)) ∧
      ∀ i j, r i / r j = (u i : ℝ) / (u j : ℝ) := by
  have hr' : r ≠ 0 := fun h => (hr ⟨0,hs⟩).ne' (congrFun h _)
  obtain ⟨v,hv,hh⟩ := rational_kernel A hr' he
  obtain ⟨a,ha',heq⟩ := proportional A ha hr he hv hh
  let D := ∏ j, (v j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (v j).den_pos
  let c := (D : ℝ) * |a|
  have hc : 0 < c := mul_pos (by exact_mod_cast hD) (abs_pos.mpr ha')
  have hu (i) : ∃ k : ℕ, (k : ℝ) = c * r i := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i)
    refine ⟨(v i).num.natAbs*k,?_⟩
    have hh : c * r i = (D : ℝ) * |(v i : ℝ)| := by
      rw [heq,abs_mul,abs_of_pos (hr i),← mul_assoc]
    rw [hh,show D = (v i).den * k from hk,Rat.cast_def,abs_div,
      abs_of_pos (show 0 < ((v i).den : ℝ) by exact_mod_cast (v i).den_pos)]
    have hn : ((v i).den : ℝ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    push_cast
    field_simp
    rw [← Int.cast_abs,← Nat.cast_natAbs,mul_comm]
  choose u hu' using hu
  refine ⟨u,fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · exact_mod_cast (hu' i).trans_gt (mul_pos hc (hr i))
  · apply Rat.cast_injective (α := ℝ)
    push_cast
    simp_rw [hu',mul_left_comm _ c,← Finset.mul_sum,← he]
  · rw [hu',hu',mul_div_mul_left _ _ hc.ne']

end InfoTheory.PaperProofs.MarkovLz78Oscillations.PairRecurrence
