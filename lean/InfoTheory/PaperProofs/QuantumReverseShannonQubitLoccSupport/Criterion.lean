import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Frame
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Compactness of `C(N)`, and the isotropic element `t(N) I ∈ C(N)`
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

variable {D R : Type} [Fintype D] [Fintype R]

/-! ### Carathéodory for cones -/

theorem cone_carath {E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] (T : Set E)
    (hT : ∀ c : ℝ, 0 ≤ c → ∀ z ∈ T, c • z ∈ T) (h0 : (0 : E) ∈ T) {ι : Type} [Fintype ι]
    (z : ι → E) (hz : ∀ i, z i ∈ T) :
    ∃ z' : Fin (Module.finrank ℝ E + 1) → E, (∀ j, z' j ∈ T) ∧ ∑ j, z' j = ∑ i, z i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 0, fun _ => h0, by simp⟩
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hx : ∑ i, z i ∈ convexHull ℝ T := by
    have : ∑ i, z i = ∑ i : ι, (1 / (Fintype.card ι : ℝ)) • ((Fintype.card ι : ℝ) • z i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, one_div_mul_cancel hn.ne', one_smul]
    rw [this]
    refine (convex_convexHull ℝ T).sum_mem (fun _ _ => by positivity) ?_
      fun i _ => subset_convexHull ℝ T (hT _ hn.le _ (hz i))
    simp [hn.ne']
  obtain ⟨κ, _, z1, w, hr, ha, hw, -, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card κ ≤ Module.finrank ℝ E + 1 :=
    ha.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℝ E + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend e (fun k => w k • z1 k) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact hT _ (hw k).le _ (hr ⟨k, rfl⟩)
    · rw [Function.extend_apply' _ _ _ hj]; exact h0
  · rw [← hx']
    refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; rfl
    · rw [e.injective.extend_apply]

instance finMat {A B : Type} [Fintype A] [Fintype B] : Module.Finite ℝ (Matrix A B ℂ) :=
  inferInstanceAs (Module.Finite ℝ (A → B → ℂ))

/-- A uniform length for framed Kraus representations. -/
noncomputable def len (D : Type) [Fintype D] : ℕ :=
  Module.finrank ℝ (Matrix (Fin 2 × D) (Fin 2 × D) ℂ × Matrix (Fin 2) (Fin 2) ℂ) + 1

/-- Every element of `C(N)` is realized with the uniform length. -/
theorem effSet_bounded_length {N : Chan (Fin 2) D} {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : Y ∈ effSet N) : ∃ w : Fin (len D) → Dat D, (∀ i, Ortho (w i)) ∧
      SameFam N.K (fun i => op (w i)) ∧ Y = ∑ i, out (w i).2.2.2 := by
  obtain ⟨ι, _, w, hw, hs', rfl⟩ := hY
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exfalso
    have := effSet_complete hw hs'
    simp at this
  let T : Set (Matrix (Fin 2 × D) (Fin 2 × D) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :=
    {z | ∃ w : Dat D, Ortho w ∧ z = (proj (op w)ᵀ, out w.2.2.2)}
  have hT : ∀ c : ℝ, 0 ≤ c → ∀ z ∈ T, c • z ∈ T := by
    rintro c hc _ ⟨w, hw, rfl⟩
    refine ⟨w.scale (Real.sqrt c), hw, ?_⟩
    rw [proj_op_scale, out_scale, Real.sq_sqrt hc]
    ext <;> simp
  have h0 : (0 : Matrix (Fin 2 × D) (Fin 2 × D) ℂ × Matrix (Fin 2) (Fin 2) ℂ) ∈ T := by
    have := hT 0 le_rfl _ ⟨w i₀, hw i₀, rfl⟩
    rwa [zero_smul] at this
  obtain ⟨z', hz', hsum⟩ := cone_carath T hT h0
    (fun i => (proj (op (w i))ᵀ, out (w i).2.2.2)) fun i => ⟨w i, hw i, rfl⟩
  choose u hu hu' using hz'
  refine ⟨u, hu, ?_, ?_⟩
  · unfold SameFam at *
    rw [hs']
    have := congrArg Prod.fst hsum
    rw [Prod.fst_sum, Prod.fst_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hu' j]
  · have := congrArg Prod.snd hsum
    rw [Prod.snd_sum, Prod.snd_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hu' j]

/-! ### Compactness -/

/-- The compact set of complete framed families of length `m`. -/
def Frames (D : Type) [Fintype D] (m : ℕ) : Set (Fin m → Dat D) :=
  {w | (∀ i, Ortho (w i)) ∧ ∑ i, out (w i).2.2.1 + ∑ i, out (w i).2.2.2 = 1}

theorem continuous_out : Continuous fun a : Fin 2 → ℂ => out a := by
  unfold out
  exact continuous_matrix fun i j => by fun_prop

theorem continuous_op : Continuous fun w : Dat D => op w := by
  unfold op
  exact continuous_matrix fun i j => by fun_prop

theorem continuous_proj {A B : Type} : Continuous fun M : Matrix A B ℂ => proj M := by
  unfold proj
  exact continuous_matrix fun i j => by
    exact (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _).star

theorem norm_le_one_of_hv {A : Type} [Fintype A] {x : A → ℂ} (h : hv x = 1) (a : A) :
    ‖x a‖ ≤ 1 := by
  have : ‖x a‖ ^ 2 ≤ 1 := by
    rw [← h]; exact Finset.single_le_sum (f := fun a => ‖x a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

theorem isCompact_frames (m : ℕ) : IsCompact (Frames D m) := by
  refine (isCompact_closedBall (0 : Fin m → Dat D) 1).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {w : Fin m → Dat D | ∀ i, Ortho (w i)} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun i => ?_
      unfold Ortho dotProduct
      refine IsClosed.and (isClosed_eq (by fun_prop) continuous_const)
        (IsClosed.and (isClosed_eq (by fun_prop) continuous_const)
          (isClosed_eq (by fun_prop) continuous_const))
    refine h1.inter (isClosed_eq ?_ continuous_const)
    refine (continuous_finsetSum _ fun i _ => continuous_out.comp (by fun_prop)).add
      (continuous_finsetSum _ fun i _ => continuous_out.comp (by fun_prop))
  · rintro w ⟨hw, hc⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hb : ∀ x : D → ℂ, star x ⬝ᵥ x = 1 → ‖x‖ ≤ 1 := fun x hx => by
      rw [star_dot_self] at hx
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact norm_le_one_of_hv (by exact_mod_cast hx)
    have ha : ∀ a : Fin 2, ∑ i, ‖(w i).2.2.1 a‖ ^ 2 + ∑ i, ‖(w i).2.2.2 a‖ ^ 2 = 1 := fun a => by
      have := congrFun (congrFun hc a) a
      simp only [Matrix.add_apply, Matrix.sum_apply, out, Matrix.of_apply, Matrix.one_apply_eq,
        RCLike.star_def, Complex.mul_conj'] at this
      exact_mod_cast this
    have ha0 : ‖(w i).2.2.1‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro a
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [← ha a]
      exact (Finset.single_le_sum (f := fun i => ‖(w i).2.2.1 a‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have ha1 : ‖(w i).2.2.2‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro a
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [← ha a]
      exact (Finset.single_le_sum (f := fun i => ‖(w i).2.2.2 a‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact norm_prod_le_iff.2 ⟨hb _ (hw i).1, norm_prod_le_iff.2 ⟨hb _ (hw i).2.1,
      norm_prod_le_iff.2 ⟨ha0, ha1⟩⟩⟩

/-- **Lemma 1.** `C(N)` is compact. -/
theorem effSet_isCompact (N : Chan (Fin 2) D) : IsCompact (effSet N) := by
  have hc : IsCompact (Frames D (len D) ∩ {w | N.choi = ∑ i, proj (op (w i))ᵀ}) := by
    refine (isCompact_frames _).inter_right (isClosed_eq continuous_const ?_)
    refine continuous_finsetSum _ fun i _ => continuous_proj.comp ?_
    exact (continuous_op.comp (continuous_apply i)).matrix_transpose
  have : effSet N = (fun w : Fin (len D) → Dat D => ∑ i, out (w i).2.2.2) ''
      (Frames D (len D) ∩ {w | N.choi = ∑ i, proj (op (w i))ᵀ}) := by
    ext Y
    constructor
    · intro hY
      obtain ⟨w, hw, hs', rfl⟩ := effSet_bounded_length hY
      exact ⟨w, ⟨⟨hw, effSet_complete hw hs'⟩, by
        change N.choi = _; rw [N.choi_eq]; exact hs'⟩, rfl⟩
    · rintro ⟨w, ⟨⟨hw, -⟩, hs'⟩, rfl⟩
      refine ⟨_, inferInstance, w, hw, ?_, rfl⟩
      change N.choi = _ at hs'
      rwa [N.choi_eq] at hs'
  rw [this]
  exact hc.image (continuous_finsetSum _ fun i _ => continuous_out.comp (by fun_prop))

/-! ### Bounds on the channel tail -/

variable [DecidableEq D]

theorem ext_isState {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [DecidableEq R] (N : Chan A B) {ρ : Matrix (R × A) (R × A) ℂ} (h : IsState ρ) :
    IsState (N.ext ρ) := by
  obtain ⟨X, hX, h1⟩ := h.ensemble
  rw [hX, ext_sum_proj, ← Fintype.sum_prod_type' (f := fun k i => proj (X k * (N.K i)ᵀ))]
  refine isState_sum ?_
  rw [Fintype.sum_prod_type]
  simp_rw [sum_hs_kraus N.tp]; exact h1

/-- If `s I ∈ C(N)` then every output state has tail roof at most `s`. -/
theorem tailRoof_ext_le [DecidableEq R] {N : Chan (Fin 2) D} {s : ℝ}
    (hs' : ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N)
    {ρ : Matrix (R × Fin 2) (R × Fin 2) ℂ} (h : IsState ρ) : tailRoof (N.ext ρ) ≤ s := by
  obtain ⟨ι, _, w, hw, hfam, hY⟩ := hs'
  obtain ⟨X, hX, h1⟩ := h.ensemble
  have e : N.ext ρ = ∑ p : (R × Fin 2) × ι, proj (X p.1 * (op (w p.2))ᵀ) := by
    rw [hX, ext_sum_proj]
    symm
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => (hfam.mul (X k)).symm
  have hw1 : ∑ p : (R × Fin 2) × ι, hs (X p.1 * (op (w p.2))ᵀ) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_hs_kraus (hfam.complete N.tp)]; exact h1
  rw [e]
  refine (roof_le tail_homog _ hw1).trans ?_
  rw [Fintype.sum_prod_type]
  calc ∑ k, ∑ i, tail (X k * (op (w i))ᵀ) ≤ ∑ k, ∑ i, val (X k) (out (w i).2.2.2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => tail_op_le (hw i) _
    _ = ∑ k, s * hs (X k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← val_sum, ← hY, val_smul_one]
    _ = s := by rw [← Finset.mul_sum, h1, mul_one]

theorem exists_state (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    ∃ ρ : Matrix (Fin 1 × A) (Fin 1 × A) ℂ, IsState ρ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨proj (Matrix.of fun _ b => if b = a then 1 else 0), isState_proj ?_⟩
  simp [hs, apply_ite]

theorem tail_set_nonempty (N : Chan (Fin 2) D) : {r : ℝ | ∃ (n : ℕ)
    (ρ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ), IsState ρ ∧ r = tailRoof (N.ext ρ)}.Nonempty := by
  obtain ⟨ρ, h⟩ := exists_state (Fin 2)
  exact ⟨_, 1, ρ, h, rfl⟩

theorem chanTail_le {N : Chan (Fin 2) D} {s : ℝ}
    (hs' : ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N) : chanTail N ≤ s := by
  refine csSup_le (tail_set_nonempty N) ?_
  rintro r ⟨n, ρ, h, rfl⟩
  exact tailRoof_ext_le hs' h

theorem tail_bddAbove (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) : BddAbove {r : ℝ | ∃ (n : ℕ)
    (ρ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ), IsState ρ ∧ r = tailRoof (N.ext ρ)} := by
  refine ⟨1 / 2, ?_⟩
  rintro r ⟨n, ρ, h, rfl⟩
  exact tailRoof_ext_le (half_mem_effSet hD N) h

theorem chanTail_nonneg (N : Chan (Fin 2) D) : 0 ≤ chanTail N := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨n, ρ, -, rfl⟩
  exact roof_nonneg tail_homog _

theorem chanTail_le_half (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) : chanTail N ≤ 1 / 2 :=
  chanTail_le (half_mem_effSet hD N)

theorem tailRoof_le_chanTail (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) {n : ℕ}
    {ρ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ} (h : IsState ρ) :
    tailRoof (N.ext ρ) ≤ chanTail N :=
  le_csSup (tail_bddAbove hD N) ⟨n, ρ, h, rfl⟩

/-- For an invertible pure input the tail roof of the output dominates any uniform lower bound of
the linear functional on `C(N)`. -/
theorem le_tailRoof_of_le_val (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.det ≠ 0) (h1 : hs X = 1) {c : ℝ}
    (hc : ∀ Y ∈ effSet N, c ≤ val X Y) : c ≤ tailRoof (N.ext (proj X)) := by
  refine le_roof tail_homog (ext_isState N (isState_proj h1)) fun m ψ hψ => ?_
  rw [ext_proj] at hψ
  have hinv : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hX)
  let L : Fin m → Matrix D (Fin 2) ℂ := fun k => (X⁻¹ * ψ k)ᵀ
  have hL : ∀ k, X * (L k)ᵀ = ψ k := fun k => by
    simp only [L, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul]
  have hfam : SameFam N.K L := by
    have h0 : SameFam (fun i => (X * (N.K i)ᵀ)ᵀ) (fun k => (ψ k)ᵀ) := by
      unfold SameFam; simpa using hψ
    have := h0.mul X⁻¹
    unfold SameFam
    simp only [Matrix.transpose_transpose, ← Matrix.mul_assoc, hinv, Matrix.one_mul] at this
    simpa [L] using this
  choose w hw hop hval using fun k => exists_frame_tail hD (L k) X
  have hmem : (∑ k, out (w k).2.2.2) ∈ effSet N :=
    ⟨_, inferInstance, w, hw, by simpa [hop] using hfam, rfl⟩
  refine (hc _ hmem).trans ?_
  rw [val_sum]
  exact Finset.sum_le_sum fun k _ => by rw [← hL k]; exact hval k

/-- A Hermitian matrix representing a real functional on Hermitian matrices. -/
theorem exists_herm (f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ) :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧
      ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.IsHermitian → f Y = (∑ i, ∑ j, H i j * Y i j).re := by
  let E0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let E1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  let Sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let Sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]
  let c : ℂ := ⟨f Sx / 2, -(f Sy) / 2⟩
  refine ⟨!![(f E0 : ℂ), c; star c, (f E1 : ℂ)], ?_, fun Y hY => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have h10 : Y 1 0 = star (Y 0 1) := (hY.apply 1 0).symm
    have h00 : (Y 0 0).im = 0 := by
      have := congrArg Complex.im (hY.apply 0 0)
      simp at this; linarith
    have h11 : (Y 1 1).im = 0 := by
      have := congrArg Complex.im (hY.apply 1 1)
      simp at this; linarith
    have hdec : Y = (Y 0 0).re • E0 + (Y 1 1).re • E1 + (Y 0 1).re • Sx + (Y 0 1).im • Sy := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E0, E1, Sx, Sy, h10, Complex.ext_iff, h00, h11]
    have hfY : f Y = (Y 0 0).re * f E0 + (Y 1 1).re * f E1 + (Y 0 1).re * f Sx +
        (Y 0 1).im * f Sy := by
      conv_lhs => rw [hdec]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hfY]
    simp [Fin.sum_univ_two, h10, c]
    ring

theorem out_isHermitian (a : Fin 2 → ℂ) : (out a).IsHermitian := by
  ext i j; simp [out, Matrix.conjTranspose_apply, mul_comm]

/-- If every pure two-qubit input has an output of tail roof at most `t`, then `t I ∈ C(N)`:
one framed Kraus representation works for all inputs. -/
theorem mem_effSet_of_forall_le (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) {t : ℝ}
    (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2)
    (hall : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 → tailRoof (N.ext (proj X)) ≤ t) :
    ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N := by
  rcases ht2.eq_or_lt with h2 | h2
  · rw [h2]; exact half_mem_effSet hD N
  by_contra hnot
  haveI : LocallyConvexSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin 2 → Fin 2 → ℂ))
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed (effSet_convex N)
    (effSet_isCompact N).isClosed hnot
  have hsm : ∀ s : ℝ, f ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = s * f 1 := fun s => by
    have : ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp
    rw [this, map_smul, smul_eq_mul]
  have hhalf := hu _ (half_mem_effSet hD N)
  rw [hsm] at hhalf hfu
  have hf1 : 0 < f 1 := by
    have : 0 < (1 / 2 - t) * f 1 := by linarith
    exact (pos_iff_pos_of_mul_pos this).1 (by linarith)
  have hu0 : 0 < u := lt_of_le_of_lt (mul_nonneg ht0 hf1.le) hfu
  obtain ⟨H, hH, hHf⟩ := exists_herm f.toLinearMap
  have hHf' : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.IsHermitian →
      f Y = (∑ i, ∑ j, H i j * Y i j).re := hHf
  let q : (Fin 2 → ℂ) → ℝ := fun a => f (out a)
  have hq : ∀ (c : ℂ) a, q (c • a) = ‖c‖ ^ 2 * q a := fun c a => by
    simp only [q]
    rw [out_smul]
    have : (((‖c‖ ^ 2 : ℝ) : ℂ) • out a) = (‖c‖ ^ 2 : ℝ) • out a := by ext i j; simp
    rw [this, map_smul, smul_eq_mul]
  have hmemsum : ∀ (w : N.κ → Dat D), (∀ i, Ortho (w i)) → (∀ i, op (w i) = N.K i) →
      u < ∑ i, q (w i).2.2.2 := fun w hw hop => by
    have := hu _ ⟨_, inferInstance, w, hw, by unfold SameFam; simp [hop], rfl⟩
    rwa [map_sum] at this
  by_cases hpos : ∀ z : Fin 2 → ℂ, 0 ≤ q z
  · -- `H` is positive semidefinite: it is a test input
    have hqH : ∀ z, q z = (star (star z) ⬝ᵥ (H *ᵥ star z)).re := fun z => by
      simp only [q]
      rw [hHf' _ (out_isHermitian z)]
      congr 1
      simp only [out, Matrix.of_apply, dotProduct, Matrix.mulVec, star_star, Pi.star_apply,
        Fin.sum_univ_two]
      ring
    have hPSD : H.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
      have h1 := hpos (star x)
      rw [hqH, star_star] at h1
      have him : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
        have := hH.im_star_dotProduct_mulVec_self x
        simpa only [RCLike.im_to_complex] using this
      rw [Complex.le_def]; exact ⟨by simpa only [star_star, Complex.zero_re] using h1, by
        rw [Complex.zero_im]; exact him.symm⟩
    obtain ⟨X₀, hX₀⟩ := psd_factor hPSD
    have hval : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.IsHermitian → f Y = val X₀ Y := fun Y hY => by
      rw [hHf' Y hY, hX₀]; rfl
    have hs0 : hs X₀ = f 1 := by
      rw [hval 1 Matrix.isHermitian_one]
      have := val_smul_one X₀ 1
      simpa using this.symm
    have hherm : ∀ Y ∈ effSet N, Y.IsHermitian := by
      rintro _ ⟨ι, _, w, -, -, rfl⟩
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => out_isHermitian _
    by_cases hdet : X₀.det = 0
    · choose w hw hop hz using fun i => exists_frame_singular hD (N.K i) X₀ hdet
      have h1 := hmemsum w hw hop
      have : ∑ i, q (w i).2.2.2 = 0 := Finset.sum_eq_zero fun i _ => by
        simp only [q]; rw [hval _ (out_isHermitian _), hz]
      rw [this] at h1; linarith
    · let r : ℂ := ((1 / Real.sqrt (f 1) : ℝ) : ℂ)
      have hr : ‖r‖ ^ 2 = 1 / f 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hf1.le]
      have hr0 : r ≠ 0 := by
        intro h; rw [h] at hr; simp at hr; exact hf1.ne hr
      have hX1 : hs (r • X₀) = 1 := by rw [hs_smul, hr, hs0]; field_simp
      have hdet' : (r • X₀).det ≠ 0 := by
        rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hr0) hdet
      have hvs : ∀ Y, val (r • X₀) Y = 1 / f 1 * val X₀ Y := fun Y => by
        have : (r • X₀)ᴴ * (r • X₀) = ((1 / f 1 : ℝ) : ℂ) • (X₀ᴴ * X₀) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hr]
          congr 1
          rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
        have e : ∑ i, ∑ j, ((r • X₀)ᴴ * (r • X₀)) i j * Y i j =
            ((1 / f 1 : ℝ) : ℂ) * ∑ i, ∑ j, (X₀ᴴ * X₀) i j * Y i j := by
          rw [this]; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [val, e, Complex.re_ofReal_mul]; rfl
      have h1 : u / f 1 ≤ tailRoof (N.ext (proj (r • X₀))) := by
        refine le_tailRoof_of_le_val hD N hdet' hX1 fun Y hY => ?_
        rw [hvs, ← hval _ (hherm Y hY), one_div, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right (hu Y hY).le hf1.le
      have h3 := h1.trans (hall _ hX1)
      rw [div_le_iff₀ hf1] at h3
      linarith
  · push Not at hpos
    obtain ⟨z, hz⟩ := hpos
    choose w hw hop hle using fun i => exists_frame_neg hD (N.K i) q hq hz
    have h1 := hmemsum w hw hop
    have : ∑ i, q (w i).2.2.2 ≤ 0 := Finset.sum_nonpos fun i _ => hle i
    linarith

/-- **Lemma 2.** The isotropic operator `t(N) I` belongs to `C(N)`. -/
theorem chanTail_mem (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    ((chanTail N : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N :=
  mem_effSet_of_forall_le hD N (chanTail_nonneg N) (chanTail_le_half hD N)
    fun _ hX => tailRoof_le_chanTail hD N (isState_proj hX)

/-- `t(N)` is the least `s` with `s I ∈ C(N)`. -/
theorem chanTail_isLeast (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    IsLeast {s : ℝ | ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N} (chanTail N) :=
  ⟨chanTail_mem hD N, fun _ hs' => chanTail_le hs'⟩

end InfoTheory.PaperProofs.QubitLocc
