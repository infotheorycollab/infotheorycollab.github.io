import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.OneShot

/-!
# Continuity of the tail parameter `t(N)`

Channels carry the topology of their Choi matrices.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

/-- The topology of Choi matrices. -/
noncomputable instance chanTop {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    TopologicalSpace (Chan A B) := TopologicalSpace.induced Chan.choi inferInstance

section
variable {D : Type} [Fintype D] [DecidableEq D]

theorem continuous_choi {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    Continuous (Chan.choi : Chan A B → _) := continuous_induced_dom

theorem tendsto_chan {A B α : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {l : Filter α} {N : α → Chan A B} {M : Chan A B} :
    Tendsto N l (𝓝 M) ↔ Tendsto (fun k => (N k).choi) l (𝓝 M.choi) := by
  rw [nhds_induced, tendsto_comap_iff]; rfl

theorem chanTail_congr (hD : 2 ≤ Fintype.card D) {N M : Chan (Fin 2) D} (h : N.choi = M.choi) :
    chanTail N = chanTail M := by
  have e : effSet N = effSet M := by
    ext Y
    simp only [effSet, Set.mem_setOf_eq, SameFam, ← Chan.choi_eq, h]
  have h1 := chanTail_isLeast hD N
  rw [e] at h1
  exact h1.unique (chanTail_isLeast hD M)

/-- A bounded-length optimal frame family. -/
theorem exists_optimal_frames (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    ∃ w ∈ Frames D (len D), N.choi = ∑ i, proj (op (w i))ᵀ ∧
      ((chanTail N : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ∑ i, out (w i).2.2.2 := by
  obtain ⟨w, hw, hfam, hY⟩ := effSet_bounded_length (chanTail_mem hD N)
  exact ⟨w, ⟨hw, effSet_complete hw hfam⟩, by rw [N.choi_eq]; exact hfam, hY⟩

theorem continuous_frames_choi (m : ℕ) :
    Continuous fun w : Fin m → Dat D => ∑ i, proj (op (w i))ᵀ :=
  continuous_finsetSum _ fun i _ => continuous_proj.comp
    (continuous_op.comp (continuous_apply i)).matrix_transpose

theorem continuous_frames_out (m : ℕ) :
    Continuous fun w : Fin m → Dat D => ∑ i, out (w i).2.2.2 :=
  continuous_finsetSum _ fun i _ => continuous_out.comp (by fun_prop)

/-- Lower semicontinuity along sequences. -/
theorem chanTail_le_of_tendsto (hD : 2 ≤ Fintype.card D) {N : ℕ → Chan (Fin 2) D}
    {M : Chan (Fin 2) D} (h : Tendsto N atTop (𝓝 M)) {s : ℕ → ℝ} {c : ℝ}
    (hs' : Tendsto s atTop (𝓝 c)) (hle : ∀ k, chanTail (N k) ≤ s k) : chanTail M ≤ c := by
  choose w hw hc hY using fun k => exists_optimal_frames hD (N k)
  obtain ⟨v, hv', φ, hφ, hlim⟩ := (isCompact_frames (D := D) (len D)).tendsto_subseq hw
  have h1 : M.choi = ∑ i, proj (op (v i))ᵀ := by
    refine tendsto_nhds_unique ((tendsto_chan.1 h).comp hφ.tendsto_atTop) ?_
    have := ((continuous_frames_choi (D := D) (len D)).tendsto v).comp hlim
    refine this.congr fun k => ?_
    simp only [Function.comp]; rw [hc]
  have h2 : Tendsto (fun k => ((chanTail (N (φ k)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) atTop
      (𝓝 (∑ i, out (v i).2.2.2)) := by
    have := ((continuous_frames_out (D := D) (len D)).tendsto v).comp hlim
    refine this.congr fun k => ?_
    simp only [Function.comp]; rw [hY]
  have h3 : Tendsto (fun k => chanTail (N (φ k))) atTop
      (𝓝 ((∑ i, out (v i).2.2.2) 0 0).re) := by
    have h4 := (Complex.continuous_re.tendsto _).comp
      (((continuous_apply_apply (0 : Fin 2) (0 : Fin 2)).tendsto _).comp h2)
    refine h4.congr fun k => ?_
    simp only [Function.comp, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  set c' := ((∑ i, out (v i).2.2.2) 0 0).re
  have h5 : ((c' : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ∑ i, out (v i).2.2.2 := by
    refine tendsto_nhds_unique ?_ h2
    exact ((Complex.continuous_ofReal.tendsto _).comp h3).smul_const _
  have h6 : ((c' : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet M := by
    refine ⟨_, inferInstance, v, hv'.1, ?_, h5⟩
    unfold SameFam; rw [← M.choi_eq]; exact h1
  exact (chanTail_le h6).trans
    (le_of_tendsto_of_tendsto' h3 (hs'.comp hφ.tendsto_atTop) fun k => hle _)

/-- **Closure of LOCC.** If the resource simulates channels arbitrarily close to `N`, then it obeys
the exact criterion for `N`, and hence simulates `N` exactly. -/
theorem closure_criterion (hD : 2 ≤ Fintype.card D) {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀]
    [Fintype B₀] [DecidableEq B₀] (Φ : Matrix A₀ B₀ ℂ) (hΦ : hs Φ = 1)
    {N : ℕ → Chan (Fin 2) D} {M : Chan (Fin 2) D} (h : Tendsto N atTop (𝓝 M))
    (hsim : ∀ k, ∃ P : Locc Unit D (Fin 2 × A₀) B₀, Simulates P (proj Φ) (N k)) :
    lamMax Φ ≤ 1 - chanTail M := by
  have h1 : ∀ k, chanTail (N k) ≤ 1 - lamMax Φ := fun k => by
    have := ((one_shot_tfae hD (N k) Φ hΦ).out 2 4).1 (hsim k)
    linarith
  have := chanTail_le_of_tendsto hD h tendsto_const_nhds h1
  linarith

theorem continuous_hs {A B : Type} [Fintype A] [Fintype B] :
    Continuous fun M : Matrix A B ℂ => hs M := by
  unfold hs
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    ((continuous_id.matrix_elem a b).norm.pow 2)

theorem continuous_tail {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    Continuous fun M : Matrix A B ℂ => tail M := continuous_hs.sub continuous_lamMax

theorem isCompact_sphere {A B : Type} [Fintype A] [Fintype B] :
    IsCompact {M : Matrix A B ℂ | hs M = 1} := by
  refine (isCompact_closedBall (0 : A → B → ℂ) 1).of_isClosed_subset
    (isClosed_eq continuous_hs continuous_const) fun M hM => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro b
  refine norm_le_one_of_hv (A := A × B) (x := fun p => M p.1 p.2) ?_ (a, b)
  exact (hs_eq_hv (M : Matrix A B ℂ)).symm.trans hM

/-- Unitary freedom for two families of the same length. -/
theorem same_length_freedom {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {m : ℕ} {K L : Fin m → Matrix B A ℂ} (h : SameFam K L) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ, U * Uᴴ = 1 ∧ ∀ i, K i = ∑ j, U j i • L j := by
  let V : (Fin m → Matrix B A ℂ) → Matrix (A × B) (Fin m) ℂ := fun K =>
    Matrix.of fun p i => K i p.2 p.1
  have hV : ∀ K : Fin m → Matrix B A ℂ, V K * (V K)ᴴ = ∑ i, proj (K i)ᵀ := fun K => by
    ext p q; simp [V, Matrix.mul_apply, Matrix.sum_apply, proj]
  obtain ⟨U, hU, h1⟩ := factor_freedom (V K) (V L) (by rw [hV, hV]; exact h)
  refine ⟨U, hU, fun i => ?_⟩
  ext b a
  have := congrFun (congrFun h1 (a, b)) i
  simp only [V, Matrix.of_apply, Matrix.mul_apply] at this
  rw [this, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

theorem sameFam_unitary {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {m : ℕ} (L : Fin m → Matrix B A ℂ) {U : Matrix (Fin m) (Fin m) ℂ} (hU : U * Uᴴ = 1) :
    SameFam L fun i => ∑ j, U j i • L j := by
  unfold SameFam
  ext p q
  have hu : ∀ j j', ∑ i, U j i * star (U j' i) = if j = j' then 1 else 0 := fun j j' => by
    have := congrFun (congrFun hU j) j'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [Matrix.sum_apply, proj, Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have : ∀ j', ∑ i, U j i * L j p.2 p.1 * (star (U j' i) * star (L j' q.2 q.1)) =
      (if j = j' then 1 else 0) * (L j p.2 p.1 * star (L j' q.2 q.1)) := fun j' => by
    rw [← hu, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Upper semicontinuity along sequences. -/
theorem le_chanTail_of_tendsto (hD : 2 ≤ Fintype.card D) {N : ℕ → Chan (Fin 2) D}
    {M : Chan (Fin 2) D} (h : Tendsto N atTop (𝓝 M)) {c : ℝ} (hc0 : 0 ≤ c)
    (hle : ∀ k, c < chanTail (N k)) : c ≤ chanTail M := by
  have hbad : ∀ k, ∃ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 ∧ c < tailRoof ((N k).ext (proj X)) := by
    intro k
    by_contra hcon
    push Not at hcon
    have := chanTail_le (mem_effSet_of_forall_le hD (N k) hc0
      ((hle k).le.trans (chanTail_le_half hD _)) hcon)
    exact absurd (hle k) (not_lt.2 this)
  choose X hX1 hX using hbad
  choose w hw hcw _ using fun k => exists_optimal_frames hD (N k)
  obtain ⟨v, hv', φ, hφ, hlim⟩ := (isCompact_frames (D := D) (len D)).tendsto_subseq hw
  haveI : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  obtain ⟨X', hX', ψ, hψ, hlimX⟩ :=
    (isCompact_sphere (A := Fin 2) (B := Fin 2)).tendsto_subseq fun k => hX1 (φ k)
  have h1 : M.choi = ∑ i, proj (op (v i))ᵀ := by
    refine tendsto_nhds_unique ((tendsto_chan.1 h).comp hφ.tendsto_atTop) ?_
    have := ((continuous_frames_choi (D := D) (len D)).tendsto v).comp hlim
    refine this.congr fun k => ?_
    simp only [Function.comp]; rw [hcw]
  obtain ⟨u, hu, hcu, hY⟩ := exists_optimal_frames hD M
  obtain ⟨U, hU, hUL⟩ := same_length_freedom (K := fun i => op (u i)) (L := fun i => op (v i))
    (by unfold SameFam; rw [← hcu, h1])
  let F : Matrix (Fin 2) (Fin 2) ℂ × (Fin (len D) → Dat D) → ℝ := fun p =>
    ∑ i, tail (p.1 * (∑ j, U j i • op (p.2 j))ᵀ)
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun i _ => continuous_tail.comp ?_
    refine continuous_fst.matrix_mul (Continuous.matrix_transpose ?_)
    refine continuous_finsetSum _ fun j _ => ?_
    have hj : Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × (Fin (len D) → Dat D) =>
        op (p.2 j) := continuous_op.comp ((continuous_apply j).comp continuous_snd)
    first
      | exact hj.const_smul (U j i)
      | exact continuous_const.smul hj
  have h2 : Tendsto (fun k => F (X (φ (ψ k)), w (φ (ψ k)))) atTop (𝓝 (F (X', v))) :=
    (hF.tendsto _).comp (hlimX.prodMk_nhds (hlim.comp hψ.tendsto_atTop))
  have h3 : ∀ k, c ≤ F (X (φ (ψ k)), w (φ (ψ k))) := fun k => by
    set n := φ (ψ k)
    refine (hX n).le.trans ?_
    have hfam : SameFam (N n).K fun i => ∑ j, U j i • op (w n j) := by
      have a := sameFam_unitary (fun i => op (w n i)) hU
      unfold SameFam at *
      rw [← a, ← (N n).choi_eq]; exact hcw n
    rw [ext_proj, hfam.mul]
    refine roof_le tail_homog _ ?_
    rw [sum_hs_kraus (hfam.complete (N n).tp), hX1]
  refine (ge_of_tendsto' h2 h3).trans ?_
  have h4 : F (X', v) = ∑ i, tail (X' * (op (u i))ᵀ) :=
    Finset.sum_congr rfl fun i _ => by rw [hUL i]
  rw [h4]
  calc _ ≤ ∑ i, val X' (out (u i).2.2.2) := Finset.sum_le_sum fun i _ => tail_op_le (hu.1 i) _
    _ = chanTail M := by rw [← val_sum, ← hY, val_smul_one, hX', mul_one]

instance {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    FirstCountableTopology (Chan A B) := by
  haveI : FirstCountableTopology (Matrix (A × B) (A × B) ℂ) :=
    inferInstanceAs (FirstCountableTopology (A × B → A × B → ℂ))
  exact TopologicalSpace.firstCountableTopology_induced _ _ _

/-- **Theorem 1, part 3 (continuity).** `N ↦ t(N)` is continuous. -/
theorem continuous_chanTail (hD : 2 ≤ Fintype.card D) :
    Continuous (chanTail : Chan (Fin 2) D → ℝ) := by
  refine continuous_iff_seqContinuous.2 fun N M h => ?_
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_contra hcon
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have := chanTail_le_of_tendsto hD (h.comp hφ.tendsto_atTop) tendsto_const_nhds
      (fun k => not_lt.1 (hbad k))
    exact absurd ha (not_lt.2 this)
  · by_contra hcon
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have h0 := chanTail_nonneg M
    have := le_chanTail_of_tendsto hD (h.comp hφ.tendsto_atTop) (c := (chanTail M + a) / 2)
      (by linarith) (fun k => by
        have : a ≤ chanTail (N (φ k)) := not_lt.1 (hbad k)
        simp only [Function.comp]; linarith)
    linarith

end

end InfoTheory.PaperProofs.QubitLocc
