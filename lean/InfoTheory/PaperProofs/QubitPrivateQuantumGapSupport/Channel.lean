import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Central
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Regroup

/-! The ceiling for products of qubit channels with an antidegradable side channel. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

variable {B E F G X Y C D : Type} [Fintype B] [Fintype E] [Fintype F] [Fintype G] [Fintype X]
  [Fintype Y] [Fintype C] [Fintype D] [DecidableEq B] [DecidableEq E] [DecidableEq F]
  [DecidableEq G] [DecidableEq X] [DecidableEq Y] [DecidableEq C] [DecidableEq D]

lemma Bd.mono {N : Chan X B E} {ρ : Op X} {c d : ℝ} (h : Bd N ρ c) (hcd : c ≤ d) : Bd N ρ d := by
  obtain ⟨F, E', _, _, _, _, _, _, H, hD, hm, hc⟩ := h
  exact ⟨F, E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, H, hD, hm, hc.trans hcd⟩

/-- Covers depend only on the output map. -/
lemma Bd.congr {N : Chan X B E} {L : Chan X B F} {ρ : Op X} {c : ℝ} (h : Bd N ρ c)
    (e : ∀ σ, N.out σ = L.out σ) : Bd L ρ c := by
  obtain ⟨F', E', _, _, _, _, _, _, H, hD, hm, hc⟩ := h
  exact ⟨F', E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, H, hD, fun σ => (hm σ).trans (e σ), hc⟩

/-- Coherent information at one input state, written through a square factor. -/
lemma conditional_factor (N : Chan X B E) (M : Op X) :
    conditional (jointR (N.V * M)) = N.ic (M * Mᴴ) := by
  rw [Chan.coherent]; exact (coh_jointR _).symm

lemma joint_state (N : Chan X B E) {M : Op X} (h : IsState (M * Mᴴ)) :
    IsState (jointR (N.V * M)) := by
  refine ⟨jointR_pos _, ?_⟩
  rw [← trace_trL, trL_jointR, ← S_out_rhoB, out_trace, h.2]

/-- A singular qubit state is pure. -/
lemma singular_pure {ρ : Op Qb} (h : IsState ρ) (hd : ρ.det = 0) :
    ∃ v : Qb → ℂ, ρ = projector v := by
  let U : Op Qb := h.1.isHermitian.eigenvectorUnitary
  let d := h.1.isHermitian.eigenvalues
  have hρ : ρ = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := spectral_decomp_mat h.1.isHermitian
  have hs : d 0 + d 1 = 1 := by
    have := h.spectrum.sum_one
    rwa [Fin.sum_univ_two] at this
  have hp : d 0 * d 1 = 0 := by
    have h1 := h.1.isHermitian.det_eq_prod_eigenvalues
    rw [hd, Fin.prod_univ_two] at h1
    have h2 : (((d 0 * d 1 : ℝ)) : ℂ) = 0 := by rw [Complex.ofReal_mul]; exact h1.symm
    exact Complex.ofReal_eq_zero.mp h2
  have ent (i j : Qb) : ρ i j = U i 0 * d 0 * conj (U j 0) + U i 1 * d 1 * conj (U j 1) := by
    conv_lhs => rw [hρ]
    rw [diag_entry, Fin.sum_univ_two]; rfl
  rcases mul_eq_zero.mp hp with h0 | h0
  · refine ⟨fun i => U i 1, ?_⟩
    have h1 : d 1 = 1 := by linarith
    ext i j; rw [ent, h0, h1]; simp [projector]
  · refine ⟨fun i => U i 0, ?_⟩
    have h1 : d 0 = 1 := by linarith
    ext i j; rw [ent, h0, h1]; simp [projector]

/-- Every qubit channel has at every input state a degradable cover whose cost exceeds the
positive part of the coherent information by at most `C`. -/
theorem qubit_letter (chen : ChenCriterion) (N : Chan Qb Qb E) {ρ : Op Qb} (h : IsState ρ) :
    Bd N ρ (max (N.ic ρ) 0 + Cstar) := by
  have hC : 0 ≤ Cstar := scalar_bound.1
  have main {τ : Op Qb} (ht : IsState τ) (hd : τ.det ≠ 0) :
      Bd N τ (max (N.ic τ) 0 + Cstar) := by
    obtain ⟨M, rfl⟩ := exists_factor ht.1
    have hM : IsUnit M.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      rw [Matrix.det_mul, h0, zero_mul] at hd
      exact hd rfl
    have := (piece_ceiling chen scalar_bound (joint_state N ht)).cover hM
    rwa [conditional_factor] at this
  by_cases hd : ρ.det = 0
  · obtain ⟨v, rfl⟩ := singular_pure h hd
    have hhalf : IsState ((2:ℂ)⁻¹ • (1 : Op Qb)) := by
      refine ⟨Matrix.PosSemidef.one.smul ?_, by simp [Matrix.trace_smul]⟩
      rw [show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by norm_num)
    obtain ⟨F, E', _, _, _, _, _, _, H, hD, hm, -⟩ := main hhalf (by
      rw [Matrix.det_smul, Matrix.det_one]; simp)
    refine ⟨F, E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, H, hD, hm, ?_⟩
    rw [Chan.ic_pure]
    exact add_nonneg (le_max_right _ _) hC
  · exact main h hd

/-- An antidegradable channel has a zero-cost cover at every input. -/
theorem antideg_letter [Nonempty C] (M : Chan Y C D) (hM : M.AD) {ρ : Op Y} (h : IsState ρ) :
    Bd M ρ 0 := by
  obtain ⟨m, A, hA⟩ := hM
  have : Nonempty (Fin m) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h1 := (M.env_state h).2
    have h2 := out_trace A (M.env ρ)
    rw [h1, hA] at h2
    have h3 : A.V = 0 := by ext ⟨c, g⟩; exact hc.elim g
    have h4 := A.iso
    rw [h3, Matrix.mul_zero] at h4
    have h5 : (1 : Op D).trace = 0 := by rw [← h4, Matrix.trace_zero]
    rw [Matrix.trace_one] at h5
    have h6 : IsEmpty D := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h5)
    rw [Matrix.trace] at h1
    simp at h1
  -- the four-party amplitude with two copies of the receiver
  let K : Matrix ((Y × C) × C) (Fin m) ℂ := Matrix.of fun i g =>
    ∑ d, A.V (i.2,g) d * M.V (i.1.2,d) i.1.1
  let s : ℂ := ((Real.sqrt (1/2) : ℝ) : ℂ)
  have hs : s * s = 1/2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  have hs' : conj s = s := Complex.conj_ofReal _
  have k1 (y c z c') : ∑ e, ∑ g, K ((y,c),e) g * conj (K ((z,c'),e) g) =
      jointR M.V (y,c) (z,c') := by
    have hi (d d' : D) : ∑ e, ∑ g, A.V (e,g) d * conj (A.V (e,g) d') = if d = d' then 1 else 0 := by
      have := A.orth d' d
      simp only [mul_comm (conj _)] at this
      rw [this]; simp [eq_comm]
    calc _ = ∑ e, ∑ g, ∑ d, ∑ d', (M.V (c,d) y * conj (M.V (c',d') z)) *
          (A.V (e,g) d * conj (A.V (e,g) d')) := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => ?_
            simp only [K, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => by ring
      _ = ∑ d, ∑ d', (M.V (c,d) y * conj (M.V (c',d') z)) *
          ∑ e, ∑ g, A.V (e,g) d * conj (A.V (e,g) d') := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
      _ = _ := by simp [hi, jointR]
  have k2 (y c z c') : ∑ e, ∑ g, K ((y,e),c) g * conj (K ((z,e),c') g) =
      jointR M.V (y,c) (z,c') := by
    rw [jointR_apply]
    change _ = M.out (Matrix.single y z 1) c c'
    rw [← hA]
    have hent (d d' : D) : M.env (Matrix.single y z (1:ℂ)) d d' =
        ∑ e, M.V (e,d) y * conj (M.V (e,d') z) := by
      rw [Chan.env, ← jointR_flip_apply]; rfl
    simp only [Chan.out, trR, Matrix.of_apply, quad, hent, K, map_sum, map_mul,
      Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ =>
      Finset.sum_congr rfl fun e _ => by ring
  let Z : Matrix ((C × Option (Fin m)) × (C × Option (Fin m))) Y ℂ := Matrix.of fun i r =>
    match i with
    | ((x, none), (y, some g)) => s * K ((r,x),y) g
    | ((x, some g), (y, none)) => s * K ((r,y),x) g
    | _ => 0
  have hsym : ∀ p q r, Z (p,q) r = Z (q,p) r := by
    rintro ⟨x,f⟩ ⟨y,k⟩ r
    rcases f with _ | f <;> rcases k with _ | k <;> rfl
  have hJ : jointR (dropF Z) = jointR M.V := by
    ext ⟨r,b⟩ ⟨t,c⟩
    have hh : jointR (dropF Z) (r,b) (t,c) =
        s * s * (∑ y, ∑ g, K ((r,b),y) g * conj (K ((t,c),y) g)) +
        s * s * ∑ y, ∑ g, K ((r,y),b) g * conj (K ((t,y),c) g) := by
      simp only [jointR, dropF, Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
        Fintype.sum_option, Equiv.prodAssoc_symm_apply, id_eq, Z, map_zero, mul_zero, zero_add,
        add_zero, Finset.sum_const_zero, map_mul, hs', Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hh, k1, k2, hs]; ring
  have hout (σ : Op Y) : trR (trR (Z * σ * Zᴴ)) = M.out σ := by
    rw [← dropF_trR]
    ext b c
    rw [act_joint, hJ, ← act_joint]; rfl
  have hiso : Zᴴ * Z = 1 := by
    ext i j
    have h1 : (Z * Matrix.single j i (1:ℂ) * Zᴴ).trace = (Matrix.single j i (1:ℂ)).trace := by
      rw [← trace_trR, ← trace_trR, hout, out_trace]
    rw [trace_mul_cycle] at h1
    by_cases hij : i = j
    · subst hij; simpa [Matrix.trace_mul_single] using h1
    · simpa [Matrix.trace_mul_single, hij, Ne.symm hij, Matrix.one_apply] using h1
  let H : Chan Y (C × Option (Fin m)) (C × Option (Fin m)) := ⟨Z, hiso⟩
  refine ⟨Option (Fin m), C × Option (Fin m), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, H, degr_of_symm Z hsym, hout, ?_⟩
  obtain ⟨T, rfl⟩ := exists_factor h.1
  rw [Chan.coherent]
  refine (coh_symm (Z * T) fun p q r => ?_).le
  simp only [Matrix.mul_apply, hsym p q]

/-- The product of `n` channels, each with its own amplitudes. -/
def prodChan {n : ℕ} (N : Fin n → Chan X B E) : Chan (Fin n → X) (Fin n → B) (Fin n → E) where
  V := Matrix.of fun i j => ∏ a, (N a).V (i.1 a,i.2 a) (j a)
  iso := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      map_prod, ← Finset.prod_mul_distrib]
    let f (a : Fin n) (b : B) (e : E) := conj ((N a).V (b,e) (x a)) * (N a).V (b,e) (y a)
    have hs (b : Fin n → B) :
        (∑ e : Fin n → E, ∏ a, f a (b a) (e a)) = ∏ a, ∑ e, f a (b a) e :=
      (Fintype.prod_sum (κ := fun _ : Fin n => E) (fun a => f a (b a))).symm
    change (∑ b : Fin n → B, ∑ e : Fin n → E, ∏ a, f a (b a) (e a)) = _
    simp_rw [hs]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => B) (fun a b => ∑ e, f a b e)]
    simp only [f, Chan.orth]
    by_cases h : x = y
    · simp [h]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma prodChan_const (N : Chan X B E) (n : ℕ) : prodChan (fun _ : Fin n => N) = N.power n := rfl

lemma state_submatrix {ρ : Op X} (h : IsState ρ) (e : Y ≃ X) : IsState (ρ.submatrix e e) :=
  ⟨h.1.submatrix _, by rw [← h.2]; exact e.sum_comp (fun i => ρ i i)⟩

/-- Covers of the factors give a cover of the product. -/
theorem Bd.prod {n : ℕ} (N : Fin n → Chan X B E) (c : Fin n → ℝ)
    (h : ∀ i (τ : Op X), IsState τ → Bd (N i) τ (c i)) {ρ : Op (Fin n → X)} (hρ : IsState ρ) :
    Bd (prodChan N) ρ (∑ i, c i) := by
  induction n with
  | zero =>
    have hu : ∀ σ : Op (Fin 0 → X), ∀ a b, σ a b = σ default default := fun σ a b => by
      rw [Subsingleton.elim a default, Subsingleton.elim b default]
    let H : Chan (Fin 0 → X) ((Fin 0 → B) × Unit) Unit := ⟨Matrix.of fun _ _ => 1, by
      ext i j
      rw [Subsingleton.elim i j]; simp [Matrix.mul_apply]⟩
    have hV : ∀ p q r, H.V (p,q) r = 1 := fun _ _ _ => rfl
    refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, H, ⟨Unit, inferInstance, inferInstance, ⟨Matrix.of fun _ _ => 1, ?_⟩,
        fun σ => ?_⟩, fun σ => ?_, ?_⟩
    · ext i j
      rw [Subsingleton.elim i j]; simp [Matrix.mul_apply]
    · ext a b
      simp [Chan.out, trR, trL, Matrix.mul_apply, H]
    · ext a b
      simp [Chan.out, trR, Matrix.mul_apply, H, prodChan]
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      have h1 : H.out ρ = (H.env ρ).submatrix (fun _ => ()) (fun _ => ()) := by
        ext a b
        simp [Chan.out, Chan.env, trR, trL, Matrix.mul_apply, H]
      have h2 : S (H.out ρ) = S (H.env ρ) := by
        rw [h1]
        exact S_equiv (⟨fun _ => (), fun _ => (default, ()), fun _ => Subsingleton.elim _ _,
          fun _ => rfl⟩ : ((Fin 0 → B) × Unit) ≃ Unit) (H.env ρ)
      rw [Chan.ic, h2, sub_self]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    have hρ' : IsState (ρ.submatrix e e) := state_submatrix hρ e
    have h1 := h 0 (trR (ρ.submatrix e e)) hρ'.left
    have h2 := ih (fun i => N i.succ) (fun i => c i.succ) (fun i => h i.succ) hρ'.right
    have h3 := (h1.tensor hρ'.1 h2).relabel e.symm (Fin.consEquiv (fun _ : Fin (n+1) => B)).symm
      (Fin.consEquiv (fun _ : Fin (n+1) => E)).symm
    have h4 : (ρ.submatrix e e).submatrix e.symm e.symm = ρ := by ext i j; simp
    rw [h4, ← Fin.sum_univ_succ] at h3
    refine h3.congr fun σ => ?_
    congr 1
    have hV : (QubitPrivateQuantumGap.relabel ((N 0).tensor (prodChan fun i : Fin n => N i.succ)) e.symm
        (Fin.consEquiv (fun _ : Fin (n+1) => B)).symm
        (Fin.consEquiv (fun _ : Fin (n+1) => E)).symm).V = (prodChan N).V := by
      ext ⟨b, z⟩ x
      simp only [QubitPrivateQuantumGap.relabel, Chan.tensor, prodChan, Matrix.submatrix_apply, Matrix.of_apply,
        Fin.prod_univ_succ]
      rfl
    cases hp : prodChan N with
    | mk V iso =>
      rw [hp] at hV
      cases hq : (QubitPrivateQuantumGap.relabel ((N 0).tensor (prodChan fun i : Fin n => N i.succ)) e.symm
        (Fin.consEquiv (fun _ : Fin (n+1) => B)).symm
        (Fin.consEquiv (fun _ : Fin (n+1) => E)).symm) with
      | mk V' iso' => rw [hq] at hV; simp only at hV; subst hV; rfl

/-- Theorem 1, product form. The private information of any ensemble on the joint input of
qubit channels and one antidegradable channel is at most the sum of the single-letter
coherent informations plus `C` for each qubit channel. -/
theorem ceiling_product (chen : ChenCriterion) {n : ℕ} (N : Fin n → Chan Qb Qb E)
    [Nonempty C] (M : Chan Y C D) (hM : M.AD) (s : Ensemble ((Fin n → Qb) × Y)) :
    s.gain ((prodChan N).tensor M) ≤ ∑ i, ((N i).Q1 + Cstar) := by
  have hρ := Ensemble.avg_state s
  have h1 := Bd.prod N (fun i => (N i).Q1 + Cstar) (fun i τ ht =>
    (qubit_letter chen (N i) ht).mono (add_le_add
      (max_le ((N i).ic_le_Q1 ht) (N i).Q1_nonneg) le_rfl)) hρ.left
  have h2 := antideg_letter M hM hρ.right
  have h3 := h1.tensor hρ.1 h2
  rw [add_zero] at h3
  exact h3.gain s

/-- The same bound without the side channel. -/
theorem ceiling_block (chen : ChenCriterion) {n : ℕ} (N : Fin n → Chan Qb Qb E)
    (s : Ensemble (Fin n → Qb)) : s.gain (prodChan N) ≤ ∑ i, ((N i).Q1 + Cstar) :=
  (Bd.prod N (fun i => (N i).Q1 + Cstar) (fun i τ ht =>
    (qubit_letter chen (N i) ht).mono (add_le_add
      (max_le ((N i).ic_le_Q1 ht) (N i).Q1_nonneg) le_rfl)) (Ensemble.avg_state s)).gain s

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
