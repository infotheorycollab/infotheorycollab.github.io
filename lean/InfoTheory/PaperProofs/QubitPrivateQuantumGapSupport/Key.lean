import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Channel

/-! One-way key from a two-qubit state: measurements on `Rⁿ`, a public label, and the
difference of conditional mutual informations. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

variable {B E F G R X Y I J K L : Type} [Fintype B] [Fintype E] [Fintype F] [Fintype G]
  [Fintype R] [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq B] [DecidableEq E] [DecidableEq F] [DecidableEq G] [DecidableEq R]
  [DecidableEq X] [DecidableEq Y]

/-- Coherent information of a degradable channel is concave (homogeneous form). -/
lemma ic_concave [Nonempty B] {H : Chan X B E} (h : Degr H.V) (T : J → Op X)
    (hT : ∀ j, (T j).PosSemidef) : ∑ j, H.ic (T j) ≤ H.ic (∑ j, T j) := by
  obtain ⟨G, _, _, D, hD⟩ := h
  have hG : Nonempty G := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h1 := D.iso
    have h2 : D.V = 0 := by ext ⟨e, g⟩; exact hc.elim g
    rw [h2, Matrix.mul_zero] at h1
    obtain ⟨b⟩ := ‹Nonempty B›
    have := congrFun (congrFun h1 b) b
    simp at this
  let τ (σ : Op X) : Op (G × E) := (D.V * H.out σ * D.Vᴴ).submatrix Prod.swap Prod.swap
  have hl (σ) : trL (τ σ) = H.env σ := by
    change trR (D.V * H.out σ * D.Vᴴ) = _
    exact hD σ
  have hs (σ) : S (τ σ) = S (H.out σ) := by
    rw [← S_iso D.V D.iso (H.out σ)]
    exact S_equiv (Equiv.prodComm G E) _
  have h1 := conditional_sum (ρ := fun j => τ (T j)) (fun j =>
    ((out_pos H (hT j)).mul_mul_conjTranspose_same D.V).submatrix _)
  have h2 : ∑ j, τ (T j) = τ (∑ j, T j) := by
    ext a b
    simp only [τ, Matrix.sum_apply, Matrix.submatrix_apply, out_sum, Matrix.mul_sum, Matrix.sum_mul]
  rw [h2] at h1
  simp only [conditional, hl, hs, Finset.sum_sub_distrib] at h1
  simp only [Chan.ic, Finset.sum_sub_distrib]
  linarith

/-- Private information conditioned on a public label is at most the cover cost at the
overall average input. -/
theorem Bd.labelled [Nonempty B] {N : Chan X B E} {ρ : Op X} {c : ℝ} (h : Bd N ρ c)
    (T : L → K → Op X) (hT : ∀ l k, (T l k).PosSemidef) (hs : ∑ l, ∑ k, T l k = ρ) :
    ∑ l, ((S (N.out (∑ k, T l k)) - ∑ k, S (N.out (T l k))) -
      (S (N.env (∑ k, T l k)) - ∑ k, S (N.env (T l k)))) ≤ c := by
  obtain ⟨F, E', _, _, _, _, _, _, H, hD, hm, hc⟩ := h
  have h1 (l) : Bd N (∑ k, T l k) (H.ic (∑ k, T l k)) :=
    ⟨F, E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, H, hD, hm, le_rfl⟩
  have h2 := ic_concave hD (fun l => ∑ k, T l k) (fun l => Matrix.posSemidef_sum _ fun k _ => hT l k)
  rw [hs] at h2
  exact (Finset.sum_le_sum fun l _ => (h1 l).cone (T l) (hT l) rfl).trans (h2.trans hc)

/-- Tensor power of a rectangular matrix, on strings. -/
def powM (n : ℕ) (A : Matrix I J ℂ) : Matrix (Fin n → I) (Fin n → J) ℂ :=
  Matrix.of fun x y => ∏ a, A (x a) (y a)

lemma powM_mul {n : ℕ} (A : Matrix I J ℂ) (C : Matrix J K ℂ) [DecidableEq J] :
    powM n (A * C) = powM n A * powM n C := by
  ext x y
  simp only [powM, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun a j => A (x a) j * C j (y a))

lemma powM_star {n : ℕ} (A : Matrix I J ℂ) : powM n Aᴴ = (powM n A)ᴴ := by
  ext x y
  simp [powM, Matrix.conjTranspose_apply]

lemma powM_state {n : ℕ} {ρ : Op X} (h : IsState ρ) : IsState (powM n ρ) := by
  obtain ⟨M, hM⟩ := exists_factor h.1
  refine ⟨?_, ?_⟩
  · rw [← hM, powM_mul, powM_star]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · have := (Fintype.prod_sum (fun (_ : Fin n) (j : X) => ρ j j)).symm
    simp only [Matrix.trace, Matrix.diag, powM, Matrix.of_apply]
    rw [this]
    have ht : ∑ j, ρ j j = 1 := h.2
    simp [ht]

lemma chan_ext {N M : Chan X B E} (h : N.V = M.V) : N = M := by
  cases N; cases M; simp only at h; subst h; rfl

lemma power_succ (N : Chan X B E) (n : ℕ) :
    QubitPrivateQuantumGap.relabel (N.tensor (N.power n))
      (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
      (Fin.consEquiv (fun _ : Fin (n+1) => B)).symm
      (Fin.consEquiv (fun _ : Fin (n+1) => E)).symm = N.power (n+1) := by
  apply chan_ext
  ext ⟨b, z⟩ x
  simp only [QubitPrivateQuantumGap.relabel, Chan.tensor, Chan.power, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.prod_univ_succ]
  rfl

/-- A cover at `ρ` gives a cover of `n` uses at the product input `ρ^{⊗n}`. -/
theorem Bd.power {N : Chan X B E} {ρ : Op X} (hρ : IsState ρ) {c : ℝ} (h : Bd N ρ c) (n : ℕ) :
    Bd (N.power n) (powM n ρ) (n * c) := by
  induction n with
  | zero =>
    have := Bd.prod (fun _ : Fin 0 => N) (fun _ => 0) (fun i => i.elim0) (powM_state (n := 0) hρ)
    rw [prodChan_const] at this
    simpa using this
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    have hk : (powM (n+1) ρ).submatrix e e = ρ ⊗ₖ powM n ρ := by
      ext ⟨x, u⟩ ⟨y, v⟩
      simp only [powM, Matrix.submatrix_apply, Matrix.of_apply, Fin.prod_univ_succ,
        Matrix.kroneckerMap_apply]
      rfl
    have hs := powM_state (n := n) hρ
    have hs' := state_submatrix (powM_state (n := n+1) hρ) e
    have h1 : trR ((powM (n+1) ρ).submatrix e e) = ρ := by rw [hk, trR_kron, hs.2, one_smul]
    have h2 : trL ((powM (n+1) ρ).submatrix e e) = powM n ρ := by
      rw [hk, trL_kron, hρ.2, one_smul]
    have h3 := (Bd.tensor hs'.1 (h1.symm ▸ h) (h2.symm ▸ ih)).relabel e.symm
      (Fin.consEquiv (fun _ : Fin (n+1) => B)).symm (Fin.consEquiv (fun _ : Fin (n+1) => E)).symm
    rw [power_succ] at h3
    have h4 : ((powM (n+1) ρ).submatrix e e).submatrix e.symm e.symm = powM (n+1) ρ := by
      ext i j; simp
    rw [h4] at h3
    refine h3.mono (le_of_eq ?_)
    push_cast; ring

/-- A measurement on `Rⁿ` and a public label drawn from its outcome. -/
structure Protocol (R : Type) [Fintype R] [DecidableEq R] (n : ℕ) where
  outcomes : ℕ
  labels : ℕ
  Λ : Fin outcomes → Op (Fin n → R)
  pos : ∀ x, (Λ x).PosSemidef
  sum : ∑ x, Λ x = 1
  q : Fin outcomes → ProbDist (Fin labels)

/-- For the vector `∑ᵣ |r⟩ Z(·,r)`, the unnormalized state of `BⁿEⁿ` after the outcome with
operator `Λ` on `Rⁿ`: `Tr_{Rⁿ}[(Λ ⊗ 1) ψ^{⊗n}]`. -/
def steer (Z : Matrix (B × E) R ℂ) {n : ℕ} (Λ : Op (Fin n → R)) :
    Op ((Fin n → B) × (Fin n → E)) := Matrix.of fun i j => ∑ r, ∑ s,
  Λ s r * ((∏ a, Z (i.1 a, i.2 a) (r a)) * conj (∏ a, Z (j.1 a, j.2 a) (s a)))

/-- The unnormalized state of `BⁿEⁿ` for label `t` and outcome `x`. -/
def Protocol.post {n : ℕ} (p : Protocol R n) (Z : Matrix (B × E) R ℂ) (t : Fin p.labels)
    (x : Fin p.outcomes) : Op ((Fin n → B) × (Fin n → E)) :=
  ((p.q x).pmf t : ℂ) • steer Z (p.Λ x)

/-- `I(X;Y|T) = H(XT) + H(YT) - H(T) - H(XYT)` for `∑ |t,x⟩⟨t,x| ⊗ W t x`. -/
def condInfo (W : L → K → Op Y) : ℝ :=
  (∑ t, ∑ x, negPLogP (W t x).trace.re) + (∑ t, S (∑ x, W t x)) -
    (∑ t, negPLogP (∑ x, (W t x).trace.re)) - ∑ t, ∑ x, S (W t x)

/-- `I(X;Bⁿ|T) - I(X;Eⁿ|T)`. -/
def Protocol.advantage {n : ℕ} (p : Protocol R n) (Z : Matrix (B × E) R ℂ) : ℝ :=
  condInfo (fun t x => trR (p.post Z t x)) - condInfo (fun t x => trL (p.post Z t x))

/-- The regularized Devetak–Winter expression for one-way key. -/
def keyRate (Z : Matrix (B × E) R ℂ) : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ ∃ p : Protocol R n, p.advantage Z / (n:ℝ) = r}

/-- The input operator prepared by outcome `x` and label `t`. -/
def Protocol.input {n : ℕ} (p : Protocol R n) (M : Op R) (t : Fin p.labels)
    (x : Fin p.outcomes) : Op (Fin n → R) :=
  ((p.q x).pmf t : ℂ) • (powM n M * (p.Λ x)ᵀ * (powM n M)ᴴ)

lemma steer_eq (Z : Matrix (B × E) R ℂ) {n : ℕ} (Λ : Op (Fin n → R)) (N : Chan R B E) (M : Op R)
    (h : Z = N.V * M) :
    steer Z Λ = (N.power n).V * (powM n M * Λᵀ * (powM n M)ᴴ) * (N.power n).Vᴴ := by
  have h1 : (Matrix.of fun i r => ∏ a, Z (i.1 a, i.2 a) (r a) :
      Matrix ((Fin n → B) × (Fin n → E)) (Fin n → R) ℂ) = (N.power n).V * powM n M := by
    ext i r
    simp only [h, Matrix.of_apply, Matrix.mul_apply, powM, Chan.power, ← Finset.prod_mul_distrib]
    exact Fintype.prod_sum (fun a j => N.V (i.1 a, i.2 a) j * M j (r a))
  have h2 : (N.power n).V * (powM n M * Λᵀ * (powM n M)ᴴ) * (N.power n).Vᴴ =
      ((N.power n).V * powM n M) * Λᵀ * ((N.power n).V * powM n M)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h2, ← h1]
  ext i j
  simp only [steer, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Finset.sum_mul, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

lemma advantage_le [Nonempty B] {n : ℕ} (p : Protocol R n) (N : Chan R B E) (M : Op R) {c : ℝ}
    (h : Bd (N.power n) (powM n (M * Mᴴ)) c) : p.advantage (N.V * M) ≤ c := by
  have hT (t x) : (p.input M t x).PosSemidef :=
    ((p.pos x).transpose.mul_mul_conjTranspose_same _).smul
      (Complex.zero_le_real.mpr ((p.q x).nonneg t))
  have hs : ∑ t, ∑ x, p.input M t x = powM n (M * Mᴴ) := by
    rw [Finset.sum_comm]
    have h1 (x) : ∑ t, p.input M t x = powM n M * (p.Λ x)ᵀ * (powM n M)ᴴ := by
      simp only [Protocol.input, ← Finset.sum_smul]
      rw [← Complex.ofReal_sum, (p.q x).sum_one, Complex.ofReal_one, one_smul]
    simp only [h1]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, p.sum, Matrix.transpose_one,
      Matrix.mul_one, powM_mul, powM_star]
  have hd := h.labelled (p.input M) hT hs
  have hpost (t x) : p.post (N.V * M) t x =
      (N.power n).V * p.input M t x * (N.power n).Vᴴ := by
    rw [Protocol.post, steer_eq _ _ N M rfl, Protocol.input, Matrix.mul_smul, Matrix.smul_mul]
  have ho (t x) : trR (p.post (N.V * M) t x) = (N.power n).out (p.input M t x) := by
    rw [hpost]; rfl
  have he (t x) : trL (p.post (N.V * M) t x) = (N.power n).env (p.input M t x) := by
    rw [hpost]; rfl
  unfold Protocol.advantage condInfo
  simp only [ho, he, ← out_sum, ← env_sum, out_trace, env_trace]
  simp only [Finset.sum_sub_distrib] at hd
  linarith

/-- Every purified operator is a channel applied to a square factor. -/
lemma polar [Nonempty E] (Z : Matrix (B × E) B ℂ) : ∃ (N : Chan B B E) (M : Op B), Z = N.V * M := by
  obtain ⟨M, hM⟩ := exists_factor (Matrix.posSemidef_conjTranspose_mul_self Z)
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨W, hW, hZ⟩ := gram_iso M Zᴴ (by rw [hM, Matrix.conjTranspose_conjTranspose])
    (i := fun b => (b, e)) (fun a b h => congrArg Prod.fst h)
  refine ⟨⟨Wᴴ, by rw [Matrix.conjTranspose_conjTranspose, hW]⟩, Mᴴ, ?_⟩
  rw [← Matrix.conjTranspose_conjTranspose Z, hZ, Matrix.conjTranspose_mul]

/-- Theorem 2: for a two-qubit state with any purification, the one-way key expression is at
most the positive part of the coherent information plus `C`. -/
theorem key_ceiling (chen : ChenCriterion) [Nonempty E] (Z : Matrix (Qb × E) Qb ℂ)
    (h : IsState (jointR Z)) :
    keyRate Z ≤ max (S (trL (jointR Z)) - S (jointR Z)) 0 + Cstar := by
  change _ ≤ max (conditional (jointR Z)) 0 + Cstar
  obtain ⟨N, M, rfl⟩ := polar Z
  have hρ : IsState (M * Mᴴ) := by
    refine ⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩
    rw [← out_trace N (M * Mᴴ), S_out_rhoB, ← trL_jointR, trace_trL, h.2]
  have hb := qubit_letter chen N hρ
  rw [← conditional_factor] at hb
  have hC := scalar_bound.1
  refine Real.sSup_le ?_ (add_nonneg (le_max_right _ _) hC)
  rintro _ ⟨n, hn, p, rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm]
  exact advantage_le p N M (hb.power hρ n)

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
