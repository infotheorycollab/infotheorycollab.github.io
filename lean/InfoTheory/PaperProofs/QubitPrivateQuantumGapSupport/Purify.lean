import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Piece
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Isometric freedom of purifications, and the two kinds of rank-two or extendible pieces. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker InnerProductSpace

lemma iso_extend {P V : Type} [AddCommGroup P] [Module ℂ P] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A B : P →ₗ[ℂ] V)
    (h : ∀ u, ‖A u‖ = ‖B u‖) : ∃ L : V →ₗᵢ[ℂ] V, ∀ u, L (A u) = B u := by
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [← norm_eq_zero, ← h, hu, norm_zero]
  let f : LinearMap.range A →ₗ[ℂ] V :=
    ((LinearMap.ker A).liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hf (u : P) : f ⟨A u, LinearMap.mem_range_self A u⟩ = B u := by
    have h1 : A.quotKerEquivRange.symm ⟨A u, LinearMap.mem_range_self A u⟩ =
        (LinearMap.ker A).mkQ u := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change ((LinearMap.ker A).liftQ B hk) (A.quotKerEquivRange.symm _) = _
    rw [h1]
    rfl
  let g : LinearMap.range A →ₗᵢ[ℂ] V := ⟨f, by
    rintro ⟨_, u, rfl⟩
    rw [hf, ← h]
    rfl⟩
  refine ⟨g.extend, fun u => ?_⟩
  have := g.extend_apply ⟨A u, LinearMap.mem_range_self A u⟩
  exact this.trans (hf u)

variable {B E F G R X P Q : Type} [Fintype B] [Fintype E] [Fintype F] [Fintype G] [Fintype R]
  [Fintype X] [Fintype P] [Fintype Q] [DecidableEq B] [DecidableEq E] [DecidableEq F]
  [DecidableEq G] [DecidableEq R] [DecidableEq X] [DecidableEq P] [DecidableEq Q]

lemma lin_apply (M : Matrix P Q ℂ) (u : EuclideanSpace ℂ Q) :
    (Matrix.toEuclideanLin M u).ofLp = M *ᵥ u.ofLp := rfl

lemma gram_square (X K : Matrix P Q ℂ) (h : X * Xᴴ = K * Kᴴ) :
    ∃ W : Op Q, W * Wᴴ = 1 ∧ K = X * W := by
  have hn (M : Matrix P Q ℂ) (u : EuclideanSpace ℂ P) :
      ‖Matrix.toEuclideanLin Mᴴ u‖^2 = (star u.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ u.ofLp)).re := by
    rw [← @inner_self_eq_norm_sq ℂ, EuclideanSpace.inner_eq_star_dotProduct]
    rw [lin_apply, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rfl
  obtain ⟨L, hL⟩ := iso_extend (Matrix.toEuclideanLin Xᴴ) (Matrix.toEuclideanLin Kᴴ) (fun u => by
    have := (hn X u).trans ((by rw [h]) : _ = _) |>.trans (hn K u).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this)
  let U : Op Q := Matrix.toEuclideanLin.symm L.toLinearMap
  have hU : Matrix.toEuclideanLin U = L.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hUL (v : EuclideanSpace ℂ Q) : (L v).ofLp = U *ᵥ v.ofLp := by
    have := congrArg (fun T : EuclideanSpace ℂ Q →ₗ[ℂ] EuclideanSpace ℂ Q => (T v).ofLp) hU
    exact this.symm
  have hUU : Uᴴ * U = 1 := by
    ext i j
    have h1 := L.inner_map_map (EuclideanSpace.single i (1:ℂ)) (EuclideanSpace.single j (1:ℂ))
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      hUL, hUL] at h1
    simp [dotProduct, Pi.single_apply] at h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    calc ∑ k, star (U k i) * U k j = ∑ k, U k j * conj (U k i) :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := h1.trans (by simp [eq_comm])
  have hUX : U * Xᴴ = Kᴴ := by
    ext i j
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℂ Q => v.ofLp)
      (hL (EuclideanSpace.single j (1:ℂ)))) i
    change (L _).ofLp i = _ at h1
    rw [hUL, lin_apply, lin_apply, Matrix.mulVec_mulVec] at h1
    simpa using h1
  refine ⟨Uᴴ, by rw [Matrix.conjTranspose_conjTranspose, hUU], ?_⟩
  rw [← Matrix.conjTranspose_conjTranspose K, ← hUX, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Two factors of one operator differ by a coisometry of the auxiliary space. -/
lemma gram_iso (X : Matrix P B ℂ) (K : Matrix P Q ℂ) (h : X * Xᴴ = K * Kᴴ)
    {i : B → Q} (hi : Function.Injective i) : ∃ W : Matrix B Q ℂ, W * Wᴴ = 1 ∧ K = X * W := by
  have hb := basisMap_iso hi
  obtain ⟨W, hW, hK⟩ := gram_square (X * (basisMap i)ᴴ) K (by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (basisMap i), hb, Matrix.one_mul, h])
  refine ⟨(basisMap i)ᴴ * W, ?_, by rw [hK, Matrix.mul_assoc]⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc W, hW, Matrix.one_mul, hb]

lemma act_joint (Z : Matrix (B × E) R ℂ) (σ : Op R) (b c : B) :
    trR (Z * σ * Zᴴ) b c = ∑ s, ∑ r, σ r s * jointR Z (r,b) (s,c) := by
  simp only [trR, jointR, Matrix.of_apply, quad, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
  rw [Complex.star_def]; ring

lemma act_flip (Z : Matrix (B × E) R ℂ) (σ : Op R) (e f : E) :
    trL (Z * σ * Zᴴ) e f = ∑ s, ∑ r, σ r s * jointR (flipBC Z) (r,e) (s,f) := by
  rw [← act_joint]
  simp only [trR, trL, Matrix.of_apply, quad]
  rfl

/-- If the state shared with the environment is extendible, the piece is degradable. -/
theorem degr_of_env_ext [Nonempty G] (Z : Matrix (B × B) R ℂ)
    (K : Matrix ((R × B) × B) G ℂ)
    (h1 : ∀ r e s f, ∑ e', ∑ g, K ((r,e),e') g * conj (K ((s,f),e') g) =
      jointR (flipBC Z) (r,e) (s,f))
    (h2 : ∀ r e s f, ∑ e', ∑ g, K ((r,e'),e) g * conj (K ((s,e'),f) g) =
      jointR (flipBC Z) (r,e) (s,f)) : Degr Z := by
  let X : Matrix (R × B) B ℂ := Matrix.of fun i b => Z (b,i.2) i.1
  let L : Matrix (R × B) (B × G) ℂ := Matrix.of fun i j => K (i,j.1) j.2
  have hXL : X * Xᴴ = L * Lᴴ := by
    ext ⟨r,e⟩ ⟨s,f⟩
    have := h1 r e s f
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X, L, Matrix.of_apply,
      Fintype.sum_prod_type, Complex.star_def]
    rw [this]
    rfl
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨W, hW, hL⟩ := gram_iso X L hXL (i := fun b => (b,g₀)) (fun a b h => congrArg Prod.fst h)
  let D : Chan B B G := ⟨Wᵀ, by
    have := congrArg Matrix.transpose hW
    rw [Matrix.transpose_mul, Matrix.transpose_one] at this
    ext i j
    have h' := congrFun (congrFun this i) j
    rw [← h']
    simp [Matrix.mul_apply]⟩
  refine ⟨G, inferInstance, inferInstance, D, fun σ => ?_⟩
  ext e f
  have hent (r : R) (e₀ e : B) (g : G) : K ((r,e₀),e) g = ∑ b, Z (b,e₀) r * W b (e,g) := by
    have := congrFun (congrFun hL (r,e₀)) (e,g)
    simpa [L, X, Matrix.mul_apply] using this
  rw [act_flip]
  simp_rw [← h2, hent]
  simp only [Chan.out, trR, Matrix.of_apply, D, quad, Matrix.transpose_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Complex.star_def]
  -- both sides are the same finite sum in a different order
  have hl : (∑ g, ∑ c, ∑ b, ∑ e₀, ∑ s, ∑ r,
      W b (e,g) * (Z (b,e₀) r * σ r s * conj (Z (c,e₀) s)) * conj (W c (f,g))) =
      ∑ s, ∑ r, ∑ e₀, ∑ g, ∑ c, ∑ b,
        σ r s * (Z (b,e₀) r * W b (e,g) * (conj (Z (c,e₀) s) * conj (W c (f,g)))) := by
    have hswap : (∑ g, ∑ c, ∑ b, ∑ e₀, ∑ s, ∑ r,
      W b (e,g) * (Z (b,e₀) r * σ r s * conj (Z (c,e₀) s)) * conj (W c (f,g))) =
      ∑ x : G × B × B × B × R × R, W x.2.2.1 (e,x.1) * (Z (x.2.2.1,x.2.2.2.1) x.2.2.2.2.2 *
        σ x.2.2.2.2.2 x.2.2.2.2.1 * conj (Z (x.2.1,x.2.2.2.1) x.2.2.2.2.1)) *
          conj (W x.2.1 (f,x.1)) := by simp only [Fintype.sum_prod_type]
    have hswap' : (∑ s, ∑ r, ∑ e₀, ∑ g, ∑ c, ∑ b,
        σ r s * (Z (b,e₀) r * W b (e,g) * (conj (Z (c,e₀) s) * conj (W c (f,g))))) =
      ∑ x : R × R × B × G × B × B, σ x.2.1 x.1 * (Z (x.2.2.2.2.2,x.2.2.1) x.2.1 *
        W x.2.2.2.2.2 (e,x.2.2.2.1) * (conj (Z (x.2.2.2.2.1,x.2.2.1) x.1) *
          conj (W x.2.2.2.2.1 (f,x.2.2.2.1)))) := by simp only [Fintype.sum_prod_type]
    rw [hswap, hswap']
    let q : G × B × B × B × R × R ≃ R × R × B × G × B × B :=
      { toFun := fun x => (x.2.2.2.2.1, x.2.2.2.2.2, x.2.2.2.1, x.1, x.2.1, x.2.2.1)
        invFun := fun x => (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.2.2.1, x.1, x.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv q _ _ fun x => ?_
    simp only [q, Equiv.coe_fn_mk]
    ring
  refine Eq.trans ?_ (hl.trans ?_)
  · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun e₀ _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun r _ => ?_
    ring
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun e₀ _ => Finset.sum_congr rfl fun g _ => ?_
    rfl

/-- An operator with a swap-symmetric dilation is degradable at zero cost. -/
lemma degr_of_symm (Z : Matrix (B × B) R ℂ) (h : ∀ p q r, Z (p,q) r = Z (q,p) r) : Degr Z := by
  have hf : flipBC Z = Z := by ext ⟨p,q⟩ r; exact h q p r
  refine ⟨Unit, inferInstance, inferInstance,
    ⟨Matrix.of fun i b => if i.1 = b then 1 else 0, ?_⟩, fun σ => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have hs : trL (Z * σ * Zᴴ) = trR (Z * σ * Zᴴ) := by
      ext e f; rw [act_flip, act_joint, hf]
    rw [hs]
    ext e f
    simp [Chan.out, trR, Matrix.mul_apply]

lemma coh_symm (Z : Matrix (B × B) R ℂ) (h : ∀ p q r, Z (p,q) r = Z (q,p) r) : coh Z = 0 := by
  have hf : flipBC Z = Z := by ext ⟨p,q⟩ r; exact h q p r
  have := coh_flip Z
  rw [hf] at this
  linarith

/-- An extendible operator has a zero-cost piece. -/
theorem piece_of_ext [Nonempty B] [Nonempty G] {J : Op (R × B)} (K : Matrix ((R × B) × B) G ℂ)
    (h1 : ∀ r e s f, ∑ e', ∑ g, K ((r,e),e') g * conj (K ((s,f),e') g) = J (r,e) (s,f))
    (h2 : ∀ r e s f, ∑ e', ∑ g, K ((r,e'),e) g * conj (K ((s,e'),f) g) = J (r,e) (s,f)) :
    Piece J 0 := by
  let Z : Matrix ((B × Option G) × (B × Option G)) R ℂ := Matrix.of fun i r =>
    match i with
    | ((x, none), (y, some g)) => K ((r,x),y) g
    | ((x, some g), (y, none)) => K ((r,y),x) g
    | _ => 0
  have hsym : ∀ p q r, Z (p,q) r = Z (q,p) r := by
    rintro ⟨x,f⟩ ⟨y,k⟩ r
    rcases f with _ | f <;> rcases k with _ | k <;> rfl
  have hZ : Piece (((2:ℝ):ℂ) • J) 0 := by
    refine .mk Z (degr_of_symm Z hsym) ?_ (coh_symm Z hsym).le
    ext ⟨r,b⟩ ⟨s,c⟩
    have hh : jointR (dropF Z) (r,b) (s,c) =
        (∑ y, ∑ g, K ((r,b),y) g * conj (K ((s,c),y) g)) +
        ∑ y, ∑ g, K ((r,y),b) g * conj (K ((s,y),c) g) := by
      simp only [jointR, dropF, Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
        Fintype.sum_option, Equiv.prodAssoc_symm_apply, id_eq, Z, map_zero, mul_zero, zero_add,
        add_zero, Finset.sum_const_zero]
      congr 1
      exact Finset.sum_comm
    rw [hh, h1, h2, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring_nf
  have := hZ.scale (t := 1/2) (by norm_num)
  rw [smul_smul, ← Complex.ofReal_mul] at this
  simpa using this

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
