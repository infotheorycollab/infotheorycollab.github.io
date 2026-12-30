import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Cover

/-! Covers of product channels. The cost is subadditive over the input marginals. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C E F G R X Y X' B' E' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  [Fintype F] [Fintype G] [Fintype R] [Fintype X] [Fintype Y] [Fintype X'] [Fintype B'] [Fintype E']
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  [DecidableEq R] [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq B'] [DecidableEq E']

/-- Relabel the basis of the input, output and environment of a channel. -/
def relabel (N : Chan X B E) (x : X' ≃ X) (b : B' ≃ B) (e : E' ≃ E) : Chan X' B' E' where
  V := N.V.submatrix (Equiv.prodCongr b e) x
  iso := by
    ext i j
    have h := congrFun (congrFun N.iso (x i)) (x j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply] at h ⊢
    rw [(Equiv.prodCongr b e).sum_comp (fun z => star (N.V z (x i)) * N.V z (x j)), h]
    simp [Matrix.one_apply]

lemma relabel_joint (N : Chan X B E) (x : X' ≃ X) (b : B' ≃ B) (e : E' ≃ E) (σ : Op X') :
    (relabel N x b e).V * σ * (relabel N x b e).Vᴴ =
      (N.V * σ.submatrix x.symm x.symm * N.Vᴴ).submatrix (Equiv.prodCongr b e)
        (Equiv.prodCongr b e) := by
  ext i j
  simp only [relabel, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  rw [← x.sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  rw [← x.sum_comp]
  simp

lemma relabel_out (N : Chan X B E) (x : X' ≃ X) (b : B' ≃ B) (e : E' ≃ E) (σ : Op X') :
    (relabel N x b e).out σ = (N.out (σ.submatrix x.symm x.symm)).submatrix b b := by
  rw [Chan.out, relabel_joint]
  ext i j
  exact e.sum_comp (fun k => (N.V * σ.submatrix x.symm x.symm * N.Vᴴ) (b i,k) (b j,k))

lemma relabel_env (N : Chan X B E) (x : X' ≃ X) (b : B' ≃ B) (e : E' ≃ E) (σ : Op X') :
    (relabel N x b e).env σ = (N.env (σ.submatrix x.symm x.symm)).submatrix e e := by
  rw [Chan.env, relabel_joint]
  ext i j
  exact b.sum_comp (fun k => (N.V * σ.submatrix x.symm x.symm * N.Vᴴ) (k,e i) (k,e j))

lemma relabel_ic (N : Chan X B E) (x : X' ≃ X) (b : B' ≃ B) (e : E' ≃ E) (σ : Op X') :
    (relabel N x b e).ic σ = N.ic (σ.submatrix x.symm x.symm) := by
  rw [Chan.ic, relabel_out, relabel_env, S_equiv, S_equiv, Chan.ic]

lemma Bd.relabel {N : Chan X B E} {ρ : Op X} {c : ℝ} (h : Bd N ρ c)
    (x : X' ≃ X) (b : B' ≃ B) (e : E' ≃ E) :
    Bd (relabel N x b e) (ρ.submatrix x x) c := by
  obtain ⟨F, E₂, _, _, _, _, _, _, H, ⟨G, _, _, D, hD⟩, hm, hc⟩ := h
  let e₁ := Equiv.prodCongr b (Equiv.refl F)
  refine ⟨F, E₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    QubitPrivateQuantumGap.relabel H x e₁ (Equiv.refl E₂),
    ⟨G, inferInstance, inferInstance, QubitPrivateQuantumGap.relabel D e₁ (Equiv.refl _) (Equiv.refl _), ?_⟩,
    ?_, ?_⟩
  · intro σ
    change (QubitPrivateQuantumGap.relabel D e₁ _ _).out
      ((QubitPrivateQuantumGap.relabel H x e₁ _).out σ) =
      (QubitPrivateQuantumGap.relabel H x e₁ _).env σ
    rw [relabel_out, relabel_out, relabel_env]
    have hs (τ : Op (B × F)) : (τ.submatrix e₁ e₁).submatrix e₁.symm e₁.symm = τ := by
      ext i j; simp
    rw [hs]
    congr 1
    exact hD _
  · intro σ
    rw [relabel_out, relabel_out, ← hm]
    rfl
  · rw [relabel_ic]
    have hs : (ρ.submatrix x x).submatrix x.symm x.symm = ρ := by ext i j; simp
    rwa [hs]

lemma trR_kron (S₁ : Op A) (T : Op B) : trR (S₁ ⊗ₖ T) = T.trace • S₁ := by
  ext i j
  simp [trR, kroneckerMap_apply, Matrix.trace, ← Finset.mul_sum, mul_comm]

lemma trL_kron (S₁ : Op A) (T : Op B) : trL (S₁ ⊗ₖ T) = S₁.trace • T := by
  ext i j
  simp [trL, kroneckerMap_apply, Matrix.trace, Finset.sum_mul]

lemma tensor_trR (N : Chan X B E) (L : Chan Y C F) (ρ : Op (X × Y)) :
    trR ((N.tensor L).out ρ) = N.out (trR ρ) := by
  conv_lhs => rw [kron_parts ρ]
  conv_rhs => rw [kron_parts ρ]
  simp only [out_sum, trR_sum, Chan.tensor_out, trR_kron, out_trace, Block.out_smul]

lemma tensor_trL (N : Chan X B E) (L : Chan Y C F) (ρ : Op (X × Y)) :
    trL ((N.tensor L).out ρ) = L.out (trL ρ) := by
  conv_lhs => rw [kron_parts ρ]
  conv_rhs => rw [kron_parts ρ]
  simp only [out_sum, trL_sum, Chan.tensor_out, trL_kron, out_trace, Block.out_smul]

lemma tensor_env_trR (N : Chan X B E) (L : Chan Y C F) (ρ : Op (X × Y)) :
    trR ((N.tensor L).env ρ) = N.env (trR ρ) := by
  conv_lhs => rw [kron_parts ρ]
  conv_rhs => rw [kron_parts ρ]
  simp only [env_sum, trR_sum, Chan.tensor_env, trR_kron, env_trace, env_smul]

lemma tensor_env_trL (N : Chan X B E) (L : Chan Y C F) (ρ : Op (X × Y)) :
    trL ((N.tensor L).env ρ) = L.env (trL ρ) := by
  conv_lhs => rw [kron_parts ρ]
  conv_rhs => rw [kron_parts ρ]
  simp only [env_sum, trL_sum, Chan.tensor_env, trL_kron, env_trace, env_smul]

lemma refOut_sum (D : Chan B E G) {J : Type} [Fintype J] (T : J → Op (R × B)) :
    D.refOut (∑ j, T j) = ∑ j, D.refOut (T j) := by
  simp only [← Block.carry_out, out_sum]

lemma refOut_kron (D : Chan B E G) (S₁ : Op R) (T : Op B) :
    D.refOut (S₁ ⊗ₖ T) = S₁ ⊗ₖ D.out T := by
  rw [← Block.carry_out, Block.carry_tensor]

/-- Applying local channels one after the other. -/
lemma tensor_steps (D : Chan X B E) (K : Chan Y C F) (ρ : Op (X × Y)) :
    (D.refOut ((K.refOut ρ).submatrix Prod.swap Prod.swap)).submatrix Prod.swap Prod.swap =
      (D.tensor K).out ρ := by
  have hsub {J P Q : Type} [Fintype J] (T : J → Op P) (f : Q → P) :
      (∑ j, T j).submatrix f f = ∑ j, (T j).submatrix f f := by
    ext i j; simp [Matrix.sum_apply]
  have hswap {P Q : Type} (S₁ : Op P) (T : Op Q) :
      (S₁ ⊗ₖ T).submatrix Prod.swap Prod.swap = T ⊗ₖ S₁ := by
    ext i j; simp [kroneckerMap_apply, mul_comm]
  rw [kron_parts ρ]
  simp only [refOut_sum, hsub, refOut_kron, hswap, out_sum, Chan.tensor_out]

/-- Mutual information does not increase under local channels. -/
lemma mutual_dpi (D : Chan X B E) (K : Chan Y C F) {ρ : Op (X × Y)} (h : ρ.PosSemidef) :
    S (D.out (trR ρ)) + S (K.out (trL ρ)) - S ((D.tensor K).out ρ) ≤
      S (trR ρ) + S (trL ρ) - S ρ := by
  have h1 := cond_dpi K h
  have hp : (K.refOut ρ).PosSemidef := by rw [← Block.carry_out]; exact out_pos _ h
  have h2 := cond_dpi D (hp.submatrix Prod.swap)
  have hl {P Q : Type} [Fintype P] [Fintype Q] (τ : Op (P × Q)) :
      trL (τ.submatrix Prod.swap Prod.swap) = trR τ := rfl
  have hr {P Q : Type} [Fintype P] [Fintype Q] (τ : Op (P × Q)) :
      trR (τ.submatrix Prod.swap Prod.swap) = trL τ := rfl
  have hstep := tensor_steps D K ρ
  have hS : S (D.refOut ((K.refOut ρ).submatrix Prod.swap Prod.swap)) = S ((D.tensor K).out ρ) := by
    rw [← hstep, S_swap]
  have hD : trL (D.refOut ((K.refOut ρ).submatrix Prod.swap Prod.swap)) = D.out (trR ρ) := by
    rw [← hr, hstep, tensor_trR]
  have hK : trL (K.refOut ρ) = K.out (trL ρ) := by
    rw [kron_parts ρ]
    simp only [refOut_sum, trL_sum, refOut_kron, trL_kron, out_sum, Block.out_smul]
  have hR : trR (K.refOut ρ) = trR ρ := by
    rw [kron_parts ρ]
    simp only [refOut_sum, trR_sum, refOut_kron, trR_kron, out_trace]
  rw [conditional, conditional, hK] at h1
  rw [conditional, conditional, hS, hD, S_swap, hl, hR] at h2
  linarith

def groupOut (B F C G : Type) : (B × C) × (F × G) ≃ (B × F) × (C × G) :=
  Equiv.prodProdProdComm B C F G

theorem Bd.tensor {N : Chan X B E} {L : Chan Y C G} {ρ : Op (X × Y)} {c d : ℝ}
    (hρ : ρ.PosSemidef) (h : Bd N (trR ρ) c) (k : Bd L (trL ρ) d) :
    Bd (N.tensor L) ρ (c + d) := by
  obtain ⟨F₁, E₁, _, _, _, _, _, _, H, ⟨G₁, _, _, D, hD⟩, hm, hc⟩ := h
  obtain ⟨F₂, E₂, _, _, _, _, _, _, K, ⟨G₂, _, _, P, hP⟩, km, kc⟩ := k
  let g := groupOut B F₁ C F₂
  have hDP (σ : Op (X × Y)) : (D.tensor P).out ((H.tensor K).out σ) = (H.tensor K).env σ := by
    rw [kron_parts σ]
    simp only [out_sum, env_sum, Chan.tensor_out, Chan.tensor_env]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    · exact hD _
    · exact hP _
  have hs (τ : Op ((B × F₁) × (C × F₂))) : (τ.submatrix g g).submatrix g.symm g.symm = τ := by
    ext i j; simp
  refine ⟨F₁ × F₂, E₁ × E₂, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    QubitPrivateQuantumGap.relabel (H.tensor K) (Equiv.refl _) g (Equiv.refl _),
    ⟨G₁ × G₂, inferInstance, inferInstance,
      QubitPrivateQuantumGap.relabel (D.tensor P) g (Equiv.refl _) (Equiv.refl _), ?_⟩, ?_, ?_⟩
  · intro σ
    change (QubitPrivateQuantumGap.relabel (D.tensor P) g _ _).out
      ((QubitPrivateQuantumGap.relabel (H.tensor K) _ g _).out σ) =
      (QubitPrivateQuantumGap.relabel (H.tensor K) _ g _).env σ
    rw [relabel_out, relabel_out, relabel_env, hs, hDP]
  · intro σ
    rw [relabel_out]
    change trR (((H.tensor K).out σ).submatrix g g) = _
    rw [kron_parts σ]
    simp only [out_sum, Chan.tensor_out]
    ext ⟨b,a⟩ ⟨b',a'⟩
    simp only [trR, Matrix.of_apply, Matrix.submatrix_apply, Matrix.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [kroneckerMap_apply, ← hm, ← km]
    simp only [trR, Matrix.of_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rfl
  · rw [relabel_ic]
    change (H.tensor K).ic ρ ≤ c + d
    have hq := mutual_dpi D P (out_pos (H.tensor K) hρ)
    rw [hDP, tensor_trR, tensor_trL] at hq
    have h1 : D.out (H.out (trR ρ)) = H.env (trR ρ) := hD _
    have h2 : P.out (K.out (trL ρ)) = K.env (trL ρ) := hP _
    rw [h1, h2] at hq
    simp only [Chan.ic] at hc kc ⊢
    linarith

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
