import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CitedInputs
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.TwoLetterKkt
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.AlhejjiSmith

/-! # The BSSC converse barrier decomposition -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private lemma map_pair_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : ProbDist α) (f : α → β) (g : α → γ) :
    (Q.map (fun a => (f a, g a))).fst = Q.map f := by
  classical
  refine probDist_eq_of_pmf_eq fun b => ?_
  simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b
  · rw [if_pos h, Finset.sum_eq_single (g a)]
    · simp [h]
    · intro c _ hc; simp [hc.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]; refine Finset.sum_eq_zero fun c _ => by simp [h]

private lemma map_pair_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (Q : ProbDist α) (f : α → β) (g : α → γ) :
    (Q.map (fun a => (f a, g a))).snd = Q.map g := by
  classical
  refine probDist_eq_of_pmf_eq fun c => ?_
  simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = c
  · rw [if_pos h, Finset.sum_eq_single (f a)]
    · simp [h]
    · intro b _ hb; simp [hb.symm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]; refine Finset.sum_eq_zero fun b _ => by simp [h]

/-! ### Part (c): Convex-Concave Barrier Inequality & Projective Cone Convexity -/

/-- **Theorem 4(c), singularity-free chain-rule identity:**
`H(U, V) - H(V, Z) = H(U | Z, V) - H(Z | U, V)` for any joint distribution `P` of `(U, V, Z)`. -/
theorem singularity_free_entropy_identity {U V Z : Type*} [Fintype U] [Fintype V] [Fintype Z]
    (P : ProbDist (U × V × Z)) :
    shannonEntropy (P.map (fun t => (t.1, t.2.1))) -
    shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) =
    condEntropy (P.map (fun t => (t.1, (t.2.2, t.2.1)))) -
    condEntropy (P.map (fun t => (t.2.2, (t.1, t.2.1)))) := by
  unfold condEntropy
  have hsnd1 : (P.map (fun t => (t.1, (t.2.2, t.2.1)))).snd = P.map (fun t => (t.2.2, t.2.1)) := by
    classical
    refine probDist_eq_of_pmf_eq fun zv => ?_
    simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.2.2, t.2.1) = zv
    · rw [if_pos h, Finset.sum_eq_single t.1]
      · simp [h]
      · intro u _ hu; simp [hu.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun u _ => by simp [h]
  have hsnd2 : (P.map (fun t => (t.2.2, (t.1, t.2.1)))).snd = P.map (fun t => (t.1, t.2.1)) := by
    classical
    refine probDist_eq_of_pmf_eq fun uv => ?_
    simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.1, t.2.1) = uv
    · rw [if_pos h, Finset.sum_eq_single t.2.2]
      · simp [h]
      · intro z _ hz; simp [hz.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun z _ => by simp [h]
  let e1 : (U × Z × V) ≃ (Z × U × V) :=
    { toFun := fun t => (t.2.1, t.1, t.2.2)
      invFun := fun t => (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 : P.map (fun t => (t.2.2, (t.1, t.2.1))) =
      (P.map (fun t => (t.1, (t.2.2, t.2.1)))).map e1 := by rw [Bridge.map_comp_eq]; rfl
  have h2 : P.map (fun t => (t.2.2, t.2.1)) =
      (P.map (fun t => (t.2.1, t.2.2))).map (Equiv.prodComm V Z) := by rw [Bridge.map_comp_eq]; rfl
  rw [hsnd1, hsnd2, h1, h2, Bridge.shannonEntropy_map_equiv e1,
    Bridge.shannonEntropy_map_equiv (Equiv.prodComm V Z)]
  ring

/-- **Theorem 4(c), Convex-Concave Barrier Inequality (`eq:barrier_ineq`):**
If `G = Φ + Ψ_c + Ψ_k` where along `P(δ) = (1 - δ) P̃ + δ Q` (`δ ∈ [0, δ₀]`, `δ₀ ∈ (0, 1)`):
1. `Φ(P(δ)) = (1 - δ) Φ(P̃) + δ Φ(Q)` (affine on the ray),
2. `Ψ_c(P(δ)) - Ψ_c(P̃) ≤ δ g_c` (supporting gradient upper bound of concave `Ψ_c`),
3. `Ψ_k` is convex along `δ ∈ [0, δ₀]`,
then for every `δ ∈ [0, δ₀]`,
`G(P(δ)) ≤ G(P̃) + δ * (Φ(Q) - Φ(P̃) + g_c + (1 / δ₀) * (Ψ_k(P(δ₀)) - Ψ_k(P̃)))`. -/
theorem convex_concave_barrier_ineq
    {Φ Ψc Ψk : ℝ → ℝ} {δ δ0 gc : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ δ0) (hδ0_pos : 0 < δ0)
    (hΦ : Φ δ = (1 - δ) * Φ 0 + δ * Φ 1)
    (hΨc : Ψc δ - Ψc 0 ≤ δ * gc)
    (hΨk : ConcaveOn ℝ (Set.Icc (0 : ℝ) δ0) (fun t => -Ψk t)) :
    (Φ δ + Ψc δ + Ψk δ) ≤
      (Φ 0 + Ψc 0 + Ψk 0) +
      δ * ((Φ 1 - Φ 0) + gc + (1 / δ0) * (Ψk δ0 - Ψk 0)) := by
  have ht0 : 0 ≤ δ / δ0 := div_nonneg hδ0 hδ0_pos.le
  have ht1 : δ / δ0 ≤ 1 := (div_le_one hδ0_pos).mpr hδ1
  have hconc := hΨk.2 ⟨le_rfl, hδ0_pos.le⟩ ⟨hδ0_pos.le, le_rfl⟩
    (show (0 : ℝ) ≤ 1 - δ / δ0 by linarith) ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  have hcomb : (1 - δ / δ0) * 0 + (δ / δ0) * δ0 = δ := by field_simp [hδ0_pos.ne']; ring
  rw [hcomb] at hconc
  have hΨk_le : Ψk δ - Ψk 0 ≤ δ * ((1 / δ0) * (Ψk δ0 - Ψk 0)) := by
    have h1 : Ψk δ ≤ (1 - δ / δ0) * Ψk 0 + (δ / δ0) * Ψk δ0 := by linarith
    have h2 : (1 - δ / δ0) * Ψk 0 + (δ / δ0) * Ψk δ0 - Ψk 0 =
        δ * ((1 / δ0) * (Ψk δ0 - Ψk 0)) := by field_simp [hδ0_pos.ne']; ring
    linarith
  linarith

/-- **Theorem 4(c), convexity of the projective cone `C(B, δ₀)`:**
For any convex set `B ⊂ ℝ^d`, any convex set `Qset ⊂ ℝ^d` (such as `{ Q(a) | a ∈ [0, 1] }`),
and any `δ₀ ∈ (0, 1)`, the projective cone
`C(B, δ₀) = { (1 - δ) P̃ + δ Q | P̃ ∈ B, Q ∈ Qset, δ ∈ [0, δ₀] }` is convex. -/
theorem projectiveCone_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B Qset : Set E} (hB : Convex ℝ B) (hQ : Convex ℝ Qset)
    {δ0 : ℝ} (hδ0_pos : 0 ≤ δ0) (hδ0_lt : δ0 < 1) :
    Convex ℝ { P : E | ∃ Ptilde ∈ B, ∃ Q ∈ Qset, ∃ δ ∈ Set.Icc (0 : ℝ) δ0,
      P = (1 - δ) • Ptilde + δ • Q } := by
  rintro P₁ ⟨Pt₁, hPt₁, Q₁, hQ₁, δ₁, hδ₁, rfl⟩ P₂ ⟨Pt₂, hPt₂, Q₂, hQ₂, δ₂, hδ₂, rfl⟩
    γ₁ γ₂ hγ₁ hγ₂ hγsum
  set δbar := γ₁ * δ₁ + γ₂ * δ₂ with hδbar_def
  have hδbar_mem : δbar ∈ Set.Icc (0 : ℝ) δ0 := by
    refine ⟨add_nonneg (mul_nonneg hγ₁ hδ₁.1) (mul_nonneg hγ₂ hδ₂.1), ?_⟩
    calc γ₁ * δ₁ + γ₂ * δ₂ ≤ γ₁ * δ0 + γ₂ * δ0 :=
          add_le_add (mul_le_mul_of_nonneg_left hδ₁.2 hγ₁) (mul_le_mul_of_nonneg_left hδ₂.2 hγ₂)
      _ = (γ₁ + γ₂) * δ0 := (add_mul _ _ _).symm
      _ = δ0 := by rw [hγsum, one_mul]
  have h1m_pos : 0 < 1 - δbar := by linarith [hδbar_mem.2]
  -- Convex combination for Ptilde
  set a₁ := γ₁ * (1 - δ₁) / (1 - δbar)
  set a₂ := γ₂ * (1 - δ₂) / (1 - δbar)
  have ha₁ : 0 ≤ a₁ := div_nonneg (mul_nonneg hγ₁ (by linarith [hδ₁.2])) h1m_pos.le
  have ha₂ : 0 ≤ a₂ := div_nonneg (mul_nonneg hγ₂ (by linarith [hδ₂.2])) h1m_pos.le
  have hasum : a₁ + a₂ = 1 := by
    simp only [a₁, a₂, ← add_div]
    rw [div_eq_one_iff_eq h1m_pos.ne']
    calc γ₁ * (1 - δ₁) + γ₂ * (1 - δ₂) = (γ₁ + γ₂) - (γ₁ * δ₁ + γ₂ * δ₂) := by ring
      _ = 1 - δbar := by rw [hγsum, ← hδbar_def]
  have hPt_mem : a₁ • Pt₁ + a₂ • Pt₂ ∈ B := hB hPt₁ hPt₂ ha₁ ha₂ hasum
  by_cases hδbar0 : δbar = 0
  · -- Then γ₁ δ₁ = 0 and γ₂ δ₂ = 0, so Q can be Q₁
    have h1 : γ₁ * δ₁ = 0 := le_antisymm (by linarith [mul_nonneg hγ₂ hδ₂.1]) (mul_nonneg hγ₁ hδ₁.1)
    have h2 : γ₂ * δ₂ = 0 := le_antisymm (by linarith [mul_nonneg hγ₁ hδ₁.1]) (mul_nonneg hγ₂ hδ₂.1)
    refine ⟨a₁ • Pt₁ + a₂ • Pt₂, hPt_mem, Q₁, hQ₁, 0, ⟨le_rfl, hδ0_pos⟩, ?_⟩
    simp only [sub_zero, one_smul, zero_smul, add_zero, smul_add, smul_smul, h1, h2]
    have ha1' : a₁ = γ₁ * (1 - δ₁) := by simp [a₁, hδbar0]
    have ha2' : a₂ = γ₂ * (1 - δ₂) := by simp [a₂, hδbar0]
    rw [ha1', ha2']
    simp only [one_mul]
  · have hδbar_pos : 0 < δbar := lt_of_le_of_ne hδbar_mem.1 (Ne.symm hδbar0)
    set b₁ := γ₁ * δ₁ / δbar
    set b₂ := γ₂ * δ₂ / δbar
    have hb₁ : 0 ≤ b₁ := div_nonneg (mul_nonneg hγ₁ hδ₁.1) hδbar_pos.le
    have hb₂ : 0 ≤ b₂ := div_nonneg (mul_nonneg hγ₂ hδ₂.1) hδbar_pos.le
    have hbsum : b₁ + b₂ = 1 := by
      simp only [b₁, b₂, ← add_div]
      exact div_self hδbar0
    have hQ_mem : b₁ • Q₁ + b₂ • Q₂ ∈ Qset := hQ hQ₁ hQ₂ hb₁ hb₂ hbsum
    refine ⟨a₁ • Pt₁ + a₂ • Pt₂, hPt_mem, b₁ • Q₁ + b₂ • Q₂, hQ_mem, δbar, hδbar_mem, ?_⟩
    simp only [smul_add, smul_smul]
    have hc1 : (1 - δbar) * a₁ = γ₁ * (1 - δ₁) := mul_div_cancel₀ _ h1m_pos.ne'
    have hc2 : (1 - δbar) * a₂ = γ₂ * (1 - δ₂) := mul_div_cancel₀ _ h1m_pos.ne'
    have hc3 : δbar * b₁ = γ₁ * δ₁ := mul_div_cancel₀ _ hδbar0
    have hc4 : δbar * b₂ = γ₂ * δ₂ := mul_div_cancel₀ _ hδbar0
    rw [hc1, hc2, hc3, hc4]
    abel

/-! ### Part (c) (Full): Channel-Specific DC Decomposition and Barrier Inequality -/

/-- Concave part `c_new(P) = (1/2) H(Y) + (1/2) H(Z) + H(U | Z, V) - H(Z | U, V)` of `G_T(1/2, 0; P)`. -/
noncomputable def dualFuncG_cNew {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) : ℝ :=
  let J := bcDualJoint T P
  (1 / 2 : ℝ) * shannonEntropy (J.map (fun z => z.2.1)) +
  (1 / 2 : ℝ) * shannonEntropy (J.map (fun z => z.2.2)) +
  condEntropy (J.map (fun z => (z.1.1, (z.2.2, z.1.2.1)))) -
  condEntropy (J.map (fun z => (z.2.2, (z.1.1, z.1.2.1))))

/-- Convex part `k_new(P) = -H(U, Y)` of `G_T(1/2, 0; P)`. -/
noncomputable def dualFuncG_kNew {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) : ℝ :=
  -shannonEntropy ((bcDualJoint T P).map (fun z => (z.1.1, z.2.1)))

/-- Affine part `Φ(P) = H(U | V) - H(Z | V)` in the barrier decomposition. -/
noncomputable def barrierPhi {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) : ℝ :=
  let J := bcDualJoint T P
  condEntropy (J.map (fun z => (z.1.1, z.1.2.1))) -
  condEntropy (J.map (fun z => (z.2.2, z.1.2.1)))

/-- Concave part `Ψ_c(P) = (1/2) (H(Y) + H(Z))` in the barrier decomposition. -/
noncomputable def barrierPsiC {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) : ℝ :=
  let J := bcDualJoint T P
  (1 / 2 : ℝ) * shannonEntropy (J.map (fun z => z.2.1)) +
  (1 / 2 : ℝ) * shannonEntropy (J.map (fun z => z.2.2))

/-- **Theorem 4(c), singularity-free DC decomposition and barrier decomposition:**
For any finite DMBC `T` and `P : ProbDist (U × V × X)`,
`G_T(1/2, 0; P) = c_new(P) + k_new(P) = Φ(P) + Ψ_c(P) + k_new(P)`. -/
theorem dualFuncG_dc_and_barrier_decomp {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) :
    dualFuncG T (1 / 2) (fun _ => 0) P = dualFuncG_cNew T P + dualFuncG_kNew T P ∧
    dualFuncG T (1 / 2) (fun _ => 0) P = barrierPhi T P + barrierPsiC T P + dualFuncG_kNew T P := by
  set J := bcDualJoint T P
  have hPUV : J.map (fun z => (z.1.1, z.1.2.1)) = P.map (fun t => (t.1, t.2.1)) := by
    classical
    refine probDist_eq_of_pmf_eq fun uv => ?_
    rcases uv with ⟨u, v⟩
    simp only [ProbDist.map, J, bcDualJoint, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ =>
      Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (u', v') = (u, v)
    · simp only [h, ↓reduceIte, ← Finset.mul_sum, ← Fintype.sum_prod_type, T.sum_one, mul_one]
    · simp [h]
  have hbar : dualFuncG T (1 / 2) (fun _ => 0) P =
      barrierPhi T P + barrierPsiC T P + dualFuncG_kNew T P := by
    unfold dualFuncG barrierPhi barrierPsiC dualFuncG_kNew mutualInfo condEntropy
    dsimp only
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    rw [map_pair_fst, map_pair_snd, map_pair_fst, map_pair_snd, map_pair_fst, map_pair_snd,
      map_pair_snd, map_pair_snd]
    have hV : J.map (fun z => z.1.2.1) = P.map (fun t => t.2.1) := by
      rw [← map_pair_snd J (fun z => z.1.1) (fun z => z.1.2.1), hPUV, map_pair_snd]
    have hU : J.map (fun z => z.1.1) = P.map (fun t => t.1) := by
      rw [← map_pair_fst J (fun z => z.1.1) (fun z => z.1.2.1), hPUV, map_pair_fst]
    have hVZ : shannonEntropy (J.map (fun z => (z.2.2, z.1.2.1))) =
        shannonEntropy (J.map (fun z => (z.1.2.1, z.2.2))) := by
      have : J.map (fun z => (z.2.2, z.1.2.1)) =
          (J.map (fun z => (z.1.2.1, z.2.2))).map (Equiv.prodComm V Z) := by
        rw [Bridge.map_comp_eq]; rfl
      rw [this, Bridge.shannonEntropy_map_equiv (Equiv.prodComm V Z)]
    rw [hPUV, hV, hU, hVZ]
    ring
  have hsing := singularity_free_entropy_identity (J.map (fun z => (z.1.1, z.1.2.1, z.2.2)))
  simp only [Bridge.map_comp_eq, Function.comp_def] at hsing
  have hdc : barrierPhi T P =
      condEntropy (J.map (fun z => (z.1.1, (z.2.2, z.1.2.1)))) -
      condEntropy (J.map (fun z => (z.2.2, (z.1.1, z.1.2.1)))) := by
    change condEntropy (J.map (fun z => (z.1.1, z.1.2.1))) -
      condEntropy (J.map (fun z => (z.2.2, z.1.2.1))) = _
    unfold condEntropy at hsing ⊢
    simp only [map_pair_snd] at hsing ⊢
    have hVZ : shannonEntropy (J.map (fun z => (z.2.2, z.1.2.1))) =
        shannonEntropy (J.map (fun z => (z.1.2.1, z.2.2))) := by
      have : J.map (fun z => (z.2.2, z.1.2.1)) =
          (J.map (fun z => (z.1.2.1, z.2.2))).map (Equiv.prodComm V Z) := by
        rw [Bridge.map_comp_eq]; rfl
      rw [this, Bridge.shannonEntropy_map_equiv (Equiv.prodComm V Z)]
    rw [hVZ] at hsing ⊢
    linarith only [hsing]
  refine ⟨?_, hbar⟩
  rw [hbar, hdc]
  unfold dualFuncG_cNew barrierPsiC dualFuncG_kNew
  ring

/-- `bcDualJoint T` commutes with convex mixtures `Bridge.probMix`. -/
private lemma bcDualJoint_probMix {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (P₁ P₂ : ProbDist (U × V × X)) :
    bcDualJoint T (Bridge.probMix t ht0 ht1 P₁ P₂) =
      Bridge.probMix t ht0 ht1 (bcDualJoint T P₁) (bcDualJoint T P₂) := by
  refine probDist_eq_of_pmf_eq fun z => ?_
  simp only [bcDualJoint, Bridge.probMix]; ring

/-- `ProbDist.map` commutes with `Bridge.probMix`. -/
lemma map_probMix {α β : Type*} [Fintype α] [Fintype β]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (P₁ P₂ : ProbDist α) (f : α → β) :
    (Bridge.probMix t ht0 ht1 P₁ P₂).map f =
      Bridge.probMix t ht0 ht1 (P₁.map f) (P₂.map f) := by
  classical
  refine probDist_eq_of_pmf_eq fun b => ?_
  simp only [ProbDist.map, Bridge.probMix]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private theorem barrier_output_entropy_mix_ge {X Y Z U V R : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype R]
    (T : BroadcastChannel X Y Z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (P Q : ProbDist (U × V × X)) (f : (U × V × X) × (Y × Z) → R) :
    t * shannonEntropy ((bcDualJoint T P).map f) +
      (1 - t) * shannonEntropy ((bcDualJoint T Q).map f) ≤
      shannonEntropy ((bcDualJoint T (Bridge.probMix t ht0 ht1 P Q)).map f) := by
  rw [bcDualJoint_probMix, map_probMix]
  exact Bridge.shannonEntropy_concave t ht0 ht1 _ _

/-- **Theorem 4(c), concavity of `Ψ_c` and convexity of `k_new = -H(U, Y)`:**
Along any mixture `P(δ) = (1 - δ) P̃ + δ Q`:
- `barrierPsiC T` is concave;
- `-dualFuncG_kNew T` (`H(U, Y)`) is concave (so `dualFuncG_kNew T` is convex). -/
theorem barrier_psiC_concave_and_kNew_convex {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Ptilde Q : ProbDist (U × V × X)) :
    let Pδ := Bridge.probMix (1 - δ) (by linarith) (by linarith) Ptilde Q
    (1 - δ) * barrierPsiC T Ptilde + δ * barrierPsiC T Q ≤ barrierPsiC T Pδ ∧
    dualFuncG_kNew T Pδ ≤ (1 - δ) * dualFuncG_kNew T Ptilde + δ * dualFuncG_kNew T Q := by
  intro Pδ
  have h1m0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h1m1 : 1 - δ ≤ 1 := by linarith
  have h1m : 1 - (1 - δ) = δ := by ring
  have hY := barrier_output_entropy_mix_ge T h1m0 h1m1 Ptilde Q (fun z => z.2.1)
  have hZ := barrier_output_entropy_mix_ge T h1m0 h1m1 Ptilde Q (fun z => z.2.2)
  have hUY := barrier_output_entropy_mix_ge T h1m0 h1m1 Ptilde Q (fun z => (z.1.1, z.2.1))
  rw [h1m] at hY hZ hUY
  unfold barrierPsiC dualFuncG_kNew
  constructor
  · linarith only [hY, hZ]
  · linarith only [hUY]

/-- Scaling a nonnegative conditional fibre scales its unnormalized entropy. -/
lemma barrier_fiber_entropy_mul {A : Type*} [Fintype A] (c : ℝ) (hc : 0 ≤ c)
    (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) :
    MutualInformationSharpContinuity.Gu (fun i => c * w i) = c * MutualInformationSharpContinuity.Gu w := by
  unfold MutualInformationSharpContinuity.Gu
  rw [← Finset.mul_sum]
  simp_rw [Bridge.negPLogP_mul hc (hw _), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Bridge.negPLogP_mul hc (Finset.sum_nonneg fun i _ => hw i)]
  ring

/-- Conditional entropy is affine across mixtures of distributions with disjoint conditioning supports. -/
private lemma condEntropy_affine_disjoint_snd {A V : Type*} [Fintype A] [Fintype V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (P₁ P₂ : ProbDist (A × V))
    (hdisj : ∀ v : V, P₁.snd.pmf v = 0 ∨ P₂.snd.pmf v = 0) :
    condEntropy (Bridge.probMix (1 - δ) (by linarith) (by linarith) P₁ P₂) =
      (1 - δ) * condEntropy P₁ + δ * condEntropy P₂ := by
  let G := MutualInformationSharpContinuity.Gu (α := A)
  have h1m0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h1m1 : 1 - (1 - δ) = δ := by ring
  have hZero (P : ProbDist (A × V)) (v : V) (h : P.snd.pmf v = 0) (a : A) :
      P.pmf (a, v) = 0 := by
    have hle : P.pmf (a, v) ≤ P.snd.pmf v :=
      Finset.single_le_sum (fun a _ => P.nonneg (a, v)) (Finset.mem_univ a)
    rw [h] at hle
    exact le_antisymm hle (P.nonneg _)
  simp only [MutualInformationSharpContinuity.condEntropy_eq_sum_Gu, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  change G (fun a => (1 - δ) * P₁.pmf (a, v) + (1 - (1 - δ)) * P₂.pmf (a, v)) =
    (1 - δ) * G (fun a => P₁.pmf (a, v)) + δ * G (fun a => P₂.pmf (a, v))
  rw [h1m1]
  rcases hdisj v with h | h
  · simp only [hZero P₁ v h, mul_zero, zero_add, G, MutualInformationSharpContinuity.Gu_zero]
    exact barrier_fiber_entropy_mul δ hδ0 _ (fun a => P₂.nonneg (a, v))
  · simp only [hZero P₂ v h, mul_zero, add_zero, G, MutualInformationSharpContinuity.Gu_zero]
    exact barrier_fiber_entropy_mul (1 - δ) h1m0 _ (fun a => P₁.nonneg (a, v))

/-- **Theorem 4(c), exact affineness of `Φ = H(U | V) - H(Z | V)` across disjoint `V`-supports:** -/
theorem barrierPhi_affine_disjoint_V {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Ptilde Q : ProbDist (U × V × X))
    (hdisj : ∀ v : V, (Ptilde.map (fun t => t.2.1)).pmf v = 0 ∨
      (Q.map (fun t => t.2.1)).pmf v = 0) :
    barrierPhi T (Bridge.probMix (1 - δ) (by linarith) (by linarith) Ptilde Q) =
      (1 - δ) * barrierPhi T Ptilde + δ * barrierPhi T Q := by
  unfold barrierPhi
  dsimp only
  rw [bcDualJoint_probMix, map_probMix, map_probMix]
  have hV_eq : ∀ R : ProbDist (U × V × X),
      ((bcDualJoint T R).map (fun z => (z.1.1, z.1.2.1))).snd = R.map (fun t => t.2.1) := by
    intro R
    rw [map_pair_snd]
    classical
    refine probDist_eq_of_pmf_eq fun v => ?_
    simp only [ProbDist.map, bcDualJoint, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v' _ =>
      Finset.sum_congr rfl fun x _ => ?_
    by_cases hv : v' = v
    · simp only [hv, ↓reduceIte, ← Finset.mul_sum, ← Fintype.sum_prod_type, T.sum_one, mul_one]
    · simp [hv]
  have hVz_eq : ∀ R : ProbDist (U × V × X),
      ((bcDualJoint T R).map (fun z => (z.2.2, z.1.2.1))).snd = R.map (fun t => t.2.1) := by
    intro R
    rw [map_pair_snd]
    rw [← hV_eq R, map_pair_snd]
  have h1 := condEntropy_affine_disjoint_snd hδ0 hδ1
    ((bcDualJoint T Ptilde).map (fun z => (z.1.1, z.1.2.1)))
    ((bcDualJoint T Q).map (fun z => (z.1.1, z.1.2.1)))
    (fun v => by rw [hV_eq, hV_eq]; exact hdisj v)
  have h2 := condEntropy_affine_disjoint_snd hδ0 hδ1
    ((bcDualJoint T Ptilde).map (fun z => (z.2.2, z.1.2.1)))
    ((bcDualJoint T Q).map (fun z => (z.2.2, z.1.2.1)))
    (fun v => by rw [hVz_eq, hVz_eq]; exact hdisj v)
  rw [h1, h2]; ring

/-- **Theorem 4(c), channel-specific Convex-Concave Barrier Inequality (`eq:barrier_ineq`):**
For any finite DMBC `T` (in particular `T = bcProd binarySkewSymmetricBC binarySkewSymmetricBC`),
any two distributions `Ptilde, Q : ProbDist (U × V × X)` with disjoint `V`-supports,
any `δ₀ ∈ (0, 1)`, any `δ ∈ [0, δ₀]`, and any supporting slope `gc` of `Ψ_c` at `Ptilde` along
`t ↦ (1 - t) Ptilde + t Q`,
`G_T(1/2, 0; P(δ)) ≤ G_T(1/2, 0; Ptilde) + δ * (Φ(Q) - Φ(Ptilde) + gc + (1 / δ₀) * (k_new(P(δ₀)) - k_new(Ptilde)))`. -/
theorem dualFuncG_convex_concave_barrier {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z)
    (Ptilde Q : ProbDist (U × V × X))
    (hdisj : ∀ v : V, (Ptilde.map (fun t => t.2.1)).pmf v = 0 ∨
      (Q.map (fun t => t.2.1)).pmf v = 0)
    {δ δ0 gc : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ δ0) (hδ0_pos : 0 < δ0) (hδ0_le1 : δ0 ≤ 1)
    (hgc : barrierPsiC T (Bridge.probMix (1 - δ) (by linarith) (by linarith) Ptilde Q) -
        barrierPsiC T Ptilde ≤ δ * gc) :
    let Pmix := fun (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) =>
      Bridge.probMix (1 - t) (by linarith) (by linarith) Ptilde Q
    dualFuncG T (1 / 2) (fun _ => 0) (Pmix δ hδ0 (le_trans hδ1 hδ0_le1)) ≤
      dualFuncG T (1 / 2) (fun _ => 0) Ptilde +
      δ * ((barrierPhi T Q - barrierPhi T Ptilde) + gc +
        (1 / δ0) * (dualFuncG_kNew T (Pmix δ0 hδ0_pos.le hδ0_le1) - dualFuncG_kNew T Ptilde)) := by
  intro Pmix
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp0 : ∀ t, 0 ≤ clamp t := fun t => le_max_left 0 _
  have hclamp1 : ∀ t, clamp t ≤ 1 := fun t => max_le (by norm_num) (min_le_left 1 t)
  have hclamp_id : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → clamp t = t := fun ht0 ht1 => by
    simp [clamp, min_eq_right ht1, max_eq_right ht0]
  let Φ : ℝ → ℝ := fun t => barrierPhi T (Pmix (clamp t) (hclamp0 t) (hclamp1 t))
  let Ψc : ℝ → ℝ := fun t => barrierPsiC T (Pmix (clamp t) (hclamp0 t) (hclamp1 t))
  let Ψk : ℝ → ℝ := fun t => dualFuncG_kNew T (Pmix (clamp t) (hclamp0 t) (hclamp1 t))
  have hP0 : Pmix 0 le_rfl (by norm_num) = Ptilde := by
    refine probDist_eq_of_pmf_eq fun z => by simp [Pmix, Bridge.probMix]
  have hP1 : Pmix 1 (by norm_num) le_rfl = Q := by
    refine probDist_eq_of_pmf_eq fun z => by simp [Pmix, Bridge.probMix]
  have hΦ0 : Φ 0 = barrierPhi T Ptilde := by
    simp only [Φ, hclamp_id le_rfl (by norm_num : (0 : ℝ) ≤ 1), hP0]
  have hΦ1 : Φ 1 = barrierPhi T Q := by
    simp only [Φ, hclamp_id (by norm_num : (0 : ℝ) ≤ 1) le_rfl, hP1]
  have hΨc0 : Ψc 0 = barrierPsiC T Ptilde := by
    simp only [Ψc, hclamp_id le_rfl (by norm_num : (0 : ℝ) ≤ 1), hP0]
  have hΨk0 : Ψk 0 = dualFuncG_kNew T Ptilde := by
    simp only [Ψk, hclamp_id le_rfl (by norm_num : (0 : ℝ) ≤ 1), hP0]
  have hΦ_δ : Φ δ = (1 - δ) * Φ 0 + δ * Φ 1 := by
    rw [hΦ0, hΦ1]
    simp only [Φ, hclamp_id hδ0 (le_trans hδ1 hδ0_le1), Pmix]
    exact barrierPhi_affine_disjoint_V T hδ0 (le_trans hδ1 hδ0_le1) Ptilde Q hdisj
  have hΨc_δ : Ψc δ - Ψc 0 ≤ δ * gc := by
    rw [hΨc0]
    simp only [Ψc, hclamp_id hδ0 (le_trans hδ1 hδ0_le1)]
    exact hgc
  have hΨk_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) δ0) (fun t => -Ψk t) := by
    refine ⟨convex_Icc 0 δ0, ?_⟩
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    simp only [smul_eq_mul]
    have ht1_le1 : t₁ ≤ 1 := le_trans ht₁.2 hδ0_le1
    have ht2_le1 : t₂ ≤ 1 := le_trans ht₂.2 hδ0_le1
    have hcomb_mem : a * t₁ + b * t₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht1_le1, ht2_le1]⟩
    simp only [Ψk, hclamp_id ht₁.1 ht1_le1, hclamp_id ht₂.1 ht2_le1,
      hclamp_id hcomb_mem.1 hcomb_mem.2]
    have hmix_eq : Pmix (a * t₁ + b * t₂) hcomb_mem.1 hcomb_mem.2 =
        Bridge.probMix (1 - b) (by linarith) (by linarith)
          (Pmix t₁ ht₁.1 ht1_le1) (Pmix t₂ ht₂.1 ht2_le1) := by
      refine probDist_eq_of_pmf_eq fun z => ?_
      simp only [Pmix, Bridge.probMix]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    rw [hmix_eq]
    have hconv := (barrier_psiC_concave_and_kNew_convex T hb (by linarith : b ≤ 1)
      (Pmix t₁ ht₁.1 ht1_le1) (Pmix t₂ ht₂.1 ht2_le1)).2
    have ha_eq : 1 - b = a := by linarith
    have hscale := congrArg (fun r => r * dualFuncG_kNew T (Pmix t₁ ht₁.1 ht1_le1)) ha_eq
    linarith only [hconv, hscale]
  have hmain := convex_concave_barrier_ineq hδ0 hδ1 hδ0_pos hΦ_δ hΨc_δ hΨk_conc
  have hL : Φ δ + Ψc δ + Ψk δ =
      dualFuncG T (1 / 2) (fun _ => 0) (Pmix δ hδ0 (le_trans hδ1 hδ0_le1)) := by
    simp only [Φ, Ψc, Ψk, hclamp_id hδ0 (le_trans hδ1 hδ0_le1)]
    exact (dualFuncG_dc_and_barrier_decomp T _).2.symm
  have hR0 : Φ 0 + Ψc 0 + Ψk 0 = dualFuncG T (1 / 2) (fun _ => 0) Ptilde := by
    rw [hΦ0, hΨc0, hΨk0]
    exact (dualFuncG_dc_and_barrier_decomp T Ptilde).2.symm
  have hΨk_δ0 : Ψk δ0 = dualFuncG_kNew T (Pmix δ0 hδ0_pos.le hδ0_le1) := by
    simp only [Ψk, hclamp_id hδ0_pos.le hδ0_le1]
  rw [hL, hR0, hΦ0, hΦ1, hΨk0, hΨk_δ0] at hmain
  exact hmain

private noncomputable def barrierEntropyLine {A : Type*} [Fintype A] (P Q : ProbDist A) (t : ℝ) : ℝ :=
  ∑ i, negPLogP ((1 - t) * P.pmf i + t * Q.pmf i)

noncomputable def barrierEntropySlope {A : Type*} [Fintype A] (P Q : ProbDist A) : ℝ :=
  ∑ i, -((Q.pmf i - P.pmf i) * log2 (P.pmf i) + (Q.pmf i - P.pmf i) / Real.log 2)

private lemma barrierEntropyLine_hasDerivAt {A : Type*} [Fintype A] (P Q : ProbDist A)
    (hP : ∀ i, 0 < P.pmf i) :
    HasDerivAt (barrierEntropyLine P Q) (barrierEntropySlope P Q) 0 := by
  unfold barrierEntropyLine barrierEntropySlope
  refine HasDerivAt.fun_sum fun i _ => ?_
  let a := P.pmf i
  let b := Q.pmf i - P.pmf i
  have ha : 0 < a := hP i
  have h := (linear_mul_log2_hasSecondDerivAt (b := b) ha).1.neg
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + b * t :=
    (show Continuous (fun t : ℝ => a + b * t) by fun_prop).continuousAt.eventually_const_lt
      (by simpa only [mul_zero, add_zero] using ha)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hNear] with t ht
  rw [show (1 - t) * P.pmf i + t * Q.pmf i = a + b * t by dsimp [a, b]; ring]
  simp only [negPLogP, if_neg (not_le.mpr ht), Pi.neg_apply]
  ring

private lemma barrierEntropyLine_concaveOn {A : Type*} [Fintype A] (P Q : ProbDist A) :
    ConcaveOn ℝ (Set.Icc 0 1) (barrierEntropyLine P Q) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro t ht u hu a b ha hb hab
  simp only [smul_eq_mul, barrierEntropyLine, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let f (v : ℝ) := (1 - v) * P.pmf i + v * Q.pmf i
  have hNonneg (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f v :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) (P.nonneg i)) (mul_nonneg hv.1 (Q.nonneg i))
  have hAff : f (a * t + b * u) = a * f t + b * f u := by
    dsimp [f]
    linear_combination -(P.pmf i) * hab
  change a * negPLogP (f t) + b * negPLogP (f u) ≤ negPLogP (f (a * t + b * u))
  rw [hAff]
  simpa only [smul_eq_mul] using concaveOn_negPLogP.2 (hNonneg t ht) (hNonneg u hu) ha hb hab

private lemma barrierEntropyLine_eq {A : Type*} [Fintype A] (P Q : ProbDist A) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    barrierEntropyLine P Q t = shannonEntropy (Bridge.probMix (1 - t) (sub_nonneg.mpr ht1) (by linarith) P Q) := by
  simp only [barrierEntropyLine, shannonEntropy, Bridge.probMix]
  rw [show 1 - (1 - t) = t by ring]

/-- The derivative of the concave entropy part in the direction from the old face to the added column. -/
noncomputable def barrierPsiC_directionalSlope {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P Q : ProbDist (U × V × X)) : ℝ :=
  (1 / 2 : ℝ) * barrierEntropySlope ((bcDualJoint T P).map (fun x => x.2.1)) ((bcDualJoint T Q).map (fun x => x.2.1)) +
  (1 / 2 : ℝ) * barrierEntropySlope ((bcDualJoint T P).map (fun x => x.2.2)) ((bcDualJoint T Q).map (fun x => x.2.2))

/-- The supporting tangent inequality for the concrete BSSC barrier entropy term. -/
theorem barrierPsiC_directional_upper {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P Q : ProbDist (U × V × X))
    (hY : ∀ y, 0 < ((bcDualJoint T P).map (fun x => x.2.1)).pmf y)
    (hZ : ∀ z, 0 < ((bcDualJoint T P).map (fun x => x.2.2)).pmf z)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    barrierPsiC T (Bridge.probMix (1 - δ) (sub_nonneg.mpr hδ1) (by linarith) P Q) - barrierPsiC T P ≤
      δ * barrierPsiC_directionalSlope T P Q := by
  let PY := (bcDualJoint T P).map (fun z => z.2.1)
  let PZ := (bcDualJoint T P).map (fun z => z.2.2)
  let QY := (bcDualJoint T Q).map (fun z => z.2.1)
  let QZ := (bcDualJoint T Q).map (fun z => z.2.2)
  let ψ (t : ℝ) := (1 / 2 : ℝ) * barrierEntropyLine PY QY t + (1 / 2 : ℝ) * barrierEntropyLine PZ QZ t
  have hΨ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      ψ t = barrierPsiC T (Bridge.probMix (1 - t) (sub_nonneg.mpr ht1) (by linarith) P Q) := by
    unfold ψ barrierPsiC
    rw [bcDualJoint_probMix]
    dsimp only
    rw [map_probMix, map_probMix,
      barrierEntropyLine_eq PY QY ht0 ht1, barrierEntropyLine_eq PZ QZ ht0 ht1]
  have hΨ0 : ψ 0 = barrierPsiC T P := by
    rw [hΨ 0 le_rfl zero_le_one]
    congr 1
    exact probDist_eq_of_pmf_eq fun x => by simp [Bridge.probMix]
  have hConc : ConcaveOn ℝ (Set.Icc 0 1) ψ :=
    ((barrierEntropyLine_concaveOn PY QY).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      ((barrierEntropyLine_concaveOn PZ QZ).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hDeriv : HasDerivAt ψ (barrierPsiC_directionalSlope T P Q) 0 :=
    ((barrierEntropyLine_hasDerivAt PY QY hY).const_mul (1 / 2)).add
      ((barrierEntropyLine_hasDerivAt PZ QZ hZ).const_mul (1 / 2))
  rw [← hΨ δ hδ0 hδ1, ← hΨ0]
  rcases hδ0.eq_or_lt with hZero | hPos
  · simp [← hZero]
  have h := hConc.slope_le_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hPos hDeriv
  rw [slope_def_field, sub_zero, div_le_iff₀ hPos] at h
  nlinarith only [h]

/-- The printed barrier inequality with the directional derivative of the actual entropy term. -/
theorem dualFuncG_barrier_with_directional_derivative {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P Q : ProbDist (U × V × X))
    (hDisjoint : ∀ v : V, (P.map (fun t => t.2.1)).pmf v = 0 ∨ (Q.map (fun t => t.2.1)).pmf v = 0)
    (hY : ∀ y, 0 < ((bcDualJoint T P).map (fun x => x.2.1)).pmf y)
    (hZ : ∀ z, 0 < ((bcDualJoint T P).map (fun x => x.2.2)).pmf z)
    {δ δ0 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ δ0) (hδ0pos : 0 < δ0) (hδ0lt : δ0 < 1) :
    let Pmix := fun (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) =>
      Bridge.probMix (1 - t) (by linarith) (by linarith) P Q
    dualFuncG T (1 / 2) (fun _ => 0) (Pmix δ hδ0 (hδ1.trans hδ0lt.le)) ≤
      dualFuncG T (1 / 2) (fun _ => 0) P + δ *
        ((barrierPhi T Q - barrierPhi T P) + barrierPsiC_directionalSlope T P Q +
          (1 / δ0) * (dualFuncG_kNew T (Pmix δ0 hδ0pos.le hδ0lt.le) - dualFuncG_kNew T P)) := by
  exact dualFuncG_convex_concave_barrier T P Q hDisjoint hδ0 hδ1 hδ0pos hδ0lt.le
    (barrierPsiC_directional_upper T P Q hY hZ hδ0 (hδ1.trans hδ0lt.le))

/-- Lift a distribution on the encoder table to the joint input law. -/
noncomputable def barrierEncodedLaw {X U V : Type*} [Fintype X] [Fintype U] [Fintype V]
    (f : U → V → X) (P : ProbDist (U × V)) : ProbDist (U × V × X) :=
  P.map fun u => (u.1, u.2, f u.1 u.2)

lemma barrier_map_positive_of_atom {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (project : A → B) (a : A) (b : B) (h : project a = b)
    (ha : 0 < P.pmf a) : 0 < (P.map project).pmf b := by
  let mass (t : A) := @ite ℝ (project t = b) (Classical.propDecidable _) (P.pmf t) 0
  change 0 < ∑ t, mass t
  have hAt : 0 < mass a := by simp [mass, h, ha]
  have hNonneg (t : A) : 0 ≤ mass t := by
    by_cases ht : project t = b
    · simpa [mass, ht] using P.nonneg t
    · simp [mass, ht]
  exact hAt.trans_le (Finset.single_le_sum (f := mass) (fun t _ => hNonneg t) (Finset.mem_univ a))

/-- A fully supported BSSC input law gives strictly positive output marginals at each receiver. -/
theorem bsscPower_dualMarginals_positive {n : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (P : ProbDist (U × V × BoolVec n))
    (hInput : ∀ x : BoolVec n, ∃ u v, 0 < P.pmf (u, v, x)) :
    let J := bcDualJoint (bcPower binarySkewSymmetricBC n) P
    (∀ y, 0 < (J.map (fun t => t.2.1)).pmf y) ∧ (∀ z, 0 < (J.map (fun t => t.2.2)).pmf z) := by
  classical
  intro J
  constructor
  · intro y
    let x : BoolVec n := fun _ => true
    let z : BoolVec n := fun _ => true
    obtain ⟨u, v, h⟩ := hInput x
    let p : (U × V × BoolVec n) × (BoolVec n × BoolVec n) := ((u, v, x), y, z)
    have hT : 0 < (bcPower binarySkewSymmetricBC n).trans x (y, z) := by
      change 0 < ∏ i : Fin n, binarySkewSymmetricBC.trans (x i) (y i, z i)
      exact Finset.prod_pos fun i _ => by norm_num [x, z, binarySkewSymmetricBC]
    have hp : 0 < J.pmf p := mul_pos h hT
    exact barrier_map_positive_of_atom J (fun t => t.2.1) p y rfl hp
  · intro z
    let x : BoolVec n := fun _ => false
    let y : BoolVec n := fun _ => false
    obtain ⟨u, v, h⟩ := hInput x
    let p : (U × V × BoolVec n) × (BoolVec n × BoolVec n) := ((u, v, x), y, z)
    have hT : 0 < (bcPower binarySkewSymmetricBC n).trans x (y, z) := by
      change 0 < ∏ i : Fin n, binarySkewSymmetricBC.trans (x i) (y i, z i)
      exact Finset.prod_pos fun i _ => by norm_num [x, y, binarySkewSymmetricBC]
    have hp : 0 < J.pmf p := mul_pos h hT
    exact barrier_map_positive_of_atom J (fun t => t.2.2) p z rfl hp

/-- The actual barrier inequality on a BSSC face with full input support. -/
theorem bsscPower_dualFuncG_barrier {n : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (P Q : ProbDist (U × V × BoolVec n))
    (hInput : ∀ x : BoolVec n, ∃ u v, 0 < P.pmf (u, v, x))
    (hDisjoint : ∀ v : V, (P.map (fun t => t.2.1)).pmf v = 0 ∨ (Q.map (fun t => t.2.1)).pmf v = 0)
    {δ δ0 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ δ0) (hδ0pos : 0 < δ0) (hδ0lt : δ0 < 1) :
    let T := bcPower binarySkewSymmetricBC n
    let Pmix := fun (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) =>
      Bridge.probMix (1 - t) (by linarith) (by linarith) P Q
    dualFuncG T (1 / 2) (fun _ => 0) (Pmix δ hδ0 (hδ1.trans hδ0lt.le)) ≤
      dualFuncG T (1 / 2) (fun _ => 0) P + δ *
        ((barrierPhi T Q - barrierPhi T P) + barrierPsiC_directionalSlope T P Q +
          (1 / δ0) * (dualFuncG_kNew T (Pmix δ0 hδ0pos.le hδ0lt.le) - dualFuncG_kNew T P)) := by
  obtain ⟨hY, hZ⟩ := bsscPower_dualMarginals_positive P hInput
  exact dualFuncG_barrier_with_directional_derivative _ P Q hDisjoint hY hZ hδ0 hδ1 hδ0pos hδ0lt

/-- The two-letter product encoder and an arbitrary added third column. -/
def bsscBarrierEncoder (third : Fin 2 → BoolVec 2) (u : Fin 2) (v : Fin 3) : BoolVec 2 :=
  if v = 2 then third u else fun i => if i = 0 then decide (v = 1) else decide (u = 1)

noncomputable def barrierFaceLaw (P : ProbDist (Fin 2 × Fin 2)) : ProbDist (Fin 2 × Fin 3) :=
  P.map fun p => (p.1, p.2.castSucc)

noncomputable def barrierAddedColumnLaw (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ProbDist (Fin 2 × Fin 3) :=
  (ProbDist.bernoulli (1 - a) (by linarith) (by linarith)).map
    fun b => ((if b then 1 else 0), 2)

private lemma barrierFaceEncoder_full_support (third : Fin 2 → BoolVec 2)
    (P : ProbDist (Fin 2 × Fin 2)) (hP : ∀ uv, 0 < P.pmf uv) (x : BoolVec 2) :
    ∃ u v, 0 < (barrierEncodedLaw (bsscBarrierEncoder third) (barrierFaceLaw P)).pmf (u, v, x) := by
  classical
  let u : Fin 2 := if x 1 then 1 else 0
  let v : Fin 2 := if x 0 then 1 else 0
  have he : bsscBarrierEncoder third u v.castSucc = x := by
    funext i
    fin_cases i <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;>
      simp [bsscBarrierEncoder, u, v, h₀, h₁]
  refine ⟨u, v.castSucc, ?_⟩
  unfold barrierEncodedLaw barrierFaceLaw
  rw [Bridge.map_comp_eq]
  let tag (uv : Fin 2 × Fin 2) := (uv.1, uv.2.castSucc, bsscBarrierEncoder third uv.1 uv.2.castSucc)
  change 0 < (P.map tag).pmf (u, v.castSucc, x)
  have hv : tag (u, v) = (u, v.castSucc, x) := by simp only [tag, he]
  exact barrier_map_positive_of_atom P tag (u, v) (u, v.castSucc, x) hv (hP (u, v))

private lemma barrierFaceColumn_disjoint (third : Fin 2 → BoolVec 2) (P : ProbDist (Fin 2 × Fin 2))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (v : Fin 3) :
    ((barrierEncodedLaw (bsscBarrierEncoder third) (barrierFaceLaw P)).map (fun t => t.2.1)).pmf v = 0 ∨
      ((barrierEncodedLaw (bsscBarrierEncoder third) (barrierAddedColumnLaw a ha0 ha1)).map (fun t => t.2.1)).pmf v = 0 := by
  classical
  by_cases hv : v = 2
  · left
    subst v
    unfold barrierEncodedLaw barrierFaceLaw
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]
    unfold ProbDist.map
    dsimp only
    refine Finset.sum_eq_zero fun uv _ => ?_
    have hne : uv.2.castSucc ≠ (2 : Fin 3) := by
      intro h
      have hval := congrArg Fin.val h
      have hu := uv.2.isLt
      simp at hval
      omega
    simp [Function.comp_def, hne]
  · right
    unfold barrierEncodedLaw barrierAddedColumnLaw
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]
    unfold ProbDist.map
    dsimp only
    exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hv]

/-- The printed BSSC two-letter barrier on the interior of the product face and its added column. -/
theorem bssc_productFace_barrier (third : Fin 2 → BoolVec 2) (P : ProbDist (Fin 2 × Fin 2))
    (hP : ∀ uv, 0 < P.pmf uv) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {δ δ0 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ δ0) (hδ0pos : 0 < δ0) (hδ0lt : δ0 < 1) :
    let T := bcPower binarySkewSymmetricBC 2
    let P₀ := barrierEncodedLaw (bsscBarrierEncoder third) (barrierFaceLaw P)
    let Q := barrierEncodedLaw (bsscBarrierEncoder third) (barrierAddedColumnLaw a ha0 ha1)
    let Pmix := fun (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) => Bridge.probMix (1 - t) (by linarith) (by linarith) P₀ Q
    dualFuncG T (1 / 2) (fun _ => 0) (Pmix δ hδ0 (hδ1.trans hδ0lt.le)) ≤
      dualFuncG T (1 / 2) (fun _ => 0) P₀ + δ *
        ((barrierPhi T Q - barrierPhi T P₀) + barrierPsiC_directionalSlope T P₀ Q +
          (1 / δ0) * (dualFuncG_kNew T (Pmix δ0 hδ0pos.le hδ0lt.le) - dualFuncG_kNew T P₀)) :=
  bsscPower_dualFuncG_barrier _ _ (barrierFaceEncoder_full_support third P hP)
    (barrierFaceColumn_disjoint third P a ha0 ha1) hδ0 hδ1 hδ0pos hδ0lt

private lemma barrier_fiber_entropy_superadd {A : Type*} [Fintype A]
    (v w : A → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) :
    MutualInformationSharpContinuity.Gu v + MutualInformationSharpContinuity.Gu w ≤
      MutualInformationSharpContinuity.Gu (v + w) := by
  let m := ∑ i, v i
  let n := ∑ i, w i
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => hv i
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun i _ => hw i
  have hzero (u : A → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 0) :
      u = fun _ => 0 := by
    funext i
    exact le_antisymm ((Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)).trans_eq hs) (hu i)
  rcases hm0.eq_or_lt with hm | hm
  · rw [hzero v hv hm.symm, MutualInformationSharpContinuity.Gu_zero]
    rw [show (fun _ : A => (0 : ℝ)) + w = w from funext (fun i => zero_add (w i)), zero_add]
  rcases hn0.eq_or_lt with hn | hn
  · rw [hzero w hw hn.symm, MutualInformationSharpContinuity.Gu_zero]
    rw [show v + (fun _ : A => (0 : ℝ)) = v from funext (fun i => add_zero (v i)), add_zero]
  have hmnp := add_pos hm hn
  let normalize (u : A → ℝ) (hu : ∀ i, 0 ≤ u i) (huPos : 0 < ∑ i, u i) : ProbDist A :=
    {pmf := fun i => u i / (∑ j, u j)
     nonneg := fun i => div_nonneg (hu i) huPos.le
     sum_one := by rw [← Finset.sum_div, div_self huPos.ne']}
  have hsum : ∑ i, (v + w) i = m + n := Finset.sum_add_distrib
  have hPosVW : 0 < ∑ i, (v + w) i := hsum.symm ▸ hmnp
  let Pv := normalize v hv hm
  let Pw := normalize w hw hn
  let Pvw := normalize (v + w) (fun i => add_nonneg (hv i) (hw i)) hPosVW
  have hG (u : A → ℝ) (hu : ∀ i, 0 ≤ u i) (huPos : 0 < ∑ i, u i) :
      MutualInformationSharpContinuity.Gu u = (∑ i, u i) * shannonEntropy (normalize u hu huPos) := by
    let p := normalize u hu huPos
    have hEq : u = fun i => (∑ j, u j) * p.pmf i := by
      funext i
      change u i = (∑ j, u j) * (u i / (∑ j, u j))
      field_simp [huPos.ne']
    calc MutualInformationSharpContinuity.Gu u = MutualInformationSharpContinuity.Gu (fun i => (∑ j, u j) * p.pmf i) :=
            congrArg _ hEq
      _ = (∑ i, u i) * MutualInformationSharpContinuity.Gu p.pmf := barrier_fiber_entropy_mul _ huPos.le _ p.nonneg
      _ = (∑ i, u i) * shannonEntropy p := by
        simp only [MutualInformationSharpContinuity.Gu, p.sum_one, show negPLogP 1 = 0 by simp [negPLogP, log2],
          sub_zero, shannonEntropy]
  let t := m / (m + n)
  have ht0 : 0 ≤ t := div_nonneg hm.le hmnp.le
  have ht1 : t ≤ 1 := (div_le_one hmnp).mpr (by linarith)
  have hQ : Pvw = Bridge.probMix t ht0 ht1 Pv Pw := by
    refine probDist_eq_of_pmf_eq fun i => ?_
    change (v i + w i) / (∑ j, (v + w) j) = t * (v i / m) + (1 - t) * (w i / n)
    rw [hsum]
    dsimp [t]
    field_simp [hm.ne', hn.ne', hmnp.ne']
    ring
  have hConc := Bridge.shannonEntropy_concave t ht0 ht1 Pv Pw
  rw [← hQ] at hConc
  have hWeighted := mul_le_mul_of_nonneg_left hConc hmnp.le
  have hEq : (m + n) * (t * shannonEntropy Pv + (1 - t) * shannonEntropy Pw) =
      m * shannonEntropy Pv + n * shannonEntropy Pw := by
    dsimp [t]
    field_simp [hmnp.ne']
    ring
  rw [hEq] at hWeighted
  rw [hG v hv hm, hG w hw hn, hG (v + w) (fun i => add_nonneg (hv i) (hw i)) hPosVW, hsum]
  exact hWeighted

private lemma barrier_fiber_entropy_concave_mix {A : Type*} [Fintype A]
    (v w : A → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * MutualInformationSharpContinuity.Gu v + b * MutualInformationSharpContinuity.Gu w ≤
      MutualInformationSharpContinuity.Gu (fun i => a * v i + b * w i) := by
  rw [← barrier_fiber_entropy_mul a ha v hv, ← barrier_fiber_entropy_mul b hb w hw]
  exact barrier_fiber_entropy_superadd _ _ (fun i => mul_nonneg ha (hv i)) (fun i => mul_nonneg hb (hw i))

private noncomputable def barrierConeEntropy {A : Type*} [Fintype A] (w : A → ℝ) : ℝ :=
  ∑ i, negPLogP (w i)

private noncomputable def barrierConeConditionalEntropy {A B : Type*} [Fintype A] [Fintype B]
    (w : A × B → ℝ) : ℝ :=
  ∑ j, MutualInformationSharpContinuity.Gu (fun i => w (i, j))

private lemma barrierConeEntropy_concave_mix {A : Type*} [Fintype A]
    (v w : A → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * barrierConeEntropy v + b * barrierConeEntropy w ≤ barrierConeEntropy (fun i => a * v i + b * w i) := by
  simp only [barrierConeEntropy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [smul_eq_mul] using concaveOn_negPLogP.2 (hv i) (hw i) ha hb hab

private lemma barrierConeConditionalEntropy_concave_mix {A B : Type*} [Fintype A] [Fintype B]
    (v w : A × B → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * barrierConeConditionalEntropy v + b * barrierConeConditionalEntropy w ≤
      barrierConeConditionalEntropy (fun i => a * v i + b * w i) := by
  simp only [barrierConeConditionalEntropy, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ =>
    barrier_fiber_entropy_concave_mix _ _ (fun i => hv (i, j)) (fun i => hw (i, j)) a b ha hb

private noncomputable def barrierConeOutputMap {A B : Type*} [Fintype A] [Fintype B] (K : A → B → ℝ) :
    (A → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun w y := ∑ i, w i * K i y
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

private lemma barrierConeOutputMap_nonneg {A B : Type*} [Fintype A] [Fintype B] (K : A → B → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (v : A → ℝ) (hv : ∀ i, 0 ≤ v i) (j : B) :
    0 ≤ barrierConeOutputMap K v j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hK i j)

private lemma barrierConeOutputMap_mix {A B : Type*} [Fintype A] [Fintype B] (K : A → B → ℝ)
    (v w : A → ℝ) (a b : ℝ) :
    barrierConeOutputMap K (fun i => a * v i + b * w i) =
      fun j => a * barrierConeOutputMap K v j + b * barrierConeOutputMap K w j := by
  change barrierConeOutputMap K (a • v + b • w) = a • barrierConeOutputMap K v + b • barrierConeOutputMap K w
  simp

private noncomputable def barrierOutputKernel {X Y Z U V R : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (project : (U × V) → (Y × Z) → R)
    (uv : U × V) (r : R) : ℝ := by
  classical
  exact ∑ yz, if project uv yz = r then T.trans (f uv.1 uv.2) yz else 0

private lemma barrierOutputKernel_nonneg {X Y Z U V R : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (project : (U × V) → (Y × Z) → R)
    (uv : U × V) (r : R) : 0 ≤ barrierOutputKernel T f project uv r := by
  classical
  unfold barrierOutputKernel
  exact Finset.sum_nonneg fun yz _ => by split_ifs <;> simp [T.nonneg]

private lemma barrier_outputMap_eq {X Y Z U V R : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype R]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (P : ProbDist (U × V))
    (project : (U × V) → (Y × Z) → R) :
    barrierConeOutputMap (barrierOutputKernel T f project) P.pmf =
      ((bcDualJoint T (barrierEncodedLaw f P)).map (fun j => project (j.1.1, j.1.2.1) j.2)).pmf := by
  classical
  funext r
  let encMass (uv : U × V) (x : U × V × X) :=
    @ite ℝ ((uv.1, uv.2, f uv.1 uv.2) = x) (Classical.propDecidable _) (P.pmf uv) 0
  let outMass (j : (U × V × X) × (Y × Z)) :=
    @ite ℝ (project (j.1.1, j.1.2.1) j.2 = r) (Classical.propDecidable _)
      ((∑ uv, encMass uv j.1) * T.trans j.1.2.2 j.2) 0
  change (∑ uv, P.pmf uv * barrierOutputKernel T f project uv r) = ∑ j, outMass j
  rw [Fintype.sum_prod_type outMass]
  calc
    _ = ∑ uv : U × V, ∑ yz, if project uv yz = r then P.pmf uv * T.trans (f uv.1 uv.2) yz else 0 := by
      simp only [barrierOutputKernel, Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ uv : U × V, ∑ j : U × V × X, ∑ yz, if (uv.1, uv.2, f uv.1 uv.2) = j then
        if project (j.1, j.2.1) yz = r then P.pmf uv * T.trans j.2.2 yz else 0 else 0 := by
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single (uv.1, uv.2, f uv.1 uv.2)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      funext j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yz _ => ?_
      by_cases h : project (j.1, j.2.1) yz = r <;> simp [h, encMass, outMass, Finset.sum_mul, ite_mul]

private lemma barrier_outputKernel_conditionedZ {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (uv uv' : U × V) (z : Z) :
    barrierOutputKernel T f (fun a yz => (yz.2, a)) uv (z, uv') =
      @ite ℝ (uv = uv') (Classical.propDecidable _)
        ((Known.Operational.marginalSnd T).trans (f uv.1 uv.2) z) 0 := by
  classical
  unfold barrierOutputKernel
  by_cases h : uv = uv'
  · subst uv'
    rw [ite_eq_left rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hz'; simp [hz']
    · simp
  · simp [h]

private lemma barrier_condEntropy_z_eq_linear {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (P : ProbDist (U × V)) :
    condEntropy ((bcDualJoint T (barrierEncodedLaw f P)).map (fun x => (x.2.2, (x.1.1, x.1.2.1)))) =
      ∑ uv, P.pmf uv * shannonEntropy (Bridge.dmcRow (Known.Operational.marginalSnd T) (f uv.1 uv.2)) := by
  classical
  rw [MutualInformationSharpContinuity.condEntropy_eq_sum_Gu, ← barrier_outputMap_eq T f P (fun uv yz => (yz.2, uv))]
  refine Finset.sum_congr rfl fun uv _ => ?_
  let R := Bridge.dmcRow (Known.Operational.marginalSnd T) (f uv.1 uv.2)
  have hRow (z : Z) : barrierConeOutputMap (barrierOutputKernel T f (fun a yz => (yz.2, a))) P.pmf (z, uv) =
      P.pmf uv * R.pmf z := by
    change (∑ uv', P.pmf uv' * barrierOutputKernel T f (fun a yz => (yz.2, a)) uv' (z, uv)) = _
    simp only [barrier_outputKernel_conditionedZ]
    rw [Finset.sum_eq_single uv]
    · simp [R, Bridge.dmcRow]
    · intro uv' _ h; simp [h]
    · simp
  rw [show (fun z => barrierConeOutputMap (barrierOutputKernel T f (fun a yz => (yz.2, a))) P.pmf (z, uv)) =
      (fun z => P.pmf uv * R.pmf z) from funext hRow,
    barrier_fiber_entropy_mul _ (P.nonneg uv) _ R.nonneg]
  change P.pmf uv * MutualInformationSharpContinuity.Gu R.pmf = P.pmf uv * shannonEntropy R
  simp [MutualInformationSharpContinuity.Gu, shannonEntropy, R.sum_one, negPLogP, log2]

private lemma barrier_concaveOn_nonnegative {A : Type*} : Convex ℝ {w : A → ℝ | ∀ i, 0 ≤ w i} := by
  intro v hv w hw a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))

private lemma barrier_entropy_of_outputMap_concave {A B : Type*} [Fintype A] [Fintype B]
    (K : A → B → ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    ConcaveOn ℝ {w : A → ℝ | ∀ i, 0 ≤ w i} (fun w => barrierConeEntropy (barrierConeOutputMap K w)) := by
  refine ⟨barrier_concaveOn_nonnegative, ?_⟩
  intro v hv w hw a b ha hb hab
  change a * barrierConeEntropy (barrierConeOutputMap K v) + b * barrierConeEntropy (barrierConeOutputMap K w) ≤
    barrierConeEntropy (barrierConeOutputMap K (fun i => a * v i + b * w i))
  rw [barrierConeOutputMap_mix]
  exact barrierConeEntropy_concave_mix _ _ (barrierConeOutputMap_nonneg K hK v hv)
    (barrierConeOutputMap_nonneg K hK w hw) a b ha hb hab

private lemma barrier_condEntropy_of_outputMap_concave {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (K : A → (B × C) → ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    ConcaveOn ℝ {w : A → ℝ | ∀ i, 0 ≤ w i}
      (fun w => barrierConeConditionalEntropy (barrierConeOutputMap K w)) := by
  refine ⟨barrier_concaveOn_nonnegative, ?_⟩
  intro v hv w hw a b ha hb _
  change a * barrierConeConditionalEntropy (barrierConeOutputMap K v) +
    b * barrierConeConditionalEntropy (barrierConeOutputMap K w) ≤
      barrierConeConditionalEntropy (barrierConeOutputMap K (fun i => a * v i + b * w i))
  rw [barrierConeOutputMap_mix]
  exact barrierConeConditionalEntropy_concave_mix _ _ (barrierConeOutputMap_nonneg K hK v hv)
    (barrierConeOutputMap_nonneg K hK w hw) a b ha hb

/-- The extension of `c_new` to nonnegative encoder weights. -/
noncomputable def barrierChannelConeConcavePart {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (w : U × V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * barrierConeEntropy (barrierConeOutputMap (barrierOutputKernel T f (fun _ yz => yz.1)) w) +
    (1 / 2 : ℝ) * barrierConeEntropy (barrierConeOutputMap (barrierOutputKernel T f (fun _ yz => yz.2)) w) +
    barrierConeConditionalEntropy (barrierConeOutputMap (barrierOutputKernel T f (fun uv yz => (uv.1, (yz.2, uv.2)))) w) -
    ∑ uv, w uv * shannonEntropy (Bridge.dmcRow (Known.Operational.marginalSnd T) (f uv.1 uv.2))

/-- The extension of `k_new` to nonnegative encoder weights. -/
noncomputable def barrierChannelConeConvexPart {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (w : U × V → ℝ) : ℝ :=
  -barrierConeEntropy (barrierConeOutputMap (barrierOutputKernel T f (fun uv yz => (uv.1, yz.1))) w)

/-- The two DC components are concave and convex on the whole nonnegative cone. -/
theorem barrier_channelCone_concave_and_convex {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (f : U → V → X) :
    ConcaveOn ℝ {w : U × V → ℝ | ∀ i, 0 ≤ w i} (barrierChannelConeConcavePart T f) ∧
    ConvexOn ℝ {w : U × V → ℝ | ∀ i, 0 ≤ w i} (barrierChannelConeConvexPart T f) := by
  have half : 0 ≤ (1 / 2 : ℝ) := by norm_num
  let y : (U × V) → (Y × Z) → Y := fun _ yz => yz.1
  let z : (U × V) → (Y × Z) → Z := fun _ yz => yz.2
  let uzv : (U × V) → (Y × Z) → U × (Z × V) := fun uv yz => (uv.1, (yz.2, uv.2))
  let uy : (U × V) → (Y × Z) → U × Y := fun uv yz => (uv.1, yz.1)
  have hY := barrier_entropy_of_outputMap_concave _ (barrierOutputKernel_nonneg T f y)
  have hZ := barrier_entropy_of_outputMap_concave _ (barrierOutputKernel_nonneg T f z)
  have hUZV := barrier_condEntropy_of_outputMap_concave _ (barrierOutputKernel_nonneg T f uzv)
  have hUY := barrier_entropy_of_outputMap_concave _ (barrierOutputKernel_nonneg T f uy)
  let rowEntropy (uv : U × V) := shannonEntropy (Bridge.dmcRow (Known.Operational.marginalSnd T) (f uv.1 uv.2))
  have hLinear : ConvexOn ℝ {w : U × V → ℝ | ∀ i, 0 ≤ w i} (fun w => ∑ i, w i * rowEntropy i) := by
    refine ⟨barrier_concaveOn_nonnegative, ?_⟩
    intro v _ w _ a b _ _ _
    change (∑ i, (a * v i + b * w i) * rowEntropy i) ≤ a * (∑ i, v i * rowEntropy i) + b * (∑ i, w i * rowEntropy i)
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum, le_refl]
  exact ⟨(((hY.smul half).add (hZ.smul half)).add hUZV).sub hLinear, hUY.neg⟩

/-- On laws with mass one the two extensions evaluate to the actual BSSC objective components. -/
theorem barrier_channelCone_eq_components {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (f : U → V → X) (P : ProbDist (U × V)) :
    barrierChannelConeConcavePart T f P.pmf = dualFuncG_cNew T (barrierEncodedLaw f P) ∧
    barrierChannelConeConvexPart T f P.pmf = dualFuncG_kNew T (barrierEncodedLaw f P) := by
  constructor
  · unfold barrierChannelConeConcavePart dualFuncG_cNew
    dsimp only
    rw [barrier_condEntropy_z_eq_linear]
    simp only [barrier_outputMap_eq, barrierConeEntropy, barrierConeConditionalEntropy, shannonEntropy,
      MutualInformationSharpContinuity.condEntropy_eq_sum_Gu]
  · unfold barrierChannelConeConvexPart dualFuncG_kNew
    rw [barrier_outputMap_eq]
    rfl

/-- The embedding into the first two columns of a two-by-three encoder table. -/
noncomputable def barrierFaceEmbed : (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 × Fin 3 → ℝ) :=
  barrierConeOutputMap (fun uv w => if (uv.1, uv.2.castSucc) = w then 1 else 0)

/-- Third-column law as a table of weights, zero on the first two columns. -/
def barrierThirdColumn (a : ℝ) (uv : Fin 2 × Fin 3) : ℝ :=
  if uv.2 = 2 then if uv.1 = 0 then a else 1 - a else 0

private lemma barrierFaceLaw_pmf (P : ProbDist (Fin 2 × Fin 2)) :
    (barrierFaceLaw P).pmf = barrierFaceEmbed P.pmf := by
  funext w
  change (∑ uv : Fin 2 × Fin 2, @ite ℝ ((uv.1, uv.2.castSucc) = w) (Classical.propDecidable _) (P.pmf uv) 0) =
    ∑ uv : Fin 2 × Fin 2, P.pmf uv * (if (uv.1, uv.2.castSucc) = w then 1 else 0)
  refine Finset.sum_congr rfl fun uv _ => ?_
  by_cases h : (uv.1, uv.2.castSucc) = w <;> simp [h]

private lemma barrierAddedColumnLaw_pmf (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (barrierAddedColumnLaw a ha0 ha1).pmf = barrierThirdColumn a := by
  funext w
  rcases w with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;>
    norm_num [barrierAddedColumnLaw, barrierThirdColumn, ProbDist.map, Fintype.sum_bool, ProbDist.bernoulli]

/-- The embedded face weights and the Bernoulli third-column weights in the printed barrier. -/
theorem bssc_productFace_barrier_weights (P : ProbDist (Fin 2 × Fin 2))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∀ (u v : Fin 2), (barrierFaceLaw P).pmf (u, v.castSucc) = P.pmf (u, v)) ∧
    (∀ u : Fin 2, (barrierFaceLaw P).pmf (u, 2) = 0) ∧
    (barrierAddedColumnLaw a ha0 ha1).pmf = barrierThirdColumn a := by
  refine ⟨?_, ?_, barrierAddedColumnLaw_pmf a ha0 ha1⟩
  · intro u v
    rw [barrierFaceLaw_pmf]
    change (∑ uv : Fin 2 × Fin 2, P.pmf uv * (if (uv.1, uv.2.castSucc) = (u, v.castSucc) then 1 else 0)) = _
    rw [Finset.sum_eq_single (u, v)]
    · simp
    · intro uv _ hne
      have htag : (uv.1, uv.2.castSucc) ≠ (u, v.castSucc) := by
        intro h
        have hu : uv.1 = u := congrArg (Prod.fst : Fin 2 × Fin 3 → Fin 2) h
        have hv : uv.2.castSucc = v.castSucc := congrArg (Prod.snd : Fin 2 × Fin 3 → Fin 3) h
        exact hne (Prod.ext hu (Fin.castSucc_injective 2 hv))
      simp [htag]
    · simp
  · intro u
    rw [barrierFaceLaw_pmf]
    change (∑ uv : Fin 2 × Fin 2, P.pmf uv * (if (uv.1, uv.2.castSucc) = (u, (2 : Fin 3)) then 1 else 0)) = 0
    refine Finset.sum_eq_zero fun uv _ => ?_
    have htag : (uv.1, uv.2.castSucc) ≠ (u, (2 : Fin 3)) := by
      intro h
      have hval := congrArg (fun x : Fin 2 × Fin 3 => x.2.val) h
      have hu := uv.2.isLt
      simp at hval
      omega
    simp [htag]

/-- Convexity of the projective cone as defined for the BSSC product face. -/
theorem bssc_productFace_projectiveCone_convex {B : Set (Fin 2 × Fin 2 → ℝ)} (hB : Convex ℝ B)
    {δ0 : ℝ} (hδ0nonneg : 0 ≤ δ0) (hδ0 : δ0 < 1) :
    Convex ℝ {w : Fin 2 × Fin 3 → ℝ | ∃ p ∈ B, ∃ a ∈ Set.Icc (0 : ℝ) 1,
      ∃ δ ∈ Set.Icc (0 : ℝ) δ0, w = (1 - δ) • barrierFaceEmbed p + δ • barrierThirdColumn a} := by
  let Q := barrierThirdColumn '' Set.Icc (0 : ℝ) 1
  have hQ : Convex ℝ Q := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    have hIcc : s * a + t * b ∈ Set.Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) ha hb hs ht hst
    refine ⟨s * a + t * b, hIcc, ?_⟩
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, barrierThirdColumn]
    split_ifs <;> nlinarith
  have h := projectiveCone_convex (Qset := Q) (B := barrierFaceEmbed '' B) (hB.linear_image _) hQ hδ0nonneg hδ0
  convert h using 1
  ext w
  constructor
  · rintro ⟨p, hp, a, ha, d, hd, rfl⟩
    exact ⟨barrierFaceEmbed p, ⟨p, hp, rfl⟩, barrierThirdColumn a, ⟨a, ha, rfl⟩, d, hd, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨a, ha, rfl⟩, d, hd, rfl⟩
    exact ⟨p, hp, a, ha, d, hd, rfl⟩

private lemma barrier_bcDualJoint_map_column {X Y Z U V V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype V']
    (T : BroadcastChannel X Y Z) (Q : ProbDist (U × V × X)) (g : V → V') :
    bcDualJoint T (Q.map (fun t => (t.1, g t.2.1, t.2.2))) =
      (bcDualJoint T Q).map (fun t => ((t.1.1, g t.1.2.1, t.1.2.2), t.2)) := by
  classical
  refine probDist_eq_of_pmf_eq ?_
  rintro ⟨x, yz⟩
  let tag (p : U × V × X) := (p.1, g p.2.1, p.2.2)
  let a (p : U × V × X) := @ite ℝ (tag p = x) (Classical.propDecidable _) (Q.pmf p) 0
  let b (p : (U × V × X) × (Y × Z)) :=
    @ite ℝ ((tag p.1, p.2) = (x, yz)) (Classical.propDecidable _) (Q.pmf p.1 * T.trans p.1.2.2 p.2) 0
  change (∑ p, a p) * T.trans x.2.2 yz = ∑ p, b p
  rw [Finset.sum_mul, Fintype.sum_prod_type b]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : tag p = x
  · have hX : p.2.2 = x.2.2 := congrArg (fun q : U × V' × X => q.2.2) hp
    rw [Finset.sum_eq_single yz]
    · simp [a, b, hp, hX]
    · intro yz' _ hne
      simp [b, hne]
    · simp
  · simp [a, b, hp]

private lemma barrier_condEntropy_map_column_injective {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] (Q : ProbDist (A × B)) {g : B → C} (hg : Function.Injective g) :
    condEntropy (Q.map (fun p => (p.1, g p.2))) = condEntropy Q := by
  unfold condEntropy
  have hi : Function.Injective (fun p : A × B => (p.1, g p.2)) := by
    intro p q h
    exact Prod.ext (congrArg (Prod.fst : A × C → A) h) (hg (congrArg (Prod.snd : A × C → C) h))
  rw [shannonEntropy_map_injective Q hi]
  have hId : Q.map (fun p => (p.1, p.2)) = Q := by
    classical
    refine probDist_eq_of_pmf_eq fun p => ?_
    simp [ProbDist.map]
  have hProj : Q.map Prod.snd = Q.snd := by
    have h := map_pair_snd Q Prod.fst Prod.snd
    rw [hId] at h
    exact h.symm
  have hMarg : (Q.map (fun p => (p.1, g p.2))).snd = Q.snd.map g := by
    rw [map_pair_snd, ← hProj, Bridge.map_comp_eq]
    rfl
  rw [hMarg, shannonEntropy_map_injective _ hg]

/-- An injective relabeling of columns preserves the one-point dual objective. -/
theorem dualFuncG_half_map_column_injective {X Y Z U V V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype V']
    (T : BroadcastChannel X Y Z) (Q : ProbDist (U × V × X)) {g : V → V'} (hg : Function.Injective g) :
    dualFuncG T (1 / 2) (fun _ => 0) (Q.map (fun t => (t.1, g t.2.1, t.2.2))) =
      dualFuncG T (1 / 2) (fun _ => 0) Q := by
  let Q' := Q.map (fun t => (t.1, g t.2.1, t.2.2))
  change dualFuncG T (1 / 2) (fun _ => 0) Q' = dualFuncG T (1 / 2) (fun _ => 0) Q
  rw [(dualFuncG_dc_and_barrier_decomp T Q').2, (dualFuncG_dc_and_barrier_decomp T Q).2]
  unfold barrierPhi barrierPsiC dualFuncG_kNew
  dsimp only
  rw [show bcDualJoint T Q' = (bcDualJoint T Q).map (fun t => ((t.1.1, g t.1.2.1, t.1.2.2), t.2)) from
    barrier_bcDualJoint_map_column T Q g]
  simp only [Bridge.map_comp_eq, Function.comp_def]
  have hU := barrier_condEntropy_map_column_injective
    ((bcDualJoint T Q).map (fun t => (t.1.1, t.1.2.1))) hg
  have hZ := barrier_condEntropy_map_column_injective
    ((bcDualJoint T Q).map (fun t => (t.2.2, t.1.2.1))) hg
  simp only [Bridge.map_comp_eq, Function.comp_def] at hU hZ
  simp only [hU, hZ]

/-- The BSSC two-letter product encoder, in the manuscript's column order. -/
def bsscBarrierProductEncoder (u v : Fin 2) : BoolVec 2 :=
  fun i => if i = 0 then decide (v = 1) else decide (u = 1)

/-- The embedded face has the objective of the original two-by-two table. -/
theorem bssc_productFace_objective_eq (third : Fin 2 → BoolVec 2) (P : ProbDist (Fin 2 × Fin 2)) :
    let T := bcPower binarySkewSymmetricBC 2
    dualFuncG T (1 / 2) (fun _ => 0) (barrierEncodedLaw (bsscBarrierEncoder third) (barrierFaceLaw P)) =
      dualFuncG T (1 / 2) (fun _ => 0) (barrierEncodedLaw bsscBarrierProductEncoder P) := by
  intro T
  let Q := barrierEncodedLaw bsscBarrierProductEncoder P
  let g : Fin 2 → Fin 3 := Fin.castSucc
  let Q' := Q.map (fun t => (t.1, g t.2.1, t.2.2))
  have hQ : barrierEncodedLaw (bsscBarrierEncoder third) (barrierFaceLaw P) = Q' := by
    simp only [barrierEncodedLaw, barrierFaceLaw, Q', Q, Bridge.map_comp_eq]
    congr 1
    funext uv
    rcases uv with ⟨u, v⟩
    fin_cases v <;> simp [g, bsscBarrierEncoder] <;>
      funext i <;> fin_cases i <;> simp [bsscBarrierProductEncoder]
  rw [hQ]
  exact dualFuncG_half_map_column_injective T Q (Fin.castSucc_injective 2)

/-- The two-letter barrier in the printed encoder-weight and product-face coordinates. -/
theorem bssc_productFace_barrier_printed (third : Fin 2 → BoolVec 2) (p : ProbDist (Fin 2 × Fin 2))
    (hp : ∀ uv, 0 < p.pmf uv) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {δ δ0 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ δ0) (hδ0pos : 0 < δ0) (hδ0lt : δ0 < 1) :
    let T := bcPower binarySkewSymmetricBC 2
    let f := bsscBarrierEncoder third
    let P := barrierFaceLaw p
    let Q := barrierAddedColumnLaw a ha0 ha1
    let enc := barrierEncodedLaw f
    let Jmix := fun (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) =>
      enc (Bridge.probMix (1 - t) (by linarith) (by linarith) P Q)
    dualFuncG T (1 / 2) (fun _ => 0) (Jmix δ hδ0 (hδ1.trans hδ0lt.le)) ≤
      dualFuncG T (1 / 2) (fun _ => 0) (barrierEncodedLaw bsscBarrierProductEncoder p) + δ *
        ((barrierPhi T (enc Q) - barrierPhi T (enc P)) + barrierPsiC_directionalSlope T (enc P) (enc Q) +
          (1 / δ0) * (dualFuncG_kNew T (Jmix δ0 hδ0pos.le hδ0lt.le) - dualFuncG_kNew T (enc P))) := by
  dsimp only
  have hFace := bssc_productFace_objective_eq third p
  dsimp only at hFace
  rw [← hFace]
  simpa only [barrierEncodedLaw, map_probMix] using
    bssc_productFace_barrier third p hp a ha0 ha1 hδ0 hδ1 hδ0pos hδ0lt

/-- The coefficient of the barrier bound at perturbed parameters, using an
actual positive secant for the auxiliary-output entropy. -/
noncomputable def weightedBarrierSlope {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ)
    (P Q : ProbDist (U × V × X)) (δ₀ : ℝ) (h₀ : 0 ≤ δ₀) (h₁ : δ₀ ≤ 1) : ℝ :=
  let JP := bcDualJoint T P
  let JQ := bcDualJoint T Q
  barrierPhi T Q - barrierPhi T P +
    ((1 - α) * barrierEntropySlope (JP.map (fun j => j.2.1)) (JQ.map (fun j => j.2.1)) +
      α * barrierEntropySlope (JP.map (fun j => j.2.2)) (JQ.map (fun j => j.2.2))) +
    (∑ t, (Q.pmf t - P.pmf t) * b t.2.2) +
    (1 / δ₀) * (dualFuncG_kNew T (Bridge.probMix (1 - δ₀) (sub_nonneg.mpr h₁)
      (by linarith) P Q) - dualFuncG_kNew T P)

/-- At the center weight and zero tilt, the weighted coefficient is
exactly the tangent and finite secant in the printed barrier inequality. -/
theorem weightedBarrierSlope_half_zero {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P Q : ProbDist (U × V × X))
    {δ₀ : ℝ} (h₀ : 0 ≤ δ₀) (h₁ : δ₀ ≤ 1) :
    weightedBarrierSlope T (1 / 2) (fun _ => 0) P Q δ₀ h₀ h₁ =
      barrierPhi T Q - barrierPhi T P + barrierPsiC_directionalSlope T P Q +
        (1 / δ₀) * (dualFuncG_kNew T (Bridge.probMix (1 - δ₀) (sub_nonneg.mpr h₁)
          (by linarith) P Q) - dualFuncG_kNew T P) := by
  unfold weightedBarrierSlope barrierPsiC_directionalSlope
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  ring

private lemma barrier_entropy_tangent {A : Type*} [Fintype A] (P Q : ProbDist A)
    (hP : ∀ a, 0 < P.pmf a) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    shannonEntropy (Bridge.probMix (1 - δ) (sub_nonneg.mpr hδ₁) (by linarith) P Q) -
      shannonEntropy P ≤ δ * barrierEntropySlope P Q := by
  rw [← barrierEntropyLine_eq P Q hδ₀ hδ₁]
  have hz : barrierEntropyLine P Q 0 = shannonEntropy P := by
    simp [barrierEntropyLine, shannonEntropy]
  rw [← hz]
  rcases hδ₀.eq_or_lt with h | h
  · simp [← h]
  have hs := (barrierEntropyLine_concaveOn P Q).slope_le_of_hasDerivAt
    ⟨le_rfl, zero_le_one⟩ ⟨hδ₀, hδ₁⟩ h (barrierEntropyLine_hasDerivAt P Q hP)
  rw [slope_def_field, sub_zero, div_le_iff₀ h] at hs
  simpa only [mul_comm δ] using hs

/-- The finite-secanted barrier inequality for arbitrary channel parameters, weights, and tilts. -/
theorem dualFuncG_le_weightedBarrier {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X → ℝ)
    (P Q : ProbDist (U × V × X))
    (hDisjoint : ∀ v : V, (P.map (fun t => t.2.1)).pmf v = 0 ∨
      (Q.map (fun t => t.2.1)).pmf v = 0)
    (hY : ∀ y, 0 < ((bcDualJoint T P).map (fun j => j.2.1)).pmf y)
    (hZ : ∀ z, 0 < ((bcDualJoint T P).map (fun j => j.2.2)).pmf z)
    {δ δ₀ : ℝ} (hδ : 0 ≤ δ) (hδδ₀ : δ ≤ δ₀) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    dualFuncG T α b (Bridge.probMix (1 - δ) (by linarith) (by linarith) P Q) ≤
      dualFuncG T α b P + δ * weightedBarrierSlope T α b P Q δ₀ hδ₀.le hδ₁ := by
  let M (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :=
    Bridge.probMix (1 - t) (sub_nonneg.mpr ht₁) (by linarith) P Q
  let R := M δ hδ (hδδ₀.trans hδ₁)
  let R₀ := M δ₀ hδ₀.le hδ₁
  let HY (P : ProbDist (U × V × X)) := shannonEntropy ((bcDualJoint T P).map (fun j => j.2.1))
  let HZ (P : ProbDist (U × V × X)) := shannonEntropy ((bcDualJoint T P).map (fun j => j.2.2))
  let E (P : ProbDist (U × V × X)) := ∑ t, P.pmf t * b t.2.2
  have hdecomp (S : ProbDist (U × V × X)) :
      dualFuncG T α b S = barrierPhi T S + ((1 - α) * HY S + α * HZ S) +
        dualFuncG_kNew T S + E S := by
    have h := (dualFuncG_dc_and_barrier_decomp T S).2
    unfold dualFuncG barrierPsiC at h
    unfold dualFuncG HY HZ E
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
    linarith only [h]
  have hEY : HY R - HY P ≤ δ *
      barrierEntropySlope ((bcDualJoint T P).map (fun j => j.2.1))
        ((bcDualJoint T Q).map (fun j => j.2.1)) := by
    unfold HY R M
    rw [bcDualJoint_probMix, map_probMix]
    exact barrier_entropy_tangent _ _ hY hδ (hδδ₀.trans hδ₁)
  have hEZ : HZ R - HZ P ≤ δ *
      barrierEntropySlope ((bcDualJoint T P).map (fun j => j.2.2))
        ((bcDualJoint T Q).map (fun j => j.2.2)) := by
    unfold HZ R M
    rw [bcDualJoint_probMix, map_probMix]
    exact barrier_entropy_tangent _ _ hZ hδ (hδδ₀.trans hδ₁)
  have haff : barrierPhi T R = (1 - δ) * barrierPhi T P + δ * barrierPhi T Q :=
    barrierPhi_affine_disjoint_V T hδ (hδδ₀.trans hδ₁) P Q hDisjoint
  have htilt : E R - E P = δ * (∑ t, (Q.pmf t - P.pmf t) * b t.2.2) := by
    dsimp [E, R, M, Bridge.probMix]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hx₀ : 0 ≤ δ / δ₀ := div_nonneg hδ hδ₀.le
  have hx₁ : δ / δ₀ ≤ 1 := (div_le_one hδ₀).mpr hδδ₀
  have hR : Bridge.probMix (1 - δ / δ₀) (sub_nonneg.mpr hx₁) (by linarith) P R₀ = R := by
    refine probDist_eq_of_pmf_eq fun t => ?_
    simp only [R, R₀, M, Bridge.probMix]
    field_simp [hδ₀.ne'] <;> ring
  have hK₀ := (barrier_psiC_concave_and_kNew_convex T hx₀ hx₁ P R₀).2
  rw [hR] at hK₀
  have hK : dualFuncG_kNew T R - dualFuncG_kNew T P ≤
      δ * ((1 / δ₀) * (dualFuncG_kNew T R₀ - dualFuncG_kNew T P)) := by
    rw [show δ * (1 / δ₀ * (dualFuncG_kNew T R₀ - dualFuncG_kNew T P)) =
      (δ / δ₀) * (dualFuncG_kNew T R₀ - dualFuncG_kNew T P) by ring]
    linarith only [hK₀]
  change dualFuncG T α b R ≤ _
  rw [hdecomp R, hdecomp P]
  unfold weightedBarrierSlope
  change _ ≤ _ + δ * ((_ - _) + (_ + _) + _ +
    (1 / δ₀) * (dualFuncG_kNew T R₀ - dualFuncG_kNew T P))
  linarith only [haff, htilt, hK, mul_le_mul_of_nonneg_left hEY (sub_nonneg.mpr hα₁),
    mul_le_mul_of_nonneg_left hEZ hα₀]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.singularity_free_entropy_identity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.projectiveCone_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_dc_and_barrier_decomp,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrier_psiC_concave_and_kNew_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrierPhi_affine_disjoint_V,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_convex_concave_barrier,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrierPsiC_directional_upper,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_barrier_with_directional_derivative,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_barrier,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrier_channelCone_concave_and_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrier_channelCone_eq_components,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_barrier_weights,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_projectiveCone_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_half_map_column_injective,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_objective_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_barrier_printed,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.weightedBarrierSlope_half_zero,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_le_weightedBarrier] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
