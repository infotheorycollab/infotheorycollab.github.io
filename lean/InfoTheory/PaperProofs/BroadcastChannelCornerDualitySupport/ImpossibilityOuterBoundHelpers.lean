import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Impossibility
import Mathlib.Topology.TietzeExtension

/-!
# Helpers for Theorem 5(a) (`k_degraded_outer_bound`)

Proves:
- `continuousOn_concaveEnv_GJ`: continuity of `concaveEnv (GJFunc W WJ)` on `simplex X` (via
  Tietze extension + `continuousOn_concaveEnv`).
- `RandBCCode.fano_receiver2`: receiver-2 Fano inequality
  `log2 M₂ - I(M₂; Y₂^n) ≤ n * fanoTerm n M₂ (code.avgError W)` (via receiver-swap symmetry
  applied to `RandBCCode.fano_joint_err`).
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

open scoped Classical in
/-- Continuity of `concaveEnv (GJFunc W WJ)` on `simplex X`. -/
lemma continuousOn_concaveEnv_GJ {X Y₁ Y₂ J : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype J] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (WJ : DMC (RowClass W) J) :
    ContinuousOn (fun v : X → ℝ => if hv : v ∈ simplex X then concaveEnv (GJFunc W WJ) (ofSimplex hv) else 0)
      (simplex X) := by
  have hcont_sub : Continuous (fun v : simplex X => GJFunc W WJ (ofSimplex v.2)) := by
    have hc := (continuousOn_GJFunc W WJ).comp_continuous continuous_subtype_val (fun v => v.2)
    exact hc.congr fun v => by simp [v.2]
  let fC : C(simplex X, ℝ) := ⟨fun v => GJFunc W WJ (ofSimplex v.2), hcont_sub⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (isCompact_simplex X).isClosed fC
  exact continuousOn_concaveEnv (f := GJFunc W WJ) (fvec := g) g.continuous fun p => by
    have h1 : g (toVec p) = fC ⟨toVec p, toVec_mem_simplex p⟩ := by
      have := congr_fun (congr_arg DFunLike.coe hg) ⟨toVec p, toVec_mem_simplex p⟩
      exact this
    simpa [fC, ofSimplex_toVec] using h1.symm

/-- Receiver-2 Fano inequality: `log2 M₂ - I(M₂; Y₂^n) ≤ n * fanoTerm n M₂ (code.avgError W)`. -/
lemma RandBCCode.fano_receiver2 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {M₁ M₂ n : ℕ} (hn : 0 < n)
    (code : RandBCCode (X := X) (Y₁ := Y₁) (Y₂ := Y₂) M₁ M₂ n) :
    log2 (M₂ : ℝ) - mutualInfo ((code.joint W).map fun z => (z.1.2, fun i => (z.2.2 i).2)) ≤
      (n : ℝ) * fanoTerm n M₂ (code.avgError W) := by
  classical
  let Wswap : BroadcastChannel X Y₂ Y₁ :=
    { trans := fun x y => W.trans x y.swap
      nonneg := fun x y => W.nonneg x y.swap
      sum_one := fun x => by
        rw [← W.sum_one x]
        exact Fintype.sum_equiv (Equiv.prodComm Y₂ Y₁) _ _ (fun _ => rfl) }
  let cswap : RandBCCode (X := X) (Y₁ := Y₂) (Y₂ := Y₁) M₂ M₁ n :=
    { enc := fun m₂ m₁ => code.enc m₁ m₂
      dec₁ := code.dec₂
      dec₂ := code.dec₁
      hM₁ := code.hM₂
      hM₂ := code.hM₁ }
  let eΩ : ((Fin M₁ × Fin M₂) × (Fin n → X) × (Fin n → Y₁ × Y₂)) ≃
      ((Fin M₂ × Fin M₁) × (Fin n → X) × (Fin n → Y₂ × Y₁)) :=
    Equiv.prodCongr (Equiv.prodComm _ _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => Equiv.prodComm _ _))
  have hJ_swap : cswap.joint Wswap = (code.joint W).map eΩ := by
    refine probDist_eq_of_toVec ?_; funext z
    simp only [toVec, ProbDist.map]
    rw [Finset.sum_eq_single (eΩ.symm z)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, RandBCCode.joint, cswap, Wswap, eΩ, DMC.power]
      have hcard : ((M₂ * M₁ : ℕ) : ℝ) = ((M₁ * M₂ : ℕ) : ℝ) := by rw [Nat.mul_comm]
      rw [hcard]; rfl
    · intro a _ ha; simp [show eΩ a ≠ z from fun h => ha (eΩ.symm_apply_eq.mpr h.symm).symm]
    · simp
  have herr_swap : cswap.avgError Wswap = code.avgError W := by
    unfold RandBCCode.avgError; rw [hJ_swap]
    simp only [ProbDist.map]
    have hsum : ∀ z : (Fin M₂ × Fin M₁) × (Fin n → X) × (Fin n → Y₂ × Y₁),
        (∑ a, if eΩ a = z then (code.joint W).pmf a else 0) = (code.joint W).pmf (eΩ.symm z) := fun z => by
      rw [Finset.sum_eq_single (eΩ.symm z)]; · simp
      · intro a _ ha; simp [show eΩ a ≠ z from fun h => ha (eΩ.symm_apply_eq.mpr h.symm).symm]
      · simp
    exact Fintype.sum_equiv eΩ.symm _ _ fun z => by
      have hiff : (cswap.dec₁ (fun i => (z.2.2 i).1) ≠ z.1.1 ∨ cswap.dec₂ (fun i => (z.2.2 i).2) ≠ z.1.2) ↔
          (code.dec₁ (fun i => ((eΩ.symm z).2.2 i).1) ≠ (eΩ.symm z).1.1 ∨
           code.dec₂ (fun i => ((eΩ.symm z).2.2 i).2) ≠ (eΩ.symm z).1.2) := by
        simp [cswap, eΩ, or_comm]
      exact if_congr hiff (by convert hsum z) rfl
  have hP2_eq : (cswap.joint Wswap).map (fun z => (z.1.1, fun i => (z.2.2 i).1)) =
      (code.joint W).map (fun z => (z.1.2, fun i => (z.2.2 i).2)) := by
    rw [hJ_swap, map_comp_eq]; rfl
  have hfano := RandBCCode.fano_joint_err Wswap cswap
  dsimp only at hfano
  rw [hP2_eq, herr_swap] at hfano
  let P2 := (code.joint W).map fun z => (z.1.2, fun i => (z.2.2 i).2)
  have : Nonempty (Fin M₂) := ⟨⟨0, code.hM₂⟩⟩
  have hM₂_unif : P2.fst = ProbDist.uniform := by
    refine probDist_eq_of_toVec ?_; funext m₂
    rw [probDist_fst_eq_map]; dsimp only [P2]; rw [map_comp_eq]
    simp only [toVec, ProbDist.map, Function.comp_def, RandBCCode.joint, ProbDist.uniform, Fintype.card_fin]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∀ m₁ : Fin M₁, ∑ m₂' : Fin M₂, ∑ xy : (Fin n → X) × (Fin n → Y₁ × Y₂),
        (if m₂' = m₂ then 1 / ((M₁ * M₂ : ℕ) : ℝ) * (code.enc m₁ m₂').pmf xy.1 * (W.power n).trans xy.1 xy.2 else 0) =
        1 / ((M₁ * M₂ : ℕ) : ℝ) := fun m₁ => by
      rw [Finset.sum_eq_single m₂]
      · simp only [↓reduceIte]; rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one, ← Finset.mul_sum, (code.enc m₁ m₂).sum_one, mul_one]
      · intro m₂' _ hm₂'; refine Finset.sum_eq_zero fun xy _ => by simp [hm₂']
      · simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hM₁r : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr code.hM₁.ne'
    have hM₂r : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr code.hM₂.ne'
    field_simp [hM₁r, hM₂r]
  have hH_M2 : shannonEntropy P2.fst = log2 (M₂ : ℝ) := by
    rw [hM₂_unif, shannonEntropy_uniform, Fintype.card_fin]
  have hmi_eq : log2 (M₂ : ℝ) - mutualInfo P2 = condEntropy P2 := by
    rw [← hH_M2]; unfold mutualInfo condEntropy; ring
  have hhn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul : (n : ℝ) * fanoTerm n M₂ (code.avgError W) =
      binaryEntropy (code.avgError W) + code.avgError W * log2 (M₂ : ℝ) := by
    unfold fanoTerm; exact mul_div_cancel₀ _ hhn
  rw [hmul]; change log2 (M₂ : ℝ) - mutualInfo P2 ≤ _; rw [hmi_eq]; exact hfano

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
