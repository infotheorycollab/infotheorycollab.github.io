import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks

/-! Exact rates for the punctured binary quadric in Theorem 3(c). -/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
open VLSAInstance
open scoped Matrix BigOperators

namespace Quadric

abbrev V := Fin 4 → ZMod 2
abbrev Mat := Matrix (Fin 4) (Fin 4) (ZMod 2)
abbrev Points := {v : V // v ≠ 0}

def q (X : Mat) (v : V) : ZMod 2 := dotProduct v (X.mulVec v)

lemma rm (X : Mat) : q X ∈ evalRM2 (ZMod 2) 4 := by
  have h : q X = ∑ i : Fin 4, ∑ j : Fin 4, X i j • (fun x : V => x i * x j) := by
    ext x
    simp only [q, dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Or.inr ⟨(i,j), rfl⟩)

-- Ten upper triangular entries in the order of the certificate's monomials.
def mat (n : ℕ) : Mat :=
  let b (i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0
  !![b 0, b 4, b 5, b 6; 0, b 1, b 7, b 8; 0, 0, b 2, b 9; 0, 0, 0, b 3]

def cert : Fin 14 → ℕ × ℕ :=
  ![(33, 1), (65, 5), (126, 2), (164, 5), (178, 2), (274, 4), (338, 8),
    (344, 1), (609, 5), (776, 7), (840, 2), (881, 5), (900, 9), (984, 4)]

def Xw (i : Fin 14) := mat (cert i).1
def wt (i : Fin 14) := (cert i).2

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

lemma wt_sum : ∑ i, wt i = 60 := by decide
lemma tr : ∀ i, Matrix.trace (Xw i) = 1 := by decide

lemma cover (x : Points) :
    (∑ i, if q (Xw i) x.val ≠ 0 then wt i else 0) = 16 := by
  have h : ∀ a b c d : ZMod 2, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      (∑ i, if q (Xw i) ![a,b,c,d] ≠ 0 then wt i else 0) = 16 := by decide
  have he : x.val = ![x.val 0, x.val 1, x.val 2, x.val 3] := by
    ext i; fin_cases i <;> rfl
  rw [he]
  apply h
  by_contra! hn
  exact x.property (by rw [he]; ext i; fin_cases i <;> simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])

variable (inst : VLSAInstance (ZMod 2) 5 1 15) (e : Fin 15 ≃ Points)
    (hker : ∀ c, inst.F.mulVec c = 0 ↔ ∃ X : Mat, ∀ k, c k = q X (e k).val)
    (hG : ∀ X : Mat, inst.G.mulVec (fun k => q X (e k).val) 0 = Matrix.trace X)

include hker hG in
lemma binary_rate : inst.R_Z_bin_star = 4 / 15 := by
  have hmin : ∀ I : Finset (Fin 15), inst.rho I = 1 → 4 ≤ I.card := by
    intro I hI
    obtain ⟨c, hcF, hcG, hs⟩ := exists_codeword_supp_subset_of_rho_eq_one inst I hI
    obtain ⟨X,hX⟩ := (hker c).mp hcF
    have hne : q X ≠ 0 := by
      intro hz
      have hc0 : c = 0 := funext fun k => by rw [hX,hz]; rfl
      rw [hc0, Matrix.mulVec_zero] at hcG
      exact zero_ne_one hcG
    have hweight := evalRM2_min_weight_binary (by decide : Fintype.card (ZMod 2) = 2)
      4 (by decide) _ (rm X) hne
    refine le_trans hweight ?_
    have nz : ∀ x ∈ Finset.univ.filter (fun x => q X x ≠ 0), x ≠ 0 := by
      intro x hx he
      exact (Finset.mem_filter.mp hx).2 (by simp [he,q])
    refine Finset.card_le_card_of_injOn (fun x => if h : x ≠ 0 then e.symm ⟨x,h⟩ else 0) ?_ ?_
    · intro x hx
      simp only [dite_eq_left (nz x hx)]
      exact hs _ (by rw [hX, e.apply_symm_apply]; exact (Finset.mem_filter.mp hx).2)
    · intro x hx y hy hxy
      simp only [dite_eq_left (nz x hx), dite_eq_left (nz y hy)] at hxy
      exact congrArg Subtype.val (e.symm.injective hxy)
  refine le_antisymm ?_ (by simpa using R_Z_bin_star_ge_of_min_support inst (by decide) 4 hmin)
  let c (i : Fin 14) (k : Fin 15) := q (Xw i) (e k).val
  let S (i : Fin 14) := Finset.univ.filter fun k => c i k ≠ 0
  have hs (i : Fin 14) : inst.rho (S i) = 1 := by
    refine rho_eq_N_of_supported_right_inv inst (S i) (Matrix.of fun k _ => c i k) ?_ ?_ ?_
    · ext j l; exact congrFun ((hker _).mpr ⟨Xw i, fun k => rfl⟩) j
    · ext j l; fin_cases j; fin_cases l
      change inst.G.mulVec (fun k => q (Xw i) (e k).val) 0 = (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0
      simp [hG,tr]
    · intro k hk _
      simpa [S] using hk
  have hb : BddBelow {r : ℝ | (fun _ => r) ∈ inst.P_bin} :=
    ⟨0, fun r hr => (prop_foundations_b inst (R_lin_subset_R_ind inst (P_bin_sub_R_lin inst hr))).1 0⟩
  apply csInf_le hb
  let w (i : Fin 14) : ℝ := wt i / (60 : ℝ)
  have hw : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div, ← Nat.cast_sum, wt_sum]
    norm_num
  refine ⟨∑ i, w i • indicatorVec (S i), (convex_convexHull ℝ _).sum_mem
    (fun i _ => by unfold w; positivity) hw (fun i _ => subset_convexHull ℝ _ ⟨S i,hs i,rfl⟩), ?_⟩
  intro k
  have hk : (∑ i, if c i k ≠ 0 then (wt i : ℝ) else 0) = 16 := by
    exact_mod_cast cover (e k)
  change (∑ i, w i • indicatorVec (S i)) k ≤ (4 : ℝ) / 15
  rw [Finset.sum_apply]
  calc
    _ = (∑ i, if c i k ≠ 0 then (wt i : ℝ) else 0) / 60 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hh : c i k = 0 <;> simp [indicatorVec, S, w, hh]
    _ ≤ _ := by rw [hk]; norm_num

include hker hG in
theorem thm_binary_benchmarks_c_quadric :
    R_Z_star inst = 1 / 4 ∧ R_Z_lin_star inst = 1 / 4 ∧
    (fun _ => (1 : ℝ) / 4) ∈ inst.R_lin_single 4 ∧ inst.R_Z_bin_star = 4 / 15 := by
  let s : DetSection inst 4 :=
    { hL := by omega
      toFun := fun u k j => (e k).1 j * dotProduct (e k).1 (u 0)
      ker_F := fun u => by
        ext r j
        change (inst.F.mulVec (fun k => (e k).1 j * dotProduct (e k).1 (u 0))) r = 0
        have hmem : inst.F.mulVec (fun k => (e k).1 j * dotProduct (e k).1 (u 0)) = 0 := by
          rw [hker]
          refine ⟨Matrix.of fun a b => if a = j then u 0 b else 0, fun k => ?_⟩
          simp only [q, dotProduct, Matrix.mulVec, Matrix.of_apply]
          symm
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun b _ => by ring
          · intro a _ haj; simp [haj]
          · intro h; exact absurd (Finset.mem_univ j) h
        exact congrFun hmem r
      sec_G := fun u => by
        ext i j; fin_cases i
        change (inst.G.mulVec (fun k => (e k).1 j * dotProduct (e k).1 (u 0))) 0 = u 0 j
        let X : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun a b => if a = j then u 0 b else 0
        have hfun : (fun k => (e k).1 j * dotProduct (e k).1 (u 0)) =
            (fun k => dotProduct (e k).1 (X.mulVec (e k).1)) := by
          ext k
          symm
          change ∑ a : Fin 4, (e k).1 a * ∑ b : Fin 4, X a b * (e k).1 b = (e k).1 j * ∑ b : Fin 4, (e k).1 b * u 0 b
          rw [Finset.sum_eq_single j]
          · simp only [X, Matrix.of_apply, ↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun b _ => by ring
          · intro a _ haj; simp only [X, Matrix.of_apply, haj, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hfun]; change inst.G.mulVec (fun k => q X (e k).val) 0 = _; rw [hG X]
        unfold Matrix.trace Matrix.diag
        rw [Finset.sum_eq_single j]
        · simp [X]
        · intro a _ haj; simp [X, haj]
        · intro h; exact absurd (Finset.mem_univ j) h }
  have hslin : s.IsLinear := by
    constructor
    · intro u1 u2; ext k j
      change (e k).1 j * dotProduct (e k).1 (u1 0 + u2 0) =
        (e k).1 j * dotProduct (e k).1 (u1 0) + (e k).1 j * dotProduct (e k).1 (u2 0)
      rw [dotProduct_add, mul_add]
    · intro c u; ext k j
      change (e k).1 j * dotProduct (e k).1 (c • u 0) = c * ((e k).1 j * dotProduct (e k).1 (u 0))
      rw [dotProduct_smul, smul_eq_mul]; ring
  have hs_rate : ∀ k : Fin 15, s.coordEntropyVec k ≤ 1 / (4 : ℝ) := fun k => by
    let φ : ZMod 2 → (Fin 4 → ZMod 2) := fun α j => (e k).1 j * α
    let ψ : Matrix (Fin 1) (Fin 4) (ZMod 2) → ZMod 2 := fun u => dotProduct (e k).1 (u 0)
    have hHq_le : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin 4) (ZMod 2)))
        (fun u => s.toFun u k) ≤ 1 := by
      have h1 : (fun u => s.toFun u k) = φ ∘ ψ := rfl
      rw [h1]
      calc Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin 4) (ZMod 2))) (φ ∘ ψ)
          ≤ Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin 4) (ZMod 2))) ψ := by
            unfold Hq; exact div_le_div_of_nonneg_right (H2_map_le _ ψ φ)
              (le_of_lt (log2_pos_of_two_le (by decide)))
        _ ≤ 1 := by
            unfold Hq; exact (div_le_one (log2_pos_of_two_le (by decide))).mpr (H2_le_log2_card _ ψ)
    exact div_le_div_of_nonneg_right hHq_le (by positivity)
  -- Cut lower bound on `S_diag = {e.symm e_i : i : Fin 4}` (`|S_diag| = 4`, `rho S_diagᶜ = 0`)!
  let diagPt (i : Fin 4) : Points :=
    ⟨Pi.single i 1, fun h0 => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 i)⟩
  let S_diag : Finset (Fin 15) := Finset.univ.image fun i : Fin 4 => e.symm (diagPt i)
  have hS_card : S_diag.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by
      have h1 := congrArg (fun p => p.1 i) (e.symm.injective hij)
      by_contra hne; simp [diagPt, Pi.single_eq_of_ne hne] at h1)]
    simp
  have hrho_Sc : inst.rho S_diagᶜ = 0 := by
    by_contra hne0
    have hle1 := rho_le_N inst S_diagᶜ
    have h1 : inst.rho S_diagᶜ = 1 := by omega
    obtain ⟨c, hcF, hcG, hcsupp⟩ := exists_codeword_supp_subset_of_rho_eq_one inst S_diagᶜ h1
    obtain ⟨X, hX⟩ := (hker c).mp hcF
    have hdiag0 : ∀ i : Fin 4, X i i = 0 := fun i => by
      have hnot : e.symm (diagPt i) ∉ S_diagᶜ := by
        simp only [Finset.mem_compl, not_not]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hc0 : c (e.symm (diagPt i)) = 0 := by
        by_contra hne; exact hnot (hcsupp _ hne)
      rw [hX, e.apply_symm_apply] at hc0
      simpa [q, diagPt, dotProduct, Matrix.mulVec, Pi.single_apply] using hc0
    have htr0 : Matrix.trace X = 0 := Finset.sum_eq_zero fun i _ => hdiag0 i
    have hGeq : inst.G.mulVec c 0 = Matrix.trace X := by
      have hcf : c = fun k => dotProduct (e k).1 (X.mulVec (e k).1) := funext hX
      rw [hcf]; exact hG X
    rw [hGeq, htr0] at hcG; exact zero_ne_one hcG
  have hRZ_ge : 1 / (4 : ℝ) ≤ R_Z_star inst := by
    have := R_Z_star_ge_inv_card_of_cut inst S_diag (by omega) hrho_Sc
    rwa [hS_card] at this
  have hRZ_le_lin : R_Z_star inst ≤ R_Z_lin_star inst := by
    have hbdd : BddBelow {r : ℝ | (fun _ => r) ∈ inst.R_ind} :=
      ⟨0, fun r hr => (prop_foundations_b inst hr).1 0⟩
    have hne : ({r : ℝ | (fun _ => r) ∈ inst.R_lin}).Nonempty :=
      ⟨1 / (4 : ℝ), subset_closure (Set.mem_iUnion.mpr ⟨4, s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩)⟩
    exact csInf_le_csInf hbdd hne fun r hr => R_lin_subset_R_ind inst hr
  have hRZlin_le : R_Z_lin_star inst ≤ 1 / (4 : ℝ) := by
    have hmem : (fun _ => 1 / (4 : ℝ)) ∈ inst.R_lin :=
      subset_closure (Set.mem_iUnion.mpr ⟨4, s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩)
    have hbdd : BddBelow {r : ℝ | (fun _ => r) ∈ inst.R_lin} :=
      ⟨0, fun r hr => (prop_foundations_b inst (R_lin_subset_R_ind inst hr)).1 0⟩
    exact csInf_le hbdd hmem
  exact ⟨le_antisymm (le_trans hRZ_le_lin hRZlin_le) hRZ_ge,
    le_antisymm hRZlin_le (le_trans hRZ_ge hRZ_le_lin),
    ⟨s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩, binary_rate inst e hker hG⟩

end Quadric
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
