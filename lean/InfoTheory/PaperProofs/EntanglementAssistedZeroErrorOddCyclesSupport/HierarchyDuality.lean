import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.Definitions
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.ProductReductions
import InfoTheory.Known.ZeroError
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Proposition 1: Parameter Hierarchy and State-Discrimination Duality

Formalizes Proposition 1 of the paper:
- `prop_hierarchy_a`:
  `\alpha(G) ≤ \alpha_q(G) ≤ \alpha_p(G) ≤ \beta_*(G) ≤ \alpha_*^{\mathrm{frac}}(G) ≤ \vartheta(G)`
  and `\alpha_q(G) ≤ \alpha_*(G) ≤ \alpha_*^{\mathrm{frac}}(G) ≤ \vartheta(G)`.
- `prop_hierarchy_b`:
  `\beta_*(G)^{-1} = \inf P_{\mathrm{succ}}^{\mathrm{opt}}({M_x})` via Holevo–Yuen–Kennedy–Lax
  SDP duality (proved self-contained via finite-dimensional Hahn–Banach separation).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

open InfoTheory

/-! ## Basic Boundedness and Nonemptiness Helpers -/

lemma betaStar_code_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (C : StateWeightedPacking G d) :
    (∑ x : V, (C.M x).trace.re) / C.H.trace.re ≤ (Fintype.card V : ℝ) := by
  rw [div_le_iff₀ C.trace_H_pos]
  have h_each : ∀ x : V, (C.M x).trace.re ≤ C.H.trace.re := by
    intro x
    have h := trace_re_nonneg_of_posSemidef (C.le_H x)
    rw [Matrix.trace_sub, Complex.sub_re] at h
    linarith
  calc ∑ x : V, (C.M x).trace.re ≤ ∑ _x : V, C.H.trace.re := Finset.sum_le_sum (fun x _ => h_each x)
    _ = (Fintype.card V : ℝ) * C.H.trace.re := by simp

lemma betaStar_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { r : ℝ | ∃ (d : ℕ) (C : StateWeightedPacking G d),
      r = (∑ x : V, (C.M x).trace.re) / C.H.trace.re } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro r ⟨d, C, rfl⟩
  exact betaStar_code_le_card C

lemma one_le_alphaQ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ alphaQ G := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  let C : QuantumIndepCode G 1 1 :=
    { hm := Nat.one_pos
      hd := Nat.one_pos
      E := fun _ x => if x = v0 then 1 else 0
      herm := fun _ x => by split_ifs; exact Matrix.isHermitian_one; exact Matrix.isHermitian_zero
      idemp := fun _ x => by split_ifs <;> simp
      sum_eq := fun _ => by simp
      ortho := fun i j _ _ hij _ => absurd (Subsingleton.elim i j) hij }
  have hbdd : BddAbove { m : ℕ | ∃ d : ℕ, Nonempty (QuantumIndepCode G m d) } := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨d, ⟨code⟩⟩
    -- Each `code` gives a `ProjPacking` of value `m ≤ |V|`
    let P : V → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ i : Fin m, code.E i x
    let pcode : ProjPacking G d :=
      { hd := code.hd
        P := P
        herm := fun x => isHermitian_sum Finset.univ (fun i => code.E i x) (fun i _ => code.herm i x)
        idemp := fun x => by
          simp only [P, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, Finset.sum_eq_single i]
          · exact code.idemp i x
          · intro j _ hji; exact code.ortho i j x x hji.symm (Or.inl rfl)
          · intro h; exact absurd (Finset.mem_univ _) h
        ortho := fun x y hxy => by
          simp only [P, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_eq_zero; intro i _
          apply Finset.sum_eq_zero; intro j _
          by_cases hij : i = j
          · subst hij; exact quantumIndepCode_same_msg_ortho code i (G.ne_of_adj hxy)
          · exact code.ortho j i x y (Ne.symm hij) (Or.inr hxy) }
    have hval : (∑ x : V, (pcode.P x).trace.re) / (d : ℝ) = (m : ℝ) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp code.hd)
      have hsum : ∑ x : V, (pcode.P x).trace.re = (m : ℝ) * (d : ℝ) := by
        simp only [pcode, P, Matrix.trace_sum, Complex.re_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ i : Fin m, ∑ x : V, (code.E i x).trace.re = (d : ℝ) := by
          intro i
          have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) (code.sum_eq i)
          rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one, Fintype.card_fin] at h
          simpa using h
        simp [h1]
      rw [hsum, mul_div_cancel_right₀ _ hd_ne]
    have hle := alphaP_code_le_card pcode
    rw [hval] at hle
    exact_mod_cast hle
  exact le_csSup hbdd ⟨1, ⟨C⟩⟩

lemma alphaStar_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { m : ℕ | ∃ d : ℕ, Nonempty (EAZeroErrorCode G m d) } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨d, ⟨code⟩⟩
  have hH_tr : code.H.trace.re = 1 := by rw [code.trace_H]; simp
  let fcode : FracEACode G m d :=
    { hm := code.hm
      hd := code.hd
      S := code.S
      H := code.H
      pos := code.pos
      sum_le := fun i => by rw [code.sum_eq i, sub_self]; exact Matrix.PosSemidef.zero
      trace_H_pos := by linarith
      ortho := code.ortho }
  have hle := alphaStarFrac_code_le_card fcode
  have hval : (∑ i : Fin m, ∑ x : V, (fcode.S i x).trace.re) / fcode.H.trace.re = (m : ℝ) := by
    have h1 : ∀ i : Fin m, ∑ x : V, (code.S i x).trace.re = 1 := by
      intro i
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) (code.sum_eq i)
      rw [Matrix.trace_sum, Complex.re_sum, hH_tr] at h
      exact h
    simp [fcode, hH_tr, h1]
  rw [hval] at hle
  exact_mod_cast hle

lemma alphaQ_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { m : ℕ | ∃ d : ℕ, Nonempty (QuantumIndepCode G m d) } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨d, ⟨code⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr code.hd
  let ecode : EAZeroErrorCode G m d :=
    { hm := code.hm
      hd := code.hd
      S := fun i x => (((d : ℝ)⁻¹ : ℝ) : ℂ) • code.E i x
      H := (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      pos := fun i x => posSemidef_smul_real
        (posSemidef_of_herm_idemp (code.herm i x) (code.idemp i x)) (by positivity)
      sum_eq := fun i => by rw [← Finset.smul_sum, code.sum_eq i]
      trace_H := by
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
        norm_cast
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp code.hd))
      ortho := fun i j x y hij hxy => by
        rw [Matrix.smul_mul, Matrix.mul_smul, code.ortho i j x y hij hxy, smul_zero, smul_zero] }
  have hle : m ≤ alphaStar G := le_csSup (alphaStar_bddAbove G) ⟨d, ⟨ecode⟩⟩
  have hcard : alphaStar G ≤ Fintype.card V := by
    by_cases hne : { k : ℕ | ∃ d : ℕ, Nonempty (EAZeroErrorCode G k d) }.Nonempty
    · exact csSup_le hne (fun k hk => by
        obtain ⟨d', ⟨c'⟩⟩ := hk
        have hH_tr : c'.H.trace.re = 1 := by rw [c'.trace_H]; simp
        let fcode : FracEACode G k d' :=
          { hm := c'.hm, hd := c'.hd, S := c'.S, H := c'.H, pos := c'.pos,
            sum_le := fun i => by rw [c'.sum_eq i, sub_self]; exact Matrix.PosSemidef.zero,
            trace_H_pos := by linarith, ortho := c'.ortho }
        have hle' := alphaStarFrac_code_le_card fcode
        have hval : (∑ i : Fin k, ∑ x : V, (fcode.S i x).trace.re) / fcode.H.trace.re = (k : ℝ) := by
          have h1' : ∀ i : Fin k, ∑ x : V, (c'.S i x).trace.re = 1 := by
            intro i
            have h := congrArg (fun M : Matrix (Fin d') (Fin d') ℂ => M.trace.re) (c'.sum_eq i)
            rw [Matrix.trace_sum, Complex.re_sum, hH_tr] at h; exact h
          simp [fcode, hH_tr, h1']
        rw [hval] at hle'; exact_mod_cast hle')
    · unfold alphaStar; rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  exact hle.trans hcard

/-! ## Part (a): Parameter Hierarchy -/

theorem indepNumber_le_alphaQ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    indepNumber G ≤ alphaQ G := by
  classical
  obtain ⟨S, hS, hcard⟩ := Known.exists_indepSet_card_eq_indepNumber G
  by_cases hm : S.card = 0
  · rw [← hcard, hm]; exact Nat.zero_le _
  · have hm_pos : 0 < S.card := Nat.pos_of_ne_zero hm
    let e := S.equivFin
    let C : QuantumIndepCode G S.card 1 :=
      { hm := hm_pos
        hd := Nat.one_pos
        E := fun i x => if x = (e.symm i).1 then 1 else 0
        herm := fun i x => by split_ifs; exact Matrix.isHermitian_one; exact Matrix.isHermitian_zero
        idemp := fun i x => by split_ifs <;> simp
        sum_eq := fun i => by simp
        ortho := fun i j x y hij hxy => by
          by_cases hx : x = (e.symm i).1
          · by_cases hy : y = (e.symm j).1
            · exfalso
              subst hx hy
              rcases hxy with heq | hadj
              · exact hij (e.symm.injective (Subtype.ext heq))
              · exact hS _ (e.symm i).2 _ (e.symm j).2 hadj
            · simp [hy]
          · simp [hx] }
    rw [← hcard]
    exact le_csSup (alphaQ_bddAbove G) ⟨1, ⟨C⟩⟩

theorem alphaQ_le_alphaP {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (alphaQ G : ℝ) ≤ alphaP G := by
  have hne : { m : ℕ | ∃ d : ℕ, Nonempty (QuantumIndepCode G m d) }.Nonempty := by
    have h1 := one_le_alphaQ G
    by_contra h
    have heq : alphaQ G = 0 := by unfold alphaQ; rw [Set.not_nonempty_iff_eq_empty.mp h]; simp
    omega
  obtain ⟨d, ⟨code⟩⟩ := Nat.sSup_mem hne (alphaQ_bddAbove G)
  let P : V → Matrix (Fin d) (Fin d) ℂ := fun x => ∑ i : Fin (alphaQ G), code.E i x
  let pcode : ProjPacking G d :=
    { hd := code.hd
      P := P
      herm := fun x => isHermitian_sum Finset.univ (fun i => code.E i x) (fun i _ => code.herm i x)
      idemp := fun x => by
        simp only [P, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact code.idemp i x
        · intro j _ hji; exact code.ortho i j x x hji.symm (Or.inl rfl)
        · intro h; exact absurd (Finset.mem_univ _) h
      ortho := fun x y hxy => by
        simp only [P, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        by_cases hij : i = j
        · subst hij; exact quantumIndepCode_same_msg_ortho code i (G.ne_of_adj hxy)
        · exact code.ortho j i x y (Ne.symm hij) (Or.inr hxy) }
  have hval : (∑ x : V, (pcode.P x).trace.re) / (d : ℝ) = (alphaQ G : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp code.hd)
    have hsum : ∑ x : V, (pcode.P x).trace.re = (alphaQ G : ℝ) * (d : ℝ) := by
      simp only [pcode, P, Matrix.trace_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ i : Fin (alphaQ G), ∑ x : V, (code.E i x).trace.re = (d : ℝ) := by
        intro i
        have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) (code.sum_eq i)
        rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one, Fintype.card_fin] at h
        simpa using h
      simp [h1]
    rw [hsum, mul_div_cancel_right₀ _ hd_ne]
  rw [← hval]
  exact le_csSup (alphaP_bddAbove G) ⟨d, pcode, rfl⟩

theorem alphaP_le_betaStar {V : Type*} [Fintype V] (G : SimpleGraph V) :
    alphaP G ≤ betaStar G := by
  have hne : { r : ℝ | ∃ (d : ℕ) (C : ProjPacking G d),
      r = (∑ x : V, (C.P x).trace.re) / (d : ℝ) }.Nonempty := by
    let C0 : ProjPacking G 1 :=
      { hd := Nat.one_pos, P := fun _ => 0, herm := fun _ => Matrix.isHermitian_zero,
        idemp := fun _ => by simp, ortho := fun _ _ _ => by simp }
    exact ⟨_, 1, C0, rfl⟩
  apply csSup_le hne
  rintro r ⟨d, code, rfl⟩
  let swp : StateWeightedPacking G d :=
    { hd := code.hd
      M := code.P
      H := 1
      pos := fun x => posSemidef_of_herm_idemp (code.herm x) (code.idemp x)
      le_H := fun x => by
        have h := sum_ortho_proj_le_one ({x} : Finset V) code.P
          (fun y _ => code.herm y) (fun y _ => code.idemp y)
          (fun y hy z hz hyz => by simp at hy hz; exact absurd (hy.trans hz.symm) hyz)
        simpa using h
      trace_H_pos := by rw [Matrix.trace_one, Fintype.card_fin]; simp [code.hd]
      ortho := code.ortho }
  have htr : swp.H.trace.re = (d : ℝ) := by simp [swp]
  have hle := le_csSup (betaStar_bddAbove G) ⟨d, swp, rfl⟩
  change (∑ x : V, (code.P x).trace.re) / swp.H.trace.re ≤ betaStar G at hle
  rwa [htr] at hle

theorem betaStar_le_alphaStarFrac {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    betaStar G ≤ alphaStarFrac G := by
  classical
  have hne : { r : ℝ | ∃ (d : ℕ) (C : StateWeightedPacking G d),
      r = (∑ x : V, (C.M x).trace.re) / C.H.trace.re }.Nonempty := by
    let C0 : StateWeightedPacking G 1 :=
      { hd := Nat.one_pos, M := fun _ => 0, H := 1,
        pos := fun _ => Matrix.PosSemidef.zero,
        le_H := fun _ => by simp [Matrix.PosSemidef.one],
        trace_H_pos := by simp, ortho := fun _ _ _ => by simp }
    exact ⟨_, 1, C0, rfl⟩
  apply csSup_le hne
  rintro r ⟨d, code, rfl⟩
  let e := Fintype.equivFin V
  let fcode : FracEACode G (Fintype.card V) d :=
    { hm := Fintype.card_pos
      hd := code.hd
      S := fun i x => if e x = i then code.M x else 0
      H := code.H
      pos := fun i x => by split_ifs; exact code.pos x; exact Matrix.PosSemidef.zero
      sum_le := fun i => by
        have hsum : ∑ x : V, (if e x = i then code.M x else 0) = code.M (e.symm i) := by
          rw [Finset.sum_eq_single (e.symm i)]
          · simp
          · intro x _ hx
            have hne' : e x ≠ i := fun h => hx (by rw [← h, e.symm_apply_apply])
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        exact code.le_H (e.symm i)
      trace_H_pos := code.trace_H_pos
      ortho := fun i j x y hij hxy => by
        by_cases hx : e x = i
        · by_cases hy : e y = j
          · simp only [hx, hy, ↓reduceIte]
            rcases hxy with rfl | hadj
            · exact absurd (hx.symm.trans hy) hij
            · exact code.ortho x y hadj
          · simp [hy]
        · simp [hx] }
  have hval : ∑ i : Fin (Fintype.card V), ∑ x : V, (fcode.S i x).trace.re =
      ∑ x : V, (code.M x).trace.re := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_eq_single (e x)]
    · simp [fcode]
    · intro i _ hi; simp [fcode, Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle := le_csSup (alphaStarFrac_bddAbove G) ⟨Fintype.card V, d, fcode, rfl⟩
  change (∑ i : Fin (Fintype.card V), ∑ x : V, (fcode.S i x).trace.re) / code.H.trace.re ≤
    alphaStarFrac G at hle
  rwa [hval] at hle

theorem alphaQ_le_alphaStar {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    alphaQ G ≤ alphaStar G := by
  have hne : { m : ℕ | ∃ d : ℕ, Nonempty (QuantumIndepCode G m d) }.Nonempty := by
    have h1 := one_le_alphaQ G
    by_contra h
    have heq : alphaQ G = 0 := by unfold alphaQ; rw [Set.not_nonempty_iff_eq_empty.mp h]; simp
    omega
  obtain ⟨d, ⟨code⟩⟩ := Nat.sSup_mem hne (alphaQ_bddAbove G)
  let ecode : EAZeroErrorCode G (alphaQ G) d :=
    { hm := code.hm
      hd := code.hd
      S := fun i x => (((d : ℝ)⁻¹ : ℝ) : ℂ) • code.E i x
      H := (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
      pos := fun i x => posSemidef_smul_real
        (posSemidef_of_herm_idemp (code.herm i x) (code.idemp i x)) (by positivity)
      sum_eq := fun i => by rw [← Finset.smul_sum, code.sum_eq i]
      trace_H := by
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
        norm_cast
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp code.hd))
      ortho := fun i j x y hij hxy => by
        rw [Matrix.smul_mul, Matrix.mul_smul, code.ortho i j x y hij hxy, smul_zero, smul_zero] }
  exact le_csSup (alphaStar_bddAbove G) ⟨d, ⟨ecode⟩⟩

theorem alphaStar_le_alphaStarFrac {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (alphaStar G : ℝ) ≤ alphaStarFrac G := by
  have hne : { m : ℕ | ∃ d : ℕ, Nonempty (EAZeroErrorCode G m d) }.Nonempty := by
    have h1 : 1 ≤ alphaStar G := (one_le_alphaQ G).trans (alphaQ_le_alphaStar G)
    by_contra h
    have heq : alphaStar G = 0 := by unfold alphaStar; rw [Set.not_nonempty_iff_eq_empty.mp h]; simp
    omega
  obtain ⟨d, ⟨code⟩⟩ := Nat.sSup_mem hne (alphaStar_bddAbove G)
  have hH_tr : code.H.trace.re = 1 := by rw [code.trace_H]; simp
  let fcode : FracEACode G (alphaStar G) d :=
    { hm := code.hm
      hd := code.hd
      S := code.S
      H := code.H
      pos := code.pos
      sum_le := fun i => by rw [code.sum_eq i, sub_self]; exact Matrix.PosSemidef.zero
      trace_H_pos := by linarith
      ortho := code.ortho }
  have hval : (∑ i : Fin (alphaStar G), ∑ x : V, (fcode.S i x).trace.re) / fcode.H.trace.re =
      (alphaStar G : ℝ) := by
    have h1 : ∀ i : Fin (alphaStar G), ∑ x : V, (code.S i x).trace.re = 1 := by
      intro i
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) (code.sum_eq i)
      rw [Matrix.trace_sum, Complex.re_sum, hH_tr] at h
      exact h
    simp [fcode, hH_tr, h1]
  rw [← hval]
  exact le_csSup (alphaStarFrac_bddAbove G) ⟨alphaStar G, d, fcode, rfl⟩

/-- Tensor product `|v⟩⟨v| ⊗ A` on `Fin (r * d)` via `finProdFinEquiv`. -/
def rankOneKron {r d : ℕ} (v : Fin r → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (r * d)) (Fin (r * d)) ℂ :=
  Matrix.of fun a b =>
    let p := finProdFinEquiv.symm a
    let q := finProdFinEquiv.symm b
    ((v p.1 * v q.1 : ℝ) : ℂ) * A p.2 q.2

lemma rankOneKron_posSemidef {r d : ℕ} (v : Fin r → ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : (rankOneKron v A).PosSemidef := by
  let S := psdSqrt hA
  let B : Matrix (Fin (r * d)) (Fin d) ℂ :=
    Matrix.of fun a j =>
      let p := finProdFinEquiv.symm a
      (v p.1 : ℂ) * S p.2 j
  have heq : rankOneKron v A = B * Bᴴ := by
    ext a b
    simp only [rankOneKron, B, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    have h1 : ∑ j : Fin d, (v (finProdFinEquiv.symm a).1 : ℂ) * S (finProdFinEquiv.symm a).2 j *
        ((v (finProdFinEquiv.symm b).1 : ℂ) * starRingEnd ℂ (S (finProdFinEquiv.symm b).2 j)) =
        ((v (finProdFinEquiv.symm a).1 * v (finProdFinEquiv.symm b).1 : ℝ) : ℂ) *
        ∑ j : Fin d, S (finProdFinEquiv.symm a).2 j * Sᴴ j (finProdFinEquiv.symm b).2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_mul]
      ring
    rw [h1, ← Matrix.mul_apply, (psdSqrt_isHermitian hA).eq, psdSqrt_mul_self hA]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose B

lemma rankOneKron_mul_rankOneKron {r d : ℕ} (v w : Fin r → ℝ)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    rankOneKron v A * rankOneKron w B =
      ((∑ k : Fin r, v k * w k : ℝ) : ℂ) •
        Matrix.of (fun a b =>
          let p := finProdFinEquiv.symm a
          let q := finProdFinEquiv.symm b
          ((v p.1 * w q.1 : ℝ) : ℂ) * (A * B) p.2 q.2) := by
  ext a b
  simp only [Matrix.mul_apply, rankOneKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Proposition 1(a), last inequality: `\alpha_*^{\mathrm{frac}}(G) ≤ \vartheta(G)`. -/
theorem alphaStarFrac_le_lovaszTheta {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    alphaStarFrac G ≤ lovaszTheta G := by
  have hne_f : { r : ℝ | ∃ (m d : ℕ) (C : FracEACode G m d),
      r = (∑ i : Fin m, ∑ x : V, (C.S i x).trace.re) / C.H.trace.re }.Nonempty := by
    classical
    obtain ⟨v0⟩ := ‹Nonempty V›
    let C : FracEACode G 1 1 :=
      { hm := Nat.one_pos, hd := Nat.one_pos,
        S := fun _ x => if x = v0 then 1 else 0, H := 1,
        pos := fun _ x => by split_ifs; exact Matrix.PosSemidef.one; exact Matrix.PosSemidef.zero,
        sum_le := fun _ => by simp [Matrix.PosSemidef.zero],
        trace_H_pos := by simp,
        ortho := fun i j _ _ hij _ => absurd (Subsingleton.elim i j) hij }
    exact ⟨_, 1, 1, C, rfl⟩
  apply csSup_le hne_f
  rintro val ⟨m, d, code, rfl⟩
  apply le_csInf (Known.lovaszTheta_set_nonempty G)
  rintro t ⟨r, u, c, hu, hc, ht⟩
  have ht_pos : 0 < t := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have h1 := (ht v0).2
    have h2 : 0 < 1 / (∑ k : Fin r, c k * u v0 k) ^ 2 :=
      div_pos one_pos (sq_pos_of_ne_zero (ht v0).1)
    linarith
  -- Define `M_i = ∑_x |u_x⟩⟨u_x| ⊗ S_{i,x}` on `Fin (r * d)`
  let M : Fin m → Matrix (Fin (r * d)) (Fin (r * d)) ℂ :=
    fun i => ∑ x : V, rankOneKron (u x) (code.S i x)
  have hM_pos : ∀ i, (M i).PosSemidef := fun i =>
    posSemidef_sum Finset.univ _ (fun x _ => rankOneKron_posSemidef (u x) (code.pos i x))
  have hM_ortho : ∀ i j : Fin m, i ≠ j → M i * M j = 0 := by
    intro i j hij
    simp only [M, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_eq_zero; intro y _
    apply Finset.sum_eq_zero; intro x _
    rw [rankOneKron_mul_rankOneKron]
    by_cases hxy : adjOrEq G x y
    · rw [code.ortho i j x y hij hxy]
      ext a b; simp
    · have hne_xy : x ≠ y := fun h => hxy (Or.inl h)
      have hnadj : ¬ G.Adj x y := fun h => hxy (Or.inr h)
      rw [hu.2 x y hne_xy hnadj]
      simp
  let P : Fin m → Matrix (Fin (r * d)) (Fin (r * d)) ℂ := fun i => suppProj (hM_pos i)
  have hP_le : (1 - ∑ i : Fin m, P i).PosSemidef :=
    sum_ortho_proj_le_one Finset.univ P
      (fun i _ => suppProj_isHermitian (hM_pos i))
      (fun i _ => suppProj_idemp (hM_pos i))
      (fun i _ j _ hij => suppProj_mul_suppProj_eq_zero (hM_pos i) (hM_pos j) (hM_ortho i j hij))
  -- Compression operator `V_c : Matrix (Fin d) (Fin (r * d)) ℂ` with `V_c * V_cᴴ = 1`
  let Vc : Matrix (Fin d) (Fin (r * d)) ℂ :=
    Matrix.of fun a b =>
      let q := finProdFinEquiv.symm b
      if q.2 = a then (c q.1 : ℂ) else 0
  have hVc : Vc * Vcᴴ = 1 := by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Vc, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte]
      have hsum : ∑ k : Fin r, ∑ j : Fin d,
          (if j = a₁ then (c k : ℂ) else 0) * star (if j = a₁ then (c k : ℂ) else 0) =
          ((∑ k : Fin r, (c k) ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_eq_single a₁]
        · simp [sq, Complex.ofReal_mul]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hc, Complex.ofReal_one]
    · simp only [ha, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : j = a₁
      · subst hj; simp [ha]
      · simp [hj]
  let Y : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => Vc * P i * Vcᴴ
  have hY_pos : ∀ i, (Y i).PosSemidef := fun i =>
    (suppProj_posSemidef (hM_pos i)).mul_mul_conjTranspose_same Vc
  have hY_le : (1 - ∑ i : Fin m, Y i).PosSemidef := by
    have hdiff : (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i : Fin m, Y i =
        Vc * (1 - ∑ i : Fin m, P i) * Vcᴴ := by
      simp only [Y]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVc, Matrix.mul_sum, Matrix.sum_mul]
    rw [hdiff]
    exact hP_le.mul_mul_conjTranspose_same Vc
  -- Key Cauchy-Schwarz step: `Tr(Y_i S_{i,x}) ≥ (1/t) Tr(S_{i,x})`
  have hkey : ∀ (i : Fin m) (x : V),
      (code.S i x).trace.re / t ≤ (Y i * code.S i x).trace.re := by
    intro i x
    -- First, `(1 - P_i) * (rankOneKron (u x) (S i x)) = 0` because `M_i ⪰ rankOneKron (u x) (S i x)`
    -- and `(1 - P_i) * M_i * (1 - P_i) = 0`.
    have h1P_M : (1 - P i) * M i * (1 - P i) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, suppProj_mul_self (hM_pos i), sub_self, Matrix.zero_mul]
    have hM_ge : (M i - rankOneKron (u x) (code.S i x)).PosSemidef := by
      classical
      have hdiff : M i - rankOneKron (u x) (code.S i x) =
          ∑ y ∈ Finset.univ.erase x, rankOneKron (u y) (code.S i y) := by
        simp only [M]
        have hsum := Finset.add_sum_erase Finset.univ (fun y => rankOneKron (u y) (code.S i y))
          (Finset.mem_univ x)
        rw [← hsum]; abel
      rw [hdiff]
      exact posSemidef_sum _ _ (fun y _ => rankOneKron_posSemidef (u y) (code.pos i y))
    have h1P_S : ((1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i)).trace.re = 0 := by
      have h1P_herm : (1 - P i).IsHermitian := Matrix.isHermitian_one.sub (suppProj_isHermitian (hM_pos i))
      have hle : ((1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i)).trace.re ≤
          ((1 - P i) * M i * (1 - P i)).trace.re := by
        have hsub : (1 - P i) * M i * (1 - P i) -
            (1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i) =
            (1 - P i) * (M i - rankOneKron (u x) (code.S i x)) * (1 - P i)ᴴ := by
          rw [h1P_herm.eq]; noncomm_ring
        have hnn := trace_re_nonneg_of_posSemidef (hM_ge.mul_mul_conjTranspose_same (1 - P i))
        rw [← hsub, Matrix.trace_sub, Complex.sub_re] at hnn
        linarith
      have hnn : 0 ≤ ((1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i)).trace.re := by
        have h1 : (1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i) =
            (1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i)ᴴ := by rw [h1P_herm.eq]
        rw [h1]
        exact trace_re_nonneg_of_posSemidef
          ((rankOneKron_posSemidef (u x) (code.pos i x)).mul_mul_conjTranspose_same (1 - P i))
      rw [h1P_M] at hle
      simp at hle
      linarith
    have h1P_S_zero : (1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i) = 0 := by
      have h1P_herm : (1 - P i).IsHermitian := Matrix.isHermitian_one.sub (suppProj_isHermitian (hM_pos i))
      have hpsd : ((1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i)).PosSemidef := by
        have h1 : (1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i) =
            (1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i)ᴴ := by rw [h1P_herm.eq]
        rw [h1]
        exact (rankOneKron_posSemidef (u x) (code.pos i x)).mul_mul_conjTranspose_same (1 - P i)
      exact posSemidef_eq_zero_of_trace_re_eq_zero hpsd h1P_S
    -- Therefore `P_i * (|u_x⟩⟨u_x| ⊗ S_{i,x}^{1/2}) = |u_x⟩⟨u_x| ⊗ S_{i,x}^{1/2}`
    let T : Matrix (Fin (r * d)) (Fin d) ℂ :=
      Matrix.of fun a j =>
        let p := finProdFinEquiv.symm a
        (u x p.1 : ℂ) * psdSqrt (code.pos i x) p.2 j
    have hTT : T * Tᴴ = rankOneKron (u x) (code.S i x) := by
      ext a b
      simp only [T, rankOneKron, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
        Complex.star_def, map_mul, Complex.conj_ofReal]
      have h1 : ∑ j : Fin d, (u x (finProdFinEquiv.symm a).1 : ℂ) *
            psdSqrt (code.pos i x) (finProdFinEquiv.symm a).2 j *
            ((u x (finProdFinEquiv.symm b).1 : ℂ) *
              starRingEnd ℂ (psdSqrt (code.pos i x) (finProdFinEquiv.symm b).2 j)) =
          ((u x (finProdFinEquiv.symm a).1 * u x (finProdFinEquiv.symm b).1 : ℝ) : ℂ) *
          ∑ j : Fin d, psdSqrt (code.pos i x) (finProdFinEquiv.symm a).2 j *
            (psdSqrt (code.pos i x))ᴴ j (finProdFinEquiv.symm b).2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_mul]; ring
      rw [h1, ← Matrix.mul_apply, (psdSqrt_isHermitian (code.pos i x)).eq, psdSqrt_mul_self]
    have hPT : P i * T = T := by
      let D1 := (1 - P i) * T
      have h0 : D1 * D1ᴴ = 0 := by
        have h1P_herm : (1 - P i).IsHermitian := Matrix.isHermitian_one.sub (suppProj_isHermitian (hM_pos i))
        simp only [D1, Matrix.conjTranspose_mul, h1P_herm.eq]
        calc (1 - P i) * T * (Tᴴ * (1 - P i))
            = (1 - P i) * (T * Tᴴ) * (1 - P i) := by simp only [Matrix.mul_assoc]
          _ = (1 - P i) * rankOneKron (u x) (code.S i x) * (1 - P i) := by rw [hTT]
          _ = 0 := h1P_S_zero
      have hdiff0 : D1 = 0 := by
        ext a b
        have hdiag := congrFun (congrFun h0 a) a
        have hre := congrArg Complex.re hdiag
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
          Complex.re_sum, Complex.zero_re] at hre
        have hsq : ∑ j : Fin d, ‖D1 a j‖ ^ 2 = 0 := by
          convert hre using 2 with j
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hb : ‖D1 a b‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsq b (Finset.mem_univ b)
        simpa using hb
      simp only [D1, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hdiff0
      exact hdiff0.symm
    let A1 : Matrix (Fin (r * d)) (Fin d) ℂ := P i * Vcᴴ * psdSqrt (code.pos i x)
    have hT_Vc : Tᴴ * Vcᴴ = ((∑ k : Fin r, c k * u x k : ℝ) : ℂ) • psdSqrt (code.pos i x) := by
      ext a b
      simp only [T, Vc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hsum : ∑ k : Fin r, ∑ j : Fin d,
          (u x k : ℂ) * starRingEnd ℂ (psdSqrt (code.pos i x) j a) *
            (starRingEnd ℂ (if j = b then (c k : ℂ) else 0)) =
          (∑ k : Fin r, ((c k * u x k : ℝ) : ℂ)) * (psdSqrt (code.pos i x))ᴴ a b := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_eq_single b]
        · simp [Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_mul]; ring
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, (psdSqrt_isHermitian (code.pos i x)).eq, Complex.ofReal_sum]
    have hTA1 : (Tᴴ * A1).trace = ((∑ k : Fin r, c k * u x k : ℝ) : ℂ) * (code.S i x).trace := by
      have h1 : Tᴴ * A1 = (P i * T)ᴴ * Vcᴴ * psdSqrt (code.pos i x) := by
        simp only [A1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [(suppProj_isHermitian (hM_pos i)).eq]
      rw [h1, hPT, hT_Vc, Matrix.smul_mul, psdSqrt_mul_self, Matrix.trace_smul, smul_eq_mul]
    have hTT_tr : (Tᴴ * T).trace.re = (code.S i x).trace.re := by
      have h1 : Tᴴ * T = ((∑ k : Fin r, (u x k) ^ 2 : ℝ) : ℂ) • code.S i x := by
        ext a b
        simp only [T, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hsum : ∑ k : Fin r, ∑ j : Fin d,
            (u x k : ℂ) * starRingEnd ℂ (psdSqrt (code.pos i x) j a) *
              ((u x k : ℂ) * psdSqrt (code.pos i x) j b) =
            (∑ k : Fin r, (((u x k) ^ 2 : ℝ) : ℂ)) *
              ((psdSqrt (code.pos i x))ᴴ * psdSqrt (code.pos i x)) a b := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          simp only [Matrix.conjTranspose_apply, Complex.star_def, sq, Complex.ofReal_mul]; ring
        rw [hsum, (psdSqrt_isHermitian (code.pos i x)).eq, psdSqrt_mul_self, Complex.ofReal_sum]
      rw [h1, hu.1 x, Complex.ofReal_one, one_smul]
    have hA1A1_tr : (A1ᴴ * A1).trace.re = (Y i * code.S i x).trace.re := by
      have h1 : (A1ᴴ * A1).trace = (Y i * code.S i x).trace := by
        let S1 := psdSqrt (code.pos i x)
        let Pi := P i
        have hS1_h : S1ᴴ = S1 := (psdSqrt_isHermitian (code.pos i x)).eq
        have hS1_sq : S1 * S1 = code.S i x := psdSqrt_mul_self (code.pos i x)
        have hPi_h : Piᴴ = Pi := (suppProj_isHermitian (hM_pos i)).eq
        have hPi_sq : Pi * Pi = Pi := suppProj_idemp (hM_pos i)
        change ((Pi * Vcᴴ * S1)ᴴ * (Pi * Vcᴴ * S1)).trace = (Vc * Pi * Vcᴴ * code.S i x).trace
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS1_h, hPi_h,
          Matrix.conjTranspose_conjTranspose]
        calc (S1 * (Vc * Pi) * (Pi * Vcᴴ * S1)).trace
            = (S1 * (Vc * (Pi * Pi) * Vcᴴ) * S1).trace := by simp only [Matrix.mul_assoc]
          _ = (S1 * (Vc * Pi * Vcᴴ) * S1).trace := by rw [hPi_sq]
          _ = (S1 * (S1 * (Vc * Pi * Vcᴴ))).trace := Matrix.trace_mul_comm _ S1
          _ = (Vc * Pi * Vcᴴ * (S1 * S1)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (S1 * S1)]
          _ = (Vc * Pi * Vcᴴ * code.S i x).trace := by rw [hS1_sq]
      rw [h1]
    -- Cauchy-Schwarz for rectangular matrices `T, A1 : Matrix (Fin (r * d)) (Fin d) ℂ`:
    -- `‖(Tᴴ * A1).trace‖^2 ≤ (Tᴴ * T).trace.re * (A1ᴴ * A1).trace.re`
    have hcs_rect : ‖(Tᴴ * A1).trace‖ ^ 2 ≤ (Tᴴ * T).trace.re * (A1ᴴ * A1).trace.re := by
      have htr1 : (Tᴴ * A1).trace = ∑ p : Fin (r * d) × Fin d, star (T p.1 p.2) * A1 p.1 p.2 := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
      have htr2 : (Tᴴ * T).trace.re = ∑ p : Fin (r * d) × Fin d, ‖T p.1 p.2‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        congr 1; funext a; congr 1; funext b
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have htr3 : (A1ᴴ * A1).trace.re = ∑ p : Fin (r * d) × Fin d, ‖A1 p.1 p.2‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        congr 1; funext a; congr 1; funext b
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [htr1, htr2, htr3]
      have h1 : ‖∑ p : Fin (r * d) × Fin d, star (T p.1 p.2) * A1 p.1 p.2‖ ≤
          ∑ p : Fin (r * d) × Fin d, ‖T p.1 p.2‖ * ‖A1 p.1 p.2‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl; intro p _; rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (r * d) × Fin d))
        (fun p => ‖T p.1 p.2‖) (fun p => ‖A1 p.1 p.2‖)
      have h3 : ‖∑ p : Fin (r * d) × Fin d, star (T p.1 p.2) * A1 p.1 p.2‖ ^ 2 ≤
          (∑ p : Fin (r * d) × Fin d, ‖T p.1 p.2‖ * ‖A1 p.1 p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h3.trans h2
    rw [hTA1, hTT_tr, hA1A1_tr] at hcs_rect
    have hS_nn : 0 ≤ (code.S i x).trace.re := trace_re_nonneg_of_posSemidef (code.pos i x)
    have hS_norm : ‖(code.S i x).trace‖ = (code.S i x).trace.re := by
      conv_lhs => rw [trace_eq_ofReal_re_of_isHermitian (code.pos i x).isHermitian]
      rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
    rw [norm_mul, Complex.norm_real, hS_norm, mul_pow, Real.norm_eq_abs, sq_abs] at hcs_rect
    by_cases hS0 : (code.S i x).trace.re = 0
    · rw [hS0, zero_div]
      exact trace_mul_re_nonneg_of_posSemidef (hY_pos i) (code.pos i x)
    · have hS_pos : 0 < (code.S i x).trace.re := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hcu_sq : 1 / t ≤ (∑ k : Fin r, c k * u x k) ^ 2 := by
        have h1 := (ht x).2
        have h2 : 0 < (∑ k : Fin r, c k * u x k) ^ 2 := sq_pos_of_ne_zero (ht x).1
        rw [div_le_iff₀ h2] at h1
        rw [div_le_iff₀ ht_pos]
        linarith
      have hle1 : (∑ k : Fin r, c k * u x k) ^ 2 * (code.S i x).trace.re ≤
          (Y i * code.S i x).trace.re := by
        nlinarith [hcs_rect]
      calc (code.S i x).trace.re / t
          = (1 / t) * (code.S i x).trace.re := by ring
        _ ≤ (∑ k : Fin r, c k * u x k) ^ 2 * (code.S i x).trace.re :=
            mul_le_mul_of_nonneg_right hcu_sq hS_nn
        _ ≤ (Y i * code.S i x).trace.re := hle1
  -- Sum over `x` and `i`
  have hH_pos : code.H.PosSemidef := by
    have i0 : Fin m := ⟨0, code.hm⟩
    have h1 := code.sum_le i0
    have h2 := posSemidef_sum Finset.univ (fun y => code.S i0 y) (fun y _ => code.pos i0 y)
    have heq : code.H = (code.H - ∑ y : V, code.S i0 y) + ∑ y : V, code.S i0 y := (sub_add_cancel _ _).symm
    rw [heq]; exact h1.add h2
  have htotal : (∑ i : Fin m, ∑ x : V, (code.S i x).trace.re) / t ≤ code.H.trace.re := by
    calc (∑ i : Fin m, ∑ x : V, (code.S i x).trace.re) / t
        = ∑ i : Fin m, ∑ x : V, (code.S i x).trace.re / t := by
          rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_div]
      _ ≤ ∑ i : Fin m, ∑ x : V, (Y i * code.S i x).trace.re :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun x _ => hkey i x))
      _ = ∑ i : Fin m, (Y i * ∑ x : V, code.S i x).trace.re := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      _ ≤ ∑ i : Fin m, (Y i * code.H).trace.re :=
          Finset.sum_le_sum (fun i _ => trace_mul_le_of_le (hY_pos i) (code.sum_le i))
      _ = ((∑ i : Fin m, Y i) * code.H).trace.re := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
      _ ≤ (1 * code.H).trace.re := trace_mul_le_of_le_left hY_le hH_pos
      _ = code.H.trace.re := by rw [Matrix.one_mul]
  rw [div_le_iff₀ code.trace_H_pos]
  rw [div_le_iff₀ ht_pos] at htotal
  linarith

/-- Proposition 1(a) bundled: full parameter hierarchy for every nonempty finite simple graph `G`. -/
theorem prop_hierarchy_a {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ((indepNumber G : ℝ) ≤ (alphaQ G : ℝ) ∧
     (alphaQ G : ℝ) ≤ alphaP G ∧
     alphaP G ≤ betaStar G ∧
     betaStar G ≤ alphaStarFrac G ∧
     alphaStarFrac G ≤ lovaszTheta G) ∧
    ((alphaQ G : ℝ) ≤ (alphaStar G : ℝ) ∧
     (alphaStar G : ℝ) ≤ alphaStarFrac G ∧
     alphaStarFrac G ≤ lovaszTheta G) :=
  ⟨⟨by exact_mod_cast indepNumber_le_alphaQ G,
    alphaQ_le_alphaP G,
    alphaP_le_betaStar G,
    betaStar_le_alphaStarFrac G,
    alphaStarFrac_le_lovaszTheta G⟩,
   ⟨by exact_mod_cast alphaQ_le_alphaStar G,
    alphaStar_le_alphaStarFrac G,
    alphaStarFrac_le_lovaszTheta G⟩⟩

/-! ## Part (b): State-Discrimination SDP Duality -/

/-- Weak duality for minimum-error quantum state discrimination: for any POVM `Y` and any `H ⪰ M_x`,
    `∑_x Re Tr(Y_x M_x) ≤ Re Tr(H)`. -/
lemma discrim_weak_duality {V : Type*} [Fintype V] {d : ℕ}
    {M Y : V → Matrix (Fin d) (Fin d) ℂ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hY : IsPOVM V Y) (hH_ge : ∀ x, (H - M x).PosSemidef) :
    ∑ x : V, (Y x * M x).trace.re ≤ H.trace.re := by
  calc ∑ x : V, (Y x * M x).trace.re
      ≤ ∑ x : V, (Y x * H).trace.re :=
        Finset.sum_le_sum (fun x _ => trace_mul_le_of_le (hY.1 x) (hH_ge x))
    _ = ((∑ x : V, Y x) * H).trace.re := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
    _ = (1 * H).trace.re := by rw [hY.2]
    _ = H.trace.re := by rw [Matrix.one_mul]

lemma optDiscrimProb_bddAbove {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (E : GOrthogonalEnsemble G d) :
    BddAbove { r : ℝ | ∃ Y : V → Matrix (Fin d) (Fin d) ℂ,
      IsPOVM V Y ∧ r = ∑ x : V, (Y x * E.M x).trace.re } := by
  refine ⟨(∑ x : V, E.M x).trace.re, ?_⟩
  rintro r ⟨Y, hY, rfl⟩
  apply discrim_weak_duality hY
  intro x
  classical
  have hdiff : (∑ y : V, E.M y) - E.M x = ∑ y ∈ Finset.univ.erase x, E.M y := by
    have hsum := Finset.add_sum_erase Finset.univ E.M (Finset.mem_univ x)
    rw [← hsum]; abel
  rw [hdiff]
  exact posSemidef_sum _ E.M (fun y _ => E.pos y)

lemma optDiscrimProb_nonempty {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (E : GOrthogonalEnsemble G d) :
    { r : ℝ | ∃ Y : V → Matrix (Fin d) (Fin d) ℂ,
      IsPOVM V Y ∧ r = ∑ x : V, (Y x * E.M x).trace.re }.Nonempty := by
  let Y0 : V → Matrix (Fin d) (Fin d) ℂ :=
    fun _ => (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hY0 : IsPOVM V Y0 := by
    refine ⟨fun _ => posSemidef_smul_real Matrix.PosSemidef.one (by positivity), ?_⟩
    simp only [Y0, Finset.sum_const, Finset.card_univ]
    ext a b
    simp only [Matrix.smul_apply, Matrix.one_apply, nsmul_eq_mul, smul_eq_mul]
    have h1 : (Fintype.card V : ℂ) * (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      norm_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    split_ifs <;> simp [← mul_assoc, h1]
  exact ⟨_, Y0, hY0, rfl⟩

lemma optDiscrimProb_pos {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (E : GOrthogonalEnsemble G d) :
    0 < optDiscrimProb E := by
  let Y0 : V → Matrix (Fin d) (Fin d) ℂ :=
    fun _ => (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hY0 : IsPOVM V Y0 := by
    refine ⟨fun _ => posSemidef_smul_real Matrix.PosSemidef.one (by positivity), ?_⟩
    simp only [Y0, Finset.sum_const, Finset.card_univ]
    ext a b
    simp only [Matrix.smul_apply, Matrix.one_apply, nsmul_eq_mul, smul_eq_mul]
    have h1 : (Fintype.card V : ℂ) * (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      norm_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    split_ifs <;> simp [← mul_assoc, h1]
  have hval : ∑ x : V, (Y0 x * E.M x).trace.re = (Fintype.card V : ℝ)⁻¹ := by
    have h1 : ∀ x : V, (Y0 x * E.M x).trace.re = (Fintype.card V : ℝ)⁻¹ * (E.M x).trace.re := by
      intro x
      simp only [Y0, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [h1, ← Finset.mul_sum, E.sum_trace_one, mul_one]
  have hle : (Fintype.card V : ℝ)⁻¹ ≤ optDiscrimProb E := by
    rw [← hval]
    exact le_csSup (optDiscrimProb_bddAbove E) ⟨Y0, hY0, rfl⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  linarith

/-- Strong duality for minimum-error quantum state discrimination (Holevo–Yuen–Kennedy–Lax):
    for any `t > optDiscrimProb E`, there exists `H ⪰ 0` with `H ⪰ M_x` for all `x`
    and `Re Tr(H) ≤ t`. -/
theorem discrim_strong_duality {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (E : GOrthogonalEnsemble G d) {t : ℝ} (ht : optDiscrimProb E < t) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ,
      H.PosSemidef ∧ (∀ x : V, (H - E.M x).PosSemidef) ∧ H.trace.re ≤ t := by
  classical
  have ht_pos : 0 < t := (optDiscrimProb_pos E).trans ht
  -- Work in the finite-dimensional real normed space `V → Fin d → Fin d → ℂ`
  -- (definitionally equal to `V → Matrix (Fin d) (Fin d) ℂ`, with all normed/metric/locally-convex instances)
  let S : Set (V → Fin d → Fin d → ℂ) :=
    { Z | ∃ (H : Matrix (Fin d) (Fin d) ℂ) (P : V → Matrix (Fin d) (Fin d) ℂ),
        H.PosSemidef ∧ H.trace.re ≤ t ∧ (∀ x, (P x).PosSemidef) ∧ ∀ x, Z x = H - P x }
  -- Show `E.M ∈ S` by contradiction using Hahn-Banach separation
  by_contra hnot
  have hnot_mem : (E.M : V → Fin d → Fin d → ℂ) ∉ S := by
    rintro ⟨H, P, hH, htr, hP, hEq⟩
    apply hnot
    refine ⟨H, hH, fun x => ?_, htr⟩
    have h1 : H - E.M x = P x := by
      have hx : E.M x = H - P x := hEq x
      rw [hx]; abel
    rw [h1]; exact hP x
  have hS_conv : Convex ℝ S := by
    rintro Z₁ ⟨H₁, P₁, hH₁, ht₁, hP₁, hZ₁⟩ Z₂ ⟨H₂, P₂, hH₂, ht₂, hP₂, hZ₂⟩ a b ha hb hab
    refine ⟨(a : ℂ) • H₁ + (b : ℂ) • H₂, fun x => (a : ℂ) • P₁ x + (b : ℂ) • P₂ x,
      (posSemidef_smul_real hH₁ ha).add (posSemidef_smul_real hH₂ hb), ?_,
      fun x => (posSemidef_smul_real (hP₁ x) ha).add (posSemidef_smul_real (hP₂ x) hb), ?_⟩
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
        smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
      nlinarith
    · intro x
      funext i j
      have hx1 := congrFun (congrFun (hZ₁ x) i) j
      have hx2 := congrFun (congrFun (hZ₂ x) i) j
      change a • Z₁ x i j + b • Z₂ x i j =
        (((a : ℂ) • H₁ + (b : ℂ) • H₂) - ((a : ℂ) • P₁ x + (b : ℂ) • P₂ x)) i j
      rw [hx1, hx2]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
  -- The PSD cone is closed in `Fin d → Fin d → ℂ`
  have hPSD_closed : IsClosed { A : Fin d → Fin d → ℂ | (Matrix.of A).PosSemidef } := by
    rw [show { A : Fin d → Fin d → ℂ | (Matrix.of A).PosSemidef } =
        (⋂ (i : Fin d) (j : Fin d), { A : Fin d → Fin d → ℂ | star (A j i) = A i j }) ∩
        (⋂ (v : Fin d → ℂ), { A : Fin d → Fin d → ℂ | 0 ≤ (∑ i : Fin d, star (v i) * ∑ j : Fin d, A i j * v j).re }) ∩
        (⋂ (v : Fin d → ℂ), { A : Fin d → Fin d → ℂ | (∑ i : Fin d, star (v i) * ∑ j : Fin d, A i j * v j).im = 0 }) by
      ext A
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Matrix.ext_iff,
        Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
      constructor
      · intro ⟨hH, h2⟩
        exact ⟨⟨fun i j => by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j,
                fun v => (Complex.le_def.mp (h2 v)).1⟩, fun v => (Complex.le_def.mp (h2 v)).2.symm⟩
      · intro ⟨⟨hH, hre⟩, him⟩
        exact ⟨by ext i j; simpa [Matrix.conjTranspose_apply] using hH i j,
               fun v => Complex.le_def.mpr ⟨hre v, (him v).symm⟩⟩]
    refine IsClosed.inter (IsClosed.inter ?_ (isClosed_iInter fun v => ?_)) (isClosed_iInter fun v => ?_)
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
  -- `{ H : H ⪰ 0 ∧ Tr(H).re ≤ t }` is compact in `Fin d → Fin d → ℂ`
  have hK_compact : IsCompact { H : Fin d → Fin d → ℂ |
      (Matrix.of H).PosSemidef ∧ (Matrix.of H).trace.re ≤ t } := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have htr_closed : IsClosed { H : Fin d → Fin d → ℂ | (∑ i : Fin d, H i i).re ≤ t } :=
        isClosed_le (by fun_prop) continuous_const
      exact hPSD_closed.inter htr_closed
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨t, fun H ⟨hH, htr⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [pi_norm_le_iff_of_nonneg (le_of_lt ht_pos)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (le_of_lt ht_pos)]
      intro j
      have hsq : ‖(Matrix.of H) i j‖ ^ 2 ≤ (Matrix.of H).trace.re ^ 2 := by
        have h1 : ‖(Matrix.of H) i j‖ ^ 2 ≤ ((Matrix.of H)ᴴ * Matrix.of H).trace.re := by
          rw [trace_conjTranspose_mul_self_re]
          exact (Finset.single_le_sum (fun b _ => sq_nonneg ‖(Matrix.of H) i b‖) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖(Matrix.of H) a b‖)
              (Finset.mem_univ i))
        have h2 : ((Matrix.of H)ᴴ * Matrix.of H).trace.re ≤ (Matrix.of H).trace.re ^ 2 := by
          rw [hH.isHermitian.eq, trace_re_eq_sum_eigenvalues hH.isHermitian]
          have hH2 : (Matrix.of H * Matrix.of H).trace.re =
              ∑ k : Fin d, (hH.isHermitian.eigenvalues k) ^ 2 := by
            have hspec := spectral_decomp hH.isHermitian
            have hU := spectral_unitary_mul_left hH.isHermitian
            have hmul : Matrix.of H * Matrix.of H =
                (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
                Matrix.diagonal (fun k => ((hH.isHermitian.eigenvalues k) ^ 2 : ℂ)) *
                (hH.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
              conv_lhs => rw [hspec]
              rw [conj_diag_mul_conj_diag hU]
              congr 2; congr 1; funext k; rw [sq]
            rw [hmul, trace_conj_unitary _ hU, Matrix.trace_diagonal]
            simp [← Complex.ofReal_pow]
          rw [hH2]
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hH.eigenvalues_nonneg k)
        linarith
      have hnn := trace_re_nonneg_of_posSemidef hH
      have hnorm_le : ‖(Matrix.of H) i j‖ ≤ (Matrix.of H).trace.re := by
        nlinarith [norm_nonneg ((Matrix.of H) i j)]
      exact hnorm_le.trans htr
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro Zn Z hZn hlim
    choose Hn Pn hHn htn hPn hEq using hZn
    obtain ⟨H, ⟨hH, hHt⟩, φ, hφ_mono, hHlim⟩ :=
      hK_compact.isSeqCompact (x := fun n => (Hn n : Fin d → Fin d → ℂ)) (fun n => ⟨hHn n, htn n⟩)
    refine ⟨Matrix.of H, fun x => Matrix.of H - Matrix.of (Z x), hH, hHt, ?_, fun x => ?_⟩
    · intro x
      have hPlim : Filter.Tendsto (fun n => (Pn (φ n) x : Fin d → Fin d → ℂ)) Filter.atTop
          (nhds (H - Z x)) := by
        have hPeq : ∀ n, (Pn (φ n) x : Fin d → Fin d → ℂ) =
            (Matrix.of.symm (Hn (φ n))) - Zn (φ n) x := by
          intro n
          have h1 : Zn (φ n) x = Hn (φ n) - Pn (φ n) x := hEq (φ n) x
          funext i j
          have h2 := congrFun (congrFun h1 i) j
          change Pn (φ n) x i j = Hn (φ n) i j - Zn (φ n) x i j
          rw [h2]; simp
        simp_rw [hPeq]
        exact hHlim.sub ((continuous_apply x).continuousAt.tendsto.comp
          (hlim.comp hφ_mono.tendsto_atTop))
      exact hPSD_closed.mem_of_tendsto hPlim (Filter.Eventually.of_forall fun n => hPn (φ n) x)
    · funext i j; simp
  -- Apply Hahn-Banach separation to separate `E.M` from `S`
  obtain ⟨f, u, hSu, hfu⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hnot_mem
  let Ebasis : V → Fin d → Fin d → ℂ → (V → Fin d → Fin d → ℂ) := fun x j i z =>
    Function.update 0 x (fun a b => if a = j ∧ b = i then z else 0)
  let Yraw : V → Matrix (Fin d) (Fin d) ℂ := fun x =>
    Matrix.of fun i j => ⟨f (Ebasis x j i 1), -f (Ebasis x j i Complex.I)⟩
  let Y : V → Matrix (Fin d) (Fin d) ℂ := fun x =>
    ((1 / 2 : ℝ) : ℂ) • (Yraw x + (Yraw x)ᴴ)
  have hf_raw : ∀ Z : V → Fin d → Fin d → ℂ,
      f Z = ∑ x : V, (Yraw x * Matrix.of (Z x)).trace.re := by
    intro Z
    have hZ_decomp : Z = ∑ x : V, ∑ i : Fin d, ∑ j : Fin d,
        ((Z x j i).re • Ebasis x j i 1 + (Z x j i).im • Ebasis x j i Complex.I) := by
      funext x a b
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [Ebasis, Function.update_self, ↓reduceIte, and_self, Complex.real_smul, mul_one]
            exact (Complex.re_add_im (Z x a b)).symm
          · intro j _ hja; simp [Ebasis, Function.update_self, Ne.symm hja]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hib
          apply Finset.sum_eq_zero; intro j _
          simp [Ebasis, Function.update_self, Ne.symm hib]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hyx
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        simp [Ebasis, Function.update_of_ne (Ne.symm hyx)]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hZ_decomp]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl; intro x _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [Yraw, Matrix.of_apply, Complex.mul_re]
    ring
  have hf_herm : ∀ Z : V → Matrix (Fin d) (Fin d) ℂ, (∀ x, (Z x).IsHermitian) →
      f Z = ∑ x : V, (Y x * Z x).trace.re := by
    intro Z hZ
    rw [hf_raw Z]
    apply Finset.sum_congr rfl; intro x _
    have hconj : ((Yraw x)ᴴ * Z x).trace.re = (Yraw x * Z x).trace.re := by
      have h1 : ((Yraw x)ᴴ * Z x).trace = star ((Z x * Yraw x).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hZ x).eq]
      rw [h1, Complex.star_def, Complex.conj_re, Matrix.trace_mul_comm]
    have hof : Matrix.of (Z x) = Z x := rfl
    rw [hof]
    simp only [Y, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      zero_mul, sub_zero, hconj]
    ring
  have hY_herm : ∀ x, (Y x).IsHermitian := by
    intro x
    change (((1 / 2 : ℝ) : ℂ) • (Yraw x + (Yraw x)ᴴ))ᴴ = ((1 / 2 : ℝ) : ℂ) • (Yraw x + (Yraw x)ᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, add_comm]
  -- Step 1: `0 ∈ S` gives `0 < u`
  have hu_pos : 0 < u := by
    have h0 : (0 : V → Fin d → Fin d → ℂ) ∈ S :=
      ⟨0, fun _ => 0, Matrix.PosSemidef.zero, by simp [le_of_lt ht_pos],
       fun _ => Matrix.PosSemidef.zero, fun _ => by funext i j; simp⟩
    have h := hSu 0 h0
    simpa using h
  -- Step 2: `Y_x ⪰ 0` for all `x`
  have hY_pos : ∀ x : V, (Y x).PosSemidef := by
    intro x
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hY_herm x, fun v => ?_⟩
    let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => v i * star (v j)
    have hQ_pos : Q.PosSemidef := by
      let colv : Matrix (Fin d) (Fin 1) ℂ := Matrix.of fun i _ => v i
      have hQ_eq : Q = colv * colvᴴ := by
        ext i j; simp [Q, colv, Matrix.mul_apply]
      rw [hQ_eq]
      exact Matrix.posSemidef_self_mul_conjTranspose colv
    have htr_Q : (Y x * Q).trace = star v ⬝ᵥ (Y x).mulVec v := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Q, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hre_nn : 0 ≤ (star v ⬝ᵥ (Y x).mulVec v).re := by
      by_contra hneg
      push_neg at hneg
      set val := (star v ⬝ᵥ (Y x).mulVec v).re
      set lam : ℝ := (u + 1) / (-val)
      have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
      let Z : V → Matrix (Fin d) (Fin d) ℂ :=
        fun y => if y = x then -((lam : ℂ) • Q) else 0
      have hZ_mem : (Z : V → Fin d → Fin d → ℂ) ∈ S := by
        refine ⟨0, fun y => if y = x then (lam : ℂ) • Q else 0,
          Matrix.PosSemidef.zero, by simp [le_of_lt ht_pos],
          fun y => by
            by_cases hy : y = x
            · simp only [hy, ↓reduceIte]; exact posSemidef_smul_real hQ_pos (le_of_lt hlam_pos)
            · simp only [hy, ↓reduceIte]; exact Matrix.PosSemidef.zero,
          fun y => by funext i j; simp only [Z]; by_cases hy : y = x <;> simp [hy]⟩
      have hZ_herm : ∀ y, (Z y).IsHermitian := fun y => by
        simp only [Z]; by_cases hy : y = x
        · simp only [hy, ↓reduceIte]
          exact ((posSemidef_smul_real hQ_pos (le_of_lt hlam_pos)).isHermitian).neg
        · simp only [hy, ↓reduceIte]; exact Matrix.isHermitian_zero
      have hlt := hSu Z hZ_mem
      rw [hf_herm Z hZ_herm] at hlt
      have hsum : ∑ y : V, (Y y * Z y).trace.re = -lam * val := by
        rw [Finset.sum_eq_single x]
        · simp only [Z, ↓reduceIte, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg,
            Matrix.trace_smul, smul_eq_mul, htr_Q, Complex.neg_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, val]
          ring
        · intro y _ hy; simp [Z, hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hlt
      have hcalc : -lam * val = u + 1 := by
        simp only [lam]
        have hne : val ≠ 0 := ne_of_lt hneg
        field_simp [hne]
      linarith
    have him_0 : (star v ⬝ᵥ (Y x).mulVec v).im = 0 := by
      have hstar : star (star v ⬝ᵥ (Y x).mulVec v) = star v ⬝ᵥ (Y x).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hYji : star (Y x j i) = Y x i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hY_herm x).eq i) j
        rw [hYji]; ring
      have h := congrArg Complex.im hstar
      simp at h; linarith
    rw [Complex.le_def]
    exact ⟨hre_nn, him_0.symm⟩
  -- Step 3: `∑_x Y_x ⪯ (u / t) I_d`
  have hYsum_le : (((u / t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ x : V, Y x).PosSemidef := by
    have hHerm : (((u / t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ x : V, Y x).IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ (isHermitian_sum Finset.univ Y (fun x _ => hY_herm x))
      change (((u / t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    have hval_re : (star v ⬝ᵥ ((((u / t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ x : V, Y x).mulVec v)).re =
        (u / t) * (∑ i : Fin d, ‖v i‖ ^ 2) - ∑ x : V, (star v ⬝ᵥ (Y x).mulVec v).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hv2 : (star v ⬝ᵥ v).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        congr 1; funext i
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hsumY : (star v ⬝ᵥ (∑ x : V, Y x).mulVec v).re =
          ∑ x : V, (star v ⬝ᵥ (Y x).mulVec v).re := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      rw [hv2, hsumY]
    have him_0 : (star v ⬝ᵥ ((((u / t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ x : V, Y x).mulVec v)).im = 0 := by
      set Mh := ((u / t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ x : V, Y x
      have hstar : star (star v ⬝ᵥ Mh.mulVec v) = star v ⬝ᵥ Mh.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hMji : star (Mh j i) = Mh i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq i) j
        rw [hMji]; ring
      have h := congrArg Complex.im hstar; simp at h; linarith
    rw [Complex.le_def]
    refine ⟨?_, him_0.symm⟩
    rw [hval_re]
    by_cases hv0 : ∑ i : Fin d, ‖v i‖ ^ 2 = 0
    · have hv_zero : v = 0 := by
        ext i
        have hi : ‖v i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hv0 i (Finset.mem_univ i)
        simpa using hi
      simp [hv_zero]
    · have hv_pos : 0 < ∑ i : Fin d, ‖v i‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hv0)
      let c_scale : ℝ := t / (∑ i : Fin d, ‖v i‖ ^ 2)
      let H0 : Matrix (Fin d) (Fin d) ℂ :=
        ((c_scale : ℂ)) • Matrix.of (fun i j => v i * star (v j))
      have hH0_pos : H0.PosSemidef := by
        have hQ_pos : (Matrix.of (fun i j => v i * star (v j))).PosSemidef := by
          let colv : Matrix (Fin d) (Fin 1) ℂ := Matrix.of fun i _ => v i
          have heq : Matrix.of (fun i j => v i * star (v j)) = colv * colvᴴ := by
            ext i j; simp [colv, Matrix.mul_apply]
          rw [heq]; exact Matrix.posSemidef_self_mul_conjTranspose colv
        exact posSemidef_smul_real hQ_pos (div_nonneg (le_of_lt ht_pos) (le_of_lt hv_pos))
      have hH0_tr : H0.trace.re = t := by
        have htr_sm : H0.trace = (c_scale : ℂ) * (Matrix.of (fun i j => v i * star (v j))).trace := by
          simp only [H0, Matrix.trace_smul, smul_eq_mul]
        rw [htr_sm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
        have h1 : ∑ i : Fin d, (v i * star (v i)).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
          congr 1; funext i
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [h1]
        exact div_mul_cancel₀ t (ne_of_gt hv_pos)
      have hmem : (fun _ : V => (H0 : Fin d → Fin d → ℂ)) ∈ S :=
        ⟨H0, fun _ => 0, hH0_pos, le_of_eq hH0_tr, fun _ => Matrix.PosSemidef.zero,
         fun _ => by funext i j; simp⟩
      have hlt := hSu (fun _ => H0) hmem
      rw [hf_herm (fun _ => H0) (fun _ => hH0_pos.isHermitian)] at hlt
      have hsum : ∑ x : V, (Y x * H0).trace.re =
          c_scale * ∑ x : V, (star v ⬝ᵥ (Y x).mulVec v).re := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        have htr : (Y x * H0).trace = (c_scale : ℂ) * (star v ⬝ᵥ (Y x).mulVec v) := by
          simp only [H0, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          congr 1
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
            dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
        rw [htr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsum] at hlt
      have hlt' : ∑ x : V, (star v ⬝ᵥ (Y x).mulVec v).re < (u / t) * (∑ i : Fin d, ‖v i‖ ^ 2) := by
        have hcs_pos : 0 < c_scale := div_pos ht_pos hv_pos
        have h1 : (u / t) * (∑ i : Fin d, ‖v i‖ ^ 2) = u / c_scale := by
          simp only [c_scale]; field_simp [ne_of_gt ht_pos, ne_of_gt hv_pos]
        rw [h1, lt_div_iff₀' hcs_pos]
        exact hlt
      simp only [Complex.zero_re]
      linarith
  -- Step 4: Rescale `Ytilde_x := (t / u) Y_x` and add slack to `x0` to form a valid POVM
  obtain ⟨x0⟩ := ‹Nonempty V›
  let slack : Matrix (Fin d) (Fin d) ℂ :=
    1 - (((t / u : ℝ) : ℂ) • ∑ x : V, Y x)
  have hslack_pos : slack.PosSemidef := by
    have heq : slack = (((t / u : ℝ) : ℂ) •
        ((((u / t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - ∑ x : V, Y x)) := by
      simp only [slack, smul_sub, smul_smul]
      have h1 : ((t / u : ℝ) : ℂ) * ((u / t : ℝ) : ℂ) = 1 := by
        norm_cast; field_simp [ne_of_gt ht_pos, ne_of_gt hu_pos]
      rw [h1, one_smul]
    rw [heq]
    exact posSemidef_smul_real hYsum_le (div_nonneg (le_of_lt ht_pos) (le_of_lt hu_pos))
  let Ytilde : V → Matrix (Fin d) (Fin d) ℂ :=
    fun x => (((t / u : ℝ) : ℂ) • Y x) + (if x = x0 then slack else 0)
  have hYtilde_povm : IsPOVM V Ytilde := by
    refine ⟨fun x => ?_, ?_⟩
    · apply Matrix.PosSemidef.add (posSemidef_smul_real (hY_pos x) (div_nonneg (le_of_lt ht_pos) (le_of_lt hu_pos)))
      split_ifs; exact hslack_pos; exact Matrix.PosSemidef.zero
    · simp only [Ytilde, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, slack]
      abel
  have hval_gt : t < ∑ x : V, (Ytilde x * E.M x).trace.re := by
    have h1 : ∑ x : V, (Ytilde x * E.M x).trace.re =
        (t / u) * ∑ x : V, (Y x * E.M x).trace.re + (slack * E.M x0).trace.re := by
      simp only [Ytilde, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      · rw [Finset.sum_eq_single x0]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have h2 : u < ∑ x : V, (Y x * E.M x).trace.re := by
      rw [← hf_herm E.M (fun x => (E.pos x).isHermitian)]
      exact hfu
    have h3 : 0 ≤ (slack * E.M x0).trace.re := trace_mul_re_nonneg_of_posSemidef hslack_pos (E.pos x0)
    have h4 : t < (t / u) * ∑ x : V, (Y x * E.M x).trace.re := by
      have := mul_lt_mul_of_pos_left h2 (div_pos ht_pos hu_pos)
      rwa [div_mul_cancel₀ t (ne_of_gt hu_pos)] at this
    linarith
  have hle_opt : ∑ x : V, (Ytilde x * E.M x).trace.re ≤ optDiscrimProb E :=
    le_csSup (optDiscrimProb_bddAbove E) ⟨Ytilde, hYtilde_povm, rfl⟩
  linarith

/-- Proposition 1(b): `\beta_*(G)^{-1} = \inf P_{\mathrm{succ}}^{\mathrm{opt}}({M_x})`
    over all finite-dimensional `G`-orthogonal quantum ensembles. -/
theorem prop_hierarchy_b {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (betaStar G)⁻¹ =
      sInf { p : ℝ | ∃ (d : ℕ) (E : GOrthogonalEnsemble G d), p = optDiscrimProb E } := by
  classical
  have hbeta_ge_one : 1 ≤ betaStar G := by
    have h1 : (1 : ℝ) ≤ (alphaQ G : ℝ) := by exact_mod_cast one_le_alphaQ G
    exact h1.trans ((alphaQ_le_alphaP G).trans (alphaP_le_betaStar G))
  have hbeta_pos : 0 < betaStar G := lt_of_lt_of_le zero_lt_one hbeta_ge_one
  have hne_ens : { p : ℝ | ∃ (d : ℕ) (E : GOrthogonalEnsemble G d), p = optDiscrimProb E }.Nonempty := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    let E0 : GOrthogonalEnsemble G 1 :=
      { hd := Nat.one_pos
        M := fun x => if x = v0 then 1 else 0
        pos := fun x => by split_ifs; exact Matrix.PosSemidef.one; exact Matrix.PosSemidef.zero
        sum_trace_one := by
          rw [Finset.sum_eq_single v0]
          · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        ortho := fun x y hxy => by
          by_cases hx : x = v0
          · subst hx; simp [G.ne_of_adj hxy |>.symm]
          · simp [hx] }
    exact ⟨optDiscrimProb E0, 1, E0, rfl⟩
  have hbdd_ens : BddBelow { p : ℝ | ∃ (d : ℕ) (E : GOrthogonalEnsemble G d), p = optDiscrimProb E } :=
    ⟨0, by rintro p ⟨d, E, rfl⟩; exact le_of_lt (optDiscrimProb_pos E)⟩
  apply le_antisymm
  · -- `(betaStar G)⁻¹ ≤ sInf ...`: for every `E`, `(betaStar G)⁻¹ ≤ optDiscrimProb E`
    apply le_csInf hne_ens
    rintro p ⟨d, E, rfl⟩
    by_contra hlt
    push_neg at hlt
    -- Pick `t` with `optDiscrimProb E < t < (betaStar G)⁻¹`
    have ht1 : optDiscrimProb E < (optDiscrimProb E + (betaStar G)⁻¹) / 2 := by linarith
    have ht2 : (optDiscrimProb E + (betaStar G)⁻¹) / 2 < (betaStar G)⁻¹ := by linarith
    obtain ⟨H, hH_pos, hH_ge, hH_tr⟩ := discrim_strong_duality E ht1
    have hH_tr_pos : 0 < H.trace.re := by
      have h1 : optDiscrimProb E ≤ H.trace.re := by
        apply csSup_le (optDiscrimProb_nonempty E)
        rintro r ⟨Y, hY, rfl⟩
        exact discrim_weak_duality hY hH_ge
      linarith [optDiscrimProb_pos E]
    let swp : StateWeightedPacking G d :=
      { hd := E.hd, M := E.M, H := H, pos := E.pos, le_H := hH_ge,
        trace_H_pos := hH_tr_pos, ortho := E.ortho }
    have hle : (1 : ℝ) / H.trace.re ≤ betaStar G := by
      have h := le_csSup (betaStar_bddAbove G) ⟨d, swp, rfl⟩
      change (∑ x : V, (E.M x).trace.re) / H.trace.re ≤ betaStar G at h
      rwa [E.sum_trace_one] at h
    have hinv : (betaStar G)⁻¹ ≤ H.trace.re := by
      rw [inv_le_comm₀ hbeta_pos hH_tr_pos]
      simpa [one_div] using hle
    linarith
  · -- `sInf ... ≤ (betaStar G)⁻¹`: for every `StateWeightedPacking`, `sInf ... ≤ Tr(H) / ∑ Tr(M_x)`
    set infP := sInf { p : ℝ | ∃ (d : ℕ) (E : GOrthogonalEnsemble G d), p = optDiscrimProb E }
    have hinf_nn : 0 ≤ infP := le_csInf hne_ens (by rintro p ⟨d, E, rfl⟩; exact le_of_lt (optDiscrimProb_pos E))
    have hle_inv : infP * betaStar G ≤ 1 := by
      by_cases hinf0 : infP = 0
      · simp [hinf0]
      · have hinf_pos : 0 < infP := lt_of_le_of_ne hinf_nn (Ne.symm hinf0)
        rw [← le_div_iff₀' hinf_pos]
        have hne_swp : { r : ℝ | ∃ (d : ℕ) (C : StateWeightedPacking G d),
            r = (∑ x : V, (C.M x).trace.re) / C.H.trace.re }.Nonempty := by
          let C0 : StateWeightedPacking G 1 :=
            { hd := Nat.one_pos, M := fun _ => 0, H := 1,
              pos := fun _ => Matrix.PosSemidef.zero,
              le_H := fun _ => by simp [Matrix.PosSemidef.one],
              trace_H_pos := by simp, ortho := fun _ _ _ => by simp }
          exact ⟨_, 1, C0, rfl⟩
        apply csSup_le hne_swp
        rintro r ⟨d, C, rfl⟩
        set s := ∑ x : V, (C.M x).trace.re
        have hs_nn : 0 ≤ s := Finset.sum_nonneg fun x _ => trace_re_nonneg_of_posSemidef (C.pos x)
        by_cases hs0 : s = 0
        · rw [hs0, zero_div]; positivity
        · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
          let E : GOrthogonalEnsemble G d :=
            { hd := C.hd
              M := fun x => ((s⁻¹ : ℝ) : ℂ) • C.M x
              pos := fun x => posSemidef_smul_real (C.pos x) (inv_nonneg.mpr (le_of_lt hs_pos))
              sum_trace_one := by
                have h1 : ∀ x : V, (((s⁻¹ : ℝ) : ℂ) • C.M x).trace.re = s⁻¹ * (C.M x).trace.re := by
                  intro x
                  simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero]
                simp_rw [h1, ← Finset.mul_sum]
                exact inv_mul_cancel₀ (ne_of_gt hs_pos)
              ortho := fun x y hxy => by
                rw [Matrix.smul_mul, Matrix.mul_smul, C.ortho x y hxy, smul_zero, smul_zero] }
          have hopt_le : optDiscrimProb E ≤ C.H.trace.re / s := by
            apply csSup_le (optDiscrimProb_nonempty E)
            rintro q ⟨Y, hY, rfl⟩
            have hH' : ∀ x : V, (((s⁻¹ : ℝ) : ℂ) • C.H - E.M x).PosSemidef := by
              intro x
              simp only [E, ← smul_sub]
              exact posSemidef_smul_real (C.le_H x) (inv_nonneg.mpr (le_of_lt hs_pos))
            have hw := discrim_weak_duality hY hH'
            have htr : (((s⁻¹ : ℝ) : ℂ) • C.H).trace.re = C.H.trace.re / s := by
              simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
            rwa [htr] at hw
          have hinf_le : infP ≤ C.H.trace.re / s :=
            (csInf_le hbdd_ens ⟨d, E, rfl⟩).trans hopt_le
          rw [le_div_iff₀' hinf_pos, mul_div_assoc', div_le_iff₀ C.trace_H_pos]
          rw [le_div_iff₀ hs_pos] at hinf_le
          linarith
    exact ((le_div_iff₀ hbeta_pos).mpr hle_inv).trans (by rw [one_div])

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
