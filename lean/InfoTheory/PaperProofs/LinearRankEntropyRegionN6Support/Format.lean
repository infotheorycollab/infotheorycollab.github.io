import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Tools

/-!
# The ten-subspace format: arrangements, functionals, and the face

Labels: `0,1,2,3` are the axes `E₀,…,E₃`, `4,…,8` are the graphs `G,A,B,C,F`, and `9` is `Z`.
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

/-! ### Arrangements -/

section Arr

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- Four coordinate axes, five full graphs and one more subspace of `W⁴`. -/
def arr (f : Fin 5 → Fin 4 → (W ≃ₗ[K] W)) (Z : Submodule K (Fin 4 → W)) :
    Fin 10 → Submodule K (Fin 4 → W) :=
  ![axis 0, axis 1, axis 2, axis 3, graphOf (f 0), graphOf (f 1), graphOf (f 2), graphOf (f 3),
    graphOf (f 4), Z]

/-- Table II: the operator array, one row of this matrix per graph `G, A, B, C, F`. -/
def opTable (T U M X Y : W ≃ₗ[K] W) : Fin 5 → Fin 4 → (W ≃ₗ[K] W) :=
  ![![.refl K W, .refl K W, .refl K W, .refl K W],
    ![.refl K W, T, X, X],
    ![.refl K W, U, M, .refl K W],
    ![.refl K W, M, M, X],
    ![.refl K W, .refl K W, X, Y]]

/-- The exact-format packed arrangement (Definition 1) in `W⁴`. -/
def packed (T U M X Y : W ≃ₗ[K] W) (P S : Submodule K W) : Fin 10 → Submodule K (Fin 4 → W) :=
  arr (opTable T U M X Y) (box ![P, P, S, S])

end Arr

/-- `V` is an exact-format packed arrangement: up to an injective linear map into the ambient
space, it is the arrangement of Definition 1. -/
def ExactFormat {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (V : Fin 10 → Submodule K W) : Prop :=
  ∃ (W' : Type v) (_ : AddCommGroup W') (_ : Module K W') (_ : FiniteDimensional K W')
    (T U M X Y : W' ≃ₗ[K] W') (P S : Submodule K W') (ψ : (Fin 4 → W') →ₗ[K] W),
    Function.Injective ψ ∧ ∀ i, V i = (packed T U M X Y P S i).map ψ

/-! ### Functionals -/

/-- The label of the `i`-th axis. -/
def ax (i : Fin 4) : Fin 10 := Fin.castLE (by norm_num) i
/-- The label of the `g`-th graph (`G, A, B, C, F`). -/
def gr (g : Fin 5) : Fin 10 := ![4, 5, 6, 7, 8] g

/-- The set of all axis labels. -/
def Eall : Finset (Fin 10) := Finset.univ.image ax
/-- The axis labels other than `i`. -/
def Eoff (i : Fin 4) : Finset (Fin 10) := (Finset.univ.filter (· ≠ i)).image ax
/-- The axis labels other than `i` and `j`. -/
def Npair (i j : Fin 4) : Finset (Fin 10) := (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j).image ax

/-- The coordinate functional `h ↦ h(S)`. -/
def ev (S : Finset (Fin 10)) : RankSpace 10 →ₗ[ℝ] ℝ := LinearMap.proj S

@[simp] theorem ev_apply (S : Finset (Fin 10)) (h : RankSpace 10) : ev S h = h S := rfl

/-- `q_{ij}(H, K) = h(H, K, N_{ij}) - 3 h(E₀)`. -/
def qF (i j : Fin 4) (a b : Fin 5) : RankSpace 10 →ₗ[ℝ] ℝ :=
  ev ({gr a, gr b} ∪ Npair i j) - (3 : ℝ) • ev {0}

/-- `p_m = I_h(Z; E_m)`. -/
def pF (m : Fin 4) : RankSpace 10 →ₗ[ℝ] ℝ := ev {9} + ev {ax m} - ev {9, ax m}

/-- `w_{ij}(H) = h(Z) + h(H, N_{ij}) - h(Z, H, N_{ij}) - ∑_{ℓ ∉ {i,j}} p_ℓ`. -/
def wF (i j : Fin 4) (a : Fin 5) : RankSpace 10 →ₗ[ℝ] ℝ :=
  ev {9} + ev ({gr a} ∪ Npair i j) - ev ({9, gr a} ∪ Npair i j)
    - ∑ l ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), pF l

/-- `r₁ = q₁₂(A, B)`. -/
def r1 : RankSpace 10 →ₗ[ℝ] ℝ := qF 1 2 1 2
/-- `r₂ = q₁₃(A, F)`. -/
def r2 : RankSpace 10 →ₗ[ℝ] ℝ := qF 1 3 1 4
/-- `r₃ = q₁₃(B, C)`. -/
def r3 : RankSpace 10 →ₗ[ℝ] ℝ := qF 1 3 2 3
/-- `r₄ = q₂₃(C, F)`. -/
def r4 : RankSpace 10 →ₗ[ℝ] ℝ := qF 2 3 3 4

/-- `D = h(E₀)`. -/
def fD : RankSpace 10 →ₗ[ℝ] ℝ := ev {0}
/-- `P = p₀`. -/
def fP : RankSpace 10 →ₗ[ℝ] ℝ := pF 0
/-- `S = p₂`. -/
def fS : RankSpace 10 →ₗ[ℝ] ℝ := pF 2
/-- `a = p₂ - w₂₃(B)`. -/
def fa : RankSpace 10 →ₗ[ℝ] ℝ := pF 2 - wF 2 3 2
/-- `c = p₂ - w₀₂(G)`. -/
def fc : RankSpace 10 →ₗ[ℝ] ℝ := pF 2 - wF 0 2 0
/-- `v = p₀ - w₀₁(B)`. -/
def fv : RankSpace 10 →ₗ[ℝ] ℝ := pF 0 - wF 0 1 2
/-- `e = w₀₁(A)`. -/
def fe : RankSpace 10 →ₗ[ℝ] ℝ := wF 0 1 1

/-- The Stage 1 format functional `δ`, a sum of Shannon-type terms. -/
def deltaF : RankSpace 10 →ₗ[ℝ] ℝ :=
  (∑ i, ev {ax i} - ev Eall)
    + (∑ g, (ev ({gr g} ∪ Eall) - ev Eall) + (ev ({9} ∪ Eall) - ev Eall))
    + ∑ g, ∑ i, ((ev {gr g} + ev (Eoff i) - ev ({gr g} ∪ Eoff i))
        + (ev ({gr g} ∪ Eall) - ev ({gr g} ∪ Eoff i)))

/-- The Stage 2 format functional `η`. -/
def etaF : RankSpace 10 →ₗ[ℝ] ℝ :=
  qF 0 1 0 4 + qF 0 2 1 4 + qF 0 2 2 3 + qF 0 3 0 2 + qF 0 3 1 3 + qF 2 3 1 0 + qF 1 2 3 0
    + (ev {9} - ∑ i, pF i)

/-- The Stage 3 format functional `θ`. -/
def thetaF : RankSpace 10 →ₗ[ℝ] ℝ :=
  (pF 0 + pF 1 - (2 : ℝ) • wF 0 1 0) + (pF 2 + pF 3 - (2 : ℝ) • wF 2 3 0)

/-- The repair bound `B₃ = θ + 164 η + 225295 δ`. -/
def B3 : RankSpace 10 →ₗ[ℝ] ℝ := thetaF + (164 : ℝ) • etaF + (225295 : ℝ) • deltaF

/-- The format face `𝓕_fmt(Φ)`. -/
def faceFmt (Φ : FieldClass.{u}) : Set (RankSpace 10) :=
  {h | h ∈ closedRankCone Φ 10 ∧ deltaF h = 0 ∧ etaF h = 0 ∧ thetaF h = 0}

/-- The face `𝓕₁₀(Φ)`. -/
def face10 (Φ : FieldClass.{u}) : Set (RankSpace 10) :=
  {h | h ∈ faceFmt Φ ∧ r1 h = 0 ∧ r2 h = 0 ∧ r3 h = 0 ∧ r4 h = 0 ∧ fc h = 0 ∧ fe h = 0}

/-! ### Evaluation of the functionals on arbitrary arrangements -/

section Eval

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

theorem rankVec_union {n : ℕ} (V : Fin n → Submodule K W) (S S' : Finset (Fin n)) :
    rankVec V (S ∪ S') = rdim (S.sup V ⊔ S'.sup V) := by
  rw [rankVec_apply, Finset.sup_union]

@[simp] theorem rankVec_singleton {n : ℕ} (V : Fin n → Submodule K W) (i : Fin n) :
    rankVec V {i} = rdim (V i) := by rw [rankVec_apply, Finset.sup_singleton]

@[simp] theorem rankVec_pair {n : ℕ} (V : Fin n → Submodule K W) (i j : Fin n) :
    rankVec V {i, j} = rdim (V i ⊔ V j) := by
  rw [rankVec_apply, Finset.sup_insert, Finset.sup_singleton]

/-- The sum of all axes. -/
def supE (V : Fin 10 → Submodule K W) : Submodule K W := Eall.sup V
/-- The sum of the axes other than `i`. -/
def supOff (V : Fin 10 → Submodule K W) (i : Fin 4) : Submodule K W := (Eoff i).sup V
/-- The sum of the axes other than `i, j`. -/
def supN (V : Fin 10 → Submodule K W) (i j : Fin 4) : Submodule K W := (Npair i j).sup V

theorem supE_eq (V : Fin 10 → Submodule K W) : supE V = Finset.univ.sup fun i => V (ax i) := by
  rw [supE, Eall, Finset.sup_image]; rfl
theorem supOff_eq (V : Fin 10 → Submodule K W) (i : Fin 4) :
    supOff V i = (Finset.univ.filter (· ≠ i)).sup fun i => V (ax i) := by
  rw [supOff, Eoff, Finset.sup_image]; rfl
theorem supN_eq (V : Fin 10 → Submodule K W) (i j : Fin 4) :
    supN V i j = (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j).sup fun i => V (ax i) := by
  rw [supN, Npair, Finset.sup_image]; rfl

theorem qF_rankVec (V : Fin 10 → Submodule K W) (i j : Fin 4) (a b : Fin 5) :
    qF i j a b (rankVec V) = rdim ((V (gr a) ⊔ V (gr b)) ⊔ supN V i j) - 3 * rdim (V 0) := by
  simp only [qF, LinearMap.sub_apply, LinearMap.smul_apply, ev_apply, smul_eq_mul,
    rankVec_union, rankVec_singleton, Finset.sup_insert, Finset.sup_singleton, supN]

theorem pF_rankVec [FiniteDimensional K W] (V : Fin 10 → Submodule K W) (m : Fin 4) :
    pF m (rankVec V) = rdim (V 9 ⊓ V (ax m)) := by
  simp only [pF, LinearMap.sub_apply, LinearMap.add_apply, ev_apply, rankVec_pair,
    rankVec_singleton]
  linarith [rdim_sup_add_inf (V 9) (V (ax m))]

theorem wF_rankVec [FiniteDimensional K W] (V : Fin 10 → Submodule K W) (i j : Fin 4) (a : Fin 5) :
    wF i j a (rankVec V) = rdim (V 9 ⊓ (V (gr a) ⊔ supN V i j))
      - ∑ l ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), rdim (V 9 ⊓ V (ax l)) := by
  simp only [wF, LinearMap.sub_apply, LinearMap.add_apply, ev_apply, LinearMap.sum_apply,
    pF_rankVec, rankVec_union, rankVec_singleton, Finset.sup_insert, Finset.sup_singleton]
  have := rdim_sup_add_inf (V 9) (V (gr a) ⊔ supN V i j)
  rw [← sup_assoc] at this
  unfold supN at *
  linarith

theorem deltaF_rankVec (V : Fin 10 → Submodule K W) :
    deltaF (rankVec V) = (∑ i, rdim (V (ax i)) - rdim (supE V))
      + (∑ g, (rdim (V (gr g) ⊔ supE V) - rdim (supE V)) + (rdim (V 9 ⊔ supE V) - rdim (supE V)))
      + ∑ g, ∑ i, ((rdim (V (gr g)) + rdim (supOff V i) - rdim (V (gr g) ⊔ supOff V i))
        + (rdim (V (gr g) ⊔ supE V) - rdim (V (gr g) ⊔ supOff V i))) := by
  simp only [deltaF, LinearMap.sub_apply, LinearMap.add_apply, ev_apply, LinearMap.sum_apply,
    rankVec_union, rankVec_singleton, Finset.sup_singleton, supE, supOff]
  rfl

end Eval

/-! ### Lipschitz constants -/

/-- `f` changes by at most `k · d` when every coordinate changes by at most `d`. -/
def Lip (f : RankSpace 10 →ₗ[ℝ] ℝ) (k : ℝ) : Prop :=
  ∀ (h h' : RankSpace 10) (d : ℝ), (∀ S, |h S - h' S| ≤ d) → |f h - f h'| ≤ k * d

theorem Lip.ev (S : Finset (Fin 10)) : Lip (ev S) 1 := fun h h' d hd => by simpa using hd S

theorem Lip.add {f g : RankSpace 10 →ₗ[ℝ] ℝ} {k l : ℝ} (hf : Lip f k) (hg : Lip g l) :
    Lip (f + g) (k + l) := fun h h' d hd => by
  have h1 := abs_le.1 (hf h h' d hd); have h2 := abs_le.1 (hg h h' d hd)
  simp only [LinearMap.add_apply]; rw [abs_le]; constructor <;> linarith

theorem Lip.sub {f g : RankSpace 10 →ₗ[ℝ] ℝ} {k l : ℝ} (hf : Lip f k) (hg : Lip g l) :
    Lip (f - g) (k + l) := fun h h' d hd => by
  have h1 := abs_le.1 (hf h h' d hd); have h2 := abs_le.1 (hg h h' d hd)
  simp only [LinearMap.sub_apply]; rw [abs_le]; constructor <;> linarith

theorem Lip.smul {f : RankSpace 10 →ₗ[ℝ] ℝ} {k : ℝ} (c : ℝ) (hf : Lip f k) :
    Lip (c • f) (|c| * k) := fun h h' d hd => by
  have h1 := hf h h' d hd
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

/-- The `ℓ₁` norm of a linear functional in the coordinate basis. -/
noncomputable def l1norm (f : RankSpace 10 →ₗ[ℝ] ℝ) : ℝ := ∑ S, |f (Pi.single S 1)|

theorem lip_l1norm (f : RankSpace 10 →ₗ[ℝ] ℝ) : Lip f (l1norm f) := fun h h' d hd => by
  have h1 (x : RankSpace 10) : f x = ∑ S, x S * f (Pi.single S 1) := by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [smul_eq_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 2
    funext T
    by_cases hT : S = T
    · subst hT; simp
    · rw [Pi.single_eq_of_ne (Ne.symm hT)]; simp [hT]
  rw [← map_sub, h1, l1norm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hd S) (abs_nonneg _)

theorem l1norm_nonneg (f : RankSpace 10 →ₗ[ℝ] ℝ) : 0 ≤ l1norm f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem etaF_eq : etaF = ((ev ({gr 0, gr 4} ∪ Npair 0 1) + ev ({gr 1, gr 4} ∪ Npair 0 2)
    + ev ({gr 2, gr 3} ∪ Npair 0 2) + ev ({gr 0, gr 2} ∪ Npair 0 3) + ev ({gr 1, gr 3} ∪ Npair 0 3)
    + ev ({gr 1, gr 0} ∪ Npair 2 3) + ev ({gr 3, gr 0} ∪ Npair 1 2))
    + (ev {9, ax 0} + ev {9, ax 1} + ev {9, ax 2} + ev {9, ax 3}))
    - ((22 : ℝ) • ev {0} + (3 : ℝ) • ev {9} + (ev {ax 1} + ev {ax 2} + ev {ax 3})) := by
  have h0 : (ax 0 : Fin 10) = 0 := rfl
  simp only [etaF, qF, pF, Fin.sum_univ_four, h0]
  module

theorem lip_etaF : Lip etaF 39 := by
  rw [etaF_eq]
  have e := Lip.ev
  have := ((((((((e ({gr 0, gr 4} ∪ Npair 0 1)).add (e ({gr 1, gr 4} ∪ Npair 0 2))).add
    (e ({gr 2, gr 3} ∪ Npair 0 2))).add (e ({gr 0, gr 2} ∪ Npair 0 3))).add
    (e ({gr 1, gr 3} ∪ Npair 0 3))).add (e ({gr 1, gr 0} ∪ Npair 2 3))).add
    (e ({gr 3, gr 0} ∪ Npair 1 2))).add
    ((((e {9, ax 0}).add (e {9, ax 1})).add (e {9, ax 2})).add (e {9, ax 3}))).sub
    ((((e {0}).smul 22).add ((e {9}).smul 3)).add
      (((e {ax 1}).add (e {ax 2})).add (e {ax 3})))
  norm_num at this ⊢
  exact this

theorem thetaF_eq : thetaF = ((3 : ℝ) • (ev {ax 0} + ev {ax 1} + ev {ax 2} + ev {ax 3})
    + (8 : ℝ) • ev {9}
    + (2 : ℝ) • (ev ({9, gr 0} ∪ Npair 0 1) + ev ({9, gr 0} ∪ Npair 2 3)))
    - ((3 : ℝ) • (ev {9, ax 0} + ev {9, ax 1} + ev {9, ax 2} + ev {9, ax 3})
      + (2 : ℝ) • (ev ({gr 0} ∪ Npair 0 1) + ev ({gr 0} ∪ Npair 2 3))) := by
  have h1 : (Finset.univ.filter fun k : Fin 4 => k ≠ 0 ∧ k ≠ 1) = {2, 3} := by decide
  have h2 : (Finset.univ.filter fun k : Fin 4 => k ≠ 2 ∧ k ≠ 3) = {0, 1} := by decide
  simp only [thetaF, wF, pF, h1, h2, Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide),
    Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]
  module

theorem lip_thetaF : Lip thetaF 40 := by
  rw [thetaF_eq]
  have e := Lip.ev
  have := ((((((e {ax 0}).add (e {ax 1})).add (e {ax 2})).add (e {ax 3})).smul 3).add
    ((e {9}).smul 8) |>.add (((e ({9, gr 0} ∪ Npair 0 1)).add
      (e ({9, gr 0} ∪ Npair 2 3))).smul 2)).sub
    ((((((e {9, ax 0}).add (e {9, ax 1})).add (e {9, ax 2})).add (e {9, ax 3})).smul 3).add
      (((e ({gr 0} ∪ Npair 0 1)).add (e ({gr 0} ∪ Npair 2 3))).smul 2))
  norm_num at this ⊢
  exact this

theorem single_inj {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] (i : Fin 4) :
    Function.Injective (LinearMap.single K (fun _ : Fin 4 => W) i) :=
  fun a b h => by simpa using congrFun h i

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
