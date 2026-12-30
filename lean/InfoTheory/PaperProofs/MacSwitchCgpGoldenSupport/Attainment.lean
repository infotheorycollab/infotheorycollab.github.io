import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.CgpReduction

/-!
# Attainment Computations and Exact Sum-Rate Theorems

Verifies all four constraints (2)–(5) of Definition 1 at:
1. The golden CGP scheme (`goldenCgpLaw`), attaining `(½ log₂ φ, ½ log₂ φ) ∈ R_CGP`.
2. The 2/3 IGP scheme (`twoThirdsIgpLaw`), attaining `(½ log₂(3/2), ½ log₂(3/2)) ∈ R_IGP`.

Combines these with the upper bounds in `CgpReduction` to conclude the exact sum-rate
evaluations:
- `cgp_sum_rate_eq`: `R_CGP^sum = log₂ φ`
- `igp_sum_rate_eq`: `R_IGP^sum = log₂(3/2)`
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MacSwitchCgpGolden

/-! ### Helper: transferring `CgpLaw` along equivalences of auxiliary alphabets -/

private lemma probDist_map_equiv_pmf {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (e : α ≃ β) (b : β) :
    (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ hne
    have : e a ≠ b := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma condMutualInfo_map_equiv {A B C A' B' C' : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [Fintype C']
    (P : ProbDist (A × B × C)) (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') :
    condMutualInfo (P.map fun ⟨a, b, c⟩ => (eA a, eB b, eC c)) = condMutualInfo P := by
  unfold condMutualInfo
  simp only [probDist_map_comp, Function.comp_def]
  have h1 : (P.map fun t => (eA t.1, eC t.2.2)) =
      (P.map fun t => (t.1, t.2.2)).map (Equiv.prodCongr eA eC) := by
    rw [probDist_map_comp]; congr 1
  have h2 : (P.map fun t => (eB t.2.1, eC t.2.2)) =
      (P.map fun t => (t.2.1, t.2.2)).map (Equiv.prodCongr eB eC) := by
    rw [probDist_map_comp]; congr 1
  have h3 : (P.map fun ⟨a, b, c⟩ => (eA a, eB b, eC c)) =
      P.map (Equiv.prodCongr eA (Equiv.prodCongr eB eC)) := by
    congr 1
  have h4 : (P.map fun t => eC t.2.2) = (P.map fun t => t.2.2).map eC := by
    rw [probDist_map_comp]; congr 1
  rw [h1, h2, h3, h4, shannonEntropy_map_equiv, shannonEntropy_map_equiv,
    shannonEntropy_map_equiv, shannonEntropy_map_equiv]

private lemma mutualInfo_map_equiv {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (P : ProbDist (A × B)) (eA : A ≃ A') (eB : B ≃ B') :
    mutualInfo (P.map fun ⟨a, b⟩ => (eA a, eB b)) = mutualInfo P := by
  unfold mutualInfo
  rw [probDist_fst_eq_map, probDist_snd_eq_map, probDist_fst_eq_map, probDist_snd_eq_map,
    probDist_map_comp, probDist_map_comp]
  simp only [Function.comp_def]
  have h1 : (P.map fun t => eA t.1) = (P.map Prod.fst).map eA := by
    rw [probDist_map_comp]; congr 1
  have h2 : (P.map fun t => eB t.2) = (P.map Prod.snd).map eB := by
    rw [probDist_map_comp]; congr 1
  have h3 : (P.map fun ⟨a, b⟩ => (eA a, eB b)) = P.map (Equiv.prodCongr eA eB) := by
    congr 1
  rw [h1, h2, h3, shannonEntropy_map_equiv, shannonEntropy_map_equiv, shannonEntropy_map_equiv]

noncomputable def CgpLaw.relabel {U₀ U₁ U₂ V₀ V₁ V₂ : Type*}
    [Fintype U₀] [Fintype U₁] [Fintype U₂] [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (e0 : U₀ ≃ V₀) (e1 : U₁ ≃ V₁) (e2 : U₂ ≃ V₂)
    (L : CgpLaw U₀ U₁ U₂) : CgpLaw V₀ V₁ V₂ where
  pU0 := fun s => (L.pU0 s).map e0
  pU1X1 := fun v0 s => (L.pU1X1 (e0.symm v0) s).map (Prod.map e1 id)
  pU2X2 := fun v0 s => (L.pU2X2 (e0.symm v0) s).map (Prod.map e2 id)

lemma CgpLaw.relabel_joint {U₀ U₁ U₂ V₀ V₁ V₂ : Type*}
    [Fintype U₀] [Fintype U₁] [Fintype U₂] [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (e0 : U₀ ≃ V₀) (e1 : U₁ ≃ V₁) (e2 : U₂ ≃ V₂) (L : CgpLaw U₀ U₁ U₂) :
    (L.relabel e0 e1 e2).joint =
      L.joint.map (fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2)) := by
  let E : (Bool × U₀ × U₁ × U₂ × Bool × Bool) ≃ (Bool × V₀ × V₁ × V₂ × Bool × Bool) :=
    { toFun := fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2)
      invFun := fun ⟨s, v0, v1, v2, x1, x2⟩ => (s, e0.symm v0, e1.symm v1, e2.symm v2, x1, x2)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _, _, _, _⟩ => by simp }
  apply probDist_ext
  intro ⟨s, v0, v1, v2, x1, x2⟩
  have hE : (L.joint.map (fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
      L.joint.map E := rfl
  rw [hE, probDist_map_equiv_pmf L.joint E]
  simp only [CgpLaw.joint, CgpLaw.relabel, E, Equiv.coe_fn_symm_mk]
  rw [probDist_map_equiv_pmf (L.pU0 s) e0 v0]
  have he1 : (L.pU1X1 (e0.symm v0) s).map (Prod.map e1 id) =
      (L.pU1X1 (e0.symm v0) s).map (Equiv.prodCongr e1 (Equiv.refl Bool)) := rfl
  have he2 : (L.pU2X2 (e0.symm v0) s).map (Prod.map e2 id) =
      (L.pU2X2 (e0.symm v0) s).map (Equiv.prodCongr e2 (Equiv.refl Bool)) := rfl
  rw [he1, he2, probDist_map_equiv_pmf _ (Equiv.prodCongr e1 (Equiv.refl Bool)),
    probDist_map_equiv_pmf _ (Equiv.prodCongr e2 (Equiv.refl Bool))]
  rfl

lemma CgpLaw.relabel_inRegion {U₀ U₁ U₂ V₀ V₁ V₂ : Type*}
    [Fintype U₀] [Fintype U₁] [Fintype U₂] [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (e0 : U₀ ≃ V₀) (e1 : U₁ ≃ V₁) (e2 : U₂ ≃ V₂) (L : CgpLaw U₀ U₁ U₂)
    {R₁ R₂ : ℝ} (h : L.InRegion R₁ R₂) :
    (L.relabel e0 e1 e2).InRegion R₁ R₂ := by
  have hj := L.relabel_joint e0 e1 e2
  have hr1 : (L.relabel e0 e1 e2).r1Bound = L.r1Bound := by
    unfold CgpLaw.r1Bound
    rw [hj, probDist_map_comp, probDist_map_comp]
    have hA : (L.joint.map ((fun ⟨s, v0, v1, v2, x1, x2⟩ => (v1, switchOut s x1 x2, (v0, v2))) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
          (u1, switchOut s x1 x2, (u0, u2))).map fun ⟨a, b, c⟩ =>
            (e1 a, (Equiv.refl Bool) b, (Equiv.prodCongr e0 e2) c) := by
      rw [probDist_map_comp]; congr 1
    have hB : (L.joint.map ((fun ⟨s, v0, v1, v2, _, _⟩ => (v1, s, (v0, v2))) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (u1, s, (u0, u2))).map fun ⟨a, b, c⟩ =>
          (e1 a, (Equiv.refl Bool) b, (Equiv.prodCongr e0 e2) c) := by
      rw [probDist_map_comp]; congr 1
    rw [hA, hB, condMutualInfo_map_equiv, condMutualInfo_map_equiv]
  have hr2 : (L.relabel e0 e1 e2).r2Bound = L.r2Bound := by
    unfold CgpLaw.r2Bound
    rw [hj, probDist_map_comp, probDist_map_comp]
    have hA : (L.joint.map ((fun ⟨s, v0, v1, v2, x1, x2⟩ => (v2, switchOut s x1 x2, (v0, v1))) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
          (u2, switchOut s x1 x2, (u0, u1))).map fun ⟨a, b, c⟩ =>
            (e2 a, (Equiv.refl Bool) b, (Equiv.prodCongr e0 e1) c) := by
      rw [probDist_map_comp]; congr 1
    have hB : (L.joint.map ((fun ⟨s, v0, v1, v2, _, _⟩ => (v2, s, (v0, v1))) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (u2, s, (u0, u1))).map fun ⟨a, b, c⟩ =>
          (e2 a, (Equiv.refl Bool) b, (Equiv.prodCongr e0 e1) c) := by
      rw [probDist_map_comp]; congr 1
    rw [hA, hB, condMutualInfo_map_equiv, condMutualInfo_map_equiv]
  have ha3 : (L.relabel e0 e1 e2).a3Bound = L.a3Bound := by
    unfold CgpLaw.a3Bound
    rw [hj, probDist_map_comp, probDist_map_comp]
    have hA : (L.joint.map ((fun ⟨s, v0, v1, v2, x1, x2⟩ => ((v1, v2), switchOut s x1 x2, v0)) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
          ((u1, u2), switchOut s x1 x2, u0)).map fun ⟨a, b, c⟩ =>
            ((Equiv.prodCongr e1 e2) a, (Equiv.refl Bool) b, e0 c) := by
      rw [probDist_map_comp]; congr 1
    have hB : (L.joint.map ((fun ⟨s, v0, v1, v2, _, _⟩ => ((v1, v2), s, v0)) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => ((u1, u2), s, u0)).map fun ⟨a, b, c⟩ =>
          ((Equiv.prodCongr e1 e2) a, (Equiv.refl Bool) b, e0 c) := by
      rw [probDist_map_comp]; congr 1
    rw [hA, hB, condMutualInfo_map_equiv, condMutualInfo_map_equiv]
  have ha4 : (L.relabel e0 e1 e2).a4Bound = L.a4Bound := by
    unfold CgpLaw.a4Bound
    rw [hj, probDist_map_comp, probDist_map_comp]
    let e012 := Equiv.prodCongr e0 (Equiv.prodCongr e1 e2)
    have hA : (L.joint.map ((fun ⟨s, v0, v1, v2, x1, x2⟩ => ((v0, v1, v2), switchOut s x1 x2)) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
          ((u0, u1, u2), switchOut s x1 x2)).map fun ⟨a, b⟩ => (e012 a, (Equiv.refl Bool) b) := by
      rw [probDist_map_comp]; congr 1
    have hB : (L.joint.map ((fun ⟨s, v0, v1, v2, _, _⟩ => ((v0, v1, v2), s)) ∘
        fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, e0 u0, e1 u1, e2 u2, x1, x2))) =
        (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => ((u0, u1, u2), s)).map fun ⟨a, b⟩ =>
          (e012 a, (Equiv.refl Bool) b) := by
      rw [probDist_map_comp]; congr 1
    rw [hA, hB, mutualInfo_map_equiv, mutualInfo_map_equiv]
  exact ⟨h.1, h.2.1, hr1.symm ▸ h.2.2.1, hr2.symm ▸ h.2.2.2.1,
    ha3.symm ▸ h.2.2.2.2.1, ha4.symm ▸ h.2.2.2.2.2⟩

/-! ### 1. Golden CGP Scheme Attainment -/

/-- `q* = 1 / (1 + φ²) = (5 - √5) / 10`. -/
noncomputable def qStar : ℝ := 1 / (1 + Real.goldenRatio ^ 2)

lemma qStar_pos : 0 < qStar := by
  unfold qStar; positivity

lemma qStar_lt_one : qStar < 1 := by
  unfold qStar
  have hφ := Real.goldenRatio_pos
  rw [div_lt_one (by positivity)]
  nlinarith

/-- Helper: point mass on `(b, b)` in `Bool × Bool`. -/
def diagConst (b : Bool) : ProbDist (Bool × Bool) where
  pmf := fun ⟨u, x⟩ => if u = b ∧ x = b then 1 else 0
  nonneg := fun ⟨u, x⟩ => by dsimp only; split_ifs <;> norm_num
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    cases b <;> simp

/-- Helper: diagonal Bernoulli distribution `U = X ~ Bern(p)` on `Bool × Bool`. -/
def diagBern (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist (Bool × Bool) where
  pmf := fun ⟨u, x⟩ => if u = x then (if u then p else 1 - p) else 0
  nonneg := fun ⟨u, x⟩ => by
    cases u <;> cases x <;> simp <;> linarith
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    ring

/-- The golden CGP scheme achieving `(½ log₂ φ, ½ log₂ φ)` on the fair binary switch MAC. -/
noncomputable def goldenCgpLaw : CgpLaw Bool Bool Bool where
  pU0 := fun s =>
    if s then ProbDist.bernoulli (1 - qStar) (by linarith [qStar_lt_one]) (by linarith [qStar_pos])
    else ProbDist.bernoulli qStar qStar_pos.le qStar_lt_one.le
  pU1X1 := fun u0 s =>
    if u0 then diagConst true
    else
      if s then diagConst false
      else diagBern (1 - Real.goldenRatio⁻¹)
        (by have := Real.one_lt_goldenRatio; rw [sub_nonneg]; exact inv_le_one_of_one_le₀ this.le)
        (by have := Real.goldenRatio_pos; linarith [inv_pos.mpr this])
  pU2X2 := fun u0 s =>
    if u0 then
      if s then diagBern Real.goldenRatio⁻¹
        (by positivity)
        (inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le)
      else diagConst true
    else diagConst false

private lemma golden_algebra_aux (x : ℝ) (hx : 0 < x) (hsq : x ^ 2 = x + 1) :
    let q := 1 / (1 + x ^ 2)
    1 - q = x ^ 2 / (1 + x ^ 2) ∧
    (1 - q) * x⁻¹ = x / (1 + x ^ 2) ∧
    (1 - q) * (1 - x⁻¹) = q ∧
    q + (1 - q) * x⁻¹ = 1 - q := by
  intro q
  have hD : (0 : ℝ) < 1 + x ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [q]; field_simp; ring
  · dsimp only [q]; field_simp; ring
  · dsimp only [q]; field_simp; nlinarith [hsq]
  · dsimp only [q]; field_simp; nlinarith [hsq]

private lemma golden_algebra :
    1 - qStar = Real.goldenRatio ^ 2 / (1 + Real.goldenRatio ^ 2) ∧
    (1 - qStar) * Real.goldenRatio⁻¹ = Real.goldenRatio / (1 + Real.goldenRatio ^ 2) ∧
    (1 - qStar) * (1 - Real.goldenRatio⁻¹) = qStar ∧
    qStar + (1 - qStar) * Real.goldenRatio⁻¹ = 1 - qStar :=
  golden_algebra_aux Real.goldenRatio Real.goldenRatio_pos Real.goldenRatio_sq

private lemma negMulLog_half_mul {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog (1 / 2 * x) = 1 / 2 * Real.negMulLog x + 1 / 2 * x * Real.log 2 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · unfold Real.negMulLog
    rw [Real.log_mul (by norm_num) hx_pos.ne', Real.log_div one_ne_zero (by norm_num), Real.log_one]
    ring

private lemma golden_K_val :
    Real.negMulLog qStar + Real.negMulLog ((1 - qStar) * Real.goldenRatio⁻¹) -
      Real.negMulLog (1 - qStar) = Real.log Real.goldenRatio := by
  have hval := golden_slice_value
  obtain ⟨h1, _, _, h4⟩ := golden_algebra
  dsimp only at hval
  rw [← h1] at hval
  simp only [sub_self, mul_zero, mul_one, K_zero_left, zero_add] at hval
  have hsub : 1 - (1 - qStar) = qStar := by ring
  rw [hsub, h4, sub_self, zero_div, add_zero] at hval
  unfold K at hval
  rw [h4] at hval
  exact hval

/-- Reduced 4-variable joint distribution `(S, U₀, U₁, U₂)` for `goldenCgpLaw` (since `X_i = U_i`). -/
private noncomputable def goldenSU : ProbDist (Bool × Bool × Bool × Bool) :=
  goldenCgpLaw.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, u0, u1, u2)

private lemma golden_joint_diag :
    ∀ t : Bool × Bool × Bool × Bool × Bool × Bool,
      goldenCgpLaw.joint.pmf t ≠ 0 →
      t.2.2.2.2.1 = t.2.2.1 ∧ t.2.2.2.2.2 = t.2.2.2.1 := by
  intro ⟨s, u0, u1, u2, x1, x2⟩ hne
  simp only [CgpLaw.joint, goldenCgpLaw, diagConst, diagBern] at hne
  cases u0 <;> cases s <;> cases u1 <;> cases u2 <;> cases x1 <;> cases x2 <;>
    simp at hne ⊢

private lemma golden_map_Y_eq {α : Type*} [Fintype α]
    (f : Bool → Bool → Bool → Bool → Bool → α) :
    (goldenCgpLaw.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => f s u0 u1 u2 (switchOut s x1 x2)) =
    goldenSU.map fun ⟨s, u0, u1, u2⟩ => f s u0 u1 u2 (switchOut s u1 u2) := by
  unfold goldenSU
  rw [probDist_map_comp]
  exact probDist_map_congr goldenCgpLaw.joint fun t ht => by
    obtain ⟨hx1, hx2⟩ := golden_joint_diag t ht
    simp only [Function.comp_apply, hx1, hx2]

private lemma goldenSU_pmf (s u0 u1 u2 : Bool) :
    goldenSU.pmf (s, u0, u1, u2) =
      match s, u0, u1, u2 with
      | false, true,  true,  true  => 1 / 2 * qStar
      | true,  true,  true,  true  => 1 / 2 * (1 - qStar) * Real.goldenRatio⁻¹
      | true,  true,  true,  false => 1 / 2 * qStar
      | true,  false, false, false => 1 / 2 * qStar
      | false, false, false, false => 1 / 2 * (1 - qStar) * Real.goldenRatio⁻¹
      | false, false, true,  false => 1 / 2 * qStar
      | _,     _,     _,     _     => 0 := by
  classical
  obtain ⟨_, _, hmul_sub, _⟩ := golden_algebra
  unfold goldenSU
  simp only [ProbDist.map, CgpLaw.joint, goldenCgpLaw, ProbDist.bernoulli, diagConst, diagBern]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases s <;> cases u0 <;> cases u1 <;> cases u2 <;>
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      false_and, true_and, and_true, ↓reduceIte, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add] <;>
    linarith [hmul_sub]

/-- Individual entropy evaluations for `goldenSU`, factored out to keep proof terms small. -/
private lemma goldenSU_entropies :
    let a : ℝ := 1 / 2 * qStar
    let b : ℝ := 1 / 2 * (1 - qStar) * Real.goldenRatio⁻¹
    let c : ℝ := 1 / 2 * (1 - qStar)
    shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (switchOut s u1 u2, u0)) * Real.log 2 =
      2 * Real.negMulLog c + 2 * Real.negMulLog a ∧
    shannonEntropy (goldenSU.map fun ⟨s, u0, _, _⟩ => (s, u0)) * Real.log 2 =
      2 * Real.negMulLog c + 2 * Real.negMulLog a ∧
    shannonEntropy (goldenSU.map fun ⟨s, _, u1, u2⟩ => switchOut s u1 u2) * Real.log 2 =
      2 * Real.negMulLog (1 / 2) ∧
    shannonEntropy (goldenSU.map fun ⟨s, _, _, _⟩ => s) * Real.log 2 =
      2 * Real.negMulLog (1 / 2) ∧
    shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, switchOut s u1 u2)) * Real.log 2 =
      2 * Real.negMulLog c + 2 * Real.negMulLog a ∧
    shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, s)) * Real.log 2 =
      2 * Real.negMulLog b + 4 * Real.negMulLog a ∧
    shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (switchOut s u1 u2, (u0, u2))) * Real.log 2 =
      2 * Real.negMulLog c + 2 * Real.negMulLog a ∧
    shannonEntropy (goldenSU.map fun ⟨s, u0, _, u2⟩ => (s, (u0, u2))) * Real.log 2 =
      Real.negMulLog b + 3 * Real.negMulLog a + Real.negMulLog c ∧
    shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (switchOut s u1 u2, (u0, u1))) * Real.log 2 =
      2 * Real.negMulLog c + 2 * Real.negMulLog a ∧
    shannonEntropy (goldenSU.map fun ⟨s, u0, u1, _⟩ => (s, (u0, u1))) * Real.log 2 =
      Real.negMulLog b + 3 * Real.negMulLog a + Real.negMulLog c := by
  intro a b c
  obtain ⟨_, _, _, hadd_eq⟩ := golden_algebra
  have hab : a + b = c := by dsimp only [a, b, c]; linear_combination (1 / 2 : ℝ) * hadd_eq
  have hba : b + a = c := by linarith [hab]
  have hac : a + c = 1 / 2 := by dsimp only [a, c]; ring
  have hbaa : b + a + a = 1 / 2 := by linarith [hab, hac]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change (b + a).negMulLog + a.negMulLog + (a.negMulLog + (a + b).negMulLog) = _
    rw [hab, hba]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change (b + a).negMulLog + a.negMulLog + (a.negMulLog + (a + b).negMulLog) = _
    rw [hab, hba]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add,
      Real.negMulLog_zero]
    change (b + (a + a)).negMulLog + (a + a + b).negMulLog = _
    rw [show b + (a + a) = 1 / 2 by linarith [hab, hac],
      show a + a + b = 1 / 2 by linarith [hab, hac]]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add,
      Real.negMulLog_zero]
    change (b + a + a).negMulLog + (a + (a + b)).negMulLog = _
    rw [hbaa, show a + (a + b) = 1 / 2 by linarith [hab, hac]]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change (b + a).negMulLog + a.negMulLog + (a.negMulLog + (a + b).negMulLog) = _
    rw [hab, hba]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change b.negMulLog + a.negMulLog + a.negMulLog + (a.negMulLog + (a.negMulLog + b.negMulLog)) = _
    ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change (b + a).negMulLog + a.negMulLog + (a.negMulLog + (a + b).negMulLog) = _
    rw [hab, hba]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change b.negMulLog + a.negMulLog + a.negMulLog + (a.negMulLog + (a + b).negMulLog) = _
    rw [hab]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change (b + a).negMulLog + a.negMulLog + (a.negMulLog + (a + b).negMulLog) = _
    rw [hab, hba]; ring
  · rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, goldenSU_pmf]
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
      and_true, ↓reduceIte, add_zero, zero_add, Real.negMulLog_zero]
    change (b + a).negMulLog + a.negMulLog + (a.negMulLog + (a.negMulLog + b.negMulLog)) = _
    rw [hba]; ring

/-- All four constraints (2)–(5) evaluated exactly at `goldenCgpLaw`. -/
theorem goldenCgpLaw_bounds :
    goldenCgpLaw.r1Bound = log2 Real.goldenRatio / 2 ∧
    goldenCgpLaw.r2Bound = log2 Real.goldenRatio / 2 ∧
    goldenCgpLaw.a3Bound = log2 Real.goldenRatio ∧
    goldenCgpLaw.a4Bound = log2 Real.goldenRatio := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 ≤ qStar := qStar_pos.le
  have hq1 : 0 ≤ 1 - qStar := by linarith [qStar_lt_one]
  have hφ := Real.goldenRatio_pos
  have hinv0 : 0 ≤ Real.goldenRatio⁻¹ := by positivity
  obtain ⟨_, _, _, hadd_eq⟩ := golden_algebra
  have hK := golden_K_val
  set a : ℝ := 1 / 2 * qStar with ha_def
  set b : ℝ := 1 / 2 * (1 - qStar) * Real.goldenRatio⁻¹ with hb_def
  set c : ℝ := 1 / 2 * (1 - qStar) with hc_def
  have hKa : Real.negMulLog a + Real.negMulLog b - Real.negMulLog c = Real.log Real.goldenRatio / 2 := by
    rw [ha_def, hb_def, hc_def, mul_assoc (1 / 2 : ℝ),
      negMulLog_half_mul hq0, negMulLog_half_mul (mul_nonneg hq1 hinv0), negMulLog_half_mul hq1]
    linear_combination (1 / 2 : ℝ) * hK + (1 / 2 * Real.log 2) * hadd_eq
  obtain ⟨h_YU0, h_SU0, h_Y, h_S, h_U0U1U2Y, h_U0U1U2S, h_U0U2Y, h_U0U2S, h_U0U1Y, h_U0U1S⟩ :=
    goldenSU_entropies
  -- Re-index helpers to match `r1Bound`, `r2Bound`, `a3Bound`, `a4Bound`
  have e_1 : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u1, switchOut s u1 u2, (u0, u2))) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, switchOut s u1 u2)) := by
    let e : (Bool × Bool × Bool × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨u1, y, u0, u2⟩ => (u0, u1, u2, y)
        invFun := fun ⟨u0, u1, u2, y⟩ => (u1, y, u0, u2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_1s : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u1, s, (u0, u2))) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, s)) := by
    let e : (Bool × Bool × Bool × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨u1, s, u0, u2⟩ => (u0, u1, u2, s)
        invFun := fun ⟨u0, u1, u2, s⟩ => (u1, s, u0, u2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_2 : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u2, switchOut s u1 u2, (u0, u1))) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, switchOut s u1 u2)) := by
    let e : (Bool × Bool × Bool × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨u2, y, u0, u1⟩ => (u0, u1, u2, y)
        invFun := fun ⟨u0, u1, u2, y⟩ => (u2, y, u0, u1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_2s : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u2, s, (u0, u1))) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, s)) := by
    let e : (Bool × Bool × Bool × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨u2, s, u0, u1⟩ => (u0, u1, u2, s)
        invFun := fun ⟨u0, u1, u2, s⟩ => (u2, s, u0, u1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_3 : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => ((u1, u2), switchOut s u1 u2, u0)) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, switchOut s u1 u2)) := by
    let e : ((Bool × Bool) × Bool × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨u1, u2⟩, y, u0⟩ => (u0, u1, u2, y)
        invFun := fun ⟨u0, u1, u2, y⟩ => ((u1, u2), y, u0)
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_3s : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => ((u1, u2), s, u0)) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, s)) := by
    let e : ((Bool × Bool) × Bool × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨u1, u2⟩, s, u0⟩ => (u0, u1, u2, s)
        invFun := fun ⟨u0, u1, u2, s⟩ => ((u1, u2), s, u0)
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_4 : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => ((u0, u1, u2), switchOut s u1 u2)) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, switchOut s u1 u2)) := by
    let e : ((Bool × Bool × Bool) × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨u0, u1, u2⟩, y⟩ => (u0, u1, u2, y)
        invFun := fun ⟨u0, u1, u2, y⟩ => ((u0, u1, u2), y)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_4s : shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => ((u0, u1, u2), s)) =
      shannonEntropy (goldenSU.map fun ⟨s, u0, u1, u2⟩ => (u0, u1, u2, s)) := by
    let e : ((Bool × Bool × Bool) × Bool) ≃ (Bool × Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨u0, u1, u2⟩, s⟩ => (u0, u1, u2, s)
        invFun := fun ⟨u0, u1, u2, s⟩ => ((u0, u1, u2), s)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  -- Assemble all four bounds
  have hr1 : goldenCgpLaw.r1Bound * Real.log 2 = Real.log Real.goldenRatio / 2 := by
    unfold CgpLaw.r1Bound
    rw [golden_map_Y_eq (fun _ u0 u1 u2 y => (u1, y, (u0, u2))),
      golden_map_Y_eq (fun s u0 u1 u2 _ => (u1, s, (u0, u2)))]
    unfold condMutualInfo
    simp only [probDist_map_comp, Function.comp_def, e_1, e_1s]
    linarith [h_U0U2Y, h_U0U2S, h_U0U1U2Y, h_U0U1U2S, hKa]
  have hr2 : goldenCgpLaw.r2Bound * Real.log 2 = Real.log Real.goldenRatio / 2 := by
    unfold CgpLaw.r2Bound
    rw [golden_map_Y_eq (fun _ u0 u1 u2 y => (u2, y, (u0, u1))),
      golden_map_Y_eq (fun s u0 u1 u2 _ => (u2, s, (u0, u1)))]
    unfold condMutualInfo
    simp only [probDist_map_comp, Function.comp_def, e_2, e_2s]
    linarith [h_U0U1Y, h_U0U1S, h_U0U1U2Y, h_U0U1U2S, hKa]
  have ha3 : goldenCgpLaw.a3Bound * Real.log 2 = Real.log Real.goldenRatio := by
    unfold CgpLaw.a3Bound
    rw [golden_map_Y_eq (fun _ u0 u1 u2 y => ((u1, u2), y, u0)),
      golden_map_Y_eq (fun s u0 u1 u2 _ => ((u1, u2), s, u0))]
    unfold condMutualInfo
    simp only [probDist_map_comp, Function.comp_def, e_3, e_3s]
    linarith [h_YU0, h_SU0, h_U0U1U2Y, h_U0U1U2S, hKa]
  have ha4 : goldenCgpLaw.a4Bound * Real.log 2 = Real.log Real.goldenRatio := by
    unfold CgpLaw.a4Bound
    rw [golden_map_Y_eq (fun _ u0 u1 u2 y => ((u0, u1, u2), y)),
      golden_map_Y_eq (fun s u0 u1 u2 _ => ((u0, u1, u2), s))]
    unfold mutualInfo
    simp only [probDist_fst_eq_map, probDist_snd_eq_map, probDist_map_comp, Function.comp_def,
      e_4, e_4s]
    linarith [h_Y, h_S, h_U0U1U2Y, h_U0U1U2S, hKa]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold log2; rw [div_div, eq_div_iff (by positivity)]; linarith
  · unfold log2; rw [div_div, eq_div_iff (by positivity)]; linarith
  · unfold log2; rw [eq_div_iff hlog2.ne']; exact ha3
  · unfold log2; rw [eq_div_iff hlog2.ne']; exact ha4

/-- Attainment: `(½ log₂ φ, ½ log₂ φ)` lies in `goldenCgpLaw.InRegion`. -/
theorem cgp_golden_attained :
    goldenCgpLaw.InRegion (log2 Real.goldenRatio / 2) (log2 Real.goldenRatio / 2) := by
  obtain ⟨hr1, hr2, ha3, ha4⟩ := goldenCgpLaw_bounds
  have hpos : 0 ≤ log2 Real.goldenRatio := by
    unfold log2
    exact div_nonneg (Real.log_nonneg Real.one_lt_goldenRatio.le) (Real.log_pos (by norm_num)).le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 2. The 2/3 IGP Scheme Attainment -/

/-- The 2/3 IGP scheme (`U₀ = Unit`, `α = δ = 2/3`, `β = γ = 1`, `U_i = X_i = V_i`). -/
noncomputable def twoThirdsIgpLaw : CgpLaw Unit Bool Bool where
  pU0 := fun _ => ProbDist.uniform
  pU1X1 := fun _ s =>
    if s then diagConst true else diagBern (2 / 3) (by norm_num) (by norm_num)
  pU2X2 := fun _ s =>
    if s then diagBern (2 / 3) (by norm_num) (by norm_num) else diagConst true

/-- Reduced 3-variable joint distribution `(S, U₁, U₂)` for `twoThirdsIgpLaw`. -/
private noncomputable def twoThirdsSU : ProbDist (Bool × Bool × Bool) :=
  twoThirdsIgpLaw.joint.map fun ⟨s, _, u1, u2, _, _⟩ => (s, u1, u2)

private lemma twoThirds_joint_diag :
    ∀ t : Bool × Unit × Bool × Bool × Bool × Bool,
      twoThirdsIgpLaw.joint.pmf t ≠ 0 →
      t.2.2.2.2.1 = t.2.2.1 ∧ t.2.2.2.2.2 = t.2.2.2.1 := by
  intro ⟨s, u0, u1, u2, x1, x2⟩ hne
  simp only [CgpLaw.joint, twoThirdsIgpLaw, diagConst, diagBern] at hne
  cases s <;> cases u1 <;> cases u2 <;> cases x1 <;> cases x2 <;> simp at hne ⊢

private lemma twoThirds_map_Y_eq {α : Type*} [Fintype α]
    (f : Bool → Unit → Bool → Bool → Bool → α) :
    (twoThirdsIgpLaw.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => f s u0 u1 u2 (switchOut s x1 x2)) =
    twoThirdsSU.map fun ⟨s, u1, u2⟩ => f s () u1 u2 (switchOut s u1 u2) := by
  unfold twoThirdsSU
  rw [probDist_map_comp]
  exact probDist_map_congr twoThirdsIgpLaw.joint fun t ht => by
    obtain ⟨hx1, hx2⟩ := twoThirds_joint_diag t ht
    cases t.2.1
    simp only [Function.comp_apply, hx1, hx2]

private lemma twoThirdsSU_pmf (s u1 u2 : Bool) :
    twoThirdsSU.pmf (s, u1, u2) =
      match s, u1, u2 with
      | false, false, true  => 1 / 6
      | false, true,  true  => 1 / 3
      | true,  true,  false => 1 / 6
      | true,  true,  true  => 1 / 3
      | _,     _,     _     => 0 := by
  classical
  unfold twoThirdsSU
  simp only [ProbDist.map, CgpLaw.joint, twoThirdsIgpLaw, ProbDist.uniform, diagConst, diagBern,
    Fintype.card_unit, Nat.cast_one, div_one]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
  cases s <;> cases u1 <;> cases u2 <;> norm_num

/-- All four constraints (2)–(5) evaluated at `twoThirdsIgpLaw`. -/
theorem twoThirdsIgpLaw_bounds :
    twoThirdsIgpLaw.r1Bound = log2 (3 / 2) / 2 + 1 / 6 ∧
    twoThirdsIgpLaw.r2Bound = log2 (3 / 2) / 2 + 1 / 6 ∧
    twoThirdsIgpLaw.a3Bound = log2 (3 / 2) ∧
    twoThirdsIgpLaw.a4Bound = log2 (3 / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_six : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog_32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  -- Evaluate each entropy via `twoThirdsSU`
  have h_U2Y : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (switchOut s u1 u2, ((), u2))) * Real.log 2 =
      2 * Real.negMulLog (1 / 6) + Real.negMulLog (2 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_U2S : shannonEntropy (twoThirdsSU.map fun ⟨s, _, u2⟩ => (s, ((), u2))) * Real.log 2 =
      Real.negMulLog (1 / 6) + Real.negMulLog (1 / 2) + Real.negMulLog (1 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_U1Y : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (switchOut s u1 u2, ((), u1))) * Real.log 2 =
      2 * Real.negMulLog (1 / 6) + Real.negMulLog (2 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_U1S : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, _⟩ => (s, ((), u1))) * Real.log 2 =
      Real.negMulLog (1 / 6) + Real.negMulLog (1 / 2) + Real.negMulLog (1 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_Y : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => switchOut s u1 u2) * Real.log 2 =
      Real.negMulLog (1 / 3) + Real.negMulLog (2 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_YU0 : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (switchOut s u1 u2, ())) * Real.log 2 =
      Real.negMulLog (1 / 3) + Real.negMulLog (2 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_S : shannonEntropy (twoThirdsSU.map fun ⟨s, _, _⟩ => s) * Real.log 2 =
      2 * Real.negMulLog (1 / 2) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_SU0 : shannonEntropy (twoThirdsSU.map fun ⟨s, _, _⟩ => (s, ())) * Real.log 2 =
      2 * Real.negMulLog (1 / 2) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_U12Y : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, switchOut s u1 u2)) * Real.log 2 =
      2 * Real.negMulLog (1 / 6) + Real.negMulLog (2 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map, switchOut]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  have h_U12S : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, s)) * Real.log 2 =
      2 * Real.negMulLog (1 / 6) + 2 * Real.negMulLog (1 / 3) := by
    rw [shannonEntropy_mul_log_two]; simp only [ProbDist.map]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, twoThirdsSU_pmf]
    norm_num [Real.negMulLog]; ring
  -- Re-indexing helpers
  have e_1 : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, switchOut s u1 u2, ((), u2))) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, switchOut s u1 u2)) := by
    let e : (Bool × Bool × Unit × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨u1, y, _, u2⟩ => (u1, u2, y)
        invFun := fun ⟨u1, u2, y⟩ => (u1, y, (), u2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_1s : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, s, ((), u2))) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, s)) := by
    let e : (Bool × Bool × Unit × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨u1, s, _, u2⟩ => (u1, u2, s)
        invFun := fun ⟨u1, u2, s⟩ => (u1, s, (), u2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_2 : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u2, switchOut s u1 u2, ((), u1))) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, switchOut s u1 u2)) := by
    let e : (Bool × Bool × Unit × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨u2, y, _, u1⟩ => (u1, u2, y)
        invFun := fun ⟨u1, u2, y⟩ => (u2, y, (), u1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_2s : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u2, s, ((), u1))) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, s)) := by
    let e : (Bool × Bool × Unit × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨u2, s, _, u1⟩ => (u1, u2, s)
        invFun := fun ⟨u1, u2, s⟩ => (u2, s, (), u1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_3 : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => ((u1, u2), switchOut s u1 u2, ())) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, switchOut s u1 u2)) := by
    let e : ((Bool × Bool) × Bool × Unit) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨u1, u2⟩, y, _⟩ => (u1, u2, y)
        invFun := fun ⟨u1, u2, y⟩ => ((u1, u2), y, ())
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_3s : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => ((u1, u2), s, ())) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, s)) := by
    let e : ((Bool × Bool) × Bool × Unit) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨u1, u2⟩, s, _⟩ => (u1, u2, s)
        invFun := fun ⟨u1, u2, s⟩ => ((u1, u2), s, ())
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_4 : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (((), u1, u2), switchOut s u1 u2)) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, switchOut s u1 u2)) := by
    let e : ((Unit × Bool × Bool) × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨_, u1, u2⟩, y⟩ => (u1, u2, y)
        invFun := fun ⟨u1, u2, y⟩ => (((), u1, u2), y)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have e_4s : shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (((), u1, u2), s)) =
      shannonEntropy (twoThirdsSU.map fun ⟨s, u1, u2⟩ => (u1, u2, s)) := by
    let e : ((Unit × Bool × Bool) × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun ⟨⟨_, u1, u2⟩, s⟩ => (u1, u2, s)
        invFun := fun ⟨u1, u2, s⟩ => (((), u1, u2), s)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  -- Log identities
  have hval_r : Real.negMulLog (1 / 6) + Real.negMulLog (1 / 3) - Real.negMulLog (1 / 2) =
      Real.log (3 / 2) / 2 + Real.log 2 / 6 := by
    unfold Real.negMulLog
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog_six, hlog_32]
    ring
  have hval_a : 3 * Real.negMulLog (1 / 3) - 2 * Real.negMulLog (1 / 2) =
      Real.log (3 / 2) := by
    unfold Real.negMulLog
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog_32]
    ring
  -- Assemble all four bounds
  have hr1 : twoThirdsIgpLaw.r1Bound * Real.log 2 = Real.log (3 / 2) / 2 + Real.log 2 / 6 := by
    unfold CgpLaw.r1Bound
    rw [twoThirds_map_Y_eq (fun _ u0 u1 u2 y => (u1, y, (u0, u2))),
      twoThirds_map_Y_eq (fun s u0 u1 u2 _ => (u1, s, (u0, u2)))]
    unfold condMutualInfo
    simp only [probDist_map_comp, Function.comp_def, e_1, e_1s]
    linarith [h_U2Y, h_U2S, h_U12Y, h_U12S, hval_r]
  have hr2 : twoThirdsIgpLaw.r2Bound * Real.log 2 = Real.log (3 / 2) / 2 + Real.log 2 / 6 := by
    unfold CgpLaw.r2Bound
    rw [twoThirds_map_Y_eq (fun _ u0 u1 u2 y => (u2, y, (u0, u1))),
      twoThirds_map_Y_eq (fun s u0 u1 u2 _ => (u2, s, (u0, u1)))]
    unfold condMutualInfo
    simp only [probDist_map_comp, Function.comp_def, e_2, e_2s]
    linarith [h_U1Y, h_U1S, h_U12Y, h_U12S, hval_r]
  have ha3 : twoThirdsIgpLaw.a3Bound * Real.log 2 = Real.log (3 / 2) := by
    unfold CgpLaw.a3Bound
    rw [twoThirds_map_Y_eq (fun _ u0 u1 u2 y => ((u1, u2), y, u0)),
      twoThirds_map_Y_eq (fun s u0 u1 u2 _ => ((u1, u2), s, u0))]
    unfold condMutualInfo
    simp only [probDist_map_comp, Function.comp_def, e_3, e_3s]
    linarith [h_YU0, h_SU0, h_U12Y, h_U12S, hval_a]
  have ha4 : twoThirdsIgpLaw.a4Bound * Real.log 2 = Real.log (3 / 2) := by
    unfold CgpLaw.a4Bound
    rw [twoThirds_map_Y_eq (fun _ u0 u1 u2 y => ((u0, u1, u2), y)),
      twoThirds_map_Y_eq (fun s u0 u1 u2 _ => ((u0, u1, u2), s))]
    unfold mutualInfo
    simp only [probDist_fst_eq_map, probDist_snd_eq_map, probDist_map_comp, Function.comp_def,
      e_4, e_4s]
    linarith [h_Y, h_S, h_U12Y, h_U12S, hval_a]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold log2; field_simp [hlog2.ne']; linarith
  · unfold log2; field_simp [hlog2.ne']; linarith
  · unfold log2; rw [eq_div_iff hlog2.ne']; exact ha3
  · unfold log2; rw [eq_div_iff hlog2.ne']; exact ha4

/-- Attainment: `(½ log₂(3/2), ½ log₂(3/2))` lies in `twoThirdsIgpLaw.InRegion`. -/
theorem igp_twoThirds_attained :
    twoThirdsIgpLaw.InRegion (log2 (3 / 2) / 2) (log2 (3 / 2) / 2) := by
  obtain ⟨hr1, hr2, ha3, ha4⟩ := twoThirdsIgpLaw_bounds
  have hpos : 0 ≤ log2 (3 / 2) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 3. Region-Level and Exact Sum-Rate Theorems -/

private lemma closure_convexHull_sum_le {S : Set (ℝ × ℝ)} {c : ℝ}
    (hS : ∀ p ∈ S, p.1 + p.2 ≤ c) :
    ∀ p ∈ closure (convexHull ℝ S), p.1 + p.2 ≤ c := by
  let H : Set (ℝ × ℝ) := { p | p.1 + p.2 ≤ c }
  have hH_convex : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    change (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ≤ c
    have hp' : p.1 + p.2 ≤ c := hp
    have hq' : q.1 + q.2 ≤ c := hq
    have h1 : a * (p.1 + p.2) ≤ a * c := mul_le_mul_of_nonneg_left hp' ha
    have h2 : b * (q.1 + q.2) ≤ b * c := mul_le_mul_of_nonneg_left hq' hb
    linarith [show a * c + b * c = c by linear_combination c * hab]
  have hH_closed : IsClosed H :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have hsub : closure (convexHull ℝ S) ⊆ H :=
    closure_minimal (convexHull_min hS hH_convex) hH_closed
  exact fun p hp => hsub hp

/-- Every rate pair in `cgpRegion` satisfies `R₁ + R₂ ≤ log₂ φ`. -/
theorem cgpRegion_sum_le {p : ℝ × ℝ} (hp : p ∈ cgpRegion) :
    p.1 + p.2 ≤ log2 Real.goldenRatio := by
  refine closure_convexHull_sum_le ?_ p hp
  rintro q ⟨_, _, _, L, hL⟩
  exact cgp_sum_rate_le L hL

/-- The golden symmetric pair `(½ log₂ φ, ½ log₂ φ)` belongs to `cgpRegion`. -/
theorem golden_mem_cgpRegion :
    (log2 Real.goldenRatio / 2, log2 Real.goldenRatio / 2) ∈ cgpRegion := by
  have hraw : (log2 Real.goldenRatio / 2, log2 Real.goldenRatio / 2) ∈ cgpRawRegion := by
    let e : Bool ≃ Fin 2 :=
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => i = 1
        left_inv := fun b => by cases b <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    exact ⟨2, 2, 2, goldenCgpLaw.relabel e e e, goldenCgpLaw.relabel_inRegion e e e cgp_golden_attained⟩
  exact subset_closure (subset_convexHull ℝ cgpRawRegion hraw)

/-- **Exact CGP sum rate:** `R_CGP^sum = log₂ φ`. -/
theorem cgp_sum_rate_eq :
    sSup { r : ℝ | ∃ p ∈ cgpRegion, p.1 + p.2 = r } = log2 Real.goldenRatio := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨log2 Real.goldenRatio, (log2 Real.goldenRatio / 2, log2 Real.goldenRatio / 2),
        golden_mem_cgpRegion, by ring⟩
    · rintro r ⟨p, hp, rfl⟩
      exact cgpRegion_sum_le hp
  · apply le_csSup
    · exact ⟨log2 Real.goldenRatio, fun r ⟨p, hp, hr⟩ => hr ▸ cgpRegion_sum_le hp⟩
    · exact ⟨(log2 Real.goldenRatio / 2, log2 Real.goldenRatio / 2), golden_mem_cgpRegion, by ring⟩

/-- Every rate pair in `igpRegion` satisfies `R₁ + R₂ ≤ log₂(3/2)`. -/
theorem igpRegion_sum_le {p : ℝ × ℝ} (hp : p ∈ igpRegion) :
    p.1 + p.2 ≤ log2 (3 / 2) := by
  refine closure_convexHull_sum_le ?_ p hp
  rintro q ⟨_, _, L, hL⟩
  exact igp_sum_rate_le L hL

/-- The 2/3 symmetric pair `(½ log₂(3/2), ½ log₂(3/2))` belongs to `igpRegion`. -/
theorem twoThirds_mem_igpRegion :
    (log2 (3 / 2) / 2, log2 (3 / 2) / 2) ∈ igpRegion := by
  have hraw : (log2 (3 / 2) / 2, log2 (3 / 2) / 2) ∈ igpRawRegion := by
    let e : Bool ≃ Fin 2 :=
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => i = 1
        left_inv := fun b => by cases b <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    exact ⟨2, 2, twoThirdsIgpLaw.relabel (Equiv.refl Unit) e e,
      twoThirdsIgpLaw.relabel_inRegion (Equiv.refl Unit) e e igp_twoThirds_attained⟩
  exact subset_closure (subset_convexHull ℝ igpRawRegion hraw)

/-- **Exact IGP sum rate:** `R_IGP^sum = log₂(3/2)`. -/
theorem igp_sum_rate_eq :
    sSup { r : ℝ | ∃ p ∈ igpRegion, p.1 + p.2 = r } = log2 (3 / 2) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨log2 (3 / 2), (log2 (3 / 2) / 2, log2 (3 / 2) / 2),
        twoThirds_mem_igpRegion, by ring⟩
    · rintro r ⟨p, hp, rfl⟩
      exact igpRegion_sum_le hp
  · apply le_csSup
    · exact ⟨log2 (3 / 2), fun r ⟨p, hp, hr⟩ => hr ▸ igpRegion_sum_le hp⟩
    · exact ⟨(log2 (3 / 2) / 2, log2 (3 / 2) / 2), twoThirds_mem_igpRegion, by ring⟩

end InfoTheory.PaperProofs.MacSwitchCgpGolden
