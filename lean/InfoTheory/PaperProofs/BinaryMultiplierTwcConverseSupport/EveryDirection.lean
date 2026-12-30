/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.GenieConverse
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.CornerInner
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section V: Derived-Channel Rate Identity, Rare-History Perturbations, and All-Slope Strictness

This file proves:
- **Lemma 2 (`lem:derived_rate`)**: `derived_channel_behavioral_achievable` — exact derived-channel
  rate identity for any `n`-step behavioral strategy pair (via Kuhn's equivalence and Shannon's
  1961 `n`-th derived-channel inner bound `ShannonDerivedChannelInnerBound`).
- **Proposition 4 (`prop:rare_state_hessian`)**: `rare_state_closed_form_and_hessian` — exact
  closed form of `D_m(a', b')`, stationarity `∇D_m(a, b) = (0, 0)`, and exact `2 × 2` Hessian.
- **Theorem 6 (`thm:every_direction`)**: `shannon_inner_strictly_suboptimal_all_slopes` — for every
  interior slope `κ > 0`, `∃ p ∈ twcCapacityRegion binaryMultiplyingChannel, S_in κ < p.1 + κ * p.2`.
-/

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BinaryMultiplierTwoWayChannel

/-! ### Section 1: Behavioral Strategies and Kuhn's Equivalence -/

/-- Bernoulli weight `p` for `true` and `1 - p` for `false`. -/
def bernWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernWeight p b := by cases b <;> simp [bernWeight] <;> linarith

lemma bernWeight_sum (p : ℝ) : ∑ b : Bool, bernWeight p b = 1 := by
  simp [Fintype.sum_bool, bernWeight]

/-- A behavioral `n`-step strategy for one terminal on the BMC: at each slot `i : Fin n`,
given the terminal's own past inputs `xh : Fin i → Bool` and past outputs `yh : Fin i → Bool`,
it outputs `P(X_i = true | xh, yh) ∈ [0, 1]`. -/
structure BehavioralStrategy (n : ℕ) where
  prob : ∀ i : Fin n, (Fin i.1 → Bool) → (Fin i.1 → Bool) → ℝ
  nonneg : ∀ i xh yh, 0 ≤ prob i xh yh
  le_one : ∀ i xh yh, prob i xh yh ≤ 1

/-- Prefix restriction of a behavioral strategy from `n + 1` to `n`. -/
def BehavioralStrategy.init {n : ℕ} (p : BehavioralStrategy (n + 1)) : BehavioralStrategy n where
  prob := fun i xh yh => p.prob i.castSucc xh yh
  nonneg := fun i xh yh => p.nonneg i.castSucc xh yh
  le_one := fun i xh yh => p.le_one i.castSucc xh yh

/-- Induced joint distribution of `(X₁^n, X₂^n)` under a behavioral `n`-step strategy pair `(p₁, p₂)`. -/
def behavioralJoint {n : ℕ} (p₁ p₂ : BehavioralStrategy n) :
    ProbDist ((Fin n → Bool) × (Fin n → Bool)) where
  pmf := fun xx =>
    ∏ i : Fin n,
      bernWeight (p₁.prob i (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
        (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (xx.1 i) *
      bernWeight (p₂.prob i (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
        (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (xx.2 i)
  nonneg := fun xx => Finset.prod_nonneg fun i _ =>
    mul_nonneg (bernWeight_nonneg (p₁.nonneg _ _ _) (p₁.le_one _ _ _) _)
      (bernWeight_nonneg (p₂.nonneg _ _ _) (p₂.le_one _ _ _) _)
  sum_one := by
    induction n with
    | zero =>
      have huniq : ∀ x : (Fin 0 → Bool) × (Fin 0 → Bool), x = (Fin.elim0, Fin.elim0) := by
        intro ⟨f, g⟩; apply Prod.ext <;> funext i <;> exact Fin.elim0 i
      rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0)]
      · simp
      · intro x _ hx; exact absurd (huniq x) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      -- Split `(Fin (m+1) → Bool) × (Fin (m+1) → Bool)` into `((Fin m → Bool) × (Fin m → Bool)) × (Bool × Bool)`:
      let e : ((Fin m → Bool) × (Fin m → Bool)) × (Bool × Bool) ≃
          (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
        { toFun := fun t => (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2)
          invFun := fun xx => ((fun i => xx.1 i.castSucc, fun i => xx.2 i.castSucc),
            (xx.1 (Fin.last m), xx.2 (Fin.last m)))
          left_inv := fun ⟨⟨f, g⟩, a, b⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> funext i <;> simp [Fin.snoc_castSucc]
            · apply Prod.ext <;> simp [Fin.snoc_last]
          right_inv := fun ⟨f, g⟩ => by
            apply Prod.ext <;> funext i <;>
              refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hinner : ∀ xx : (Fin m → Bool) × (Fin m → Bool),
          ∑ ab : Bool × Bool,
            ∏ i : Fin (m + 1),
              bernWeight (p₁.prob i (fun j => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
                (fun j => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) ((e (xx, ab)).1 i) *
              bernWeight (p₂.prob i (fun j => (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
                (fun j => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) ((e (xx, ab)).2 i) =
          ∏ i : Fin m,
            bernWeight (p₁.init.prob i (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
              (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (xx.1 i) *
            bernWeight (p₂.init.prob i (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
              (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (xx.2 i) := by
        intro xx
        have hterm : ∀ ab : Bool × Bool,
            (∏ i : Fin (m + 1),
              bernWeight (p₁.prob i (fun j => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
                (fun j => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) ((e (xx, ab)).1 i) *
              bernWeight (p₂.prob i (fun j => (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
                (fun j => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) ((e (xx, ab)).2 i)) =
            (∏ i : Fin m,
              bernWeight (p₁.init.prob i (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
                (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (xx.1 i) *
              bernWeight (p₂.init.prob i (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
                (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (xx.2 i)) *
            (bernWeight (p₁.prob (Fin.last m) xx.1 (fun j => xx.1 j && xx.2 j)) ab.1 *
             bernWeight (p₂.prob (Fin.last m) xx.2 (fun j => xx.1 j && xx.2 j)) ab.2) := by
          intro ab
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have h1 : (fun j : Fin i.1 => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩) =
                fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ := by
              funext j; dsimp only [e]
              exact Fin.snoc_castSucc (α := fun _ => Bool) ab.1 xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩
            have h2 : (fun j : Fin i.1 => (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩) =
                fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩ := by
              funext j; dsimp only [e]
              exact Fin.snoc_castSucc (α := fun _ => Bool) ab.2 xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩
            have h1' : (e (xx, ab)).1 i.castSucc = xx.1 i := by
              dsimp only [e]; exact Fin.snoc_castSucc (α := fun _ => Bool) ab.1 xx.1 i
            have h2' : (e (xx, ab)).2 i.castSucc = xx.2 i := by
              dsimp only [e]; exact Fin.snoc_castSucc (α := fun _ => Bool) ab.2 xx.2 i
            have hy : (fun j : Fin i.1 => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ &&
                (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩) =
                fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩ := by
              funext j; rw [congrFun h1 j, congrFun h2 j]
            exact congrArg₂ (· * ·)
              (congrArg₂ bernWeight (congrArg₂ (p₁.prob i.castSucc) h1 hy) h1')
              (congrArg₂ bernWeight (congrArg₂ (p₂.prob i.castSucc) h2 hy) h2')
          · have h1 : (fun j : Fin (Fin.last m).1 => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.1 := by
              funext j; dsimp only [e]
              exact Fin.snoc_castSucc (α := fun _ => Bool) ab.1 xx.1 j
            have h2 : (fun j : Fin (Fin.last m).1 => (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.2 := by
              funext j; dsimp only [e]
              exact Fin.snoc_castSucc (α := fun _ => Bool) ab.2 xx.2 j
            have hy : (fun j : Fin (Fin.last m).1 => (e (xx, ab)).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ &&
                (e (xx, ab)).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = fun j => xx.1 j && xx.2 j := by
              funext j; rw [congrFun h1 j, congrFun h2 j]
            have h1' : (e (xx, ab)).1 (Fin.last m) = ab.1 := by
              dsimp only [e]; exact Fin.snoc_last (α := fun _ => Bool) ab.1 xx.1
            have h2' : (e (xx, ab)).2 (Fin.last m) = ab.2 := by
              dsimp only [e]; exact Fin.snoc_last (α := fun _ => Bool) ab.2 xx.2
            rw [h1, h2, hy, h1', h2']; rfl
        simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.mul_sum, bernWeight_sum, mul_one, bernWeight_sum, mul_one]
      simp_rw [hinner]
      exact ih p₁.init p₂.init

/-- Behavioral forward rate `(1/n) ∑_i E[X_{2,i} h(A_i)]` where `A_i = P(X_{1,i} = 1 | X_2^{<i}, Y^{<i})`. -/
noncomputable def behavioralRate1 {n : ℕ} (p₁ p₂ : BehavioralStrategy n) : ℝ :=
  let J := behavioralJoint p₁ p₂
  (1 / (n : ℝ)) * ∑ i : Fin n,
    let Ufn : (Fin n → Bool) × (Fin n → Bool) → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun xx =>
      (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
    ∑ u : (Fin i.1 → Bool) × (Fin i.1 → Bool),
      let wu := (J.map Ufn).pmf u
      let pX2u := (J.map (fun xx => (xx.2 i, Ufn xx))).pmf (true, u)
      let A := if wu = 0 then 0 else (J.map (fun xx => (xx.1 i, Ufn xx))).pmf (true, u) / wu
      pX2u * binaryEntropy A

/-- Behavioral reverse rate `(1/n) ∑_i E[X_{1,i} h(B_i)]` where `B_i = P(X_{2,i} = 1 | X_1^{<i}, Y^{<i})`. -/
noncomputable def behavioralRate2 {n : ℕ} (p₁ p₂ : BehavioralStrategy n) : ℝ :=
  let J := behavioralJoint p₁ p₂
  (1 / (n : ℝ)) * ∑ i : Fin n,
    let Vfn : (Fin n → Bool) × (Fin n → Bool) → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun xx =>
      (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
    ∑ v : (Fin i.1 → Bool) × (Fin i.1 → Bool),
      let wv := (J.map Vfn).pmf v
      let pX1v := (J.map (fun xx => (xx.1 i, Vfn xx))).pmf (true, v)
      let B := if wv = 0 then 0 else (J.map (fun xx => (xx.2 i, Vfn xx))).pmf (true, v) / wv
      pX1v * binaryEntropy B

/-- Past inputs `x^{<i}` reconstructed from a deterministic strategy `s : DetStrategy n` and
past outputs `yh : Fin i → Bool`. -/
def detPastX {n : ℕ} (s : DetStrategy n) (i : Fin n) (yh : Fin i.1 → Bool) : Fin i.1 → Bool :=
  fun j => s ⟨j.1, Nat.lt_trans j.2 i.2⟩ (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩)

private lemma sum_fun_prod_bool {α : Type*} [Fintype α] [DecidableEq α] (g : α → Bool → ℝ) :
    (∑ f : α → Bool, ∏ a : α, g a (f a)) = ∏ a : α, ∑ b : Bool, g a b :=
  (Fintype.prod_sum g).symm

/-- Kuhn's mixed distribution over `DetStrategy n` realizing behavioral strategy `p`. -/
def kuhnMixedDist {n : ℕ} (p : BehavioralStrategy n) : ProbDist (DetStrategy n) where
  pmf := fun s =>
    ∏ i : Fin n, ∏ yh : Fin i.1 → Bool,
      bernWeight (p.prob i (detPastX s i yh) yh) (s i yh)
  nonneg := fun s => Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun yh _ =>
    bernWeight_nonneg (p.nonneg _ _ _) (p.le_one _ _ _) _
  sum_one := by
    induction n with
    | zero =>
      have huniq : ∀ s : DetStrategy 0, s = fun i => Fin.elim0 i := by
        intro s; funext i; exact Fin.elim0 i
      rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
      · simp
      · intro s _ hs; exact absurd (huniq s) hs
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      -- Split `DetStrategy (m + 1) ≃ DetStrategy m × ((Fin m → Bool) → Bool)`:
      let e : DetStrategy m × ((Fin m → Bool) → Bool) ≃ DetStrategy (m + 1) :=
        { toFun := fun sf i => Fin.lastCases sf.2 (fun j => sf.1 j) i
          invFun := fun s => (fun j => s j.castSucc, s (Fin.last m))
          left_inv := fun ⟨s, f⟩ => by
            apply Prod.ext
            · funext j; simp [Fin.lastCases_castSucc]
            · simp [Fin.lastCases_last]
          right_inv := fun s => by
            funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
              simp [Fin.lastCases_last, Fin.lastCases_castSucc] }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hinner : ∀ s : DetStrategy m,
          ∑ f : (Fin m → Bool) → Bool,
            (∏ i : Fin (m + 1), ∏ yh : Fin i.1 → Bool,
              bernWeight (p.prob i (detPastX (e (s, f)) i yh) yh) (e (s, f) i yh)) =
          ∏ i : Fin m, ∏ yh : Fin i.1 → Bool,
            bernWeight (p.init.prob i (detPastX s i yh) yh) (s i yh) := by
        intro s
        have hterm : ∀ f : (Fin m → Bool) → Bool,
            (∏ i : Fin (m + 1), ∏ yh : Fin i.1 → Bool,
              bernWeight (p.prob i (detPastX (e (s, f)) i yh) yh) (e (s, f) i yh)) =
            (∏ i : Fin m, ∏ yh : Fin i.1 → Bool,
              bernWeight (p.init.prob i (detPastX s i yh) yh) (s i yh)) *
            (∏ yh : Fin m → Bool,
              bernWeight (p.prob (Fin.last m) (detPastX (e (s, f)) (Fin.last m) yh) yh) (f yh)) := by
          intro f
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun yh _ => ?_
            have hs_eq : e (s, f) i.castSucc yh = s i yh := by simp [e, Fin.lastCases_castSucc]
            have hpast : detPastX (e (s, f)) i.castSucc yh = detPastX s i yh := by
              funext j; unfold detPastX
              show Fin.lastCases (motive := fun k : Fin (m + 1) => (Fin k.1 → Bool) → Bool) f (fun t => s t)
                (⟨j.1, Nat.lt_trans j.2 i.2⟩ : Fin m).castSucc (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩) = _
              rw [Fin.lastCases_castSucc]; rfl
            rw [hs_eq, hpast]; rfl
          · refine Finset.prod_congr rfl fun yh _ => ?_
            simp [e, Fin.lastCases_last]
        have hpast_indep : ∀ f : (Fin m → Bool) → Bool, ∀ yh : Fin m → Bool,
            detPastX (e (s, f)) (Fin.last m) yh =
              fun j : Fin m => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩) := by
          intro f yh; funext j; unfold detPastX
          show Fin.lastCases (motive := fun k : Fin (m + 1) => (Fin k.1 → Bool) → Bool) f (fun t => s t)
            j.castSucc (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩) = _
          rw [Fin.lastCases_castSucc]; rfl
        have hstep1 : (∑ f : (Fin m → Bool) → Bool,
            ∏ i : Fin (m + 1), ∏ yh : Fin i.1 → Bool,
              bernWeight (p.prob i (detPastX (e (s, f)) i yh) yh) (e (s, f) i yh)) =
            (∏ i : Fin m, ∏ yh : Fin i.1 → Bool,
              bernWeight (p.init.prob i (detPastX s i yh) yh) (s i yh)) *
            (∑ f : (Fin m → Bool) → Bool, ∏ yh : Fin m → Bool,
              bernWeight (p.prob (Fin.last m) (fun j => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩)) yh) (f yh)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hterm f]
          refine congrArg (_ * ·) (Finset.prod_congr rfl fun yh _ => ?_)
          rw [hpast_indep f yh]; rfl
        refine hstep1.trans ?_
        have hprod_sum := sum_fun_prod_bool (fun (yh : Fin m → Bool) (b : Bool) =>
          bernWeight (p.prob (Fin.last m) (fun j => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩)) yh) b)
        have hprod_one : (∏ yh : Fin m → Bool, ∑ b : Bool,
            bernWeight (p.prob (Fin.last m) (fun j => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩)) yh) b) = 1 :=
          Finset.prod_eq_one fun yh _ => bernWeight_sum _
        exact (congrArg (_ * ·) (hprod_sum.trans hprod_one)).trans (mul_one _)
      simp_rw [hinner]
      exact ih p.init

/-- Single-terminal Kuhn marginal: summing `kuhnMixedDist p` over all `s : DetStrategy n`
matching prescribed inputs `x i` along output history `y^{<i}` equals `∏ i, bernWeight (p.prob i x^{<i} y^{<i}) (x i)`. -/
lemma kuhnMixedDist_path_prob {n : ℕ} (p : BehavioralStrategy n) (x y : Fin n → Bool) :
    (∑ s : DetStrategy n,
      if ∀ i : Fin n, s i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x i then
        (kuhnMixedDist p).pmf s
      else 0) =
    ∏ i : Fin n, bernWeight (p.prob i (fun j => x ⟨j.1, Nat.lt_trans j.2 i.2⟩)
      (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (x i) := by
  induction n with
  | zero =>
    have huniq : ∀ s : DetStrategy 0, s = fun i => Fin.elim0 i := fun s => funext fun i => Fin.elim0 i
    rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
    · simp [kuhnMixedDist]
    · intro s _ hs; exact absurd (huniq s) hs
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    let e : DetStrategy m × ((Fin m → Bool) → Bool) ≃ DetStrategy (m + 1) :=
      { toFun := fun sf i => Fin.lastCases sf.2 (fun j => sf.1 j) i
        invFun := fun s => (fun j => s j.castSucc, s (Fin.last m))
        left_inv := fun ⟨s, f⟩ => by
          apply Prod.ext
          · funext j; simp [Fin.lastCases_castSucc]
          · simp [Fin.lastCases_last]
        right_inv := fun s => by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
            simp [Fin.lastCases_last, Fin.lastCases_castSucc] }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    let xinit : Fin m → Bool := fun j => x j.castSucc
    let yinit : Fin m → Bool := fun j => y j.castSucc
    have hcond : ∀ s f,
        (∀ i : Fin (m + 1), e (s, f) i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x i) ↔
        (∀ i : Fin m, s i (fun j => yinit ⟨j.1, Nat.lt_trans j.2 i.2⟩) = xinit i) ∧
          f yinit = x (Fin.last m) := by
      intro s f; constructor
      · intro h; refine ⟨fun i => ?_, ?_⟩
        · have hi := h i.castSucc; simpa [e, Fin.lastCases_castSucc, xinit, yinit] using hi
        · have hl := h (Fin.last m)
          have hy_last : (fun j : Fin (Fin.last m).1 => y ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = yinit := rfl
          rw [hy_last] at hl
          simpa [e, Fin.lastCases_last] using hl
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hy_last : (fun j : Fin (Fin.last m).1 => y ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = yinit := rfl
          rw [hy_last]
          simpa [e, Fin.lastCases_last] using h2
        · simpa [e, Fin.lastCases_castSucc, xinit, yinit] using h1 j
    have hinner : ∀ s : DetStrategy m,
        (∑ f : (Fin m → Bool) → Bool,
          if ∀ i : Fin (m + 1), e (s, f) i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x i then
            (kuhnMixedDist p).pmf (e (s, f))
          else 0) =
        (if ∀ i : Fin m, s i (fun j => yinit ⟨j.1, Nat.lt_trans j.2 i.2⟩) = xinit i then
          (kuhnMixedDist p.init).pmf s * bernWeight (p.prob (Fin.last m) xinit yinit) (x (Fin.last m))
         else 0) := by
      intro s
      by_cases hs : ∀ i : Fin m, s i (fun j => yinit ⟨j.1, Nat.lt_trans j.2 i.2⟩) = xinit i
      · simp only [hs, ↓reduceIte]
        have hterm : ∀ f : (Fin m → Bool) → Bool,
            (if ∀ i : Fin (m + 1), e (s, f) i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x i then
              (kuhnMixedDist p).pmf (e (s, f))
             else 0) =
            (kuhnMixedDist p.init).pmf s *
              (∏ yh : Fin m → Bool,
                (if yh = yinit then (if f yh = x (Fin.last m) then bernWeight (p.prob (Fin.last m) xinit yinit) (x (Fin.last m)) else 0)
                 else bernWeight (p.prob (Fin.last m) (fun j => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩)) yh) (f yh))) := by
          intro f
          simp only [hcond s f, hs, implies_true, true_and]
          by_cases hf : f yinit = x (Fin.last m)
          · simp only [hf, ↓reduceIte]
            dsimp only [kuhnMixedDist]
            rw [Fin.prod_univ_castSucc]
            refine congrArg₂ (fun a b : ℝ => a * b) ?_ ?_
            · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun yh _ => ?_
              have hs_eq : e (s, f) i.castSucc yh = s i yh := by simp [e, Fin.lastCases_castSucc]
              have hpast : detPastX (e (s, f)) i.castSucc yh = detPastX s i yh := by
                funext j; unfold detPastX
                show Fin.lastCases (motive := fun k : Fin (m + 1) => (Fin k.1 → Bool) → Bool) f (fun t => s t)
                  (⟨j.1, Nat.lt_trans j.2 i.2⟩ : Fin m).castSucc (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩) = _
                rw [Fin.lastCases_castSucc]; rfl
              rw [hs_eq, hpast]; rfl
            · refine Finset.prod_congr rfl fun yh _ => ?_
              have hpast : detPastX (e (s, f)) (Fin.last m) yh =
                  fun j : Fin m => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩) := by
                funext j; unfold detPastX
                show Fin.lastCases (motive := fun k : Fin (m + 1) => (Fin k.1 → Bool) → Bool) f (fun t => s t)
                  j.castSucc (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩) = _
                rw [Fin.lastCases_castSucc]; rfl
              rw [hpast]
              by_cases hyh : yh = yinit
              · subst hyh
                have he_last : e (s, f) (Fin.last m) yinit = f yinit := by
                  show Fin.lastCases (motive := fun k : Fin (m + 1) => (Fin k.1 → Bool) → Bool) f (fun t => s t) (Fin.last m) yinit = f yinit
                  rw [Fin.lastCases_last]
                have hx : (fun j : Fin m => s j (fun r => yinit ⟨r.1, Nat.lt_trans r.2 j.2⟩)) = xinit :=
                  funext hs
                simp only [↓reduceIte, hf, he_last, hx]
              · simp [hyh, e, Fin.lastCases_last]
          · simp only [hf, ↓reduceIte]
            have hz : (∏ yh : Fin m → Bool,
                if yh = yinit then (if f yh = x (Fin.last m) then bernWeight (p.prob (Fin.last m) xinit yinit) (x (Fin.last m)) else 0)
                else bernWeight (p.prob (Fin.last m) (fun j => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩)) yh) (f yh)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ yinit) (by rw [if_pos rfl, if_neg hf])
            rw [hz, mul_zero]
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        have hps := (Fintype.prod_sum (fun (yh : Fin m → Bool) (b : Bool) =>
          if yh = yinit then
            if b = x (Fin.last m) then bernWeight (p.prob (Fin.last m) xinit yinit) (x (Fin.last m)) else 0
          else bernWeight (p.prob (Fin.last m) (fun j => s j (fun r => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩)) yh) b)).symm
        rw [hps]
        rw [Finset.prod_eq_single yinit]
        · simp only [↓reduceIte, Fintype.sum_bool]
          cases x (Fin.last m) <;> simp
        · intro yh _ hyh; simp only [hyh, ↓reduceIte, bernWeight_sum]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hs, ↓reduceIte]
        refine Finset.sum_eq_zero fun f _ => ?_
        simp [hcond s f, hs]
    simp_rw [hinner]
    have hpull : (∑ s : DetStrategy m,
        if ∀ i : Fin m, s i (fun j => yinit ⟨j.1, Nat.lt_trans j.2 i.2⟩) = xinit i then
          (kuhnMixedDist p.init).pmf s * bernWeight (p.prob (Fin.last m) xinit yinit) (x (Fin.last m))
        else 0) =
      (∑ s : DetStrategy m,
        if ∀ i : Fin m, s i (fun j => yinit ⟨j.1, Nat.lt_trans j.2 i.2⟩) = xinit i then
          (kuhnMixedDist p.init).pmf s
        else 0) * bernWeight (p.prob (Fin.last m) xinit yinit) (x (Fin.last m)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hpull, ih p.init xinit yinit, Fin.prod_univ_castSucc]
    rfl

/-- **Kuhn's Equivalence**: Under independent mixed strategies
`P := prodDist (kuhnMixedDist p₁) (kuhnMixedDist p₂)`, the induced input law
`(stratX1 S₁ S₂, stratX2 S₁ S₂)` equals `behavioralJoint p₁ p₂`. -/
lemma kuhn_equivalence {n : ℕ} (p₁ p₂ : BehavioralStrategy n) :
    (prodDist (kuhnMixedDist p₁) (kuhnMixedDist p₂)).map (fun s => (stratX1 s.1 s.2, stratX2 s.1 s.2)) =
      behavioralJoint p₁ p₂ := by
  apply probDist_ext
  rintro ⟨x₁, x₂⟩
  let y : Fin n → Bool := fun i => x₁ i && x₂ i
  have hiff : ∀ s₁ s₂ : DetStrategy n,
      (stratX1 s₁ s₂, stratX2 s₁ s₂) = (x₁, x₂) ↔
      (∀ i : Fin n, s₁ i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₁ i) ∧
      (∀ i : Fin n, s₂ i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₂ i) := by
    intro s₁ s₂; constructor
    · intro h
      have h1 : stratX1 s₁ s₂ = x₁ := (Prod.mk.inj h).1
      have h2 : stratX2 s₁ s₂ = x₂ := (Prod.mk.inj h).2
      have hy : stratY s₁ s₂ = y := by
        funext i; rw [stratY_eq_and, h1, h2]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := congrFun h1 i; unfold stratX1 at this; rwa [hy] at this
      · have := congrFun h2 i; unfold stratX2 at this; rwa [hy] at this
    · rintro ⟨h1, h2⟩
      have hy : ∀ k (hk : k < n), stratRunY s₁ s₂ k hk = y ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          conv_lhs => unfold stratRunY
          have hhist : (fun j : Fin k => stratRunY s₁ s₂ j.1 (Nat.lt_trans j.2 hk)) =
              fun j : Fin k => y ⟨j.1, Nat.lt_trans j.2 hk⟩ :=
            funext fun j => ih j.1 j.2 (Nat.lt_trans j.2 hk)
          rw [hhist]
          exact congrArg₂ (· && ·) (h1 ⟨k, hk⟩) (h2 ⟨k, hk⟩)
      have hy' : stratY s₁ s₂ = y := funext fun i => hy i.1 i.2
      apply Prod.ext
      · funext i; unfold stratX1; rw [hy']; exact h1 i
      · funext i; unfold stratX2; rw [hy']; exact h2 i
  simp only [ProbDist.map, prodDist, Fintype.sum_prod_type]
  have hterm : ∀ s₁ s₂ : DetStrategy n,
      (if (stratX1 s₁ s₂, stratX2 s₁ s₂) = (x₁, x₂) then (kuhnMixedDist p₁).pmf s₁ * (kuhnMixedDist p₂).pmf s₂ else 0) =
      (if ∀ i : Fin n, s₁ i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₁ i then (kuhnMixedDist p₁).pmf s₁ else 0) *
      (if ∀ i : Fin n, s₂ i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₂ i then (kuhnMixedDist p₂).pmf s₂ else 0) := by
    intro s₁ s₂
    simp only [hiff s₁ s₂]
    by_cases a : ∀ i : Fin n, s₁ i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₁ i <;>
      by_cases b : ∀ i : Fin n, s₂ i (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₂ i <;>
      simp [a, b]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [kuhnMixedDist_path_prob p₁ x₁ y, kuhnMixedDist_path_prob p₂ x₂ y, ← Finset.prod_mul_distrib]
  rfl

/-! ### Section 2: Lemma 2 — Derived-Channel Rate Identity -/

/-- Rectangle factorization for deterministic strategies: `(X₂^{<i}, Y^{<i}) = (x₂h, yh)` factors
into a predicate on `s₁` alone and a predicate on `s₂` alone. -/
lemma strat_history_is_rectangle {n : ℕ} (i : Fin n)
    (x₂h yh : Fin i.1 → Bool) (s₁ s₂ : DetStrategy n) :
    ((fun j : Fin i.1 => stratX2 s₁ s₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = x₂h ∧
     (fun j : Fin i.1 => stratY s₁ s₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh) ↔
    (∀ t : Fin i.1, (s₁ ⟨t.1, Nat.lt_trans t.2 i.2⟩ (fun r : Fin t.1 => yh ⟨r.1, Nat.lt_trans r.2 t.2⟩) && x₂h t) = yh t) ∧
    (∀ t : Fin i.1, s₂ ⟨t.1, Nat.lt_trans t.2 i.2⟩ (fun r : Fin t.1 => yh ⟨r.1, Nat.lt_trans r.2 t.2⟩) = x₂h t) := by
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have hyt : stratY s₁ s₂ ⟨t.1, Nat.lt_trans t.2 i.2⟩ = yh t := congrFun hy t
      have hxt : stratX2 s₁ s₂ ⟨t.1, Nat.lt_trans t.2 i.2⟩ = x₂h t := congrFun hx t
      rw [stratY_eq_and, hxt] at hyt
      unfold stratX1 at hyt
      have hprev : (fun r : Fin t.1 => stratY s₁ s₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans t.2 i.2)⟩) =
          fun r : Fin t.1 => yh ⟨r.1, Nat.lt_trans r.2 t.2⟩ := funext fun r => congrFun hy ⟨r.1, Nat.lt_trans r.2 t.2⟩
      rwa [hprev] at hyt
    · have hxt : stratX2 s₁ s₂ ⟨t.1, Nat.lt_trans t.2 i.2⟩ = x₂h t := congrFun hx t
      unfold stratX2 at hxt
      have hprev : (fun r : Fin t.1 => stratY s₁ s₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans t.2 i.2)⟩) =
          fun r : Fin t.1 => yh ⟨r.1, Nat.lt_trans r.2 t.2⟩ := funext fun r => congrFun hy ⟨r.1, Nat.lt_trans r.2 t.2⟩
      rwa [hprev] at hxt
  · rintro ⟨h1, h2⟩
    have hy_all : ∀ k (hk : k < i.1), stratY s₁ s₂ ⟨k, Nat.lt_trans hk i.2⟩ = yh ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rw [stratY_eq_and]; unfold stratX1 stratX2
        have hprev : (fun r : Fin k => stratY s₁ s₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans hk i.2)⟩) =
            fun r : Fin k => yh ⟨r.1, Nat.lt_trans r.2 hk⟩ := funext fun r => ih r.1 r.2 (Nat.lt_trans r.2 hk)
        rw [hprev, h2 ⟨k, hk⟩, h1 ⟨k, hk⟩]
    refine ⟨funext fun t => ?_, funext fun t => hy_all t.1 t.2⟩
    unfold stratX2
    have hprev : (fun r : Fin t.1 => stratY s₁ s₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans t.2 i.2)⟩) =
        fun r : Fin t.1 => yh ⟨r.1, Nat.lt_trans r.2 t.2⟩ := funext fun r => hy_all r.1 (Nat.lt_trans r.2 t.2)
    rw [hprev]; exact h2 t

/-- **Lemma 2 (`lem:derived_rate`)**: Under Shannon's 1961 `n`-th derived-channel inner bound,
every behavioral `n`-step strategy pair `(p₁, p₂)` achieves `(behavioralRate1 p₁ p₂, behavioralRate2 p₁ p₂)`
in `twcCapacityRegion binaryMultiplyingChannel`. -/
theorem derived_channel_behavioral_achievable (H : ShannonDerivedChannelInnerBound)
    {n : ℕ} (hn : 0 < n) (p₁ p₂ : BehavioralStrategy n) :
    (behavioralRate1 p₁ p₂, behavioralRate2 p₁ p₂) ∈ twcCapacityRegion binaryMultiplyingChannel := by
  let P₁ := kuhnMixedDist p₁
  let P₂ := kuhnMixedDist p₂
  let P := prodDist P₁ P₂
  have hach := H.achievable n hn P₁ P₂
  -- Show `(1/n) I(S₁; Y^n | S₂) = behavioralRate1 p₁ p₂` and `(1/n) I(S₂; Y^n | S₁) = behavioralRate2 p₁ p₂`!
  -- First, `I(S₁; Y^n | S₂) = H(Y^n | S₂)` since `Y^n` is deterministic in `(S₁, S₂)`:
  have hI1 : condMutualInfo (P.map (fun s => (s.1, stratY s.1 s.2, s.2))) =
      condEntropy (P.map (fun s => (stratY s.1 s.2, s.2))) := by
    dsimp only [condMutualInfo, condEntropy, jointEntropy]
    simp only [probDist_map_comp]
    have h1 : shannonEntropy (P.map (fun s => (s.1, stratY s.1 s.2, s.2))) = shannonEntropy P := by
      let e : (DetStrategy n × DetStrategy n) × (Fin n → Bool) ≃ DetStrategy n × (Fin n → Bool) × DetStrategy n :=
        { toFun := fun t => (t.1.1, (t.2, t.1.2))
          invFun := fun t => ((t.1, t.2.2), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have : P.map (fun s => (s.1, stratY s.1 s.2, s.2)) = (P.map (fun s => (s, stratY s.1 s.2))).map e := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropy_map_equiv e, shannonEntropy_map_det]
    have h2 : P.map ((fun t : DetStrategy n × (Fin n → Bool) × DetStrategy n => (t.1, t.2.2)) ∘
        fun s => (s.1, stratY s.1 s.2, s.2)) = P := by
      apply probDist_ext; intro s; simp [ProbDist.map]
    have h3 : (P.map (fun s => (stratY s.1 s.2, s.2))).snd = P.map Prod.snd := by
      apply probDist_ext; intro s₂
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (stratY s.1 s.2)]
      · split_ifs with a b <;> simp_all
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 : P.map ((fun t : DetStrategy n × (Fin n → Bool) × DetStrategy n => (t.2.1, t.2.2)) ∘
        fun s => (s.1, stratY s.1 s.2, s.2)) = P.map (fun s => (stratY s.1 s.2, s.2)) := rfl
    have h5 : P.map ((fun t : DetStrategy n × (Fin n → Bool) × DetStrategy n => t.2.2) ∘
        fun s => (s.1, stratY s.1 s.2, s.2)) = P.map Prod.snd := rfl
    rw [h1, h2, h3, h4, h5]; ring
  -- Similarly `I(S₂; Y^n | S₁) = H(Y^n | S₁)`:
  have hI2 : condMutualInfo (P.map (fun s => (s.2, stratY s.1 s.2, s.1))) =
      condEntropy (P.map (fun s => (stratY s.1 s.2, s.1))) := by
    dsimp only [condMutualInfo, condEntropy, jointEntropy]
    simp only [probDist_map_comp]
    have h1 : shannonEntropy (P.map (fun s => (s.2, stratY s.1 s.2, s.1))) = shannonEntropy P := by
      let e : (DetStrategy n × DetStrategy n) × (Fin n → Bool) ≃ DetStrategy n × (Fin n → Bool) × DetStrategy n :=
        { toFun := fun t => (t.1.2, (t.2, t.1.1))
          invFun := fun t => ((t.2.2, t.1), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have : P.map (fun s => (s.2, stratY s.1 s.2, s.1)) = (P.map (fun s => (s, stratY s.1 s.2))).map e := by
        rw [probDist_map_comp]; rfl
      rw [this, shannonEntropy_map_equiv e, shannonEntropy_map_det]
    have h2 : shannonEntropy (P.map ((fun t : DetStrategy n × (Fin n → Bool) × DetStrategy n => (t.1, t.2.2)) ∘
        fun s => (s.2, stratY s.1 s.2, s.1))) = shannonEntropy P := by
      have : P.map ((fun t : DetStrategy n × (Fin n → Bool) × DetStrategy n => (t.1, t.2.2)) ∘
          fun s => (s.2, stratY s.1 s.2, s.1)) = P.map (Equiv.prodComm _ _) := rfl
      rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
    have h3 : (P.map (fun s => (stratY s.1 s.2, s.1))).snd = P.map Prod.fst := by
      apply probDist_ext; intro s₁
      simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (stratY s.1 s.2)]
      · split_ifs with a b <;> simp_all
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h4 : P.map ((fun t : DetStrategy n × (Fin n → Bool) × DetStrategy n => (t.2.1, t.2.2)) ∘
        fun s => (s.2, stratY s.1 s.2, s.1)) = P.map (fun s => (stratY s.1 s.2, s.1)) := rfl
    have h5 : P.map ((fun t : DetStrategy n × (Fin n → Bool) × DetStrategy n => t.2.2) ∘
        fun s => (s.2, stratY s.1 s.2, s.1)) = P.map Prod.fst := rfl
    rw [h1, h2, h3, h4, h5]; ring
  -- Evaluate `H(Y^n | S₂) = ∑ i, E[X_{2,i} h(A_i)]` using `condEntropy_seq_chain_rule` and `strat_history_is_rectangle`!
  have hH1 : condEntropy (P.map (fun s => (stratY s.1 s.2, s.2))) =
      (n : ℝ) * behavioralRate1 p₁ p₂ := by
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [behavioralRate1]
    rw [← mul_assoc, mul_one_div_cancel hnr, one_mul]
    rw [condEntropy_seq_chain_rule P Prod.snd n (fun s => stratY s.1 s.2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [condEntropy_bool_eq_expect_binaryEntropy P (fun s => stratY s.1 s.2 i)
      (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2))]
    dsimp only
    let J := behavioralJoint p₁ p₂
    let Ufn_J : (Fin n → Bool) × (Fin n → Bool) → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun xx =>
      (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
    let Ufn_P : DetStrategy n × DetStrategy n → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun s =>
      (fun j => stratX2 s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
       fun j => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
    -- By Kuhn's equivalence, `J.map Ufn_J = P.map Ufn_P`, etc.!
    have hKuhn : P.map (fun s => (stratX1 s.1 s.2, stratX2 s.1 s.2)) = J := kuhn_equivalence p₁ p₂
    have hU_eq : J.map Ufn_J = P.map Ufn_P := by
      rw [← hKuhn, probDist_map_comp]; congr 1; funext s; apply Prod.ext
      · rfl
      · funext j; exact (stratY_eq_and s.1 s.2 _).symm
    have hX1U_eq : J.map (fun xx => (xx.1 i, Ufn_J xx)) = P.map (fun s => (stratX1 s.1 s.2 i, Ufn_P s)) := by
      rw [← hKuhn, probDist_map_comp]; congr 1; funext s; apply Prod.ext
      · rfl
      · apply Prod.ext; rfl; funext j; exact (stratY_eq_and s.1 s.2 _).symm
    have hX2U_eq : J.map (fun xx => (xx.2 i, Ufn_J xx)) = P.map (fun s => (stratX2 s.1 s.2 i, Ufn_P s)) := by
      rw [← hKuhn, probDist_map_comp]; congr 1; funext s; apply Prod.ext
      · rfl
      · apply Prod.ext; rfl; funext j; exact (stratY_eq_and s.1 s.2 _).symm
    -- Group `(yh, s₂)` by `u = (detPastX s₂ i yh, yh)`!
    let groupFn : (Fin i.1 → Bool) × DetStrategy n → (Fin i.1 → Bool) × (Fin i.1 → Bool) :=
      fun ys => (detPastX ys.2 i ys.1, ys.1)
    rw [← Finset.sum_fiberwise_of_maps_to (g := groupFn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    -- For each `(yh, s₂)` in the fiber of `u = (x₂h, yh)`, either `s₂ i yh = false` (contributing `0`)
    -- or `s₂ i yh = true` (where the conditional probability of `Y_i = true` equals `A(u)`!).
    have hfiber : ∀ ys : (Fin i.1 → Bool) × DetStrategy n,
        groupFn ys = u →
        (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2))).pmf ys *
          binaryEntropy
            (if (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2))).pmf ys = 0 then 0
             else (P.map (fun s => (stratY s.1 s.2 i, (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2)))).pmf (true, ys) /
               (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2))).pmf ys) =
        (if ys.2 i ys.1 = true then
          (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2))).pmf ys
         else 0) *
          binaryEntropy (if (P.map Ufn_P).pmf u = 0 then 0 else (P.map (fun s => (stratX1 s.1 s.2 i, Ufn_P s))).pmf (true, u) / (P.map Ufn_P).pmf u) := by
      rintro ⟨yh, s₂⟩ hgrp
      have hyh_eq : yh = u.2 := (Prod.mk.inj hgrp).2
      have hx2h_eq : detPastX s₂ i yh = u.1 := (Prod.mk.inj hgrp).1
      -- Rectangle factorization!
      let Pred1 : DetStrategy n → Prop := fun s₁ =>
        ∀ t : Fin i.1, (s₁ ⟨t.1, Nat.lt_trans t.2 i.2⟩ (fun r : Fin t.1 => u.2 ⟨r.1, Nat.lt_trans r.2 t.2⟩) && u.1 t) = u.2 t
      let Pred2 : DetStrategy n → Prop := fun s₂' =>
        ∀ t : Fin i.1, s₂' ⟨t.1, Nat.lt_trans t.2 i.2⟩ (fun r : Fin t.1 => u.2 ⟨r.1, Nat.lt_trans r.2 t.2⟩) = u.1 t
      have hPred2_s2 : Pred2 s₂ := fun t => by
        have := congrFun hx2h_eq t; unfold detPastX at this; rwa [hyh_eq] at this
      have hrect : ∀ s₁ s₂', Ufn_P (s₁, s₂') = u ↔ Pred1 s₁ ∧ Pred2 s₂' := fun s₁ s₂' => by
        dsimp only [Ufn_P]; rw [Prod.mk.injEq]; exact strat_history_is_rectangle i u.1 u.2 s₁ s₂'
      have hrect_ys : ∀ s₁, (fun j : Fin i.1 => stratY s₁ s₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh ↔ Pred1 s₁ := fun s₁ => by
        constructor
        · intro hy
          have hx2 : (fun j : Fin i.1 => stratX2 s₁ s₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = u.1 := by
            funext j; unfold stratX2
            have hprev : (fun r : Fin j.1 => stratY s₁ s₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans j.2 i.2)⟩) =
                fun r : Fin j.1 => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩ := funext fun r => congrFun hy ⟨r.1, Nat.lt_trans r.2 j.2⟩
            rw [hprev]; exact congrFun hx2h_eq j
          exact ((hrect s₁ s₂).mp (Prod.ext hx2 (hy.trans hyh_eq))).1
        · intro h1
          exact ((Prod.mk.inj ((hrect s₁ s₂).mpr ⟨h1, hPred2_s2⟩)).2).trans hyh_eq.symm
      set A1 : ℝ := ∑ s₁ : DetStrategy n, if Pred1 s₁ then P₁.pmf s₁ else 0
      set B1 : ℝ := ∑ s₁ : DetStrategy n, if Pred1 s₁ ∧ s₁ i u.2 = true then P₁.pmf s₁ else 0
      set A2 : ℝ := ∑ s₂' : DetStrategy n, if Pred2 s₂' then P₂.pmf s₂' else 0
      have hpmf_ys : (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2))).pmf (yh, s₂) =
          A1 * P₂.pmf s₂ := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single s₂]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          simp only [Prod.mk.injEq, and_true, hrect_ys s₁]
          by_cases h1 : Pred1 s₁ <;> simp [h1]
        · intro s₂' _ hs₂'; exact Finset.sum_eq_zero fun s₁ _ => by simp [hs₂']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpmf_U : (P.map Ufn_P).pmf u = A1 * A2 := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        have : ∀ s₁ s₂', (if Ufn_P (s₁, s₂') = u then P₁.pmf s₁ * P₂.pmf s₂' else 0) =
            (if Pred1 s₁ then P₁.pmf s₁ else 0) * (if Pred2 s₂' then P₂.pmf s₂' else 0) := fun s₁ s₂' => by
          simp only [hrect s₁ s₂']; by_cases h1 : Pred1 s₁ <;> by_cases h2 : Pred2 s₂' <;> simp [h1, h2]
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, A1, A2]
      have hpmf_X1U : (P.map (fun s => (stratX1 s.1 s.2 i, Ufn_P s))).pmf (true, u) = B1 * A2 := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        have : ∀ s₁ s₂', (if (stratX1 s₁ s₂' i, Ufn_P (s₁, s₂')) = (true, u) then P₁.pmf s₁ * P₂.pmf s₂' else 0) =
            (if Pred1 s₁ ∧ s₁ i u.2 = true then P₁.pmf s₁ else 0) * (if Pred2 s₂' then P₂.pmf s₂' else 0) := by
          intro s₁ s₂'; simp only [Prod.mk.injEq, hrect s₁ s₂']
          by_cases h1 : Pred1 s₁ <;> by_cases h2 : Pred2 s₂'
          · have hyu : (fun j : Fin i.1 => stratY s₁ s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) = u.2 :=
              (Prod.mk.inj ((hrect s₁ s₂').mpr ⟨h1, h2⟩)).2
            have hx1 : stratX1 s₁ s₂' i = s₁ i u.2 := by unfold stratX1; rw [hyu]
            rw [hx1]; by_cases ha : s₁ i u.2 = true <;> simp [h1, h2, ha]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, B1, A2]
      have hpmf_Yys : (P.map (fun s => (stratY s.1 s.2 i, (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2)))).pmf (true, (yh, s₂)) =
          if s₂ i yh = true then B1 * P₂.pmf s₂ else 0 := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single s₂]
        · by_cases hs2 : s₂ i yh = true
          · simp only [hs2, ↓reduceIte, B1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s₁ _ => ?_
            simp only [Prod.mk.injEq, and_true, hrect_ys s₁]
            by_cases h1 : Pred1 s₁
            · have hy_eq : (fun j : Fin i.1 => stratY s₁ s₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh := (hrect_ys s₁).mpr h1
              have hY : stratY s₁ s₂ i = s₁ i u.2 := by
                rw [stratY_eq_and]; unfold stratX1 stratX2; rw [hy_eq, hs2, Bool.and_true, hyh_eq]
              rw [hY]; by_cases ha : s₁ i u.2 = true <;> simp [h1, ha]
            · simp [h1]
          · simp only [hs2, ↓reduceIte]
            refine Finset.sum_eq_zero fun s₁ _ => ?_
            simp only [Prod.mk.injEq, and_true, hrect_ys s₁]
            by_cases h1 : Pred1 s₁
            · have hy_eq : (fun j : Fin i.1 => stratY s₁ s₂ ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh := (hrect_ys s₁).mpr h1
              have hY : stratY s₁ s₂ i = false := by
                rw [stratY_eq_and]; unfold stratX2; rw [hy_eq]
                have hf : s₂ i yh = false := Bool.eq_false_iff.mpr hs2
                rw [hf, Bool.and_false]
              simp [hY]
            · simp [h1]
        · intro s₂' _ hs₂'; exact Finset.sum_eq_zero fun s₁ _ => by simp [hs₂']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [hpmf_ys, hpmf_U, hpmf_X1U, hpmf_Yys]
      by_cases hs2 : s₂ i yh = true
      · simp only [hs2, ↓reduceIte]
        by_cases hA1 : A1 = 0
        · simp [hA1]
        · by_cases hP2 : P₂.pmf s₂ = 0
          · simp [hP2]
          · have hA2_pos : 0 < A2 := by
              have hle : P₂.pmf s₂ ≤ A2 := by
                dsimp only [A2]
                calc P₂.pmf s₂ = (if Pred2 s₂ then P₂.pmf s₂ else 0) := by simp [hPred2_s2]
                  _ ≤ ∑ s₂' : DetStrategy n, if Pred2 s₂' then P₂.pmf s₂' else 0 :=
                      Finset.single_le_sum (f := fun s₂' => if Pred2 s₂' then P₂.pmf s₂' else 0)
                        (fun s₂' _ => by split_ifs; exact P₂.nonneg _; exact le_rfl) (Finset.mem_univ s₂)
              have hp2_pos : 0 < P₂.pmf s₂ := lt_of_le_of_ne (P₂.nonneg _) (Ne.symm hP2)
              linarith
            have hne1 : A1 * P₂.pmf s₂ ≠ 0 := mul_ne_zero hA1 hP2
            have hne2 : A1 * A2 ≠ 0 := mul_ne_zero hA1 hA2_pos.ne'
            simp only [hne1, hne2, ↓reduceIte]
            rw [mul_div_mul_right _ _ hP2, mul_div_mul_right _ _ hA2_pos.ne']
      · simp [hs2, binaryEntropy_zero]
    rw [Finset.sum_congr rfl fun ys hys => hfiber ys (Finset.mem_filter.mp hys).2]
    rw [← Finset.sum_mul, hU_eq, hX1U_eq, hX2U_eq]
    congr 1
    -- Show `∑_{groupFn ys = u} (if ys.2 i ys.1 = true then P(Y^{<i} = ys.1, S₂ = ys.2) else 0) = P(X₂_i = true, U = u)`!
    have hrew : (∑ ys ∈ Finset.filter (fun ys => groupFn ys = u) Finset.univ,
        if ys.2 i ys.1 = true then
          (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2))).pmf ys
        else 0) =
      ∑ ys ∈ Finset.filter (fun ys => groupFn ys = u) Finset.univ,
        ∑ s : DetStrategy n × DetStrategy n,
          if ys.2 i ys.1 = true ∧ (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2) = ys then P.pmf s else 0 := by
      refine Finset.sum_congr rfl fun ys _ => ?_
      by_cases h : ys.2 i ys.1 = true
      · rw [if_pos h]; simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hm : (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2) = ys
        · simp only [hm, h, and_self, ↓reduceIte]
        · simp only [hm, and_false, ↓reduceIte]
      · rw [if_neg h]
        exact (Finset.sum_eq_zero fun s _ => if_neg (fun h' => h h'.1)).symm
    rw [hrew, Finset.sum_comm]
    simp only [ProbDist.map]
    refine Finset.sum_congr rfl fun s _ => ?_
    let ys0 : (Fin i.1 → Bool) × DetStrategy n := (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.2)
    have hgrp0 : groupFn ys0 = Ufn_P s := by
      apply Prod.ext
      · funext j; rfl
      · rfl
    by_cases hU : Ufn_P s = u
    · have hmem0 : ys0 ∈ Finset.filter (fun ys => groupFn ys = u) Finset.univ := by
        simp [hgrp0, hU]
      rw [Finset.sum_eq_single ys0]
      · simp only [ys0, and_true, hU, Prod.mk.injEq]; rfl
      · intro ys _ hne; exact if_neg (fun h' => hne h'.2.symm)
      · intro h; exact absurd hmem0 h
    · rw [if_neg (by intro h; exact hU (Prod.mk.inj h).2)]
      refine Finset.sum_eq_zero fun ys hys => ?_
      have hgrp_ys : groupFn ys = u := (Finset.mem_filter.mp hys).2
      rw [if_neg]
      rintro ⟨_, heq⟩
      exact hU (hgrp0.symm.trans ((congrArg groupFn heq).trans hgrp_ys))
  -- Symmetrically `H(Y^n | S₁) = n * behavioralRate2 p₁ p₂`!
  -- Swap terminals 1 and 2 via `Prod.swap`!
  have hH2 : condEntropy (P.map (fun s => (stratY s.1 s.2, s.1))) =
      (n : ℝ) * behavioralRate2 p₁ p₂ := by
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [behavioralRate2]
    rw [← mul_assoc, mul_one_div_cancel hnr, one_mul]
    rw [condEntropy_seq_chain_rule P Prod.fst n (fun s => stratY s.1 s.2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [condEntropy_bool_eq_expect_binaryEntropy P (fun s => stratY s.1 s.2 i)
      (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1))]
    dsimp only
    let J := behavioralJoint p₁ p₂
    let Vfn_J : (Fin n → Bool) × (Fin n → Bool) → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun xx =>
      (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
    let Vfn_P : DetStrategy n × DetStrategy n → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun s =>
      (fun j => stratX1 s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
       fun j => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
    have hKuhn : P.map (fun s => (stratX1 s.1 s.2, stratX2 s.1 s.2)) = J := kuhn_equivalence p₁ p₂
    have hV_eq : J.map Vfn_J = P.map Vfn_P := by
      rw [← hKuhn, probDist_map_comp]; congr 1; funext s; apply Prod.ext
      · rfl
      · funext j; exact (stratY_eq_and s.1 s.2 _).symm
    have hX1V_eq : J.map (fun xx => (xx.1 i, Vfn_J xx)) = P.map (fun s => (stratX1 s.1 s.2 i, Vfn_P s)) := by
      rw [← hKuhn, probDist_map_comp]; congr 1; funext s; apply Prod.ext
      · rfl
      · apply Prod.ext; rfl; funext j; exact (stratY_eq_and s.1 s.2 _).symm
    have hX2V_eq : J.map (fun xx => (xx.2 i, Vfn_J xx)) = P.map (fun s => (stratX2 s.1 s.2 i, Vfn_P s)) := by
      rw [← hKuhn, probDist_map_comp]; congr 1; funext s; apply Prod.ext
      · rfl
      · apply Prod.ext; rfl; funext j; exact (stratY_eq_and s.1 s.2 _).symm
    -- Symmetric rectangle factorization (swap `s₁` and `s₂` in `strat_history_is_rectangle`)!
    have hstratY_swap : ∀ s₁ s₂ : DetStrategy n, stratY s₁ s₂ = stratY s₂ s₁ := by
      intro s₁ s₂; funext j
      have : ∀ k (hk : k < n), stratRunY s₁ s₂ k hk = stratRunY s₂ s₁ k hk := by
        intro k; induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          conv_lhs => unfold stratRunY
          conv_rhs => unfold stratRunY
          have hprev : (fun r : Fin k => stratRunY s₁ s₂ r.1 (Nat.lt_trans r.2 hk)) =
              fun r : Fin k => stratRunY s₂ s₁ r.1 (Nat.lt_trans r.2 hk) :=
            funext fun r => ih r.1 r.2 (Nat.lt_trans r.2 hk)
          rw [hprev, Bool.and_comm]
      exact this j.1 j.2
    let groupFn : (Fin i.1 → Bool) × DetStrategy n → (Fin i.1 → Bool) × (Fin i.1 → Bool) :=
      fun ys => (detPastX ys.2 i ys.1, ys.1)
    rw [← Finset.sum_fiberwise_of_maps_to (g := groupFn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfiber : ∀ ys : (Fin i.1 → Bool) × DetStrategy n,
        groupFn ys = v →
        (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1))).pmf ys *
          binaryEntropy
            (if (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1))).pmf ys = 0 then 0
             else (P.map (fun s => (stratY s.1 s.2 i, (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1)))).pmf (true, ys) /
               (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1))).pmf ys) =
        (if ys.2 i ys.1 = true then
          (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1))).pmf ys
         else 0) *
          binaryEntropy (if (P.map Vfn_P).pmf v = 0 then 0 else (P.map (fun s => (stratX2 s.1 s.2 i, Vfn_P s))).pmf (true, v) / (P.map Vfn_P).pmf v) := by
      rintro ⟨yh, s₁⟩ hgrp
      have hyh_eq : yh = v.2 := (Prod.mk.inj hgrp).2
      have hx1h_eq : detPastX s₁ i yh = v.1 := (Prod.mk.inj hgrp).1
      let Pred1 : DetStrategy n → Prop := fun s₁' =>
        ∀ t : Fin i.1, s₁' ⟨t.1, Nat.lt_trans t.2 i.2⟩ (fun r : Fin t.1 => v.2 ⟨r.1, Nat.lt_trans r.2 t.2⟩) = v.1 t
      let Pred2 : DetStrategy n → Prop := fun s₂' =>
        ∀ t : Fin i.1, (s₂' ⟨t.1, Nat.lt_trans t.2 i.2⟩ (fun r : Fin t.1 => v.2 ⟨r.1, Nat.lt_trans r.2 t.2⟩) && v.1 t) = v.2 t
      have hPred1_s1 : Pred1 s₁ := fun t => by
        have := congrFun hx1h_eq t; unfold detPastX at this; rwa [hyh_eq] at this
      have hrect : ∀ s₁' s₂', Vfn_P (s₁', s₂') = v ↔ Pred1 s₁' ∧ Pred2 s₂' := fun s₁' s₂' => by
        dsimp only [Vfn_P]; rw [Prod.mk.injEq]
        have hsw := strat_history_is_rectangle i v.1 v.2 s₂' s₁'
        have hx1 : (fun j : Fin i.1 => stratX1 s₁' s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) =
            fun j : Fin i.1 => stratX2 s₂' s₁' ⟨j.1, Nat.lt_trans j.2 i.2⟩ := by
          funext j; unfold stratX1 stratX2; simp_rw [hstratY_swap s₁' s₂']
        have hy1 : (fun j : Fin i.1 => stratY s₁' s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) =
            fun j : Fin i.1 => stratY s₂' s₁' ⟨j.1, Nat.lt_trans j.2 i.2⟩ := by
          funext j; rw [hstratY_swap s₁' s₂']
        rw [hx1, hy1, hsw, and_comm]
      have hrect_ys : ∀ s₂', (fun j : Fin i.1 => stratY s₁ s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh ↔ Pred2 s₂' := fun s₂' => by
        constructor
        · intro hy
          have hx1 : (fun j : Fin i.1 => stratX1 s₁ s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) = v.1 := by
            funext j; unfold stratX1
            have hprev : (fun r : Fin j.1 => stratY s₁ s₂' ⟨r.1, Nat.lt_trans r.2 (Nat.lt_trans j.2 i.2)⟩) =
                fun r : Fin j.1 => yh ⟨r.1, Nat.lt_trans r.2 j.2⟩ := funext fun r => congrFun hy ⟨r.1, Nat.lt_trans r.2 j.2⟩
            rw [hprev]; exact congrFun hx1h_eq j
          exact ((hrect s₁ s₂').mp (Prod.ext hx1 (hy.trans hyh_eq))).2
        · intro h2
          exact ((Prod.mk.inj ((hrect s₁ s₂').mpr ⟨hPred1_s1, h2⟩)).2).trans hyh_eq.symm
      set A1 : ℝ := ∑ s₁' : DetStrategy n, if Pred1 s₁' then P₁.pmf s₁' else 0
      set A2 : ℝ := ∑ s₂' : DetStrategy n, if Pred2 s₂' then P₂.pmf s₂' else 0
      set B2 : ℝ := ∑ s₂' : DetStrategy n, if Pred2 s₂' ∧ s₂' i v.2 = true then P₂.pmf s₂' else 0
      have hpmf_ys : (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1))).pmf (yh, s₁) =
          P₁.pmf s₁ * A2 := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₂' _ => ?_
          simp only [Prod.mk.injEq, and_true, hrect_ys s₂']
          by_cases h2 : Pred2 s₂' <;> simp [h2]
        · intro s₁' _ hs₁'; exact Finset.sum_eq_zero fun s₂' _ => by simp [hs₁']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpmf_V : (P.map Vfn_P).pmf v = A1 * A2 := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        have : ∀ s₁' s₂', (if Vfn_P (s₁', s₂') = v then P₁.pmf s₁' * P₂.pmf s₂' else 0) =
            (if Pred1 s₁' then P₁.pmf s₁' else 0) * (if Pred2 s₂' then P₂.pmf s₂' else 0) := fun s₁' s₂' => by
          simp only [hrect s₁' s₂']; by_cases h1 : Pred1 s₁' <;> by_cases h2 : Pred2 s₂' <;> simp [h1, h2]
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, A1, A2]
      have hpmf_X2V : (P.map (fun s => (stratX2 s.1 s.2 i, Vfn_P s))).pmf (true, v) = A1 * B2 := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        have : ∀ s₁' s₂', (if (stratX2 s₁' s₂' i, Vfn_P (s₁', s₂')) = (true, v) then P₁.pmf s₁' * P₂.pmf s₂' else 0) =
            (if Pred1 s₁' then P₁.pmf s₁' else 0) * (if Pred2 s₂' ∧ s₂' i v.2 = true then P₂.pmf s₂' else 0) := by
          intro s₁' s₂'; simp only [Prod.mk.injEq, hrect s₁' s₂']
          by_cases h1 : Pred1 s₁' <;> by_cases h2 : Pred2 s₂'
          · have hyv : (fun j : Fin i.1 => stratY s₁' s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) = v.2 :=
              (Prod.mk.inj ((hrect s₁' s₂').mpr ⟨h1, h2⟩)).2
            have hx2 : stratX2 s₁' s₂' i = s₂' i v.2 := by unfold stratX2; rw [hyv]
            rw [hx2]; by_cases hb : s₂' i v.2 = true <;> simp [h1, h2, hb]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, A1, B2]
      have hpmf_Yys : (P.map (fun s => (stratY s.1 s.2 i, (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1)))).pmf (true, (yh, s₁)) =
          if s₁ i yh = true then P₁.pmf s₁ * B2 else 0 := by
        simp only [ProbDist.map, P, prodDist, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s₁]
        · by_cases hs1 : s₁ i yh = true
          · simp only [hs1, ↓reduceIte, B2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₂' _ => ?_
            simp only [Prod.mk.injEq, and_true, hrect_ys s₂']
            by_cases h2 : Pred2 s₂'
            · have hy_eq : (fun j : Fin i.1 => stratY s₁ s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh := (hrect_ys s₂').mpr h2
              have hY : stratY s₁ s₂' i = s₂' i v.2 := by
                rw [stratY_eq_and]; unfold stratX1 stratX2; rw [hy_eq, hs1, Bool.true_and, hyh_eq]
              rw [hY]; by_cases hb : s₂' i v.2 = true <;> simp [h2, hb]
            · simp [h2]
          · simp only [hs1, ↓reduceIte]
            refine Finset.sum_eq_zero fun s₂' _ => ?_
            simp only [Prod.mk.injEq, and_true, hrect_ys s₂']
            by_cases h2 : Pred2 s₂'
            · have hy_eq : (fun j : Fin i.1 => stratY s₁ s₂' ⟨j.1, Nat.lt_trans j.2 i.2⟩) = yh := (hrect_ys s₂').mpr h2
              have hY : stratY s₁ s₂' i = false := by
                rw [stratY_eq_and]; unfold stratX1; rw [hy_eq]
                have hf : s₁ i yh = false := Bool.eq_false_iff.mpr hs1
                rw [hf, Bool.false_and]
              simp [hY]
            · simp [h2]
        · intro s₁' _ hs₁'; exact Finset.sum_eq_zero fun s₂' _ => by simp [hs₁']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [hpmf_ys, hpmf_V, hpmf_X2V, hpmf_Yys]
      by_cases hs1 : s₁ i yh = true
      · simp only [hs1, ↓reduceIte]
        by_cases hA2 : A2 = 0
        · simp [hA2]
        · by_cases hP1 : P₁.pmf s₁ = 0
          · simp [hP1]
          · have hA1_pos : 0 < A1 := by
              have hle : P₁.pmf s₁ ≤ A1 := by
                dsimp only [A1]
                calc P₁.pmf s₁ = (if Pred1 s₁ then P₁.pmf s₁ else 0) := by simp [hPred1_s1]
                  _ ≤ ∑ s₁' : DetStrategy n, if Pred1 s₁' then P₁.pmf s₁' else 0 :=
                      Finset.single_le_sum (f := fun s₁' => if Pred1 s₁' then P₁.pmf s₁' else 0)
                        (fun s₁' _ => by split_ifs; exact P₁.nonneg _; exact le_rfl) (Finset.mem_univ s₁)
              have hp1_pos : 0 < P₁.pmf s₁ := lt_of_le_of_ne (P₁.nonneg _) (Ne.symm hP1)
              linarith
            have hne1 : P₁.pmf s₁ * A2 ≠ 0 := mul_ne_zero hP1 hA2
            have hne2 : A1 * A2 ≠ 0 := mul_ne_zero hA1_pos.ne' hA2
            simp only [hne1, hne2, ↓reduceIte]
            rw [mul_div_mul_left _ _ hP1, mul_div_mul_left _ _ hA1_pos.ne']
      · simp [hs1, binaryEntropy_zero]
    rw [Finset.sum_congr rfl fun ys hys => hfiber ys (Finset.mem_filter.mp hys).2]
    rw [← Finset.sum_mul, hV_eq, hX1V_eq, hX2V_eq]
    congr 1
    have hrew : (∑ ys ∈ Finset.filter (fun ys => groupFn ys = v) Finset.univ,
        if ys.2 i ys.1 = true then
          (P.map (fun s => (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1))).pmf ys
        else 0) =
      ∑ ys ∈ Finset.filter (fun ys => groupFn ys = v) Finset.univ,
        ∑ s : DetStrategy n × DetStrategy n,
          if ys.2 i ys.1 = true ∧ (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1) = ys then P.pmf s else 0 := by
      refine Finset.sum_congr rfl fun ys _ => ?_
      by_cases h : ys.2 i ys.1 = true
      · rw [if_pos h]; simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hm : (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1) = ys
        · simp only [hm, h, and_self, ↓reduceIte]
        · simp only [hm, and_false, ↓reduceIte]
      · rw [if_neg h]
        exact (Finset.sum_eq_zero fun s _ => if_neg (fun h' => h h'.1)).symm
    rw [hrew, Finset.sum_comm]
    simp only [ProbDist.map]
    refine Finset.sum_congr rfl fun s _ => ?_
    let ys0 : (Fin i.1 → Bool) × DetStrategy n := (fun j : Fin i.1 => stratY s.1 s.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩, s.1)
    have hgrp0 : groupFn ys0 = Vfn_P s := by
      apply Prod.ext
      · funext j; rfl
      · rfl
    by_cases hV : Vfn_P s = v
    · have hmem0 : ys0 ∈ Finset.filter (fun ys => groupFn ys = v) Finset.univ := by
        simp [hgrp0, hV]
      rw [Finset.sum_eq_single ys0]
      · simp only [ys0, and_true, hV, Prod.mk.injEq]; rfl
      · intro ys _ hne; exact if_neg (fun h' => hne h'.2.symm)
      · intro h; exact absurd hmem0 h
    · rw [if_neg (by intro h; exact hV (Prod.mk.inj h).2)]
      refine Finset.sum_eq_zero fun ys hys => ?_
      have hgrp_ys : groupFn ys = v := (Finset.mem_filter.mp hys).2
      rw [if_neg]
      rintro ⟨_, heq⟩
      exact hV (hgrp0.symm.trans ((congrArg groupFn heq).trans hgrp_ys))
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp only [P] at hI1 hI2 hH1 hH2
  simp only [hI1, hI2, hH1, hH2, ← mul_assoc, one_div_mul_cancel hnr, one_mul] at hach
  exact hach

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
