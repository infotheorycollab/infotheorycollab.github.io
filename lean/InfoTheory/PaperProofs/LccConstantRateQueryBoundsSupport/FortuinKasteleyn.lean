import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Preliminaries
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.ProductInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Universal Pointwise BSC-to-BEC Domination via Fortuin–Kasteleyn Coupling (Theorem 1)

Formalizes Section 3 (`thm:fk`) of `paper/lcc-constant-rate-query-bounds/main.tex`:
- `posteriorBias`: `β(y) = E[(-1)^T | Y = y]` for a binary linear view `G = [g₁,…,gₘ]`
  observed through independent `BSC(α_j)` channels.
- `fk_all_zero_max` (Theorem 1, Part 1): `|β(y)| ≤ β(0)` for all `y ∈ 𝔽₂^m`.
- `fk_exact_identity` (Theorem 1, Part 2): `β(0) = P_FK[g_i ∈ span(G_A)]`.
- `fk_stochastic_domination` & `fk_bsc_to_bec` (Theorem 1, Part 3):
  `P_FK(E) ≤ P_{⊗ Bern(1 - b_j)}(E)` for every increasing event `E`, hence
  `|β(y)| ≤ P_{E ~ ⊗ Bern(b_j)}[g_i ∈ span(G_{[m]\E})]`.
- `fk_fractional_packing_bound` & `fk_uniform_packing_bound` (Theorem 1, Part 4):
  pointwise fractional blocker packing bound via Finner's inequality and uniform `exp(-w b_α^{m/w})`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

lemma zmod2_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [left; right] <;> rfl

/-- Sign character `(-1)^a ∈ {±1}` for `a : ZMod 2`. -/
def zmod2Sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [zmod2Sign, show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl
lemma zmod2Sign_one : zmod2Sign 1 = -1 := rfl
lemma zmod2Sign_sq (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  rcases ha with rfl | rfl <;> simp [zmod2Sign, show (1 : ZMod 2) ≠ 0 by decide]

/-- Dot product `⟨x, v⟩ ∈ ZMod 2`. -/
def dot2 {k : ℕ} (x v : Fin k → ZMod 2) : ZMod 2 := ∑ r : Fin k, x r * v r

lemma dot2_add_left {k : ℕ} (x y v : Fin k → ZMod 2) :
    dot2 (x + y) v = dot2 x v + dot2 y v := by
  simp [dot2, add_mul, Finset.sum_add_distrib]

lemma dot2_add_right {k : ℕ} (x u v : Fin k → ZMod 2) :
    dot2 x (u + v) = dot2 x u + dot2 x v := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

lemma dot2_zero_left {k : ℕ} (v : Fin k → ZMod 2) : dot2 0 v = 0 := by simp [dot2]
lemma dot2_zero_right {k : ℕ} (x : Fin k → ZMod 2) : dot2 x 0 = 0 := by simp [dot2]

/-- Character orthogonality over `𝔽₂^k`: `∑ x, (-1)^{⟨x, v⟩} = 2^k` if `v = 0`, else `0`. -/
lemma sum_zmod2Sign_dot2 {k : ℕ} (v : Fin k → ZMod 2) :
    ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x v) = if v = 0 then (2 : ℝ) ^ k else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [dot2_zero_right, zmod2Sign_zero, Fintype.card_pi, ZMod.card 2]
  · rw [if_neg hv]
    have hex : ∃ r : Fin k, v r ≠ 0 := by
      by_contra h; push_neg at h; exact hv (funext h)
    obtain ⟨r₀, hr₀⟩ := hex
    let e : Fin k → ZMod 2 := Pi.single r₀ 1
    have hdot : dot2 e v = 1 := by
      unfold dot2 e
      rw [Finset.sum_eq_single r₀]
      · simp [Pi.single_eq_same, zmod2_eq_one_of_ne_zero hr₀]
      · intro r _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hneg : ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x v) =
        -(∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x v)) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.addRight e)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Equiv.addRight, dot2_add_left, hdot, zmod2Sign_add, zmod2Sign_one]
    linarith

/-- Posterior bias `β(y) = E[(-1)^{⟨X, target⟩} | Y = y]` for `X ~ Unif(𝔽₂^k)` and
`Y_j = ⟨X, g_j⟩ ⊕ E_j` with independent `E_j ~ Bern(α_j)`. -/
noncomputable def posteriorBias {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (α : Fin m → ℝ) (y : Fin m → ZMod 2) : ℝ :=
  (∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
      ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (y j)) /
  (∑ x : Fin k → ZMod 2, ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (y j))

/-- Unnormalized Fortuin–Kasteleyn random-cluster weight on `A ⊆ Fin m`:
`w_FK(A) = (∏_{j ∈ A} (1 - b_j) / b_j) * 2^{-rank(G_A)}`. -/
noncomputable def fkWeight {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (b : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  (∏ j ∈ A, (1 - b j) / b j) *
    ((2 : ℝ) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (A : Set (Fin m)))))⁻¹

/-- Normalized Fortuin–Kasteleyn probability measure on `2^{[m]}`. -/
noncomputable def fkProb {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (b : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  fkWeight g b A / ∑ S : Finset (Fin m), fkWeight g b S

/-- Product Bernoulli measure on `2^{[m]}` retaining `j` independently with probability `q_j`. -/
def prodBernProb {m : ℕ} (q : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  ∏ j : Fin m, if j ∈ A then q j else 1 - q j

/-- An erasure blocker of `M([m], e)` is `B ⊆ Fin m` such that `target ∉ span(G_{[m] \ B})`. -/
def IsBlocker {m k : ℕ} (g : Fin m → (Fin k → ZMod 2)) (target : Fin k → ZMod 2)
    (B : Finset (Fin m)) : Prop :=
  ¬ InColumnSpan g target (Finset.univ \ B)

set_option maxHeartbeats 400000 in
/-- **Theorem 1, Part 1 (All-zero maximality):** `|β(y)| ≤ β(0)` for every `y ∈ 𝔽₂^m`. -/
theorem fk_all_zero_max {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (α : Fin m → ℝ)
    (hα0 : ∀ j, 0 < α j) (hα1 : ∀ j, α j < 1 / 2) (y : Fin m → ZMod 2) :
    |posteriorBias g target α y| ≤ posteriorBias g target α 0 := by
  have hbsc_pos : ∀ j a b, 0 < bscKernel (α j) a b := fun j a b => by
    unfold bscKernel; split_ifs <;> linarith [hα0 j, hα1 j]
  have hden_pos : ∀ z : Fin m → ZMod 2,
      0 < ∑ x : Fin k → ZMod 2, ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (z j) := fun z =>
    Finset.sum_pos (fun x _ => Finset.prod_pos fun j _ => hbsc_pos j _ _) Finset.univ_nonempty
  -- Case 1: target ∉ span(G) → β(z) = 0 for all z
  by_cases hspan : InColumnSpan g target Finset.univ
  swap
  · have hzero : ∀ z : Fin m → ZMod 2, posteriorBias g target α z = 0 := by
      intro z
      unfold posteriorBias
      rw [div_eq_zero_iff]
      left
      rw [inColumnSpan_iff_forall_ortho] at hspan
      push_neg at hspan
      obtain ⟨u, hu_ortho, hu_target⟩ := hspan
      have hu1 : dot2 u target = 1 := zmod2_eq_one_of_ne_zero hu_target
      have hneg : ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
            ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (z j) =
          -(∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
            ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (z j)) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight u)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.coe_addRight, dot2_add_left, hu1, zmod2Sign_add, zmod2Sign_one]
        have hprod : (∏ j : Fin m, bscKernel (α j) (dot2 x (g j) + dot2 u (g j)) (z j)) =
            ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (z j) :=
          Finset.prod_congr rfl fun j _ => by
            have h0 : dot2 u (g j) = 0 := hu_ortho j (Finset.mem_univ j)
            rw [h0, add_zero]
        rw [hprod]; ring
      linarith
    rw [hzero y, hzero 0, abs_zero]
  -- Case 2: target = 0 → β(z) = 1 for all z
  by_cases ht0 : target = 0
  · subst ht0
    have hone : ∀ z : Fin m → ZMod 2, posteriorBias g 0 α z = 1 := by
      intro z
      unfold posteriorBias
      have hnum : ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x 0) *
            ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (z j) =
          ∑ x : Fin k → ZMod 2, ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (z j) :=
        Finset.sum_congr rfl fun x _ => by simp [dot2_zero_right, zmod2Sign_zero]
      rw [hnum, div_self (hden_pos z).ne']
    rw [hone y, hone 0, abs_one]
  -- Case 3: 0 ≠ target ∈ span(G). First prove β(z) ≤ β(0) for ALL z ∈ 𝔽₂^m!
  have hle0 : ∀ z : Fin m → ZMod 2, posteriorBias g target α z ≤ posteriorBias g target α 0 := by
    intro z
    let b : Fin m → ℝ := fun j => α j / (1 - α j)
    have hb0 : ∀ j, 0 < b j := fun j => div_pos (hα0 j) (by linarith [hα1 j])
    have hb1 : ∀ j, b j < 1 := fun j => (div_lt_one (by linarith [hα1 j])).mpr (by linarith [hα1 j])
    let J : Fin m → ℝ := fun j => (1 / 2 : ℝ) * Real.log (1 / b j)
    have hJpos : ∀ j, 0 < J j := fun j =>
      mul_pos (by norm_num) (Real.log_pos ((one_lt_div (hb0 j)).mpr (hb1 j)))
    -- Express bscKernel (α j) a c = √(α_j (1 - α_j)) * exp(J_j * zmod2Sign c * zmod2Sign a)
    let Cj : Fin m → ℝ := fun j => Real.sqrt (α j * (1 - α j))
    have hCj_pos : ∀ j, 0 < Cj j := fun j => Real.sqrt_pos.mpr (mul_pos (hα0 j) (by linarith [hα1 j]))
    have hbsc_exp : ∀ j (a c : ZMod 2),
        bscKernel (α j) a c = Cj j * Real.exp (J j * zmod2Sign c * zmod2Sign a) := by
      intro j a c
      have h1a : 0 < 1 - α j := by linarith [hα1 j]
      have hsq_pos : 0 < Real.sqrt (1 / b j) := Real.sqrt_pos.mpr (div_pos one_pos (hb0 j))
      have hexpJ : Real.exp (J j) = Real.sqrt ((1 - α j) / α j) := by
        dsimp [J, b]
        rw [one_div_div, mul_comm, Real.exp_mul, Real.exp_log (div_pos h1a (hα0 j)),
            Real.sqrt_eq_rpow]
      have hexpNegJ : Real.exp (-J j) = Real.sqrt (α j / (1 - α j)) := by
        rw [Real.exp_neg, hexpJ, ← Real.sqrt_inv, inv_div]
      unfold bscKernel
      have hcases : (c = a → zmod2Sign c * zmod2Sign a = 1) ∧
          (c ≠ a → zmod2Sign c * zmod2Sign a = -1) := by
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
        have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [left; right] <;> rfl
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
          simp [zmod2Sign, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
      split_ifs with heq
      · rw [mul_assoc, hcases.1 heq, mul_one, hexpJ]
        dsimp [Cj]
        rw [← Real.sqrt_mul (mul_pos (hα0 j) h1a).le]
        have heq1 : α j * (1 - α j) * ((1 - α j) / α j) = (1 - α j) ^ 2 := by
          field_simp [(hα0 j).ne']
        rw [heq1, Real.sqrt_sq h1a.le]
      · rw [mul_assoc, hcases.2 heq, mul_neg_one, hexpNegJ]
        dsimp [Cj]
        rw [← Real.sqrt_mul (mul_pos (hα0 j) h1a).le]
        have heq1 : α j * (1 - α j) * (α j / (1 - α j)) = (α j) ^ 2 := by
          field_simp [h1a.ne']
        rw [heq1, Real.sqrt_sq (hα0 j).le]
    let μ : (Fin m → ZMod 2) → (Fin k → ZMod 2) → ℝ := fun z' x =>
      ∏ j : Fin m, Real.exp (J j * zmod2Sign (z' j) * zmod2Sign (dot2 x (g j)))
    have hμ_pos : ∀ z' x, 0 < μ z' x := fun z' x => Finset.prod_pos fun j _ => Real.exp_pos _
    have hbias_μ : ∀ z', posteriorBias g target α z' =
        (∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) * μ z' x) /
        (∑ x : Fin k → ZMod 2, μ z' x) := by
      intro z'
      unfold posteriorBias
      set C := ∏ j : Fin m, Cj j
      have hC_pos : 0 < C := Finset.prod_pos fun j _ => hCj_pos j
      have hprod_eq : ∀ x, ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) (z' j) = C * μ z' x := by
        intro x
        dsimp [C, μ]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => hbsc_exp j _ _
      simp_rw [hprod_eq]
      have h1 : ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) * (C * μ z' x) =
          C * ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) * μ z' x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : ∑ x : Fin k → ZMod 2, C * μ z' x = C * ∑ x : Fin k → ZMod 2, μ z' x :=
        (Finset.mul_sum _ _ _).symm
      rw [h1, h2, mul_div_mul_left _ _ hC_pos.ne']
    rw [hbias_μ z, hbias_μ 0]
    have hd1 : 0 < ∑ x : Fin k → ZMod 2, μ z x :=
      Finset.sum_pos (fun x _ => hμ_pos z x) Finset.univ_nonempty
    have hd2 : 0 < ∑ x : Fin k → ZMod 2, μ 0 x :=
      Finset.sum_pos (fun x _ => hμ_pos 0 x) Finset.univ_nonempty
    rw [div_le_div_iff₀ hd1 hd2]
    -- Show Δ := ∑ x, ∑ x', (zmod2Sign(dot x' target) - zmod2Sign(dot x target)) * μ z x * μ 0 x' ≥ 0
    suffices hΔ : 0 ≤ ∑ x : Fin k → ZMod 2, ∑ x' : Fin k → ZMod 2,
        (zmod2Sign (dot2 x' target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 x') by
      have hexp : ∑ x : Fin k → ZMod 2, ∑ x' : Fin k → ZMod 2,
          (zmod2Sign (dot2 x' target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 x') =
          (∑ x' : Fin k → ZMod 2, zmod2Sign (dot2 x' target) * μ 0 x') * (∑ x : Fin k → ZMod 2, μ z x) -
          (∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) * μ z x) * (∑ x' : Fin k → ZMod 2, μ 0 x') := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => by ring
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
      linarith
    -- Re-index x' = x + u, then swap sum to ∑ u, ∑ x
    have hreindex : ∑ x : Fin k → ZMod 2, ∑ x' : Fin k → ZMod 2,
        (zmod2Sign (dot2 x' target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 x') =
        ∑ u : Fin k → ZMod 2, ∑ x : Fin k → ZMod 2,
          (zmod2Sign (dot2 (x + u) target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 (x + u)) := by
      have h1 : ∀ x : Fin k → ZMod 2,
          ∑ x' : Fin k → ZMod 2,
            (zmod2Sign (dot2 x' target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 x') =
          ∑ u : Fin k → ZMod 2,
            (zmod2Sign (dot2 (x + u) target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 (x + u)) := fun x =>
        (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm
      simp_rw [h1]
      rw [Finset.sum_comm]
    rw [hreindex]
    refine Finset.sum_nonneg fun u _ => ?_
    by_cases hu0 : dot2 u target = 0
    · -- For dot2 u target = 0, every term is 0
      have h0 : ∀ x, zmod2Sign (dot2 (x + u) target) - zmod2Sign (dot2 x target) = 0 := fun x => by
        rw [dot2_add_left, hu0, add_zero, sub_self]
      simp [h0]
    · -- For dot2 u target = 1, change variable w = x + u (so x = w + u)
      have hu1 : dot2 u target = 1 := zmod2_eq_one_of_ne_zero hu0
      let A : Finset (Fin m) := Finset.univ.filter (fun j => dot2 u (g j) = z j)
      have hterm : ∀ w : Fin k → ZMod 2,
          (zmod2Sign (dot2 ((w + u) + u) target) - zmod2Sign (dot2 (w + u) target)) *
            (μ z (w + u) * μ 0 ((w + u) + u)) =
          2 * zmod2Sign (dot2 w target) *
            ∏ j ∈ A, Real.exp (2 * J j * zmod2Sign (dot2 w (g j))) := by
        intro w
        have hwu : (w + u) + u = w := by
          funext r; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
        rw [hwu, dot2_add_left, hu1, zmod2Sign_add, zmod2Sign_one]
        have hdiff : zmod2Sign (dot2 w target) - zmod2Sign (dot2 w target) * (-1) =
            2 * zmod2Sign (dot2 w target) := by ring
        rw [hdiff]
        congr 1
        dsimp [μ]
        rw [← Finset.prod_mul_distrib]
        have hprod_split : ∏ j : Fin m,
            (Real.exp (J j * zmod2Sign (z j) * zmod2Sign (dot2 (w + u) (g j))) *
             Real.exp (J j * zmod2Sign ((0 : Fin m → ZMod 2) j) * zmod2Sign (dot2 w (g j)))) =
            ∏ j : Fin m, if j ∈ A then Real.exp (2 * J j * zmod2Sign (dot2 w (g j))) else 1 := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← Real.exp_add, Pi.zero_apply, zmod2Sign_zero, mul_one, dot2_add_left, zmod2Sign_add]
          by_cases hjA : j ∈ A
          · rw [if_pos hjA]
            have hjeq : dot2 u (g j) = z j := (Finset.mem_filter.mp hjA).2
            rw [hjeq]
            have hsq : zmod2Sign (z j) * (zmod2Sign (dot2 w (g j)) * zmod2Sign (z j)) =
                zmod2Sign (dot2 w (g j)) := by
              rw [mul_left_comm, zmod2Sign_sq, mul_one]
            congr 1
            have : J j * zmod2Sign (z j) * (zmod2Sign (dot2 w (g j)) * zmod2Sign (z j)) =
                J j * zmod2Sign (dot2 w (g j)) := by rw [mul_assoc, hsq]
            linarith
          · rw [if_neg hjA]
            have hjne : dot2 u (g j) ≠ z j := fun h => hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            have hneg1 : zmod2Sign (z j) * zmod2Sign (dot2 u (g j)) = -1 := by
              rcases zmod2_zero_or_one (z j) with ha | ha <;> rcases zmod2_zero_or_one (dot2 u (g j)) with hc | hc
              · exact absurd (hc.trans ha.symm) hjne
              · rw [ha, hc]; norm_num [zmod2Sign]
              · rw [ha, hc]; norm_num [zmod2Sign]
              · exact absurd (hc.trans ha.symm) hjne
            have hcancel : J j * zmod2Sign (z j) * (zmod2Sign (dot2 w (g j)) * zmod2Sign (dot2 u (g j))) +
                J j * zmod2Sign (dot2 w (g j)) = 0 := by
              calc J j * zmod2Sign (z j) * (zmod2Sign (dot2 w (g j)) * zmod2Sign (dot2 u (g j))) +
                    J j * zmod2Sign (dot2 w (g j))
                  = J j * zmod2Sign (dot2 w (g j)) * (zmod2Sign (z j) * zmod2Sign (dot2 u (g j)) + 1) := by ring
                _ = J j * zmod2Sign (dot2 w (g j)) * (-1 + 1) := by rw [hneg1]
                _ = 0 := by ring
            rw [hcancel, Real.exp_zero]
        simp only [Pi.zero_apply] at hprod_split ⊢
        rw [hprod_split]
        simp only [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext j; simp
      have hre : ∑ x : Fin k → ZMod 2,
          (zmod2Sign (dot2 (x + u) target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 (x + u)) =
          2 * ∑ w : Fin k → ZMod 2, zmod2Sign (dot2 w target) *
            ∏ j ∈ A, Real.exp (2 * J j * zmod2Sign (dot2 w (g j))) := by
        have h1 : ∑ w : Fin k → ZMod 2,
            (zmod2Sign (dot2 ((w + u) + u) target) - zmod2Sign (dot2 (w + u) target)) *
              (μ z (w + u) * μ 0 ((w + u) + u)) =
            ∑ x : Fin k → ZMod 2,
              (zmod2Sign (dot2 (x + u) target) - zmod2Sign (dot2 x target)) * (μ z x * μ 0 (x + u)) :=
          Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hterm w]; ring
      rw [hre]
      -- Expand ∏ j ∈ A, (cosh(2 J_j) + sinh(2 J_j) * zmod2Sign(dot w (g j)))
      have hexp_cs : ∀ j (a : ZMod 2),
          Real.exp (2 * J j * zmod2Sign a) = Real.sinh (2 * J j) * zmod2Sign a + Real.cosh (2 * J j) := by
        intro j a
        rcases zmod2_zero_or_one a with rfl | rfl
        · rw [zmod2Sign_zero, mul_one, mul_one, add_comm, Real.cosh_add_sinh]
        · rw [zmod2Sign_one, mul_neg_one, mul_neg_one, ← sub_eq_neg_add, Real.cosh_sub_sinh]
      have hprod_exp : ∀ w : Fin k → ZMod 2,
          ∏ j ∈ A, Real.exp (2 * J j * zmod2Sign (dot2 w (g j))) =
          ∑ S ∈ A.powerset,
            (∏ j ∈ A \ S, Real.cosh (2 * J j)) * (∏ j ∈ S, Real.sinh (2 * J j)) *
            zmod2Sign (dot2 w (∑ j ∈ S, g j)) := by
        intro w
        simp_rw [hexp_cs]
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hsign_prod : ∀ S' : Finset (Fin m),
            ∏ j ∈ S', zmod2Sign (dot2 w (g j)) = zmod2Sign (dot2 w (∑ j ∈ S', g j)) := by
          intro S'
          induction S' using Finset.induction_on with
          | empty => simp [dot2_zero_right, zmod2Sign_zero]
          | @insert j T hj ih =>
            rw [Finset.prod_insert hj, Finset.sum_insert hj, dot2_add_right, zmod2Sign_add, ih]
        rw [Finset.prod_mul_distrib, hsign_prod S]; ring
      have htot : ∑ w : Fin k → ZMod 2, zmod2Sign (dot2 w target) *
            ∏ j ∈ A, Real.exp (2 * J j * zmod2Sign (dot2 w (g j))) =
          ∑ S ∈ A.powerset,
            ((∏ j ∈ A \ S, Real.cosh (2 * J j)) * (∏ j ∈ S, Real.sinh (2 * J j))) *
            (∑ w : Fin k → ZMod 2, zmod2Sign (dot2 w (target + ∑ j ∈ S, g j))) := by
        simp_rw [hprod_exp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [dot2_add_right, zmod2Sign_add]; ring
      have hsum_nn : 0 ≤ ∑ w : Fin k → ZMod 2, zmod2Sign (dot2 w target) *
            ∏ j ∈ A, Real.exp (2 * J j * zmod2Sign (dot2 w (g j))) := by
        rw [htot]
        refine Finset.sum_nonneg fun S _ => mul_nonneg ?_ ?_
        · exact mul_nonneg
            (Finset.prod_nonneg fun j _ => (Real.cosh_pos _).le)
            (Finset.prod_nonneg fun j _ => by
              rw [Real.sinh_eq]
              have h1 : (1 : ℝ) ≤ Real.exp (2 * J j) := Real.one_le_exp (by linarith [hJpos j])
              have h2 : Real.exp (-(2 * J j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hJpos j])
              linarith)
        · rw [sum_zmod2Sign_dot2]
          split_ifs <;> positivity
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsum_nn
  -- Now prove -β(y) ≤ β(0) by shifting y by v = encodeCol g x₁ where dot2 x₁ target = 1
  have hneg_le : -posteriorBias g target α y ≤ posteriorBias g target α 0 := by
    have hex : ∃ x₁ : Fin k → ZMod 2, dot2 x₁ target = 1 := by
      have hne : ∃ r : Fin k, target r ≠ 0 := by
        by_contra h; push_neg at h; exact ht0 (funext h)
      obtain ⟨r₀, hr₀⟩ := hne
      refine ⟨Pi.single r₀ 1, ?_⟩
      unfold dot2
      rw [Finset.sum_eq_single r₀]
      · simp [Pi.single_eq_same, zmod2_eq_one_of_ne_zero hr₀]
      · intro r _ hne'; simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ r₀) h
    obtain ⟨x₁, hx₁⟩ := hex
    let v : Fin m → ZMod 2 := fun j => dot2 x₁ (g j)
    have hflip : posteriorBias g target α (y + v) = -posteriorBias g target α y := by
      unfold posteriorBias
      rw [← neg_div]
      congr 1
      · conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight x₁)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.coe_addRight, dot2_add_left, hx₁, zmod2Sign_add, zmod2Sign_one]
        have hker : ∀ j, bscKernel (α j) (dot2 x (g j) + dot2 x₁ (g j)) ((y + v) j) =
            bscKernel (α j) (dot2 x (g j)) (y j) := by
          intro j
          unfold bscKernel
          have hiff : ((y + v) j = dot2 x (g j) + dot2 x₁ (g j)) ↔ (y j = dot2 x (g j)) := by
            simp only [Pi.add_apply, v]
            exact ⟨fun h => by simpa [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self] using congrArg (· + dot2 x₁ (g j)) h,
                   fun h => by rw [h]⟩
          by_cases h : y j = dot2 x (g j)
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        simp_rw [hker]; ring
      · conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight x₁)]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Equiv.coe_addRight, dot2_add_left]
        unfold bscKernel
        have hiff : ((y + v) j = dot2 x (g j) + dot2 x₁ (g j)) ↔ (y j = dot2 x (g j)) := by
          simp only [Pi.add_apply, v]
          exact ⟨fun h => by simpa [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self] using congrArg (· + dot2 x₁ (g j)) h,
                 fun h => by rw [h]⟩
        by_cases h : y j = dot2 x (g j)
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    rw [← hflip]
    exact hle0 (y + v)
  exact abs_le.mpr ⟨by linarith, hle0 y⟩

/-- Cardinality of `ker_A = {x ∈ 𝔽₂^k : ∀ j ∈ A, ⟨x, g_j⟩ = 0}` is `2^{k - rank(G_A)}`. -/
lemma card_ortho_eq_pow_sub_rank {m k : ℕ} (g : Fin m → (Fin k → ZMod 2)) (A : Finset (Fin m)) :
    ((Finset.univ.filter (fun x : Fin k → ZMod 2 => ∀ j ∈ A, dot2 x (g j) = 0)).card : ℝ) =
      (2 : ℝ) ^ k *
        ((2 : ℝ) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (A : Set (Fin m)))))⁻¹ := by
  -- Define linear map T : (Fin k → ZMod 2) →ₗ[ZMod 2] (A → ZMod 2) by (T x) j = dot2 x (g j)
  let T : (Fin k → ZMod 2) →ₗ[ZMod 2] (A → ZMod 2) :=
    { toFun := fun x j => dot2 x (g j.1)
      map_add' := fun x y => by funext j; exact dot2_add_left x y (g j.1)
      map_smul' := fun a x => by
        funext j; simp [dot2, mul_assoc, Finset.mul_sum] }
  -- Show finrank (range T) = finrank (span(G_A)) via dual map / rank-nullity
  -- Even simpler: ker T = (span(G_A))^⊥, whose finrank is k - finrank(span(G_A))!
  set W := Submodule.span (ZMod 2) (g '' (A : Set (Fin m)))
  have hker_eq : (Finset.univ.filter (fun x : Fin k → ZMod 2 => ∀ j ∈ A, dot2 x (g j) = 0)).card =
      Fintype.card (LinearMap.ker T) := by
    symm
    refine Fintype.card_of_subtype _ fun x => ?_
    simp [T, LinearMap.mem_ker, funext_iff]
  -- Map W →ₗ Dual(Fin k → ZMod 2) is injective, and ker T = ⋂ w ∈ W, ker(dot2 · w)
  -- Let evalW : (Fin k → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) send x ↦ (w ↦ dot2 x w)
  let evalW : (Fin k → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    { toFun := fun x =>
        { toFun := fun w => dot2 x w.1
          map_add' := fun u v => dot2_add_right x u.1 v.1
          map_smul' := fun a u => by simp [dot2, mul_left_comm, Finset.mul_sum] }
      map_add' := fun x y => by ext w; exact dot2_add_left x y w.1
      map_smul' := fun a x => by ext w; simp [dot2, mul_assoc, Finset.mul_sum] }
  have hker_evalW : LinearMap.ker evalW = LinearMap.ker T := by
    ext x
    simp only [LinearMap.mem_ker, evalW, T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.ext_iff,
      LinearMap.zero_apply, funext_iff, Pi.zero_apply]
    constructor
    · intro h j
      exact h ⟨g j.1, Submodule.subset_span ⟨j.1, Finset.mem_coe.mpr j.2, rfl⟩⟩
    · intro h ⟨w, hw⟩
      have hspan : InColumnSpan g w A := hw
      exact (inColumnSpan_iff_forall_ortho g w A).1 hspan x (fun j hj => h ⟨j, hj⟩)
  have hevalW_surj : Function.Surjective evalW := by
    intro φ
    -- Extend φ : W →ₗ ZMod 2 to ψ : (Fin k → ZMod 2) →ₗ ZMod 2
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    let x : Fin k → ZMod 2 := fun r => ψ (Pi.single r 1)
    refine ⟨x, ?_⟩
    ext ⟨w, hw⟩
    show dot2 x w = φ ⟨w, hw⟩
    have hw_exp : w = ∑ r : Fin k, w r • Pi.single r (1 : ZMod 2) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    have hψ_eq : dot2 x w = ψ w := by
      conv_rhs => rw [hw_exp, map_sum]
      unfold dot2 x
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hψ_eq]
    have := LinearMap.ext_iff.mp hψ ⟨w, hw⟩
    exact this
  have hrk_null := LinearMap.finrank_range_add_finrank_ker evalW
  rw [LinearMap.range_eq_top.mpr hevalW_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun, hker_evalW] at hrk_null
  have hcard_ker : Fintype.card (LinearMap.ker T) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker T), ZMod.card 2]
  rw [hker_eq, hcard_ker]
  have hrw : (2 : ℝ) ^ Module.finrank (ZMod 2) W * (2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker T) =
      (2 : ℝ) ^ k := by
    rw [← pow_add, hrk_null]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank (ZMod 2) W := by positivity
  rw [eq_mul_inv_iff_mul_eq₀ hpos.ne']
  push_cast
  linarith

/-- **Theorem 1, Part 2 (Exact Fortuin–Kasteleyn identity):**
`β(0) = P_FK[g_i ∈ span(G_A)]`. -/
theorem fk_exact_identity {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (α : Fin m → ℝ)
    (hα0 : ∀ j, 0 < α j) (hα1 : ∀ j, α j < 1 / 2) :
    let b : Fin m → ℝ := fun j => α j / (1 - α j)
    posteriorBias g target α 0 =
      ∑ A : Finset (Fin m), if InColumnSpan g target A then fkProb g b A else 0 := by
  intro b
  have hb0 : ∀ j, 0 < b j := fun j => div_pos (hα0 j) (by linarith [hα1 j])
  have hb1 : ∀ j, b j < 1 := fun j => (div_lt_one (by linarith [hα1 j])).mpr (by linarith [hα1 j])
  have h1a : ∀ j, 0 < 1 - α j := fun j => by linarith [hα1 j]
  -- Express bscKernel (α j) w 0 = (1 - α j) * b_j * (1 + ((1 - b_j)/b_j) * 1_{w = 0})
  have hker0 : ∀ j (w : ZMod 2),
      bscKernel (α j) w 0 = (1 - α j) * b j * (1 + if w = 0 then (1 - b j) / b j else 0) := by
    intro j w
    unfold bscKernel
    have hw : w = 0 ∨ w = 1 := by fin_cases w <;> [left; right] <;> rfl
    rcases hw with rfl | rfl
    · simp only [↓reduceIte]
      dsimp [b]; field_simp [(hα0 j).ne', (h1a j).ne']; ring
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, add_zero]
      dsimp [b]; field_simp [(h1a j).ne']
  set C := (∏ j : Fin m, (1 - α j) * b j) * (2 : ℝ) ^ k
  have hC_pos : 0 < C := mul_pos (Finset.prod_pos fun j _ => mul_pos (h1a j) (hb0 j)) (by positivity)
  -- Expand ∏ j, bscKernel (α j) (dot2 x (g j)) 0 over subsets A : Finset (Fin m)
  have hexpand : ∀ x : Fin k → ZMod 2,
      ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) 0 =
        (∏ j : Fin m, (1 - α j) * b j) *
        ∑ A : Finset (Fin m), (∏ j ∈ A, (1 - b j) / b j) *
          (if ∀ j ∈ A, dot2 x (g j) = 0 then 1 else 0) := by
    intro x
    simp_rw [hker0]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext A; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const_one, mul_one]
    by_cases hA : ∀ j ∈ A, dot2 x (g j) = 0
    · rw [if_pos hA, mul_one]
      exact Finset.prod_congr rfl fun j hj => by rw [if_pos (hA j hj)]
    · rw [if_neg hA, mul_zero]
      push Not at hA
      obtain ⟨j₀, hj₀A, hj₀ne⟩ := hA
      exact Finset.prod_eq_zero hj₀A (by rw [if_neg hj₀ne])
  -- Denominator = C * ∑ A, fkWeight g b A
  have hden : ∑ x : Fin k → ZMod 2, ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) 0 =
      C * ∑ A : Finset (Fin m), fkWeight g b A := by
    simp_rw [hexpand, ← Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    dsimp [C]
    conv_rhs => rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_ortho_eq_pow_sub_rank g A]
    unfold fkWeight; ring
  -- Numerator = C * ∑ A, if InColumnSpan g target A then fkWeight g b A else 0
  have hnum : ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
        ∏ j : Fin m, bscKernel (α j) (dot2 x (g j)) 0 =
      C * ∑ A : Finset (Fin m), if InColumnSpan g target A then fkWeight g b A else 0 := by
    simp_rw [hexpand]
    have hswap : ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
          ((∏ j : Fin m, (1 - α j) * b j) *
            ∑ A : Finset (Fin m), (∏ j ∈ A, (1 - b j) / b j) *
              (if ∀ j ∈ A, dot2 x (g j) = 0 then 1 else 0)) =
        (∏ j : Fin m, (1 - α j) * b j) *
          ∑ A : Finset (Fin m), (∏ j ∈ A, (1 - b j) / b j) *
            ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 => ∀ j ∈ A, dot2 x (g j) = 0),
              zmod2Sign (dot2 x target) := by
      rw [Finset.mul_sum]
      calc ∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x target) *
              ((∏ j : Fin m, (1 - α j) * b j) *
                ∑ A : Finset (Fin m), (∏ j ∈ A, (1 - b j) / b j) *
                  (if ∀ j ∈ A, dot2 x (g j) = 0 then 1 else 0))
          = ∑ x : Fin k → ZMod 2, ∑ A : Finset (Fin m),
              (∏ j : Fin m, (1 - α j) * b j) * (∏ j ∈ A, (1 - b j) / b j) *
                (if ∀ j ∈ A, dot2 x (g j) = 0 then zmod2Sign (dot2 x target) else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
        _ = ∑ A : Finset (Fin m), (∏ j : Fin m, (1 - α j) * b j) *
              ((∏ j ∈ A, (1 - b j) / b j) *
                ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 => ∀ j ∈ A, dot2 x (g j) = 0),
                  zmod2Sign (dot2 x target)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hswap]
    dsimp [C]
    conv_rhs => rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    set KerA := Finset.univ.filter (fun x : Fin k → ZMod 2 => ∀ j ∈ A, dot2 x (g j) = 0)
    by_cases hsp : InColumnSpan g target A
    · rw [if_pos hsp]
      have hall0 : ∀ x ∈ KerA, zmod2Sign (dot2 x target) = 1 := fun x hx => by
        have h0 : dot2 x target = 0 := (inColumnSpan_iff_forall_ortho g target A).1 hsp x (Finset.mem_filter.mp hx).2
        rw [h0, zmod2Sign_zero]
      rw [Finset.sum_congr rfl hall0, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_ortho_eq_pow_sub_rank g A]
      unfold fkWeight; ring
    · rw [if_neg hsp, mul_zero]
      rw [inColumnSpan_iff_forall_ortho] at hsp
      push Not at hsp
      obtain ⟨u, huA, hut⟩ := hsp
      have hu1 : dot2 u target = 1 := zmod2_eq_one_of_ne_zero hut
      have hsum0 : ∑ x ∈ KerA, zmod2Sign (dot2 x target) = 0 := by
        have hneg : ∑ x ∈ KerA, zmod2Sign (dot2 x target) =
            -(∑ x ∈ KerA, zmod2Sign (dot2 x target)) := by
          have hbij : ∑ x ∈ KerA, zmod2Sign (dot2 x target) =
              ∑ x ∈ KerA, zmod2Sign (dot2 (x + u) target) := by
            refine Finset.sum_bij (fun x _ => x + u) ?_ ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
              have hu0 : dot2 u (g j) = 0 := huA j hj
              rw [dot2_add_left, hx.2 j hj, hu0, add_zero]
            · intro a _ b _ hab
              simpa [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self] using
                congrArg (· + u) hab
            · intro y hy
              refine ⟨y + u, ?_, ?_⟩
              · rw [Finset.mem_filter] at hy ⊢
                refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
                have hu0 : dot2 u (g j) = 0 := huA j hj
                rw [dot2_add_left, hy.2 j hj, hu0, add_zero]
              · funext r; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
            · intro x _
              have hxuu : x + u + u = x := by
                funext r; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
              rw [hxuu]
          conv_lhs => rw [hbij]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [dot2_add_left, hu1, zmod2Sign_add, zmod2Sign_one]; ring
        linarith
      rw [hsum0, mul_zero]
  unfold posteriorBias
  simp only [Pi.zero_apply]
  rw [hnum, hden, mul_div_mul_left _ _ hC_pos.ne']
  unfold fkProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp

/-- General discrete sequential stochastic domination on `2^{[m]}`:
if a probability distribution `μ` on `Finset (Fin m)` satisfies the coordinate-wise
conditional bound `μ[j ∈ A | A ∩ {0,…,j-1} = S] ≤ q_j`, then for EVERY increasing event `E`,
`μ(E) ≤ P_{⊗ Bern(q_j)}(E)`. -/
lemma seq_stochastic_domination :
    ∀ (m : ℕ) (μ : Finset (Fin m) → ℝ) (q : Fin m → ℝ)
      (_hμ_nn : ∀ A, 0 ≤ μ A) (_hμ_sum : ∑ A : Finset (Fin m), μ A = 1)
      (_hq0 : ∀ j, 0 ≤ q j) (_hq1 : ∀ j, q j ≤ 1)
      (_hcond : ∀ (j : Fin m) (S : Finset (Fin m)),
        (∀ i ∈ S, i < j) →
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) =>
            j ∈ A ∧ A.filter (· < j) = S), μ A ≤
          q j * ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) =>
            A.filter (· < j) = S), μ A)
      (E : Finset (Fin m) → Prop) (_hE : ∀ ⦃A B⦄, A ⊆ B → E A → E B),
      (∑ A : Finset (Fin m), if E A then μ A else 0) ≤
        ∑ A : Finset (Fin m), if E A then prodBernProb q A else 0 := by
  intro m
  induction m with
  | zero =>
    intro μ q _ hμ_sum _ _ _ E _
    have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext A; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty A
    simp only [hu, Finset.sum_singleton, prodBernProb, Finset.prod_empty] at hμ_sum ⊢
    rw [hμ_sum]
    exact le_rfl
  | succ m ih =>
    intro μ q hμ_nn hμ_sum hq0 hq1 hcond E hE
    -- Split A : Finset (Fin (m + 1)) into (S : Finset (Fin m), b : Bool) where S = preimage castSucc
    let emb : Finset (Fin m) → Finset (Fin (m + 1)) := fun S => S.map Fin.castSuccEmb
    let emb1 : Finset (Fin m) → Finset (Fin (m + 1)) := fun S => insert (Fin.last m) (emb S)
    let μ' : Finset (Fin m) → ℝ := fun S => μ (emb S) + μ (emb1 S)
    let q' : Fin m → ℝ := fun j => q j.castSucc
    have hμ'_nn : ∀ S, 0 ≤ μ' S := fun S => add_nonneg (hμ_nn _) (hμ_nn _)
    -- Partition Finset (Fin (m + 1)) via Fin.last m ∈ A
    have hsplit_sum : ∀ f : Finset (Fin (m + 1)) → ℝ,
        ∑ A : Finset (Fin (m + 1)), f A = ∑ S : Finset (Fin m), (f (emb S) + f (emb1 S)) := by
      intro f
      let e : Finset (Fin m) × Bool ≃ Finset (Fin (m + 1)) :=
        { toFun := fun p => if p.2 then emb1 p.1 else emb p.1
          invFun := fun A => (Finset.univ.filter (fun j : Fin m => j.castSucc ∈ A), Fin.last m ∈ A)
          left_inv := fun ⟨S, b⟩ => by
            cases b
            · apply Prod.ext
              · ext j; simp [emb]
              · simp [emb]
            · apply Prod.ext
              · ext j; simp [emb1, emb, Fin.castSucc_ne_last]
              · simp [emb1]
          right_inv := fun A => by
            by_cases h : Fin.last m ∈ A
            · simp only [h, decide_true, ↓reduceIte, emb1, emb]
              ext x
              refine Fin.lastCases ?_ (fun j => ?_) x
              · simp [h]
              · simp [Fin.castSucc_ne_last]
            · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, emb]
              ext x
              refine Fin.lastCases ?_ (fun j => ?_) x
              · simp [h]
              · simp }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_bool]; simp [e, add_comm]
    have hμ'_sum : ∑ S : Finset (Fin m), μ' S = 1 := by
      rw [← hsplit_sum μ]; exact hμ_sum
    -- Check conditional bound for μ' on j : Fin m
    have hcond' : ∀ (j : Fin m) (S : Finset (Fin m)), (∀ i ∈ S, i < j) →
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => j ∈ A ∧ A.filter (· < j) = S), μ' A ≤
          q' j * ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.filter (· < j) = S), μ' A := by
      intro j S hSj
      have hcond_j := hcond j.castSucc (emb S) (fun i hi => by
        rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
        exact Fin.castSucc_lt_castSucc_iff.mpr (hSj i' hi'))
      have hfilt_eq : ∀ A : Finset (Fin m),
          ((emb A).filter (· < j.castSucc) = emb S ↔ A.filter (· < j) = S) ∧
          ((emb1 A).filter (· < j.castSucc) = emb S ↔ A.filter (· < j) = S) := by
        intro A
        have hnotlt : ¬ Fin.last m < j.castSucc := not_lt.mpr (Fin.le_last j.castSucc)
        constructor
        · constructor
          · intro h; ext x
            have hx := Finset.ext_iff.mp h x.castSucc
            simpa [emb] using hx
          · intro h; ext x
            refine Fin.lastCases ?_ (fun y => ?_) x
            · simp [emb, hnotlt]
            · have hy := Finset.ext_iff.mp h y
              simpa [emb] using hy
        · constructor
          · intro h; ext x
            have hx := Finset.ext_iff.mp h x.castSucc
            simpa [emb1, emb, Fin.castSucc_ne_last] using hx
          · intro h; ext x
            refine Fin.lastCases ?_ (fun y => ?_) x
            · simp [emb1, emb, hnotlt]
            · have hy := Finset.ext_iff.mp h y
              simpa [emb1, emb, Fin.castSucc_ne_last] using hy
      have hsum_L : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (m + 1)) =>
            j.castSucc ∈ A ∧ A.filter (· < j.castSucc) = emb S), μ A =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => j ∈ A ∧ A.filter (· < j) = S), μ' A := by
        rw [Finset.sum_filter, Finset.sum_filter, hsplit_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        have h1 : j.castSucc ∈ emb A ↔ j ∈ A := by simp [emb]
        have h2 : j.castSucc ∈ emb1 A ↔ j ∈ A := by simp [emb1, emb, Fin.castSucc_ne_last]
        simp only [h1, h2, (hfilt_eq A).1, (hfilt_eq A).2]
        by_cases h : j ∈ A ∧ A.filter (· < j) = S <;> simp [h, μ']
      have hsum_R : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (m + 1)) =>
            A.filter (· < j.castSucc) = emb S), μ A =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.filter (· < j) = S), μ' A := by
        rw [Finset.sum_filter, Finset.sum_filter, hsplit_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        simp only [(hfilt_eq A).1, (hfilt_eq A).2]
        by_cases h : A.filter (· < j) = S <;> simp [h, μ']
      rwa [hsum_L, hsum_R] at hcond_j
    -- Last-coordinate bound: for every S : Finset (Fin m), μ (emb1 S) ≤ q (Fin.last m) * μ' S
    have hlast : ∀ S : Finset (Fin m), μ (emb1 S) ≤ q (Fin.last m) * μ' S := by
      intro S
      have hcond_m := hcond (Fin.last m) (emb S) (fun i hi => by
        rcases Finset.mem_map.mp hi with ⟨i', _, rfl⟩
        exact Fin.castSucc_lt_last i')
      have hfilt_last : ∀ A : Finset (Fin m),
          ((emb A).filter (· < Fin.last m) = emb S ↔ A = S) ∧
          ((emb1 A).filter (· < Fin.last m) = emb S ↔ A = S) := by
        intro A
        constructor
        · constructor
          · intro h; ext x
            have hx := Finset.ext_iff.mp h x.castSucc
            simpa [emb, Fin.castSucc_lt_last] using hx
          · intro h; subst h; ext x
            refine Fin.lastCases ?_ (fun y => ?_) x
            · simp [emb]
            · simp [emb, Fin.castSucc_lt_last]
        · constructor
          · intro h; ext x
            have hx := Finset.ext_iff.mp h x.castSucc
            simpa [emb1, emb, Fin.castSucc_ne_last, Fin.castSucc_lt_last] using hx
          · intro h; subst h; ext x
            refine Fin.lastCases ?_ (fun y => ?_) x
            · simp [emb1, emb]
            · simp [emb1, emb, Fin.castSucc_ne_last, Fin.castSucc_lt_last]
      have hL : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (m + 1)) =>
            Fin.last m ∈ A ∧ A.filter (· < Fin.last m) = emb S), μ A = μ (emb1 S) := by
        rw [Finset.sum_filter, hsplit_sum]
        rw [Finset.sum_eq_single S]
        · have hnot : Fin.last m ∉ emb S := by simp [emb]
          have hin : Fin.last m ∈ emb1 S := by simp [emb1]
          rw [if_neg (fun h => hnot h.1), if_pos ⟨hin, (hfilt_last S).2.mpr rfl⟩, zero_add]
        · intro A _ hne
          rw [if_neg (fun h => hne ((hfilt_last A).1.mp h.2)),
              if_neg (fun h => hne ((hfilt_last A).2.mp h.2)), add_zero]
        · intro h; exact absurd (Finset.mem_univ S) h
      have hR : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (m + 1)) =>
            A.filter (· < Fin.last m) = emb S), μ A = μ' S := by
        rw [Finset.sum_filter, hsplit_sum]
        rw [Finset.sum_eq_single S]
        · rw [if_pos ((hfilt_last S).1.mpr rfl), if_pos ((hfilt_last S).2.mpr rfl)]
        · intro A _ hne
          rw [if_neg (fun h => hne ((hfilt_last A).1.mp h)),
              if_neg (fun h => hne ((hfilt_last A).2.mp h)), add_zero]
        · intro h; exact absurd (Finset.mem_univ S) h
      rwa [hL, hR] at hcond_m
    -- Pointwise bound at each S:
    -- (if E (emb S) then μ (emb S) else 0) + (if E (emb1 S) then μ (emb1 S) else 0)
    --   ≤ (1 - q_m) * (if E (emb S) then μ' S else 0) + q_m * (if E (emb1 S) then μ' S else 0)
    have hpt : ∀ S : Finset (Fin m),
        (if E (emb S) then μ (emb S) else 0) + (if E (emb1 S) then μ (emb1 S) else 0) ≤
        (1 - q (Fin.last m)) * (if E (emb S) then μ' S else 0) +
          q (Fin.last m) * (if E (emb1 S) then μ' S else 0) := by
      intro S
      have hsub : emb S ⊆ emb1 S := Finset.subset_insert _ _
      by_cases h0 : E (emb S)
      · have h1 : E (emb1 S) := hE hsub h0
        simp only [h0, h1, ite_true]
        dsimp [μ']; ring_nf; exact le_rfl
      · by_cases h1 : E (emb1 S)
        · simp only [h0, h1, ite_false, ite_true, zero_add, mul_zero]
          exact hlast S
        · simp [h0, h1]
    -- Apply IH to E₀(S) = E(emb S) and E₁(S) = E(emb1 S)
    have hE0 : ∀ ⦃S T : Finset (Fin m)⦄, S ⊆ T → E (emb S) → E (emb T) := fun S T hST h =>
      hE (Finset.map_subset_map.mpr hST) h
    have hE1 : ∀ ⦃S T : Finset (Fin m)⦄, S ⊆ T → E (emb1 S) → E (emb1 T) := fun S T hST h =>
      hE (Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hST)) h
    have hih0 := ih μ' q' hμ'_nn hμ'_sum (fun j => hq0 j.castSucc) (fun j => hq1 j.castSucc)
      hcond' (fun S => E (emb S)) hE0
    have hih1 := ih μ' q' hμ'_nn hμ'_sum (fun j => hq0 j.castSucc) (fun j => hq1 j.castSucc)
      hcond' (fun S => E (emb1 S)) hE1
    -- Reassemble prodBernProb on Fin (m + 1)
    have hprod_emb : ∀ S : Finset (Fin m),
        prodBernProb q (emb S) = (1 - q (Fin.last m)) * prodBernProb q' S := by
      intro S
      unfold prodBernProb
      rw [Fin.prod_univ_castSucc]
      have hnot : Fin.last m ∉ emb S := by simp [emb]
      rw [if_neg hnot, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by simp [emb, q']
    have hprod_emb1 : ∀ S : Finset (Fin m),
        prodBernProb q (emb1 S) = q (Fin.last m) * prodBernProb q' S := by
      intro S
      unfold prodBernProb
      rw [Fin.prod_univ_castSucc]
      have hin : Fin.last m ∈ emb1 S := by simp [emb1]
      rw [if_pos hin, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by simp [emb1, emb, Fin.castSucc_ne_last, q']
    rw [hsplit_sum (fun A => if E A then μ A else 0),
        hsplit_sum (fun A => if E A then prodBernProb q A else 0)]
    calc ∑ S : Finset (Fin m),
            ((if E (emb S) then μ (emb S) else 0) + (if E (emb1 S) then μ (emb1 S) else 0))
        ≤ ∑ S : Finset (Fin m),
            ((1 - q (Fin.last m)) * (if E (emb S) then μ' S else 0) +
              q (Fin.last m) * (if E (emb1 S) then μ' S else 0)) :=
            Finset.sum_le_sum fun S _ => hpt S
      _ = (1 - q (Fin.last m)) * (∑ S : Finset (Fin m), if E (emb S) then μ' S else 0) +
          q (Fin.last m) * (∑ S : Finset (Fin m), if E (emb1 S) then μ' S else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 - q (Fin.last m)) * (∑ S : Finset (Fin m), if E (emb S) then prodBernProb q' S else 0) +
          q (Fin.last m) * (∑ S : Finset (Fin m), if E (emb1 S) then prodBernProb q' S else 0) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hih0 (by linarith [hq1 (Fin.last m)]))
              (mul_le_mul_of_nonneg_left hih1 (hq0 (Fin.last m)))
      _ = ∑ S : Finset (Fin m),
            ((if E (emb S) then prodBernProb q (emb S) else 0) +
              (if E (emb1 S) then prodBernProb q (emb1 S) else 0)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;>
            · refine Finset.sum_congr rfl fun S _ => ?_
              split_ifs <;> simp [hprod_emb, hprod_emb1]

/-- **Theorem 1, Part 3 (Pointwise `BSC`-to-`BEC` domination):**
`P_FK` is stochastically dominated by `⊗ Bern(1 - b_j)`, and hence
`|β(y)| ≤ P_{Ã ~ ⊗ Bern(1 - b_j)}[target ∈ span(G_{Ã})]`. -/
theorem fk_stochastic_domination {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (b : Fin m → ℝ) (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j < 1)
    (E : Finset (Fin m) → Prop) (hE : ∀ ⦃A B⦄, A ⊆ B → E A → E B) :
    (∑ A : Finset (Fin m), if E A then fkProb g b A else 0) ≤
      ∑ A : Finset (Fin m), if E A then prodBernProb (fun j => 1 - b j) A else 0 := by
  have hw_pos : ∀ A : Finset (Fin m), 0 < fkWeight g b A := fun A =>
    mul_pos (Finset.prod_pos fun j _ => div_pos (by linarith [hb1 j]) (hb0 j)) (by positivity)
  set Z := ∑ A : Finset (Fin m), fkWeight g b A
  have hZ_pos : 0 < Z := Finset.sum_pos (fun A _ => hw_pos A) Finset.univ_nonempty
  apply seq_stochastic_domination m (fkProb g b) (fun j => 1 - b j)
  · intro A; exact div_nonneg (hw_pos A).le hZ_pos.le
  · unfold fkProb; rw [← Finset.sum_div, div_self hZ_pos.ne']
  · intro j; linarith [hb1 j]
  · intro j; linarith [hb0 j]
  · intro j S _
    -- Key rank monotonicity: fkWeight (insert j A') ≤ ((1 - b j) / b j) * fkWeight A' for j ∉ A'
    have hstep : ∀ A' : Finset (Fin m), j ∉ A' →
        fkWeight g b (insert j A') ≤ ((1 - b j) / b j) * fkWeight g b A' := by
      intro A' hjA'
      unfold fkWeight
      rw [Finset.prod_insert hjA']
      have hrk : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (A' : Set (Fin m)))) ≤
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' ((insert j A' : Finset (Fin m)) : Set (Fin m)))) :=
        Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert j A'))))
      have hpow : ((2 : ℝ) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' ((insert j A' : Finset (Fin m)) : Set (Fin m)))))⁻¹ ≤
          ((2 : ℝ) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (A' : Set (Fin m)))))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hrk)
      have hprod_nn : 0 ≤ (1 - b j) / b j * ∏ i ∈ A', (1 - b i) / b i :=
        mul_nonneg (div_nonneg (by linarith [hb1 j]) (hb0 j).le)
          (Finset.prod_nonneg fun i _ => div_nonneg (by linarith [hb1 i]) (hb0 i).le)
      calc ((1 - b j) / b j * ∏ i ∈ A', (1 - b i) / b i) *
              ((2 : ℝ) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' ((insert j A' : Finset (Fin m)) : Set (Fin m)))))⁻¹
          ≤ ((1 - b j) / b j * ∏ i ∈ A', (1 - b i) / b i) *
              ((2 : ℝ) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (A' : Set (Fin m)))))⁻¹ :=
              mul_le_mul_of_nonneg_left hpow hprod_nn
        _ = (1 - b j) / b j * ((∏ i ∈ A', (1 - b i) / b i) *
              ((2 : ℝ) ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (A' : Set (Fin m)))))⁻¹) := by ring
    -- Partition {A | A.filter (· < j) = S} into F1 (j ∈ A) and F0 (j ∉ A)
    set F := Finset.univ.filter (fun A : Finset (Fin m) => A.filter (· < j) = S)
    set F1 := F.filter (fun A => j ∈ A)
    set F0 := F.filter (fun A => j ∉ A)
    have hF1_eq : Finset.univ.filter (fun A : Finset (Fin m) => j ∈ A ∧ A.filter (· < j) = S) = F1 := by
      ext A; simp [F, F1, and_comm]
    have hsplit : ∑ A ∈ F, fkProb g b A = (∑ A ∈ F1, fkProb g b A) + (∑ A ∈ F0, fkProb g b A) :=
      (Finset.sum_filter_add_sum_filter_not F (fun A => j ∈ A) (fkProb g b)).symm
    -- Bijection A' ↦ insert j A' from F0 to F1
    have hF1_le : ∑ A ∈ F1, fkProb g b A ≤ ((1 - b j) / b j) * ∑ A' ∈ F0, fkProb g b A' := by
      have hbij : ∑ A ∈ F1, fkProb g b A = ∑ A' ∈ F0, fkProb g b (insert j A') := by
        symm
        refine Finset.sum_bij (fun A' _ => insert j A') ?_ ?_ ?_ ?_
        · intro A' hA'
          rw [Finset.mem_filter] at hA' ⊢
          rw [Finset.mem_filter] at hA' ⊢
          refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self j A'⟩
          rw [← hA'.1.2]
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hlt⟩ => ⟨hx.resolve_left (ne_of_lt hlt), hlt⟩,
                 fun ⟨hx, hlt⟩ => ⟨Or.inr hx, hlt⟩⟩
        · intro A1 hA1 A2 hA2 heq
          have h1 : j ∉ A1 := (Finset.mem_filter.mp hA1).2
          have h2 : j ∉ A2 := (Finset.mem_filter.mp hA2).2
          have := congrArg (fun T => T.erase j) heq
          rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
        · intro A hA
          rw [Finset.mem_filter] at hA
          refine ⟨A.erase j, ?_, Finset.insert_erase hA.2⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.notMem_erase j A⟩
          rw [← (Finset.mem_filter.mp hA.1).2]
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩
        · intro _ _; rfl
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_le_sum fun A' hA' => ?_
      unfold fkProb
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (hstep A' (Finset.mem_filter.mp hA').2) hZ_pos.le
    rw [hF1_eq, hsplit]
    -- From S1 ≤ ((1 - b j) / b j) * S0, deduce S1 ≤ (1 - b j) * (S1 + S0)
    have hbj : 0 < b j := hb0 j
    have h1 := mul_le_mul_of_nonneg_left hF1_le hbj.le
    rw [← mul_assoc, mul_div_cancel₀ _ hbj.ne'] at h1
    linarith
  · exact hE

/-- **Theorem 1, Part 3 (Pointwise `BSC`-to-`BEC` inequality):**
`|β(y)| ≤ P_{Ã ~ ⊗ Bern(1 - b_j)}[target ∈ span(G_{Ã})]`. -/
theorem fk_bsc_to_bec {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (α : Fin m → ℝ)
    (hα0 : ∀ j, 0 < α j) (hα1 : ∀ j, α j < 1 / 2) (y : Fin m → ZMod 2) :
    let b : Fin m → ℝ := fun j => α j / (1 - α j)
    |posteriorBias g target α y| ≤
      ∑ A : Finset (Fin m), if InColumnSpan g target A then prodBernProb (fun j => 1 - b j) A else 0 := by
  intro b
  have hb0 : ∀ j, 0 < b j := fun j => div_pos (hα0 j) (by linarith [hα1 j])
  have hb1 : ∀ j, b j < 1 := fun j => (div_lt_one (by linarith [hα1 j])).mpr (by linarith [hα1 j])
  calc |posteriorBias g target α y|
      ≤ posteriorBias g target α 0 := fk_all_zero_max g target α hα0 hα1 y
    _ = ∑ A : Finset (Fin m), if InColumnSpan g target A then fkProb g b A else 0 :=
        fk_exact_identity g target α hα0 hα1
    _ ≤ ∑ A : Finset (Fin m), if InColumnSpan g target A then prodBernProb (fun j => 1 - b j) A else 0 :=
        fk_stochastic_domination g b hb0 hb1 (InColumnSpan g target)
          (fun _ _ hsub h => inColumnSpan_mono g target hsub h)

/-- **Theorem 1, Part 4a (Pointwise fractional blocker packing bound via Finner's inequality):** -/
theorem fk_fractional_packing_bound {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (α : Fin m → ℝ)
    (hα0 : ∀ j, 0 < α j) (hα1 : ∀ j, α j < 1 / 2)
    (x : Finset (Fin m) → ℝ)
    (hx_nn : ∀ B, 0 ≤ x B)
    (hx_supp : ∀ B, 0 < x B → IsBlocker g target B)
    (hx_pack : ∀ j : Fin m, ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B ≤ 1)
    (y : Fin m → ZMod 2) :
    let b : Fin m → ℝ := fun j => α j / (1 - α j)
    let R := Finset.univ.filter (fun B : Finset (Fin m) => 0 < x B)
    |posteriorBias g target α y| ≤
      ∏ B ∈ R, (1 - ∏ j ∈ B, b j) ^ (x B) ∧
    ∏ B ∈ R, (1 - ∏ j ∈ B, b j) ^ (x B) ≤
      Real.exp (-(∑ B : Finset (Fin m), x B * ∏ j ∈ B, b j)) := by
  intro b R
  have hb0 : ∀ j, 0 < b j := fun j => div_pos (hα0 j) (by linarith [hα1 j])
  have hb1 : ∀ j, b j < 1 := fun j => (div_lt_one (by linarith [hα1 j])).mpr (by linarith [hα1 j])
  -- First inequality: via fk_bsc_to_bec + finner_inequality on (Fin m → Bool)
  have h1 : |posteriorBias g target α y| ≤ ∏ B ∈ R, (1 - ∏ j ∈ B, b j) ^ (x B) := by
    refine le_trans (fk_bsc_to_bec g target α hα0 hα1 y) ?_
    let eBool : (Fin m → Bool) ≃ Finset (Fin m) :=
      { toFun := fun u => Finset.univ.filter (fun j => u j = true)
        invFun := fun A j => decide (j ∈ A)
        left_inv := fun u => by funext j; simp
        right_inv := fun A => by ext j; simp }
    let p : ∀ j : Fin m, Bool → ℝ := fun j c => if c then 1 - b j else b j
    have hp_nn : ∀ j c, 0 ≤ p j c := fun j c => by cases c <;> dsimp [p] <;> linarith [hb0 j, hb1 j]
    have hp_sum : ∀ j, ∑ c : Bool, p j c = 1 := fun j => by rw [Fintype.sum_bool]; dsimp [p]; ring
    let f : Finset (Fin m) → (Fin m → Bool) → ℝ := fun B u =>
      if ∃ j ∈ B, u j = true then 1 else 0
    have hprod_p : ∀ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) =
        prodBernProb (fun j => 1 - b j) (eBool u) := by
      intro u
      unfold prodBernProb
      refine Finset.prod_congr rfl fun j _ => by cases h : u j <;> simp [p, eBool, h]
    -- Pointwise: 1_{target ∈ span(G_{eBool u})} ≤ ∏ B ∈ R, (f B u)^(x B)
    have hpt : ∀ u : Fin m → Bool,
        (if InColumnSpan g target (eBool u) then (1 : ℝ) else 0) ≤
          ∏ B ∈ R, (f B u) ^ (x B) := by
      intro u
      by_cases hsp : InColumnSpan g target (eBool u)
      · rw [if_pos hsp]
        have hall1 : ∀ B ∈ R, (f B u) ^ (x B) = 1 := by
          intro B hBR
          have hblk : IsBlocker g target B := hx_supp B (Finset.mem_filter.mp hBR).2
          have hinter : ∃ j ∈ B, u j = true := by
            by_contra hno; push_neg at hno
            have hsub : eBool u ⊆ Finset.univ \ B := by
              intro j hj
              rw [Finset.mem_sdiff]
              refine ⟨Finset.mem_univ j, fun hjB => ?_⟩
              have htrue : u j = true := (Finset.mem_filter.mp hj).2
              exact absurd htrue (hno j hjB)
            exact hblk (inColumnSpan_mono g target hsub hsp)
          simp [f, hinter]
        rw [Finset.prod_eq_one hall1]
      · rw [if_neg hsp]
        exact Finset.prod_nonneg fun B _ => Real.rpow_nonneg (by dsimp [f]; split_ifs <;> norm_num) _
    -- Apply Finner's inequality
    have hfinner := finner_inequality m (fun _ => Bool) p hp_nn hp_sum R id x
      (fun B hBR => (Finset.mem_filter.mp hBR).2)
      (fun j => by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => hx_nn B)) (hx_pack j)
        intro B hB; rw [Finset.mem_filter] at hB ⊢; exact ⟨Finset.mem_univ B, hB.2⟩)
      f (fun B _ u => by dsimp [f]; split_ifs <;> norm_num)
      (fun B _ u v huv => by
        dsimp [f]
        have hiff : (∃ j ∈ B, u j = true) ↔ (∃ j ∈ B, v j = true) :=
          exists_congr fun j => and_congr_right fun hj => by rw [huv j hj]
        simp only [hiff])
    -- Compute E[f B u] = 1 - ∏ j ∈ B, b j
    have hEf : ∀ B : Finset (Fin m),
        ∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) * f B u = 1 - ∏ j ∈ B, b j := by
      intro B
      have htot : ∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) = 1 := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun j _ => hp_sum j
      have hmiss : ∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) * (1 - f B u) = ∏ j ∈ B, b j := by
        have hterm : ∀ u : Fin m → Bool,
            (∏ j : Fin m, p j (u j)) * (1 - f B u) =
              ∏ j : Fin m, (if j ∈ B then (if u j = false then b j else 0) else p j (u j)) := by
          intro u
          by_cases hex : ∃ j ∈ B, u j = true
          · simp only [f, if_pos hex, sub_self, mul_zero]
            obtain ⟨j₀, hj₀B, hj₀t⟩ := hex
            symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀B, hj₀t])
          · simp only [f, if_neg hex, sub_zero, mul_one]
            push_neg at hex
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hjB : j ∈ B
            · have hf : u j = false := Bool.eq_false_iff.mpr (hex j hjB)
              simp [hjB, hf, p]
            · simp [hjB]
        simp_rw [hterm]
        rw [(Fintype.prod_sum (fun (j : Fin m) (c : Bool) =>
          if j ∈ B then if c = false then b j else 0 else p j c)).symm]
        have hcoord : ∀ j : Fin m,
            ∑ c : Bool, (if j ∈ B then if c = false then b j else 0 else p j c) =
              if j ∈ B then b j else 1 := by
          intro j
          by_cases hjB : j ∈ B
          · simp [hjB]
          · simp only [if_neg hjB]; exact hp_sum j
        simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext j; simp
      have hadd : (∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) * f B u) +
          (∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) * (1 - f B u)) =
          ∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      linarith
    calc ∑ A : Finset (Fin m), (if InColumnSpan g target A then prodBernProb (fun j => 1 - b j) A else 0)
        = ∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) *
            (if InColumnSpan g target (eBool u) then 1 else 0) := by
            rw [← Fintype.sum_equiv eBool _ _ (fun _ => rfl)]
            refine Finset.sum_congr rfl fun u _ => by rw [hprod_p u]; split_ifs <;> ring
      _ ≤ ∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) * (∏ B ∈ R, (f B u) ^ (x B)) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt u)
              (Finset.prod_nonneg fun j _ => hp_nn j _)
      _ ≤ ∏ B ∈ R, (∑ u : Fin m → Bool, (∏ j : Fin m, p j (u j)) * f B u) ^ (x B) := hfinner
      _ = ∏ B ∈ R, (1 - ∏ j ∈ B, b j) ^ (x B) := Finset.prod_congr rfl fun B _ => by rw [hEf B]
  -- Second inequality: 1 - u ≤ exp(-u)
  have h2 : ∏ B ∈ R, (1 - ∏ j ∈ B, b j) ^ (x B) ≤
      Real.exp (-(∑ B : Finset (Fin m), x B * ∏ j ∈ B, b j)) := by
    have hsum_R : ∑ B : Finset (Fin m), x B * ∏ j ∈ B, b j = ∑ B ∈ R, x B * ∏ j ∈ B, b j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B => 0 < x B)]
      have h0 : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => ¬ 0 < x B),
          x B * ∏ j ∈ B, b j = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        have hx0 : x B = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hB).2) (hx_nn B)
        rw [hx0, zero_mul]
      rw [h0, add_zero]
    rw [hsum_R, ← Finset.sum_neg_distrib, Real.exp_sum]
    have hprod_le1 : ∀ B : Finset (Fin m), ∏ j ∈ B, b j ≤ 1 := by
      intro B
      induction B using Finset.induction_on with
      | empty => simp
      | @insert j B' hjB' ih =>
        rw [Finset.prod_insert hjB']
        exact mul_le_one₀ (hb1 j).le (Finset.prod_nonneg fun i _ => (hb0 i).le) ih
    have hterm_le : ∀ B ∈ R, (1 - ∏ j ∈ B, b j) ^ (x B) ≤ Real.exp (-(x B * ∏ j ∈ B, b j)) := by
      intro B hBR
      have h1mu : 1 - ∏ j ∈ B, b j ≤ Real.exp (-(∏ j ∈ B, b j)) := by
        have := Real.add_one_le_exp (-(∏ j ∈ B, b j)); linarith
      have hnn : 0 ≤ 1 - ∏ j ∈ B, b j := by linarith [hprod_le1 B]
      have hxpos : 0 < x B := (Finset.mem_filter.mp hBR).2
      calc (1 - ∏ j ∈ B, b j) ^ (x B)
          ≤ (Real.exp (-(∏ j ∈ B, b j))) ^ (x B) := Real.rpow_le_rpow hnn h1mu hxpos.le
        _ = Real.exp (-(x B * ∏ j ∈ B, b j)) := by rw [← Real.exp_mul]; congr 1; ring
    have hterm_nn : ∀ B ∈ R, 0 ≤ (1 - ∏ j ∈ B, b j) ^ (x B) := fun B _ =>
      Real.rpow_nonneg (by linarith [hprod_le1 B]) _
    have hprod_ind : ∀ S : Finset (Finset (Fin m)),
        (∀ B ∈ S, 0 ≤ (1 - ∏ j ∈ B, b j) ^ (x B)) →
        (∀ B ∈ S, (1 - ∏ j ∈ B, b j) ^ (x B) ≤ Real.exp (-(x B * ∏ j ∈ B, b j))) →
        ∏ B ∈ S, (1 - ∏ j ∈ B, b j) ^ (x B) ≤ ∏ B ∈ S, Real.exp (-(x B * ∏ j ∈ B, b j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert B S' hBS' ih =>
        intro hnn hle
        rw [Finset.prod_insert hBS', Finset.prod_insert hBS']
        exact mul_le_mul (hle B (Finset.mem_insert_self B S'))
          (ih (fun T hT => hnn T (Finset.mem_insert_of_mem hT))
              (fun T hT => hle T (Finset.mem_insert_of_mem hT)))
          (Finset.prod_nonneg fun T hT => hnn T (Finset.mem_insert_of_mem hT))
          (Real.exp_pos _).le
    exact hprod_ind R hterm_nn hterm_le
  exact ⟨h1, h2⟩

/-- **Theorem 1, Part 4b (Uniform `BSC(α)` fractional blocker packing bound):**
When `α_j = α` (`b_α = α / (1 - α)`) and `w = ∑_B x_B > 0`:
`|β(y)| ≤ exp(-w * b_α ^ (m / w))`. -/
theorem fk_uniform_packing_bound {m k : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (x : Finset (Fin m) → ℝ)
    (hx_nn : ∀ B, 0 ≤ x B)
    (hx_supp : ∀ B, 0 < x B → IsBlocker g target B)
    (hx_pack : ∀ j : Fin m, ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B ≤ 1)
    (hw_pos : 0 < ∑ B : Finset (Fin m), x B)
    (y : Fin m → ZMod 2) :
    let bα := α / (1 - α)
    let w := ∑ B : Finset (Fin m), x B
    |posteriorBias g target (fun _ => α) y| ≤ Real.exp (-w * bα ^ ((m : ℝ) / w)) := by
  intro bα w
  have hb0 : 0 < bα := div_pos hα0 (by linarith)
  have hb1 : bα < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hfk := fk_fractional_packing_bound g target (fun _ => α) (fun _ => hα0) (fun _ => hα1)
    x hx_nn hx_supp hx_pack y
  have hle : |posteriorBias g target (fun _ => α) y| ≤
      Real.exp (-(∑ B : Finset (Fin m), x B * bα ^ B.card)) := by
    have h1 := le_trans hfk.1 hfk.2
    simp only [Finset.prod_const] at h1
    exact h1
  refine le_trans hle (Real.exp_le_exp.mpr ?_)
  rw [neg_mul, neg_le_neg_iff]
  -- Jensen's inequality for convex u ↦ bα^u = exp(u * log bα) with weights (x B / w)
  have havg_le : ∑ B : Finset (Fin m), (x B / w) * (B.card : ℝ) ≤ (m : ℝ) / w := by
    have hsum_card : ∑ B : Finset (Fin m), x B * (B.card : ℝ) ≤ (m : ℝ) := by
      have hswap : ∑ B : Finset (Fin m), x B * (B.card : ℝ) =
          ∑ j : Fin m, ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1; norm_cast; congr 1; ext j; simp
      rw [hswap]
      calc ∑ j : Fin m, ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => hx_pack j
        _ = (m : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]
    have hdiv := div_le_div_of_nonneg_right hsum_card hw_pos.le
    rw [Finset.sum_div] at hdiv
    simpa [div_mul_eq_mul_div] using hdiv
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ => Real.exp (u * Real.log bα)) :=
    convexOn_exp.comp_linearMap (LinearMap.mulRight ℝ (Real.log bα))
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := fun B => x B / w)
    (p := fun B => (B.card : ℝ))
    (fun B _ => div_nonneg (hx_nn B) hw_pos.le)
    (by rw [← Finset.sum_div, div_self hw_pos.ne'])
    (fun _ _ => Set.mem_univ _)
  have hmono : Real.exp (((m : ℝ) / w) * Real.log bα) ≤
      Real.exp ((∑ B : Finset (Fin m), (x B / w) * (B.card : ℝ)) * Real.log bα) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_right havg_le (Real.log_neg hb0 hb1).le
  have hcomb : bα ^ ((m : ℝ) / w) ≤ ∑ B : Finset (Fin m), (x B / w) * bα ^ B.card := by
    calc bα ^ ((m : ℝ) / w)
        = Real.exp (((m : ℝ) / w) * Real.log bα) := by rw [Real.rpow_def_of_pos hb0, mul_comm]
      _ ≤ Real.exp ((∑ B : Finset (Fin m), (x B / w) * (B.card : ℝ)) * Real.log bα) := hmono
      _ ≤ ∑ B : Finset (Fin m), (x B / w) * Real.exp ((B.card : ℝ) * Real.log bα) := by
          simpa [smul_eq_mul] using hjensen
      _ = ∑ B : Finset (Fin m), (x B / w) * bα ^ B.card := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, mul_comm (Real.log bα)]
  have hmul := mul_le_mul_of_nonneg_left hcomb hw_pos.le
  rw [Finset.mul_sum] at hmul
  refine le_trans hmul (le_of_eq ?_)
  refine Finset.sum_congr rfl fun B _ => ?_
  change w * (x B / w * bα ^ B.card) = x B * bα ^ B.card
  rw [← mul_assoc, mul_div_cancel₀ _ hw_pos.ne']

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
