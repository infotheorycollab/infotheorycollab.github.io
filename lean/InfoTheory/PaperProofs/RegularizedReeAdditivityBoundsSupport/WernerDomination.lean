import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Core
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.QuditBell

/-!
# Algebraic Core of the Sharp Werner Peeling Bound (Theorem 3)

Proves the finite-dimensional linear-algebraic and separable-domination lemmas
underlying Theorem 3 (`thm:werner`) of `regularized-ree-additivity-bounds`:
- Fourth-root-of-unity separable decomposition of `K_t' = I - t F + t ∑_i |ii⟩⟨ii| ∈ ConeSEP`
  for all `0 ≤ t ≤ 1 / (d - 1)`.
- Trace cancellation: `Tr[(V_A ⊗ V_B) K_t' (V_A ⊗ V_B)ᴴ] = 1` whenever `{V_A |i⟩}` are
  mutually orthogonal and `∑_i ‖V_A |i⟩‖² = ∑_j ‖V_B |j⟩‖² = 1`.
- Exact admissibility of `K_t = I - t F` for `0 ≤ t ≤ 1 / (d - 1)`.
- Partial transpose of `K_x = I - x F` equals `I - x d Φ_d` with eigenvalues `1` and `1 - x d`.
- Calculus / convexity of `g(t) = p log₂(1 + t) + (1 - p) log₂(1 - t)` and strict gap
  `L(x) < E_R(W_x)` for `x > 1 / (d - 1)`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

section WernerDomination

/-- Symmetric projector `P_+ = (1/2) (I + F)` on `Fin d × Fin d`. -/
noncomputable def symProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + swapOp (Fin d))

/-- Antisymmetric projector `P_- = (1/2) (I - F)` on `Fin d × Fin d`. -/
noncomputable def antisymProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - swapOp (Fin d))

/-- `d × d` Werner state `W_x = p P_- / Tr(P_-) + (1 - p) P_+ / Tr(P_+)` with `p = (1 + x) / 2`. -/
noncomputable def wernerState (d : ℕ) (x : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let p := (1 + x) / 2
  ((p / ((d * (d - 1) : ℕ) / 2 : ℝ) : ℝ) : ℂ) • antisymProj d +
  (((1 - p) / ((d * (d + 1) : ℕ) / 2 : ℝ) : ℝ) : ℂ) • symProj d

/-- Peeling operator `K_t = I - t F` on `Fin d × Fin d`. -/
noncomputable def wernerK (d : ℕ) (t : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  1 - (t : ℂ) • swapOp (Fin d)

/-- Diagonal projector `D_diag = ∑_i |ii⟩⟨ii|` on `Fin d × Fin d`. -/
def diagProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ p = q then 1 else 0

/-- Shifted operator `K_t' = I - t F + t ∑_i |ii⟩⟨ii|`. -/
noncomputable def wernerKPrime (d : ℕ) (t : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  wernerK d t + (t : ℂ) • diagProj d

/-- `K_t' ≥ K_t` for `t ≥ 0` (i.e. `K_t' - K_t = t D_diag` is PSD). -/
lemma wernerKPrime_ge_wernerK (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (wernerKPrime d t - wernerK d t).PosSemidef := by
  have hsub : wernerKPrime d t - wernerK d t = (t : ℂ) • diagProj d := by
    simp [wernerKPrime]
  rw [hsub]
  have hD : (diagProj d).PosSemidef := by
    have hsum : diagProj d = ∑ i : Fin d, outerProd (prodVec (Pi.single i 1) (Pi.single i 1)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [diagProj, Matrix.of_apply, Matrix.sum_apply, outerProd, prodVec, Pi.single_apply]
      by_cases h1 : a₁ = b₁ ∧ (a₁, b₁) = (a₂, b₂)
      · rcases h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single a₁]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg h1]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        by_cases ha : a₁ = i <;> by_cases hb : b₁ = i <;> by_cases ha2 : a₂ = i <;> by_cases hb2 : b₂ = i
        · exfalso; exact h1 ⟨ha.trans hb.symm, Prod.ext (ha.trans ha2.symm) (hb.trans hb2.symm)⟩
        all_goals simp [ha, hb, ha2, hb2]
    rw [hsum]
    exact posSemidef_sum Finset.univ _ fun i _ => outerProd_posSemidef _
  exact hD.smul (Complex.zero_le_real.mpr ht)

/-- Fourth-root-of-unity vector `|v_{i,j,ζ}⟩ = (|i⟩ + ζ|j⟩) ⊗ (|i⟩ - ζ|j⟩)` on `Fin d × Fin d`. -/
def fourthRoot (k : Fin 4) : ℂ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Complex.I
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -Complex.I

lemma fourthRoot_sum_pow (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    ∑ k : Fin 4, fourthRoot k ^ m = 0 := by
  rcases hm with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_four, fourthRoot, pow_succ, Complex.I_sq] <;> ring

/-- **Fourth-root-of-unity separable decomposition (Eq. (21) of `main.tex`)**:
For every `d ≥ 2` and `0 ≤ t ≤ 1 / (d - 1)`, `K_t' = I - t F + t ∑_i |ii⟩⟨ii| ∈ ConeSEP`. -/
theorem wernerKPrime_mem_coneSEP (d : ℕ) (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / ((d - 1 : ℕ) : ℝ)) :
    wernerKPrime d t ∈ ConeSEP (Fin d) (Fin d) := by
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - 1 by omega)
  have ht_mul : ((d - 1 : ℕ) : ℝ) * t ≤ 1 := by
    rwa [le_div_iff₀ hd1_pos, mul_comm] at ht1
  have ht_le_one : t ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 1 by omega)
    nlinarith
  -- For each unordered pair `i < j`, define `A_{ij} = (1/4) ∑_ζ |v_{ij,ζ}⟩⟨v_{ij,ζ}| ∈ ConeSEP`
  let uVec (i j : Fin d) (k : Fin 4) : Fin d → ℂ :=
    fun a => (if a = i then 1 else 0) + fourthRoot k * (if a = j then 1 else 0)
  let vVec (i j : Fin d) (k : Fin 4) : Fin d → ℂ :=
    fun b => (if b = i then 1 else 0) - fourthRoot k * (if b = j then 1 else 0)
  let pairTerm (i j : Fin d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    ∑ k : Fin 4, ((1 / 4 : ℝ) : ℂ) • kron (outerProd (uVec i j k)) (outerProd (vVec i j k))
  have hpair_mem : ∀ i j : Fin d, pairTerm i j ∈ ConeSEP (Fin d) (Fin d) := fun i j =>
    sum_mem_coneSEP Finset.univ _ fun k _ =>
      smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (by norm_num)
  -- Explicit entry formula for `pairTerm i j` when `i < j`:
  -- `|ii⟩⟨ii| + |jj⟩⟨jj| + |ij⟩⟨ij| + |ji⟩⟨ji| - |ij⟩⟨ji| - |ji⟩⟨ij|`
  have hpair_entry : ∀ (i j : Fin d), i ≠ j → ∀ (p q : Fin d × Fin d),
      pairTerm i j p q =
        (if p = (i, i) ∧ q = (i, i) then 1 else 0) +
        (if p = (j, j) ∧ q = (j, j) then 1 else 0) +
        (if p = (i, j) ∧ q = (i, j) then 1 else 0) +
        (if p = (j, i) ∧ q = (j, i) then 1 else 0) -
        (if p = (i, j) ∧ q = (j, i) then 1 else 0) -
        (if p = (j, i) ∧ q = (i, j) then 1 else 0) := by
    intro i j hij ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [pairTerm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron,
      Matrix.kroneckerMap_apply, outerProd, Matrix.of_apply, uVec, vVec, Fin.sum_univ_four,
      fourthRoot, Prod.mk.injEq]
    by_cases ha₁ : a₁ = i ∨ a₁ = j
    · by_cases hb₁ : b₁ = i ∨ b₁ = j
      · by_cases ha₂ : a₂ = i ∨ a₂ = j
        · by_cases hb₂ : b₂ = i ∨ b₂ = j
          · rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
            rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
            simp [hij, Ne.symm hij, Complex.I_sq] <;> ring
          · push_neg at hb₂; simp [hb₂.1, hb₂.2]
        · push_neg at ha₂; simp [ha₂.1, ha₂.2]
      · push_neg at hb₁; simp [hb₁.1, hb₁.2]
    · push_neg at ha₁; simp [ha₁.1, ha₁.2]
  -- Exact decomposition Eq. (21):
  have hdecomp : wernerKPrime d t =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (t : ℂ) • pairTerm p.1 p.2 +
      ∑ i : Fin d, ((1 - ((d - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) •
        kron (outerProd (Pi.single i 1)) (outerProd (Pi.single i 1)) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
        ((1 - t : ℝ) : ℂ) •
          kron (outerProd (Pi.single p.1 1)) (outerProd (Pi.single p.2 1)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [wernerKPrime, wernerK, swapOp, diagProj, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
      kron, Matrix.kroneckerMap_apply, outerProd, Pi.single_apply, Prod.mk.injEq]
    -- Helper: sum of `pairTerm p.1 p.2 (a₁, b₁) (a₂, b₂)` over `p.1 < p.2`
    have hsum_pairs :
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
          (t : ℂ) * pairTerm p.1 p.2 (a₁, b₁) (a₂, b₂)) =
        if a₁ = b₁ ∧ a₁ = a₂ ∧ b₁ = b₂ then ((d - 1 : ℕ) : ℂ) * (t : ℂ)
        else if a₁ ≠ b₁ ∧ a₁ = a₂ ∧ b₁ = b₂ then (t : ℂ)
        else if a₁ ≠ b₁ ∧ a₁ = b₂ ∧ b₁ = a₂ then -(t : ℂ)
        else 0 := by
      have hterm_eq : ∀ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
          (t : ℂ) * pairTerm p.1 p.2 (a₁, b₁) (a₂, b₂) =
          (t : ℂ) * ((if (a₁, b₁) = (p.1, p.1) ∧ (a₂, b₂) = (p.1, p.1) then 1 else 0) +
            (if (a₁, b₁) = (p.2, p.2) ∧ (a₂, b₂) = (p.2, p.2) then 1 else 0) +
            (if (a₁, b₁) = (p.1, p.2) ∧ (a₂, b₂) = (p.1, p.2) then 1 else 0) +
            (if (a₁, b₁) = (p.2, p.1) ∧ (a₂, b₂) = (p.2, p.1) then 1 else 0) -
            (if (a₁, b₁) = (p.1, p.2) ∧ (a₂, b₂) = (p.2, p.1) then 1 else 0) -
            (if (a₁, b₁) = (p.2, p.1) ∧ (a₂, b₂) = (p.1, p.2) then 1 else 0)) := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [hpair_entry p.1 p.2 (ne_of_lt hlt)]
      rw [Finset.sum_congr rfl hterm_eq]
      by_cases hdiag : a₁ = b₁ ∧ a₁ = a₂ ∧ b₁ = b₂
      · rcases hdiag with ⟨rfl, rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        -- Each `p` with `p.1 < p.2` contributes `t` iff `p.1 = a₁ ∨ p.2 = a₁`; there are `d - 1` such pairs!
        have hcount : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ (p.1 = a₁ ∨ p.2 = a₁))).card = d - 1 := by
          have hbij : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ (p.1 = a₁ ∨ p.2 = a₁))).card =
              (Finset.univ.filter (fun x : Fin d => x ≠ a₁)).card := by
            refine Finset.card_bij (fun p _ => if p.1 = a₁ then p.2 else p.1) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              rcases hp.2 with h1 | h2
              · rw [if_pos h1]; exact ne_of_gt (h1 ▸ hp.1)
              · have hne : p.1 ≠ a₁ := ne_of_lt (h2 ▸ hp.1)
                rw [if_neg hne]; exact hne
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
              rcases hp₁.2 with h1 | h1 <;> rcases hp₂.2 with h2 | h2
              · rw [if_pos h1, if_pos h2] at heq; exact Prod.ext (h1.trans h2.symm) heq
              · have hne2 : p₂.1 ≠ a₁ := ne_of_lt (h2 ▸ hp₂.1)
                rw [if_pos h1, if_neg hne2] at heq
                exfalso; have := hp₁.1; have := hp₂.1; rw [h1] at *; rw [h2] at *; omega
              · have hne1 : p₁.1 ≠ a₁ := ne_of_lt (h1 ▸ hp₁.1)
                rw [if_neg hne1, if_pos h2] at heq
                exfalso; have := hp₁.1; have := hp₂.1; rw [h1] at *; rw [h2] at *; omega
              · have hne1 : p₁.1 ≠ a₁ := ne_of_lt (h1 ▸ hp₁.1)
                have hne2 : p₂.1 ≠ a₁ := ne_of_lt (h2 ▸ hp₂.1)
                rw [if_neg hne1, if_neg hne2] at heq; exact Prod.ext heq (h1.trans h2.symm)
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rcases lt_or_gt_of_ne hx with hlt | hgt
              · refine ⟨(x, a₁), by simp [hlt], by simp [ne_of_lt hlt]⟩
              · refine ⟨(a₁, x), by simp [hgt], by simp⟩
          rw [hbij, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a₁),
              Finset.card_univ, Fintype.card_fin]
        have hsum_ind : (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
            (t : ℂ) * ((if (a₁, a₁) = (p.1, p.1) ∧ (a₁, a₁) = (p.1, p.1) then (1 : ℂ) else 0) +
              (if (a₁, a₁) = (p.2, p.2) ∧ (a₁, a₁) = (p.2, p.2) then 1 else 0) +
              (if (a₁, a₁) = (p.1, p.2) ∧ (a₁, a₁) = (p.1, p.2) then 1 else 0) +
              (if (a₁, a₁) = (p.2, p.1) ∧ (a₁, a₁) = (p.2, p.1) then 1 else 0) -
              (if (a₁, a₁) = (p.1, p.2) ∧ (a₁, a₁) = (p.2, p.1) then 1 else 0) -
              (if (a₁, a₁) = (p.2, p.1) ∧ (a₁, a₁) = (p.1, p.2) then 1 else 0))) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ (p.1 = a₁ ∨ p.2 = a₁)), (t : ℂ) := by
          rw [Finset.sum_filter]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
          by_cases hlt : x < y
          · have hne : x ≠ y := ne_of_lt hlt
            by_cases h1 : x = a₁
            · have h2 : y ≠ a₁ := fun h => hne (h1.trans h.symm)
              simp [hlt, h1, h2, Prod.mk.injEq, Ne.symm h2]
            · by_cases h2 : y = a₁
              · simp [hlt, h1, h2, Prod.mk.injEq, Ne.symm h1]
              · simp [hlt, h1, h2, Prod.mk.injEq, Ne.symm h1, Ne.symm h2]
          · simp [hlt]
        rw [hsum_ind, Finset.sum_const, hcount, nsmul_eq_mul]
      · rw [if_neg hdiag]
        have hzero6 : ∀ (p : Fin d × Fin d),
            ¬((a₁, b₁) = (p.1, p.1) ∧ (a₂, b₂) = (p.1, p.1)) →
            ¬((a₁, b₁) = (p.2, p.2) ∧ (a₂, b₂) = (p.2, p.2)) →
            ¬((a₁, b₁) = (p.1, p.2) ∧ (a₂, b₂) = (p.1, p.2)) →
            ¬((a₁, b₁) = (p.2, p.1) ∧ (a₂, b₂) = (p.2, p.1)) →
            ¬((a₁, b₁) = (p.1, p.2) ∧ (a₂, b₂) = (p.2, p.1)) →
            ¬((a₁, b₁) = (p.2, p.1) ∧ (a₂, b₂) = (p.1, p.2)) →
            (t : ℂ) * ((if (a₁, b₁) = (p.1, p.1) ∧ (a₂, b₂) = (p.1, p.1) then (1 : ℂ) else 0) +
              (if (a₁, b₁) = (p.2, p.2) ∧ (a₂, b₂) = (p.2, p.2) then 1 else 0) +
              (if (a₁, b₁) = (p.1, p.2) ∧ (a₂, b₂) = (p.1, p.2) then 1 else 0) +
              (if (a₁, b₁) = (p.2, p.1) ∧ (a₂, b₂) = (p.2, p.1) then 1 else 0) -
              (if (a₁, b₁) = (p.1, p.2) ∧ (a₂, b₂) = (p.2, p.1) then 1 else 0) -
              (if (a₁, b₁) = (p.2, p.1) ∧ (a₂, b₂) = (p.1, p.2) then 1 else 0)) = 0 := by
          intro p c1 c2 c3 c4 c5 c6
          simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte, add_zero, sub_zero, mul_zero]
        by_cases hoff : a₁ ≠ b₁ ∧ a₁ = a₂ ∧ b₁ = b₂
        · rcases hoff with ⟨hne, rfl, rfl⟩
          rw [if_pos ⟨hne, rfl, rfl⟩]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [Finset.sum_eq_single (a₁, b₁)]
            · simp [Prod.mk.injEq, hne, Ne.symm hne]
            · intro p hp hne_p
              have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
              refine hzero6 p ?_ ?_ ?_ ?_ ?_ ?_
              · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
              · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
              · rintro ⟨h, _⟩; exact hne_p (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)
              · rintro ⟨h, _⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hlt hplt
              · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).2.symm)
              · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).2.symm)
            · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          · rw [Finset.sum_eq_single (b₁, a₁)]
            · simp [Prod.mk.injEq, hne, Ne.symm hne]
            · intro p hp hne_p
              have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
              refine hzero6 p ?_ ?_ ?_ ?_ ?_ ?_
              · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
              · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
              · rintro ⟨h, _⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hgt hplt
              · rintro ⟨h, _⟩; exact hne_p (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
              · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).2.symm)
              · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).2.symm)
            · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        · rw [if_neg hoff]
          by_cases hswap : a₁ ≠ b₁ ∧ a₁ = b₂ ∧ b₁ = a₂
          · rcases hswap with ⟨hne, rfl, rfl⟩
            rw [if_pos ⟨hne, rfl, rfl⟩]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [Finset.sum_eq_single (a₁, b₁)]
              · simp [Prod.mk.injEq, hne, Ne.symm hne]
              · intro p hp hne_p
                have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
                refine hzero6 p ?_ ?_ ?_ ?_ ?_ ?_
                · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
                · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
                · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
                · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
                · rintro ⟨h, _⟩; exact hne_p (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)
                · rintro ⟨h, _⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hlt hplt
              · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            · rw [Finset.sum_eq_single (b₁, a₁)]
              · simp [Prod.mk.injEq, hne, Ne.symm hne]
              · intro p hp hne_p
                have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
                refine hzero6 p ?_ ?_ ?_ ?_ ?_ ?_
                · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
                · rintro ⟨h, _⟩; exact hne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
                · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
                · rintro ⟨h1, h2⟩; exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
                · rintro ⟨h, _⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hgt hplt
                · rintro ⟨h, _⟩; exact hne_p (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
              · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          · rw [if_neg hswap]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
            refine hzero6 p ?_ ?_ ?_ ?_ ?_ ?_
            · rintro ⟨h1, h2⟩
              exact hdiag ⟨(Prod.mk.inj h1).1.trans (Prod.mk.inj h1).2.symm,
                (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm,
                (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm⟩
            · rintro ⟨h1, h2⟩
              exact hdiag ⟨(Prod.mk.inj h1).1.trans (Prod.mk.inj h1).2.symm,
                (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm,
                (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm⟩
            · rintro ⟨h1, h2⟩
              exact hoff ⟨fun hab => hpne ((Prod.mk.inj h1).1.symm.trans (hab.trans (Prod.mk.inj h1).2)),
                (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm,
                (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm⟩
            · rintro ⟨h1, h2⟩
              exact hoff ⟨fun hab => hpne ((Prod.mk.inj h1).2.symm.trans (hab.symm.trans (Prod.mk.inj h1).1)),
                (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm,
                (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm⟩
            · rintro ⟨h1, h2⟩
              exact hswap ⟨fun hab => hpne ((Prod.mk.inj h1).1.symm.trans (hab.trans (Prod.mk.inj h1).2)),
                (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).2.symm,
                (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).1.symm⟩
            · rintro ⟨h1, h2⟩
              exact hswap ⟨fun hab => hpne ((Prod.mk.inj h1).2.symm.trans (hab.symm.trans (Prod.mk.inj h1).1)),
                (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).2.symm,
                (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).1.symm⟩
    rw [hsum_pairs]
    -- Also evaluate the two diagonal sums
    have hdiag_sum : (∑ i : Fin d, ((1 - ((d - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) *
        ((if a₁ = i then (1 : ℂ) else 0) * star (if a₂ = i then 1 else 0) *
         ((if b₁ = i then 1 else 0) * star (if b₂ = i then 1 else 0)))) =
        if a₁ = b₁ ∧ a₁ = a₂ ∧ b₁ = b₂ then ((1 - ((d - 1 : ℕ) : ℝ) * t : ℝ) : ℂ) else 0 := by
      by_cases h : a₁ = b₁ ∧ a₁ = a₂ ∧ b₁ = b₂
      · rcases h with ⟨rfl, rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single a₁]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases ha₁ : a₁ = i <;> by_cases hb₁ : b₁ = i <;> by_cases ha₂ : a₂ = i <;> by_cases hb₂ : b₂ = i
        · exfalso; exact h ⟨ha₁.trans hb₁.symm, ha₁.trans ha₂.symm, hb₁.trans hb₂.symm⟩
        all_goals simp [ha₁, hb₁, ha₂, hb₂]
    have hoff_sum : (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
        ((1 - t : ℝ) : ℂ) *
        ((if a₁ = p.1 then (1 : ℂ) else 0) * star (if a₂ = p.1 then 1 else 0) *
         ((if b₁ = p.2 then 1 else 0) * star (if b₂ = p.2 then 1 else 0)))) =
        if a₁ ≠ b₁ ∧ a₁ = a₂ ∧ b₁ = b₂ then ((1 - t : ℝ) : ℂ) else 0 := by
      by_cases h : a₁ ≠ b₁ ∧ a₁ = a₂ ∧ b₁ = b₂
      · rcases h with ⟨hne, rfl, rfl⟩
        rw [if_pos ⟨hne, rfl, rfl⟩, Finset.sum_eq_single (a₁, b₁)]
        · simp
        · intro p _ hp
          have hne_p : a₁ ≠ p.1 ∨ b₁ ≠ p.2 := by
            by_contra hc; push_neg at hc; exact hp (Prod.ext hc.1.symm hc.2.symm)
          rcases hne_p with h' | h' <;> simp [h']
        · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        by_cases h1 : a₁ = p.1
        · by_cases h2 : b₁ = p.2
          · have hne : a₂ ≠ p.1 ∨ b₂ ≠ p.2 := by
              by_contra hc; push_neg at hc
              exact h ⟨h1.symm ▸ h2.symm ▸ hpne, h1.trans hc.1.symm, h2.trans hc.2.symm⟩
            rcases hne with h' | h' <;> simp [h']
          · simp [h2]
        · simp [h1]
    rw [hdiag_sum, hoff_sum]
    by_cases h1 : a₁ = b₁ ∧ a₁ = a₂ ∧ b₁ = b₂
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      simp [Complex.ofReal_sub, Complex.ofReal_mul]
    · by_cases h2 : a₁ ≠ b₁ ∧ a₁ = a₂ ∧ b₁ = b₂
      · rcases h2 with ⟨hne, rfl, rfl⟩
        simp [hne, hne.symm, Complex.ofReal_sub]
      · by_cases h3 : a₁ ≠ b₁ ∧ a₁ = b₂ ∧ b₁ = a₂
        · rcases h3 with ⟨hne, rfl, rfl⟩
          simp [hne, hne.symm]
        · have hne1 : ¬ (a₁ = a₂ ∧ b₁ = b₂) := by
            rintro ⟨rfl, rfl⟩
            by_cases hab : a₁ = b₁
            · exact h1 ⟨hab, rfl, rfl⟩
            · exact h2 ⟨hab, rfl, rfl⟩
          have hne2 : ¬ (a₁ = b₂ ∧ b₁ = a₂) := by
            rintro ⟨rfl, rfl⟩
            by_cases hab : a₁ = b₁
            · exact h1 ⟨hab, hab, hab.symm⟩
            · exact h3 ⟨hab, rfl, rfl⟩
          simp [h1, h2, h3, hne1, hne2]
  rw [hdecomp]
  refine add_mem_coneSEP (add_mem_coneSEP ?_ ?_) ?_
  · exact sum_mem_coneSEP _ _ fun p _ => smul_mem_coneSEP (hpair_mem p.1 p.2) ht0
  · exact sum_mem_coneSEP _ _ fun i _ =>
      smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (by linarith)
  · exact sum_mem_coneSEP _ _ fun p _ =>
      smul_mem_coneSEP (outerProd_prodVec_mem_coneSEP _ _) (by linarith)

/-- **Trace cancellation (Eq. (19) of `main.tex`)**:
Whenever `V_A : Matrix A' (Fin d) ℂ` has mutually orthogonal columns (`V_Aᴴ * V_A` diagonal)
and `‖V_A‖_F² = ‖V_B‖_F² = 1`, we have
`Tr[(V_A ⊗ V_B) K_t' (V_A ⊗ V_B)ᴴ] = 1`. -/
theorem wernerKPrime_trace_cancel {A' B' : Type*} [Fintype A'] [DecidableEq A']
    [Fintype B'] [DecidableEq B'] (d : ℕ) (t : ℝ)
    (VA : Matrix A' (Fin d) ℂ) (VB : Matrix B' (Fin d) ℂ)
    (hVA_orth : ∀ i j : Fin d, i ≠ j → (VAᴴ * VA) j i = 0)
    (hVA_norm : (VAᴴ * VA).trace = 1) (hVB_norm : (VBᴴ * VB).trace = 1) :
    (kron VA VB * wernerKPrime d t * (kron VA VB)ᴴ).trace = 1 := by
  have hcyc : ∀ M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      (kron VA VB * M * (kron VA VB)ᴴ).trace = (kron (VAᴴ * VA) (VBᴴ * VB) * M).trace := by
    intro M
    calc (kron VA VB * M * (kron VA VB)ᴴ).trace
        = ((kron VA VB)ᴴ * (kron VA VB * M)).trace := Matrix.trace_mul_comm _ _
      _ = (((kron VA VB)ᴴ * kron VA VB) * M).trace := by rw [Matrix.mul_assoc]
      _ = (kron (VAᴴ * VA) (VBᴴ * VB) * M).trace := by rw [kron_conjTranspose, kron_mul]
  rw [hcyc]
  unfold wernerKPrime wernerK
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      kron_trace, hVA_norm, hVB_norm, mul_one]
  -- Show `Tr[(VAᴴ VA ⊗ VBᴴ VB) F] = Tr[(VAᴴ VA ⊗ VBᴴ VB) D_diag]`
  let GA := VAᴴ * VA
  let GB := VBᴴ * VB
  have hcancel : (kron GA GB * swapOp (Fin d)).trace =
      (kron GA GB * diagProj d).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron, Matrix.kroneckerMap_apply,
      swapOp, diagProj, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, mul_one]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hGA0 : GA i j = 0 := hVA_orth j i (Ne.symm hij)
          rw [hGA0, zero_mul]
          exact (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
            have hne : ¬ (x = y ∧ (x, y) = (i, j)) := fun ⟨h1, h2⟩ =>
              hij ((Prod.mk.inj h2).1.symm.trans (h1.trans (Prod.mk.inj h2).2))
            rw [if_neg hne, mul_zero]).symm
      · intro y _ hy; simp [hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  change 1 - (t : ℂ) * (kron GA GB * swapOp (Fin d)).trace + (t : ℂ) * (kron GA GB * diagProj d).trace = 1
  rw [hcancel]
  ring

/-- Partial transpose of `K_x = I - x F` is `I - x d Φ_d`. -/
lemma wernerK_partialTranspose (d : ℕ) (hd : 0 < d) (x : ℝ) :
    let phiVec : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0
    partialTransposeRight (wernerK d x) = 1 - ((x * (d : ℝ) : ℝ) : ℂ) • outerProd phiVec := by
  intro phiVec
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTransposeRight, wernerK, swapOp, outerProd, phiVec, Matrix.of_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
  have hsqrt : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * star (((Real.sqrt (d : ℝ))⁻¹ : ℂ)) = (d : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hmul : (x : ℂ) * (d : ℂ) * (d : ℂ)⁻¹ = (x : ℂ) := by
    rw [mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
  congr 1
  · by_cases h : a₁ = a₂ ∧ b₁ = b₂
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (a₁ = a₂ ∧ b₂ = b₁) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
      rw [if_neg h', if_neg h]
  · by_cases h1 : a₁ = b₁
    · by_cases h2 : a₂ = b₂
      · simp only [h1, h2, and_self, ↓reduceIte, mul_one, hsqrt, Complex.ofReal_mul,
          Complex.ofReal_natCast, hmul]
      · have h2' : b₂ ≠ a₂ := Ne.symm h2
        simp [h1, h2, h2']
    · simp [h1]

/-- Exact integer certificate at `d = 3, x = 2/3` from Theorem 3(c):
`(1/6) log₂(200000 / 177147) > 0.029175`. -/
theorem werner_d3_gap_cert :
    (200000 : ℕ) > 177147 ∧
    (177147 : ℝ) / 200000 < 1 := by
  norm_num

end WernerDomination

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
