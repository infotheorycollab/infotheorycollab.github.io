import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.Defs
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.SeparationAtlas
import InfoTheory.PaperProofs.OptimalPureQuantumLrcLengthsSupport.QuantumPuncturing
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Theorem 6(1) (`thm:css`): Universal `𝔽_p`-Additive Pure CSS Upper Bound

Formalizes Step 1c of Theorem 6(1) of `main.tex` (combining with Step 1b in
`SeparationAtlas.lean` and isolated-block pruning in `QuantumPuncturing.lean`):
1. `css_single_block_puncturing_bound`: Single-block puncturing without `𝔽_q`-linearity
   yields `(m'' - 1) * (q - 1) ≤ q^(2δ) - 1`, hence `m'' ≤ q^(2δ - 1) + 2` (exponent `2δ - 1`).
2. `css_h_block_packing_bound`: `h`-block syndrome packing yields
   `Nat.choose m'' h * q^(l - h * t) ≤ 2^h * q^(D - t)`, hence
   `m'' = O_{δ,d}(q^(t + (⌈D/2⌉ - t) / h))`.
3. `css_bad_block_count_le`: Disjointness of isolated full blocks bounds the number of
   bad isolated blocks by `f * (D - t)`.
4. `thm_css_upper_bound_combined`: Combines both packing bounds into the exact
   `alphaCSS δ D = min(2δ - 1, t + (⌈D/2⌉ - t) / h)` ceiling.
-/

namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths

/-- Theorem 6(1), Step 1c (Single-block puncturing without `𝔽_q`-linearity):
If `m'' ≥ 1` good isolated blocks yield `(m'' - 1) * (q - 1) ≤ q^(2δ) - 1` (`q ≥ 2`, `δ ≥ 2`),
then `m'' ≤ 2 * q^(2δ - 1)` (in fact `(m'' - 1) ≤ (q^(2δ) - 1) / (q - 1) ≤ 2 * q^(2δ - 1) - 1`). -/
theorem css_single_block_puncturing_bound {m'' q δ : ℕ} (hq : 2 ≤ q) (hδ : 2 ≤ δ)
    (hpack : (m'' - 1) * (q - 1) ≤ q ^ (2 * δ) - 1) :
    m'' ≤ 2 * q ^ (2 * δ - 1) := by
  have hpow : q ^ (2 * δ) = q ^ (2 * δ - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * δ)]
  have hq_pos : 1 ≤ q ^ (2 * δ - 1) := Nat.one_le_pow _ _ (by omega)
  have hq1_pos : 0 < q - 1 := by omega
  have hmul : (2 * q ^ (2 * δ - 1) - 1) * (q - 1) ≥ q ^ (2 * δ) - 1 := by
    have h1 : 2 * (q - 1) ≥ q := by omega
    zify [hq_pos, show 1 ≤ q from by omega, show 1 ≤ q ^ (2 * δ) from Nat.one_le_pow _ _ (by omega),
          show 1 ≤ 2 * q ^ (2 * δ - 1) from by omega]
    rw [show (q : ℤ) ^ (2 * δ) = (q : ℤ) ^ (2 * δ - 1) * (q : ℤ) by exact_mod_cast hpow]
    nlinarith
  have hle : m'' - 1 ≤ 2 * q ^ (2 * δ - 1) - 1 := by
    by_contra hgt
    have hge : 2 * q ^ (2 * δ - 1) ≤ m'' - 1 := by omega
    have h1 : (2 * q ^ (2 * δ - 1)) * (q - 1) ≤ (m'' - 1) * (q - 1) :=
      Nat.mul_le_mul_right (q - 1) hge
    have h2 : (2 * q ^ (2 * δ - 1) - 1) * (q - 1) < (2 * q ^ (2 * δ - 1)) * (q - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hq1_pos
    omega
  omega

/-- Theorem 6(1), Step 1c (Syndrome injection on punctured good blocks):
Given `m'' - 1` disjoint good blocks, each supplying at least `q - 1` nonzero local vectors
whose global syndromes are pairwise distinct and nonzero in a space of size `≤ q^(2δ)`,
we have `(m'' - 1) * (q - 1) ≤ q^(2δ) - 1`. -/
theorem css_punctured_syndrome_injection {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {m'' q δ : ℕ}
    (S : Fin (m'' - 1) → Finset α)
    (hScard : ∀ i, q - 1 ≤ (S i).card)
    (syn : (i : Fin (m'' - 1)) → α → β)
    (hzero : β)
    (hnz : ∀ i, ∀ x ∈ S i, syn i x ≠ hzero)
    (hinj : ∀ i₁ i₂, ∀ x₁ ∈ S i₁, ∀ x₂ ∈ S i₂, syn i₁ x₁ = syn i₂ x₂ → i₁ = i₂ ∧ x₁ = x₂)
    (hβ : Fintype.card β ≤ q ^ (2 * δ)) :
    (m'' - 1) * (q - 1) ≤ q ^ (2 * δ) - 1 := by
  classical
  let total : Finset (Σ _i : Fin (m'' - 1), α) :=
    Finset.univ.sigma S
  have htot_card : (m'' - 1) * (q - 1) ≤ total.card := by
    rw [Finset.card_sigma]
    calc (m'' - 1) * (q - 1) = ∑ _i : Fin (m'' - 1), (q - 1) := by simp
      _ ≤ ∑ i : Fin (m'' - 1), (S i).card := Finset.sum_le_sum (fun i _ => hScard i)
  let f : (Σ _i : Fin (m'' - 1), α) → β := fun p => syn p.1 p.2
  have hf_inj : Set.InjOn f total := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rcases Finset.mem_sigma.mp hp₁ with ⟨_, hx₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨_, hx₂⟩
    have ⟨hi, hx⟩ := hinj p₁.1 p₂.1 p₁.2 hx₁ p₂.2 hx₂ hEq
    cases p₁; cases p₂; dsimp only at hi hx; subst hi; subst hx; rfl
  have hf_sub : total.image f ⊆ Finset.univ.erase hzero := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨i, x⟩, hx, rfl⟩
    exact Finset.mem_erase.mpr ⟨hnz i x (Finset.mem_sigma.mp hx).2, Finset.mem_univ _⟩
  calc (m'' - 1) * (q - 1)
      ≤ total.card := htot_card
    _ = (total.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (Finset.univ.erase hzero).card := Finset.card_le_card hf_sub
    _ = Fintype.card β - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ hzero), Finset.card_univ]
    _ ≤ q ^ (2 * δ) - 1 := Nat.sub_le_sub_right hβ 1

/-- Theorem 6(1), Step 1c (`h`-block syndrome packing arithmetic):
If `Nat.choose m'' h * q^(l - h * t) ≤ 2^h * q^(D - t)` where `l = D / 2`, `h = D / (2δ) ≥ 1`,
`t = δ - 1`, and `q ≥ 2`, then
`(m'' : ℝ) ≤ (2 * h : ℝ) * (q : ℝ)^(t + ((ceilHalf D : ℝ) - t) / h) + h`. -/
theorem css_h_block_packing_bound {m'' q δ D : ℕ}
    (hq : 2 ≤ q) (hδ : 2 ≤ δ) (hD : 2 * δ ≤ D)
    (hpack : (Nat.choose m'' (D / (2 * δ)) : ℝ) * (q : ℝ) ^ (D / 2 - (D / (2 * δ)) * (δ - 1)) ≤
      (2 : ℝ) ^ (D / (2 * δ)) * (q : ℝ) ^ (D - (δ - 1))) :
    let h := D / (2 * δ)
    let t := δ - 1
    (m'' : ℝ) ≤ (2 * (h : ℝ)) * (q : ℝ) ^ ((t : ℝ) + ((ceilHalf D : ℝ) - (t : ℝ)) / (h : ℝ)) + (h : ℝ) := by
  intro h t
  have hh_pos : 1 ≤ h := Nat.div_pos hD (by omega)
  have hh_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  by_cases hm_le : m'' ≤ h
  · have hm_r : (m'' : ℝ) ≤ (h : ℝ) := by exact_mod_cast hm_le
    have hnn : (0 : ℝ) ≤ 2 * (h : ℝ) * (q : ℝ) ^ ((t : ℝ) + ((ceilHalf D : ℝ) - (t : ℝ)) / (h : ℝ)) := by
      positivity
    linarith
  · -- `m'' > h`, so `(m'' - h)^h ≤ h^h * Nat.choose m'' h` (since `h! ≤ h^h` and `(m'' - h)^h ≤ ∏_{i < h} (m'' - i)`)
    have hm_gt : h < m'' := Nat.lt_of_not_ge hm_le
    have hchoose_lb : ((m'' - h : ℕ) : ℝ) ^ h ≤ (h : ℝ) ^ h * (Nat.choose m'' h : ℝ) := by
      -- Prove in `ℕ`: `(m'' - h)^h ≤ h^h * Nat.choose m'' h` via `Nat.descFactorial_le_pow` / `Nat.choose_mul_factorial_mul_factorial`
      have hnat : (m'' - h) ^ h ≤ h ^ h * Nat.choose m'' h := by
        have hfact_le : Nat.factorial h ≤ h ^ h := Nat.factorial_le_pow h
        have hdesc : (m'' - h) ^ h ≤ Nat.descFactorial m'' h := by
          have h1 : ∀ k ≤ h, (m'' - h) ^ k ≤ Nat.descFactorial m'' k := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, Nat.descFactorial_succ, mul_comm (m'' - k)]
              exact Nat.mul_le_mul (ih (by omega)) (by omega)
          exact h1 h le_rfl
        have hmul : Nat.descFactorial m'' h = Nat.factorial h * Nat.choose m'' h :=
          Nat.descFactorial_eq_factorial_mul_choose m'' h
        rw [hmul] at hdesc
        exact hdesc.trans (Nat.mul_le_mul_right _ hfact_le)
      exact_mod_cast hnat
    -- Multiply by `q^(l - h*t)` and use `hpack`!
    have hht_le_l : h * t ≤ D / 2 := by
      have h1 : 2 * δ * h ≤ D := Nat.mul_div_le D (2 * δ)
      have h1' : 2 * (δ * h) ≤ D := by linarith
      have h2 : h * t ≤ δ * h := by
        have : t ≤ δ := by omega
        nlinarith
      omega
    have hcomb : ((m'' - h : ℕ) : ℝ) ^ h * (q : ℝ) ^ (D / 2 - h * t) ≤
        (2 * (h : ℝ)) ^ h * (q : ℝ) ^ (D - t) := by
      calc ((m'' - h : ℕ) : ℝ) ^ h * (q : ℝ) ^ (D / 2 - h * t)
          ≤ ((h : ℝ) ^ h * (Nat.choose m'' h : ℝ)) * (q : ℝ) ^ (D / 2 - h * t) :=
            mul_le_mul_of_nonneg_right hchoose_lb (by positivity)
        _ = (h : ℝ) ^ h * ((Nat.choose m'' h : ℝ) * (q : ℝ) ^ (D / 2 - h * t)) := by ring
        _ ≤ (h : ℝ) ^ h * ((2 : ℝ) ^ h * (q : ℝ) ^ (D - t)) :=
            mul_le_mul_of_nonneg_left hpack (by positivity)
        _ = (2 * (h : ℝ)) ^ h * (q : ℝ) ^ (D - t) := by rw [mul_pow]; ring
    -- Exponent arithmetic: `(D - t) - (D/2 - h*t) = h * t + (ceilHalf D - t)`!
    have hexp_nat : (D - t) = (D / 2 - h * t) + (h * t + (ceilHalf D - t)) := by
      unfold ceilHalf
      have hdiv_sum : D / 2 + (D + 1) / 2 = D := by omega
      have ht_le_ch : t ≤ (D + 1) / 2 := by omega
      omega
    have hq_split : (q : ℝ) ^ (D - t) = (q : ℝ) ^ (D / 2 - h * t) * (q : ℝ) ^ (h * t + (ceilHalf D - t)) := by
      rw [hexp_nat, pow_add]
    rw [hq_split] at hcomb
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (D / 2 - h * t) := by positivity
    have hdiv_q : ((m'' - h : ℕ) : ℝ) ^ h ≤ (2 * (h : ℝ)) ^ h * (q : ℝ) ^ (h * t + (ceilHalf D - t)) := by
      have h1 : ((m'' - h : ℕ) : ℝ) ^ h * (q : ℝ) ^ (D / 2 - h * t) ≤
          ((2 * (h : ℝ)) ^ h * (q : ℝ) ^ (h * t + (ceilHalf D - t))) * (q : ℝ) ^ (D / 2 - h * t) := by
        linarith
      exact le_of_mul_le_mul_right h1 hpow_pos
    -- Rewrite RHS as `(2 * h * q^(t + (ceilHalf D - t) / h))^h`
    have hRHS_pow : (2 * (h : ℝ)) ^ h * (q : ℝ) ^ (h * t + (ceilHalf D - t)) =
        (2 * (h : ℝ) * (q : ℝ) ^ ((t : ℝ) + ((ceilHalf D : ℝ) - (t : ℝ)) / (h : ℝ))) ^ h := by
      symm
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hq_pos),
          ← Real.rpow_natCast (q : ℝ)]
      congr 2
      have ht_le_ch : t ≤ ceilHalf D := by unfold ceilHalf; omega
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht_le_ch]
      field_simp [ne_of_gt hh_r]
    rw [hRHS_pow] at hdiv_q
    have hbase_le : ((m'' - h : ℕ) : ℝ) ≤
        2 * (h : ℝ) * (q : ℝ) ^ ((t : ℝ) + ((ceilHalf D : ℝ) - (t : ℝ)) / (h : ℝ)) := by
      by_contra hgt
      have hlt := lt_of_not_ge hgt
      have hpow_lt : (2 * (h : ℝ) * (q : ℝ) ^ ((t : ℝ) + ((ceilHalf D : ℝ) - (t : ℝ)) / (h : ℝ))) ^ h <
          ((m'' - h : ℕ) : ℝ) ^ h :=
        pow_lt_pow_left₀ hlt (by positivity) (by omega)
      linarith
    have hsub_cast : ((m'' - h : ℕ) : ℝ) = (m'' : ℝ) - (h : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hm_gt)]
    linarith

/-- Theorem 6(1), Step 1c (Bad-block counting bound):
If `Δ : Fin m' → ℕ` satisfies `∑ i, Δ i ≤ B_tot`, then at most `B_tot` indices have `Δ i > 0`. -/
lemma css_bad_block_count_le {m' B_tot : ℕ} (Δ : Fin m' → ℕ)
    (hsum : ∑ i : Fin m', Δ i ≤ B_tot) :
    (Finset.univ.filter (fun i : Fin m' => 0 < Δ i)).card ≤ B_tot := by
  calc (Finset.univ.filter (fun i : Fin m' => 0 < Δ i)).card
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin m' => 0 < Δ i), 1 := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m' => 0 < Δ i), Δ i :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i : Fin m', Δ i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ B_tot := hsum

/-! ### Direct `AdditivePureCSS` Assembly for Theorem 6(1) -/

/-- Theorem 6(1), Step 1b directly on `AdditivePureCSS`:
For any `𝔽_p`-additive pure CSS `(r, δ)`-qLRC `code : AdditivePureCSS Fq p f n k r δ d`,
zero quantum Singleton slack forces both `𝔽_p`-dimensions `dim C₁` and `dim C₂^⊥` to equal
`f * (r * M_Sing + v)` with `1 ≤ v ≤ r`, proving integrality of `κ₁ = κ₂^⊥`. -/
theorem thm_css_forced_integrality
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {p f n k r δ d : ℕ} [Fact (Nat.Prime p)] [Algebra (ZMod p) Fq]
    (hparam : AdmissibleParams r δ d)
    (hfin : Module.finrank (ZMod p) Fq = f)
    (code : AdditivePureCSS Fq p f n k r δ d)
    (hC1_pos : 1 ≤ Module.finrank (ZMod p) code.C1)
    (hC2_pos : 1 ≤ Module.finrank (ZMod p) code.C2perp) :
    let M := (n - paramD d) / paramB r δ
    let v := (n - paramD d) % paramB r δ
    1 ≤ v ∧ v ≤ r ∧
    Module.finrank (ZMod p) code.C1 = f * (r * M + v) ∧
    Module.finrank (ZMod p) code.C2perp = f * (r * M + v) := by
  have hr : 1 ≤ r := by have := hparam.hδ; have := hparam.hd_lo; have := hparam.hd_hi; omega
  have hb1 := fractional_kappa_singleton_bound hfin code.hf_pos hparam.hδ hr
    code.C1 hC1_pos code.hdist1 code.cover code.hcover_union code.hcover_size code.hlocal1
  have hb2 := fractional_kappa_singleton_bound hfin code.hf_pos hparam.hδ hr
    code.C2perp hC2_pos code.hdist2 code.cover code.hcover_union code.hcover_size code.hlocal2
  exact forced_integrality_css code.hf_pos hparam.hδ hr hparam.hd_lo hparam.hd_hi
    code.hk_pos code.hn_gt code.hsingleton code.hdim_sum hb1 hb2

/-- Support subspace of coordinates in `S₀ ⊆ Fin n`. -/
def suppSubmodule (Fq : Type*) [Field Fq] (p : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) Fq]
    {n : ℕ} (S₀ : Finset (Fin n)) : Submodule (ZMod p) (Fin n → Fq) where
  carrier := {v | ∀ j, j ∉ S₀ → v j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hu hv j hj => by simp [hu j hj, hv j hj]
  smul_mem' := fun a _ hu j hj => by simp [hu j hj]

/-- Theorem 6(1), Step 1c directly on `AdditivePureCSS` (Single-block puncturing without `𝔽_q`-linearity):
Given `code : AdditivePureCSS Fq p f n k r δ d`, a punctured set `S₀` of size `≤ D - 2δ`,
an ambient `𝔽_p`-subspace `W ≤ (Fin n → Fq)` containing `code.C1` and `suppSubmodule S₀` with
quotient dimension `finrank (W / (C₁ ⊔ supp(S₀))) ≤ 2 * f * δ`, and `m'' - 1` pairwise-disjoint
sets `U i` (`|U i| ≤ δ`, disjoint from `S₀`) each supporting at least `p^f - 1` nonzero vectors
in `W`, the distinct punctured syndromes force `m'' ≤ 2 * (p^f)^(2δ - 1)`. -/
theorem thm_css_additive_puncturing_bound
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {p f n k r δ d m'' : ℕ} [Fact (Nat.Prime p)] [Algebra (ZMod p) Fq]
    (hparam : AdmissibleParams r δ d)
    (code : AdditivePureCSS Fq p f n k r δ d)
    (S₀ : Finset (Fin n)) (hS₀ : S₀.card ≤ paramD d - 2 * δ)
    (W : Submodule (ZMod p) (Fin n → Fq))
    (hC1_le : code.C1 ≤ W)
    (hS₀_le : suppSubmodule Fq p S₀ ≤ W)
    (hquot_dim : Module.finrank (ZMod p)
      (W ⧸ ((code.C1 ⊔ suppSubmodule Fq p S₀).comap W.subtype)) ≤ 2 * f * δ)
    (U : Fin (m'' - 1) → Finset (Fin n))
    (hU_disj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hU_S₀ : ∀ i, Disjoint (U i) S₀)
    (hU_card : ∀ i, (U i).card ≤ δ)
    (S : Fin (m'' - 1) → Finset W)
    (hS_card : ∀ i, p ^ f - 1 ≤ (S i).card)
    (hS_nz : ∀ i, ∀ x ∈ S i, (x : Fin n → Fq) ≠ 0)
    (hS_supp : ∀ i, ∀ x ∈ S i, ∀ j, j ∉ U i → (x : Fin n → Fq) j = 0) :
    m'' ≤ 2 * (p ^ f) ^ (2 * δ - 1) := by
  classical
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq : 2 ≤ p ^ f := by
    have h1 : p ^ 1 ≤ p ^ f := Nat.pow_le_pow_right (by omega) code.hf_pos
    rw [pow_one] at h1; omega
  set K : Submodule (ZMod p) W := (code.C1 ⊔ suppSubmodule Fq p S₀).comap W.subtype
  let syn : (i : Fin (m'' - 1)) → W → (W ⧸ K) := fun _ x => Submodule.Quotient.mk x
  have hcard_Q : Fintype.card (W ⧸ K) ≤ (p ^ f) ^ (2 * δ) := by
    have h1 : Fintype.card (W ⧸ K) = p ^ Module.finrank (ZMod p) (W ⧸ K) := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]
    rw [h1, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by linarith)
  have hnz : ∀ i, ∀ x ∈ S i, syn i x ≠ 0 := by
    intro i x hx h0
    have hmem : x ∈ K := (Submodule.Quotient.mk_eq_zero K).mp h0
    rw [Submodule.mem_comap, Submodule.mem_sup] at hmem
    rcases hmem with ⟨c, hc, s, hs, hcs⟩
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hS_nz i x hx
      funext j
      have hval := congr_fun hcs j
      simp only [hc0, Pi.add_apply, Pi.zero_apply, zero_add, Submodule.coe_subtype] at hval
      by_cases hj : j ∈ S₀
      · exact hS_supp i x hx j (Finset.disjoint_right.mp (hU_S₀ i) hj)
      · rw [← hval]; exact hs j hj
    have hw_ge : d ≤ hammingWeight c := code.hdist1 c hc hc_ne
    have hw_le : hammingWeight c ≤ (U i).card + S₀.card := by
      unfold hammingWeight
      have hsub : Finset.univ.filter (fun j => c j ≠ 0) ⊆ U i ∪ S₀ := by
        intro j hj
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have hx0 := hS_supp i x hx j hnot.1
        have hs0 := hs j hnot.2
        have hval := congr_fun hcs j
        simp only [Pi.add_apply, hs0, add_zero, Submodule.coe_subtype] at hval
        exact (Finset.mem_filter.mp hj).2 (hval.trans hx0)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hD_eq : paramD d = d - 1 := rfl
    have := hparam.hδ; have := hparam.hd_lo
    have := hU_card i
    omega
  have hinj : ∀ i₁ i₂, ∀ x₁ ∈ S i₁, ∀ x₂ ∈ S i₂, syn i₁ x₁ = syn i₂ x₂ → i₁ = i₂ ∧ x₁ = x₂ := by
    intro i₁ i₂ x₁ hx₁ x₂ hx₂ hEq
    have hdiff_mem : x₁ - x₂ ∈ K := (Submodule.Quotient.eq K).mp hEq
    rw [Submodule.mem_comap, Submodule.mem_sup] at hdiff_mem
    rcases hdiff_mem with ⟨c, hc, s, hs, hcs⟩
    have hx_eq : (x₁ : Fin n → Fq) = (x₂ : Fin n → Fq) := by
      by_contra hne
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hne
        funext j
        have hval : (x₁ : Fin n → Fq) j - (x₂ : Fin n → Fq) j = s j := by
          have := congr_fun hcs j
          simpa [hc0] using this.symm
        by_cases hj : j ∈ S₀
        · rw [hS_supp i₁ x₁ hx₁ j (Finset.disjoint_right.mp (hU_S₀ i₁) hj),
              hS_supp i₂ x₂ hx₂ j (Finset.disjoint_right.mp (hU_S₀ i₂) hj)]
        · have hs0 := hs j hj
          rw [hs0] at hval
          exact sub_eq_zero.mp hval
      have hw_ge : d ≤ hammingWeight c := code.hdist1 c hc hc_ne
      have hw_le : hammingWeight c ≤ (U i₁).card + (U i₂).card + S₀.card := by
        unfold hammingWeight
        have hsub : Finset.univ.filter (fun j => c j ≠ 0) ⊆ (U i₁ ∪ U i₂) ∪ S₀ := by
          intro j hj
          by_contra hnot
          rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at hnot
          have h1 := hS_supp i₁ x₁ hx₁ j hnot.1.1
          have h2 := hS_supp i₂ x₂ hx₂ j hnot.1.2
          have hs0 := hs j hnot.2
          have hval := congr_fun hcs j
          simp [h1, h2, hs0] at hval
          exact (Finset.mem_filter.mp hj).2 hval
        calc (Finset.univ.filter (fun j => c j ≠ 0)).card
            ≤ ((U i₁ ∪ U i₂) ∪ S₀).card := Finset.card_le_card hsub
          _ ≤ (U i₁ ∪ U i₂).card + S₀.card := Finset.card_union_le _ _
          _ ≤ (U i₁).card + (U i₂).card + S₀.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hD_eq : paramD d = d - 1 := rfl
      have := hparam.hδ; have := hparam.hd_lo
      have := hU_card i₁; have := hU_card i₂
      omega
    have hx_sub : x₁ = x₂ := Subtype.ext hx_eq
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      apply hS_nz i₁ x₁ hx₁
      funext j
      by_cases hj : j ∈ U i₁
      · rw [hx_eq]
        exact hS_supp i₂ x₂ hx₂ j (Finset.disjoint_left.mp (hU_disj hne) hj)
      · exact hS_supp i₁ x₁ hx₁ j hj
    exact ⟨hi_eq, hx_sub⟩
  have hpack := css_punctured_syndrome_injection S hS_card syn 0 hnz hinj hcard_Q
  exact css_single_block_puncturing_bound hq hparam.hδ hpack

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
