import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.OuterBlindness

/-!
# Flag-Masked Backward Channel Construction & Markov Properties (for Theorem 3(3))

Defines the 4-ary flag-masked backward channel `flagMaskedDist` and proves its
marginal, distortion, symmetry, conditional marginal, and short Markov chain properties.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-- Encoding `Fin 4 ≃ Bool × Bool` for the 4-ary flag-masked auxiliary `(A_j, F_j)`. -/
def fin4EquivBoolPair : Fin 4 ≃ Bool × Bool where
  toFun := fun i => match i with
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (true, true)
  invFun := fun p => match p with
    | (false, false) => ⟨0, by omega⟩
    | (false, true) => ⟨1, by omega⟩
    | (true, false) => ⟨2, by omega⟩
    | (true, true) => ⟨3, by omega⟩
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

/-- Reconstruction decoder 1 for the flag-masked backward channel. -/
def flagMaskedG1 : Fin 4 × Fin 4 → Bool := fun u =>
  let (a₁, f₁) := fin4EquivBoolPair u.1
  let (_, f₂) := fin4EquivBoolPair u.2
  xor a₁ (f₁ && f₂)

/-- Reconstruction decoder 2 for the flag-masked backward channel. -/
def flagMaskedG2 : Fin 4 × Fin 4 → Bool := fun u =>
  let (_, f₁) := fin4EquivBoolPair u.1
  let (a₂, f₂) := fin4EquivBoolPair u.2
  xor a₂ (f₁ && f₂)

/-- Change-of-variables equivalence `(X₁, X₂, U₁, U₂) ≃ (((X₁, X₂), (X̂₁, X̂₂)), (F₁, F₂))`. -/
def flagMaskedEquiv :
    (Bool × Bool × Fin 4 × Fin 4) ≃ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) where
  toFun := fun t =>
    let (a₁, f₁) := fin4EquivBoolPair t.2.2.1
    let (a₂, f₂) := fin4EquivBoolPair t.2.2.2
    (((t.1, t.2.1), (xor a₁ (f₁ && f₂), xor a₂ (f₁ && f₂))), (f₁, f₂))
  invFun := fun s =>
    let (f₁, f₂) := s.2
    (s.1.1.1, s.1.1.2,
      fin4EquivBoolPair.symm (xor s.1.2.1 (f₁ && f₂), f₁),
      fin4EquivBoolPair.symm (xor s.1.2.2 (f₁ && f₂), f₂))
  left_inv := fun ⟨x₁, x₂, u₁, u₂⟩ => by
    rcases h1 : fin4EquivBoolPair u₁ with ⟨a₁, f₁⟩
    rcases h2 : fin4EquivBoolPair u₂ with ⟨a₂, f₂⟩
    have hu1 : u₁ = fin4EquivBoolPair.symm (a₁, f₁) := by rw [← h1, Equiv.symm_apply_apply]
    have hu2 : u₂ = fin4EquivBoolPair.symm (a₂, f₂) := by rw [← h2, Equiv.symm_apply_apply]
    simp only [h1, h2]
    have hx1 : xor (xor a₁ (f₁ && f₂)) (f₁ && f₂) = a₁ := by cases a₁ <;> cases f₁ <;> cases f₂ <;> rfl
    have hx2 : xor (xor a₂ (f₁ && f₂)) (f₁ && f₂) = a₂ := by cases a₂ <;> cases f₁ <;> cases f₂ <;> rfl
    rw [hx1, hx2, ← hu1, ← hu2]
  right_inv := fun ⟨⟨⟨x₁, x₂⟩, ⟨xh₁, xh₂⟩⟩, ⟨f₁, f₂⟩⟩ => by
    simp only [Equiv.apply_symm_apply]
    have hx1 : xor (xor xh₁ (f₁ && f₂)) (f₁ && f₂) = xh₁ := by cases xh₁ <;> cases f₁ <;> cases f₂ <;> rfl
    have hx2 : xor (xor xh₂ (f₁ && f₂)) (f₁ && f₂) = xh₂ := by cases xh₂ <;> cases f₁ <;> cases f₂ <;> rfl
    rw [hx1, hx2]

/-- Conditional flag kernel `P_flag(f₁, f₂ | e₁, e₂, z)` parametrized by `(s0, s1)`. -/
def flagMaskedPflag (s0 s1 : ℝ) : Bool → Bool → Bool → Bool → Bool → ℝ := fun e₁ e₂ z f₁ f₂ =>
  if e₁ = false ∧ e₂ = false then
    if z = false then
      if f₁ = false ∧ f₂ = true then s0
      else if f₁ = true ∧ f₂ = false then s0
      else if f₁ = true ∧ f₂ = true then 1 - 2 * s0
      else 0
    else
      if f₁ = false ∧ f₂ = false then s1
      else if f₁ = true ∧ f₂ = true then 1 - s1
      else 0
  else
    if f₁ = true ∧ f₂ = true then 1 else 0

lemma flagMaskedPflag_sum (s0 s1 : ℝ) (e₁ e₂ z : Bool) :
    ∑ f₁ : Bool, ∑ f₂ : Bool, flagMaskedPflag s0 s1 e₁ e₂ z f₁ f₂ = 1 := by
  cases e₁ <;> cases e₂ <;> cases z <;>
    simp only [flagMaskedPflag, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      and_self, and_false, false_and, add_zero, zero_add] <;> try ring

lemma flagMaskedPflag_sym (s0 s1 : ℝ) (e₁ e₂ z f₁ f₂ : Bool) :
    flagMaskedPflag s0 s1 e₂ e₁ z f₂ f₁ = flagMaskedPflag s0 s1 e₁ e₂ z f₁ f₂ := by
  cases e₁ <;> cases e₂ <;> cases z <;> cases f₁ <;> cases f₂ <;> simp [flagMaskedPflag]

/-- Conditional marginal kernel of `U₁` given `X₁` under the flag-masked channel. -/
def flagMaskedCondU1 (Δ α₁ : ℝ) : Bool → Bool → ℝ := fun e₁ f₁ =>
  if f₁ = false then (if e₁ = false then Δ else 0)
  else (if e₁ = false then α₁ else 1 - α₁ - Δ)

/-- Explicit 4-ary flag-masked backward channel `Q` on `Bool × Bool × Fin 4 × Fin 4`
    (Theorem 3(3) of `main.tex`), parametrized by `p, D` with `2 D (1 - D) < p`,
    `2 Δ < q_{00}^{(0)}`, `Δ < q_{00}^{(1)}`. -/
noncomputable def flagMaskedDist (p D : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p) :
    ProbDist (Bool × Bool × Fin 4 × Fin 4) := by
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set q00_0 := (1 - p') * (1 - D) ^ 2 / (1 - p)
  set q00_1 := p' * (1 - D) ^ 2 / p
  set s0 := Δ / q00_0
  set s1 := Δ / q00_1
  have hq_pos : 0 < q := by dsimp only [q]; nlinarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hp'0 : 0 < p' := div_pos (by linarith) h12q
  have hp'le : p' < p := by dsimp only [p']; rw [div_lt_iff₀ h12q]; nlinarith
  have hΔ_pos : 0 < Δ := by
    have hpd : binaryConv p' D < p := by
      have : binaryConv p' D = p' + D * (1 - 2 * p') := by unfold binaryConv; ring
      have hconv : binaryConv p' q = p := by
        unfold binaryConv; have h1 : p' * (1 - 2 * q) = p - q := div_mul_cancel₀ _ h12q.ne'; linarith
      have : D < q := by dsimp only [q]; nlinarith
      unfold binaryConv at hconv ⊢; nlinarith
    exact div_pos (mul_pos hD0 (by linarith)) (mul_pos hp0 (by linarith))
  have hq00_0_pos : 0 < q00_0 := div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith : 0 < 1 - D))) (by linarith)
  have hq00_1_pos : 0 < q00_1 := div_pos (mul_pos hp'0 (sq_pos_of_pos (by linarith : 0 < 1 - D))) hp0
  have hs0_0 : 0 < s0 := div_pos hΔ_pos hq00_0_pos
  have hs0_1 : 2 * s0 < 1 := by
    dsimp only [s0]; rw [mul_div_assoc', div_lt_one hq00_0_pos]; exact hΔ0.1
  have hs1_0 : 0 < s1 := div_pos hΔ_pos hq00_1_pos
  have hs1_1 : s1 < 1 := by
    dsimp only [s1]; rw [div_lt_one hq00_1_pos]; exact hΔ0.2
  let Pback := centralizedBackwardDist p' D hp'0.le (by linarith) hD0.le (by linarith)
  refine
    { pmf := fun t =>
        let (a₁, f₁) := fin4EquivBoolPair t.2.2.1
        let (a₂, f₂) := fin4EquivBoolPair t.2.2.2
        let xh₁ := xor a₁ (f₁ && f₂)
        let xh₂ := xor a₂ (f₁ && f₂)
        Pback.pmf ((t.1, t.2.1), (xh₁, xh₂)) *
          flagMaskedPflag s0 s1 (xor t.1 xh₁) (xor t.2.1 xh₂) (xor t.1 t.2.1) f₁ f₂
      nonneg := fun t => by
        refine mul_nonneg (Pback.nonneg _) ?_
        dsimp only [flagMaskedPflag]; split_ifs <;> linarith
      sum_one := by
        rw [Fintype.sum_equiv flagMaskedEquiv _
          (fun s => Pback.pmf s.1 * flagMaskedPflag s0 s1 (xor s.1.1.1 s.1.2.1) (xor s.1.1.2 s.1.2.2) (xor s.1.1.1 s.1.1.2) s.2.1 s.2.2)
          (fun ⟨x₁, x₂, u₁, u₂⟩ => by
            rcases h1 : fin4EquivBoolPair u₁ with ⟨a₁, f₁⟩
            rcases h2 : fin4EquivBoolPair u₂ with ⟨a₂, f₂⟩
            simp [flagMaskedEquiv, h1, h2])]
        rw [Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun s _ => ?_).trans Pback.sum_one
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [flagMaskedPflag_sum, mul_one] }

/-- Explicit factorization of `flagMaskedDist.pmf` through `flagMaskedEquiv`. -/
lemma flagMaskedDist_pmf_eq {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 ≤ (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) ≤ 1)
    (t : Bool × Bool × Fin 4 × Fin 4) :
    let q := 2 * D * (1 - D)
    let p' := (p - q) / (1 - 2 * q)
    let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
    let s0 := Δ / ((1 - p') * (1 - D) ^ 2 / (1 - p))
    let s1 := Δ / (p' * (1 - D) ^ 2 / p)
    let Pback := centralizedBackwardDist p' D hp'0 hp'1 hD0.le (by linarith)
    (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).pmf t =
      Pback.pmf (flagMaskedEquiv t).1 *
        flagMaskedPflag s0 s1 (xor (flagMaskedEquiv t).1.1.1 (flagMaskedEquiv t).1.2.1)
          (xor (flagMaskedEquiv t).1.1.2 (flagMaskedEquiv t).1.2.2)
          (xor (flagMaskedEquiv t).1.1.1 (flagMaskedEquiv t).1.1.2)
          (flagMaskedEquiv t).2.1 (flagMaskedEquiv t).2.2 := by
  rcases t with ⟨x₁, x₂, u₁, u₂⟩
  rcases h1 : fin4EquivBoolPair u₁ with ⟨a₁, f₁⟩
  rcases h2 : fin4EquivBoolPair u₂ with ⟨a₂, f₂⟩
  simp [flagMaskedDist, flagMaskedEquiv, h1, h2]

/-- Mapping `flagMaskedDist` to `(X, g(U))` recovers `centralizedBackwardDist p' D`. -/
lemma flagMaskedDist_map_back {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 ≤ (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) ≤ 1) :
    (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map
        (fun t => ((t.1, t.2.1), (flagMaskedG1 (t.2.2.1, t.2.2.2), flagMaskedG2 (t.2.2.1, t.2.2.2)))) =
      centralizedBackwardDist ((p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) D hp'0 hp'1 hD0.le (by linarith) := by
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set s0 := Δ / ((1 - p') * (1 - D) ^ 2 / (1 - p))
  set s1 := Δ / (p' * (1 - D) ^ 2 / p)
  let Pback := centralizedBackwardDist p' D hp'0 hp'1 hD0.le (by linarith)
  refine probDist_ext fun y => ?_
  classical
  unfold ProbDist.map; dsimp only
  rw [Fintype.sum_equiv flagMaskedEquiv _ (fun s => if s.1 = y then Pback.pmf s.1 *
      flagMaskedPflag s0 s1 (xor s.1.1.1 s.1.2.1) (xor s.1.1.2 s.1.2.2) (xor s.1.1.1 s.1.1.2) s.2.1 s.2.2 else 0)
    (fun ⟨x₁, x₂, u₁, u₂⟩ => by
      rw [flagMaskedDist_pmf_eq hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0 hp'1]
      rcases h1 : fin4EquivBoolPair u₁ with ⟨a₁, f₁⟩
      rcases h2 : fin4EquivBoolPair u₂ with ⟨a₂, f₂⟩
      simp [flagMaskedG1, flagMaskedG2, flagMaskedEquiv, h1, h2, Pback, s0, s1, Δ, p', q])]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [flagMaskedPflag_sum, mul_one]
  · intro s _ hs; exact Finset.sum_eq_zero fun _ _ => by simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal of `centralizedBackwardDist p' D` on `X` is `DSBS(p)`. -/
lemma centralizedBackwardDist_fst {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hp'0 : 0 ≤ (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) ≤ 1) :
    (centralizedBackwardDist ((p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) D hp'0 hp'1 hD0.le (by linarith)).fst =
      dsbsDist p hp0.le (by linarith) := by
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  have h12q : 0 < 1 - 2 * q := by linarith
  have hconv_eq : binaryConv p' q = p := by
    unfold binaryConv
    have h1 : p' * (1 - 2 * q) = p - q := div_mul_cancel₀ _ h12q.ne'
    linarith
  refine probDist_ext fun ⟨x₁, x₂⟩ => ?_
  unfold ProbDist.fst centralizedBackwardDist; dsimp only
  rw [Fintype.sum_prod_type]
  have h1 : (1 - p') * (1 - D) ^ 2 + p' * D * (1 - D) + p' * (1 - D) * D + (1 - p') * D ^ 2 = 1 - p := by
    have : binaryConv p' q = p' * (1 - 2 * D * (1 - D)) + (1 - p') * (2 * D * (1 - D)) := rfl
    linarith
  have h2 : p' * (1 - D) ^ 2 + (1 - p') * D * (1 - D) + (1 - p') * (1 - D) * D + p' * D ^ 2 = p := by
    have : binaryConv p' q = p' * (1 - 2 * D * (1 - D)) + (1 - p') * (2 * D * (1 - D)) := rfl
    linarith
  cases x₁ <;> cases x₂ <;> simp only [Fintype.sum_bool, dsbsDist, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true] <;> linarith

/-- Marginal of `flagMaskedDist` on `(X₁, X₂)` is `DSBS(p)`. -/
lemma flagMaskedDist_marg {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 ≤ (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) ≤ 1) :
    (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map (fun t => (t.1, t.2.1)) =
      dsbsDist p hp0.le (by linarith) := by
  have h : (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map (fun t => (t.1, t.2.1)) =
      ((flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map
        (fun t => ((t.1, t.2.1), (flagMaskedG1 (t.2.2.1, t.2.2.2), flagMaskedG2 (t.2.2.1, t.2.2.2))))).fst := by
    rw [← map_fst_eq_fst, map_comp_eq]; rfl
  rw [h, flagMaskedDist_map_back hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0 hp'1,
      centralizedBackwardDist_fst hp0 hp1 hD0 hDlt hD1 hp'0 hp'1]

/-- Exact Hamming distortion `E[d(X₁, g₁(U₁, U₂))] = D` and `E[d(X₂, g₂(U₁, U₂))] = D`. -/
lemma flagMaskedDist_dist {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 ≤ (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) ≤ 1) :
    (∑ t, (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).pmf t *
        binHamming.dist t.1 (flagMaskedG1 (t.2.2.1, t.2.2.2)) = D) ∧
    (∑ t, (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).pmf t *
        binHamming.dist t.2.1 (flagMaskedG2 (t.2.2.1, t.2.2.2)) = D) := by
  set p' := (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))
  let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0
  let Pback := centralizedBackwardDist p' D hp'0 hp'1 hD0.le (by linarith)
  have hQ_back := flagMaskedDist_map_back hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0 hp'1
  constructor
  · have h : ∑ t, Q.pmf t * binHamming.dist t.1 (flagMaskedG1 (t.2.2.1, t.2.2.2)) =
        ∑ y : (Bool × Bool) × (Bool × Bool), Pback.pmf y * binHamming.dist y.1.1 y.2.1 := by
      dsimp only [Pback, Q, p']
      rw [← hQ_back, ← sum_pmf_mul_comp (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0)
        (fun t => ((t.1, t.2.1), (flagMaskedG1 (t.2.2.1, t.2.2.2), flagMaskedG2 (t.2.2.1, t.2.2.2))))
        (fun y => binHamming.dist y.1.1 y.2.1)]
    rw [h, Fintype.sum_prod_type_right]
    have hinner : ∀ y : Bool × Bool, ∑ x : Bool × Bool, Pback.pmf (x, y) * binHamming.dist x.1 y.1 =
        (dsbsDist p' hp'0 hp'1).pmf y * D := fun ⟨y₁, y₂⟩ => by
      rw [Fintype.sum_prod_type]
      cases y₁ <;> cases y₂ <;> simp [Pback, centralizedBackwardDist, binHamming] <;> ring
    simp_rw [hinner, ← Finset.sum_mul, (dsbsDist p' hp'0 hp'1).sum_one, one_mul]
  · have h : ∑ t, Q.pmf t * binHamming.dist t.2.1 (flagMaskedG2 (t.2.2.1, t.2.2.2)) =
        ∑ y : (Bool × Bool) × (Bool × Bool), Pback.pmf y * binHamming.dist y.1.2 y.2.2 := by
      dsimp only [Pback, Q, p']
      rw [← hQ_back, ← sum_pmf_mul_comp (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0)
        (fun t => ((t.1, t.2.1), (flagMaskedG1 (t.2.2.1, t.2.2.2), flagMaskedG2 (t.2.2.1, t.2.2.2))))
        (fun y => binHamming.dist y.1.2 y.2.2)]
    rw [h, Fintype.sum_prod_type_right]
    have hinner : ∀ y : Bool × Bool, ∑ x : Bool × Bool, Pback.pmf (x, y) * binHamming.dist x.2 y.2 =
        (dsbsDist p' hp'0 hp'1).pmf y * D := fun ⟨y₁, y₂⟩ => by
      rw [Fintype.sum_prod_type]
      cases y₁ <;> cases y₂ <;> simp [Pback, centralizedBackwardDist, binHamming] <;> ring
    simp_rw [hinner, ← Finset.sum_mul, (dsbsDist p' hp'0 hp'1).sum_one, one_mul]

/-- Exact conditional marginal of `U₁` given `(X₁, X₂)` is independent of `X₂`. -/
lemma flagMaskedDist_u1_cond_pmf {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 < (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) < 1)
    (u₁ : Fin 4) (x₁ x₂ : Bool) :
    let q := 2 * D * (1 - D)
    let p' := (p - q) / (1 - 2 * q)
    let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
    let α₁ := D * (1 - binaryConv p' D) / p
    ((flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map (fun t => (t.2.2.1, t.2.1, t.1))).pmf (u₁, x₂, x₁) =
      (dsbsDist p hp0.le (by linarith)).pmf (x₁, x₂) *
        flagMaskedCondU1 Δ α₁ (xor (fin4EquivBoolPair u₁).1 x₁) (fin4EquivBoolPair u₁).2 := by
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set α₁ := D * (1 - binaryConv p' D) / p
  set q00_0 := (1 - p') * (1 - D) ^ 2 / (1 - p)
  set q00_1 := p' * (1 - D) ^ 2 / p
  set s0 := Δ / q00_0
  set s1 := Δ / q00_1
  let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0
  let Pback := centralizedBackwardDist p' D hp'0.le hp'1.le hD0.le (by linarith)
  change (Q.map (fun t => (t.2.2.1, t.2.1, t.1))).pmf (u₁, x₂, x₁) =
    (dsbsDist p hp0.le (by linarith)).pmf (x₁, x₂) *
      flagMaskedCondU1 Δ α₁ (xor (fin4EquivBoolPair u₁).1 x₁) (fin4EquivBoolPair u₁).2
  have h12q : 0 < 1 - 2 * q := by linarith
  have hconv_eq : binaryConv p' q = p := by
    unfold binaryConv
    have h1 : p' * (1 - 2 * q) = p - q := div_mul_cancel₀ _ h12q.ne'
    linarith
  classical
  have hsum : (Q.map (fun t => (t.2.2.1, t.2.1, t.1))).pmf (u₁, x₂, x₁) =
      ∑ u₂ : Fin 4, Q.pmf (x₁, x₂, u₁, u₂) := by
    unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₂]
      · rw [Finset.sum_eq_single u₁]
        · refine Finset.sum_congr rfl fun u₂ _ => by simp
        · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y₁ _ hy₁
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Prod.mk.injEq, hy₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hs0q : (1 - p') * (1 - D) ^ 2 * s0 = (1 - p) * Δ := by
    dsimp only [s0, q00_0]; field_simp [(show 1 - p ≠ 0 by linarith), (show 1 - p' ≠ 0 by linarith),
      (show 1 - D ≠ 0 by linarith)]
  have hs1q : p' * (1 - D) ^ 2 * s1 = p * Δ := by
    dsimp only [s1, q00_1]; field_simp [hp0.ne', hp'0.ne', (show 1 - D ≠ 0 by linarith)]
  have hα0_eq : (p' * D * (1 - D) + (1 - p') * D ^ 2) + (1 - p) * Δ = (1 - p) * α₁ := by
    dsimp only [Δ, α₁, binaryConv]
    have h1p : 1 - p ≠ 0 := by linarith
    field_simp [hp0.ne', h1p]; ring
  have hα1_eq : (1 - p') * D * (1 - D) + p' * D ^ 2 = p * α₁ := by
    dsimp only [α₁, binaryConv]; field_simp [hp0.ne']; ring
  have htot0 : (1 - p') * (1 - D) ^ 2 + p' * D * (1 - D) + p' * (1 - D) * D + (1 - p') * D ^ 2 = 1 - p := by
    have : binaryConv p' q = p' * (1 - 2 * D * (1 - D)) + (1 - p') * (2 * D * (1 - D)) := rfl
    linarith
  have htot1 : p' * (1 - D) ^ 2 + (1 - p') * D * (1 - D) + (1 - p') * (1 - D) * D + p' * D ^ 2 = p := by
    have : binaryConv p' q = p' * (1 - 2 * D * (1 - D)) + (1 - p') * (2 * D * (1 - D)) := rfl
    linarith
  have hQeQ : ∀ t, Q.pmf t = Pback.pmf (flagMaskedEquiv t).1 *
      flagMaskedPflag s0 s1 (xor (flagMaskedEquiv t).1.1.1 (flagMaskedEquiv t).1.2.1)
        (xor (flagMaskedEquiv t).1.1.2 (flagMaskedEquiv t).1.2.2)
        (xor (flagMaskedEquiv t).1.1.1 (flagMaskedEquiv t).1.1.2)
        (flagMaskedEquiv t).2.1 (flagMaskedEquiv t).2.2 :=
    flagMaskedDist_pmf_eq hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0.le hp'1.le
  ring_nf at hs0q hs1q hα0_eq hα1_eq htot0 htot1
  fin_cases u₁ <;> cases x₁ <;> cases x₂ <;>
    simp only [Fin.sum_univ_four, hQeQ, flagMaskedEquiv, fin4EquivBoolPair, Pback, centralizedBackwardDist,
      flagMaskedPflag, dsbsDist, flagMaskedCondU1, Equiv.coe_fn_mk, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.false_xor, Bool.true_xor,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false, false_and,
      mul_zero, add_zero, zero_add, mul_one] <;>
    (ring_nf; linarith)

/-- Symmetry of `flagMaskedDist` under swapping `(X₁, U₁) ↔ (X₂, U₂)`. -/
lemma flagMaskedDist_sym {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 ≤ (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) ≤ 1) :
    (flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1)) =
      flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0 := by
  set p' := (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))
  let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0
  let Pback := centralizedBackwardDist p' D hp'0 hp'1 hD0.le (by linarith)
  let eS : (Bool × Bool × Fin 4 × Fin 4) ≃ (Bool × Bool × Fin 4 × Fin 4) :=
    ⟨fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1), fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1),
     fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  refine probDist_ext fun ⟨x₁, x₂, u₁, u₂⟩ => ?_
  classical
  have h1 : (Q.map eS).pmf (x₁, x₂, u₁, u₂) = Q.pmf (x₂, x₁, u₂, u₁) := by
    unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (x₂, x₁, u₂, u₁)]
    · simp [eS]
    · intro a _ hne
      have : eS a ≠ (x₁, x₂, u₁, u₂) := fun h => hne (eS.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQeQ := flagMaskedDist_pmf_eq hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0 hp'1
  rw [show Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1)) = Q.map eS from rfl, h1, hQeQ, hQeQ]
  rcases hu1 : fin4EquivBoolPair u₁ with ⟨a₁, f₁⟩
  rcases hu2 : fin4EquivBoolPair u₂ with ⟨a₂, f₂⟩
  have hPback_sym : ∀ a b c d : Bool, Pback.pmf ((b, a), (d, c)) = Pback.pmf ((a, b), (c, d)) := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Pback, centralizedBackwardDist, dsbsDist] <;> ring
  have hxor_comm : ∀ a b : Bool, xor b a = xor a b := fun a b => by cases a <;> cases b <;> rfl
  have hand_comm : ∀ a b : Bool, (b && a) = (a && b) := fun a b => by cases a <;> cases b <;> rfl
  simp only [flagMaskedEquiv, hu1, hu2, Equiv.coe_fn_mk, hand_comm f₁ f₂, hxor_comm x₁ x₂]
  rw [hPback_sym, flagMaskedPflag_sym]

/-- Short Markov chains `U₁ - X₁ - X₂` and `U₂ - X₂ - X₁` for `flagMaskedDist`. -/
lemma flagMaskedDist_markov {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 < (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) < 1) :
    condMutualInfo ((flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map (fun t => (t.2.2.1, t.2.1, t.1))) = 0 ∧
    condMutualInfo ((flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map (fun t => (t.2.2.2, t.1, t.2.1))) = 0 := by
  let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0
  set p' := (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set α₁ := D * (1 - binaryConv p' D) / p
  have hQ_marg := flagMaskedDist_marg hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0.le hp'1.le
  have hU1 := flagMaskedDist_u1_cond_pmf hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0 hp'1
  have hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, t.2.1, t.1))) = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    refine probDist_ext fun ⟨u₁, x₂, x₁⟩ => ?_
    let R := Q.map (fun t => (t.2.2.1, t.2.1, t.1))
    have hRz : (R.map (fun t => t.2.2)).pmf x₁ = 1 / 2 := by
      have : R.map (fun t => t.2.2) = (dsbsDist p hp0.le (by linarith)).fst := by
        dsimp only [R]; rw [map_comp_eq, ← map_fst_eq_fst, ← hQ_marg, map_comp_eq]; rfl
      rw [this]; cases x₁ <;> simp [ProbDist.fst, dsbsDist] <;> ring
    have hRxz : (R.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) =
        (1 / 2) * flagMaskedCondU1 Δ α₁ (xor (fin4EquivBoolPair u₁).1 x₁) (fin4EquivBoolPair u₁).2 := by
      have hsum : (R.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) = ∑ y₂ : Bool, R.pmf (u₁, y₂, x₁) := by
        classical unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u₁]
        · refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_eq_single x₁]
          · simp
          · intro y₁ _ hy₁; simp [Prod.mk.injEq, hy₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      simp_rw [show ∀ y₂, R.pmf (u₁, y₂, x₁) = (dsbsDist p hp0.le (by linarith)).pmf (x₁, y₂) *
          flagMaskedCondU1 Δ α₁ (xor (fin4EquivBoolPair u₁).1 x₁) (fin4EquivBoolPair u₁).2 from
        fun y₂ => hU1 u₁ x₁ y₂, ← Finset.sum_mul]
      have : ∑ y₂ : Bool, (dsbsDist p hp0.le (by linarith)).pmf (x₁, y₂) = 1 / 2 := by
        cases x₁ <;> simp [dsbsDist] <;> ring
      rw [this]
    have hRyz : (R.map (fun t => (t.2.1, t.2.2))).pmf (x₂, x₁) =
        (dsbsDist p hp0.le (by linarith)).pmf (x₁, x₂) := by
      have : R.map (fun t => (t.2.1, t.2.2)) = (dsbsDist p hp0.le (by linarith)).map Prod.swap := by
        dsimp only [R]; rw [map_comp_eq, ← hQ_marg, map_comp_eq]; rfl
      rw [this]; classical unfold ProbDist.map; dsimp only; rw [Fintype.sum_prod_type]
      cases x₁ <;> cases x₂ <;> simp [dsbsDist]
    change R.pmf (u₁, x₂, x₁) = if (R.map (fun t => t.2.2)).pmf x₁ = 0 then 0 else
      (R.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) * (R.map (fun t => (t.2.1, t.2.2))).pmf (x₂, x₁) /
      (R.map (fun t => t.2.2)).pmf x₁
    rw [hRz, if_neg (by norm_num), hRxz, hRyz, hU1]
    ring
  refine ⟨hmk1, ?_⟩
  have hsym := flagMaskedDist_sym hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0.le hp'1.le
  have : Q.map (fun t => (t.2.2.2, t.1, t.2.1)) =
      (Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))).map (fun t => (t.2.2.1, t.2.1, t.1)) := by
    rw [map_comp_eq]; rfl
  rw [this, hsym]; exact hmk1

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
