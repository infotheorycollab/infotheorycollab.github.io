import InfoTheory.PaperProofs.ShannonUnionProductAntiflag

/-!
# The Total Graph `T(K_{3,3})` and the Induced Subgraphs `G₁₅`, `G₁₄`, `G₁₃`

Defines `T_K33`, `G15 = T_K33ᶜ`, `G14 = (T_K33 - a₀)ᶜ`, and `G13 = (T_K33 - {a₀, e₀₀})ᶜ`,
and certifies via the elliptic `𝔽₃⁴` embedding that
`α(G) = Θ(G) = minrk_{𝔽₃}(G) = 4` for `G ∈ {G15, G14, G13}`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonUnionProductAntiflag
open WitsenhausenForestSubadditivity (MatrixFits haemersMinrank)
open HaemersQuantumFunctionalBarrier (minrank_le_matrixRank)

/-- Decidable adjacency function for the 15-vertex total graph `T(K_{3,3})`.
Vertices: `0..2 = a₀..a₂`, `3..5 = b₀..b₂`, `6..14 = e_{ij}` at `6 + 3*i + j`. -/
def adjTK33 (u v : Fin 15) : Bool :=
  if u == v then false
  else
    let a := u.val
    let b := v.val
    (a < 3 && 3 ≤ b && b < 6) ||
    (b < 3 && 3 ≤ a && a < 6) ||
    (a < 3 && 6 ≤ b && (b - 6) / 3 == a) ||
    (b < 3 && 6 ≤ a && (a - 6) / 3 == b) ||
    (3 ≤ a && a < 6 && 6 ≤ b && (b - 6) % 3 == a - 3) ||
    (3 ≤ b && b < 6 && 6 ≤ a && (a - 6) % 3 == b - 3) ||
    (6 ≤ a && 6 ≤ b && ((a - 6) / 3 == (b - 6) / 3 || (a - 6) % 3 == (b - 6) % 3))

theorem adjTK33_symm : ∀ u v : Fin 15, adjTK33 u v = adjTK33 v u := by decide
theorem adjTK33_irrefl : ∀ u : Fin 15, adjTK33 u u = false := by decide

/-- The 15-vertex total graph `T(K_{3,3})`. -/
def T_K33 : SimpleGraph (Fin 15) where
  Adj u v := adjTK33 u v = true
  symm := ⟨fun u v h => (adjTK33_symm v u).trans h⟩
  loopless := ⟨fun u h => by rw [adjTK33_irrefl u] at h; contradiction⟩

instance : DecidableRel T_K33.Adj := fun u v =>
  inferInstanceAs (Decidable (adjTK33 u v = true))

/-- `G₁₅ := T(K_{3,3})ᶜ`. -/
def G15 : SimpleGraph (Fin 15) := T_K33ᶜ

instance : DecidableRel G15.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ T_K33.Adj u v))

/-- Inclusion of `Fin 14` into `Fin 15` omitting `a₀` (vertex `0`). -/
def fin14To15 (i : Fin 14) : Fin 15 := ⟨i.val + 1, by omega⟩

/-- `G₁₄ := (T(K_{3,3}) - a₀)ᶜ` on 14 vertices. -/
def G14 : SimpleGraph (Fin 14) := G15.comap fin14To15

instance : DecidableRel G14.Adj := fun u v =>
  inferInstanceAs (Decidable (G15.Adj (fin14To15 u) (fin14To15 v)))

/-- Inclusion of `Fin 13` into `Fin 15` omitting `a₀` (`0`) and `e₀₀` (`6`),
ordered as `[a₁, a₂, b₀, b₁, b₂, e₀₁, e₀₂, e₁₀, e₂₀, e₁₁, e₁₂, e₂₁, e₂₂]`. -/
def fin13To15 : Fin 13 → Fin 15
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 9
  | ⟨8, _⟩ => 12
  | ⟨9, _⟩ => 10
  | ⟨10, _⟩ => 11
  | ⟨11, _⟩ => 13
  | ⟨12, _⟩ => 14

/-- `G₁₃ := (T(K_{3,3}) - {a₀, e₀₀})ᶜ` on 13 vertices. -/
def G13 : SimpleGraph (Fin 13) := G15.comap fin13To15

instance : DecidableRel G13.Adj := fun u v =>
  inferInstanceAs (Decidable (G15.Adj (fin13To15 u) (fin13To15 v)))

/-! ## Elliptic `𝔽₃⁴` orthogonal embedding -/

/-- The 15 vectors in `𝔽₃⁴` embedding `T(K_{3,3})` across both non-isotropic norm orbits
of `B(u, v) = u₀v₀ + u₁v₁ + u₂v₂ - u₃v₃`. -/
def vec15 : Fin 15 → Fin 4 → ZMod 3
  | ⟨0, _⟩ => ![0, 0, 0, 1]
  | ⟨1, _⟩ => ![1, 1, 1, 1]
  | ⟨2, _⟩ => ![1, 1, 1, 2]
  | ⟨3, _⟩ => ![0, 1, 2, 0]
  | ⟨4, _⟩ => ![2, 0, 1, 0]
  | ⟨5, _⟩ => ![1, 2, 0, 0]
  | ⟨6, _⟩ => ![1, 0, 0, 0]
  | ⟨7, _⟩ => ![0, 1, 0, 0]
  | ⟨8, _⟩ => ![0, 0, 1, 0]
  | ⟨9, _⟩ => ![0, 1, 1, 2]
  | ⟨10, _⟩ => ![1, 0, 1, 2]
  | ⟨11, _⟩ => ![1, 1, 0, 2]
  | ⟨12, _⟩ => ![0, 1, 1, 1]
  | ⟨13, _⟩ => ![1, 0, 1, 1]
  | ⟨14, _⟩ => ![1, 1, 0, 1]

/-- Elliptic symmetric bilinear form `B(u, v) = u₀v₀ + u₁v₁ + u₂v₂ - u₃v₃` on `𝔽₃⁴`. -/
def ellipticForm (u v : Fin 4 → ZMod 3) : ZMod 3 :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3

private def left15 : Matrix (Fin 15) (Fin 4) (ZMod 3) := Matrix.of vec15

private def right15 : Matrix (Fin 4) (Fin 15) (ZMod 3) :=
  Matrix.of fun k v => (if k = 3 then (-1 : ZMod 3) else 1) * vec15 v k

private theorem mul15_eq_form (u v : Fin 15) :
    (left15 * right15) u v = ellipticForm (vec15 u) (vec15 v) := by
  simp [Matrix.mul_apply, left15, right15, ellipticForm, Fin.sum_univ_four]
  ring

private theorem elliptic_diag : ∀ u : Fin 15, ellipticForm (vec15 u) (vec15 u) ≠ 0 := by decide

private theorem elliptic_nonadj :
    ∀ u v : Fin 15, u ≠ v → ¬ G15.Adj u v → ellipticForm (vec15 u) (vec15 v) = 0 := by decide

theorem matrixFits_G15 : MatrixFits G15 (left15 * right15) := by
  refine ⟨fun u => ?_, fun u v hne hna => ?_⟩
  · rw [mul15_eq_form]; exact elliptic_diag u
  · rw [mul15_eq_form]; exact elliptic_nonadj u v hne hna

theorem minrank_G15_le : haemersMinrank (ZMod 3) G15 ≤ 4 := by
  simpa only [Fintype.card_fin] using
    (minrank_le_matrixRank matrixFits_G15).trans <|
      (Matrix.rank_mul_le_left left15 right15).trans (Matrix.rank_le_card_width left15)

theorem indepNumber_G15_ge : 4 ≤ indepNumber G15 :=
  le_indepNumber_iff.2 ⟨{0, 6, 7, 8}, by decide, by decide⟩

/-- Theorem 1(a): `α(G₁₅) = Θ(G₁₅) = minrk_{𝔽₃}(G₁₅) = 4`. -/
theorem G15_alpha_capacity_minrank :
    indepNumber G15 = 4 ∧ shannonCapacity G15 = 4 ∧ haemersMinrank (ZMod 3) G15 = 4 := by
  have hα_ge : 4 ≤ indepNumber G15 := indepNumber_G15_ge
  have hmr_le : haemersMinrank (ZMod 3) G15 ≤ 4 := minrank_G15_le
  have hα_le_mr : indepNumber G15 ≤ haemersMinrank (ZMod 3) G15 := indep_le_haemers (ZMod 3) G15
  have hα : indepNumber G15 = 4 := by omega
  have hmr : haemersMinrank (ZMod 3) G15 = 4 := by omega
  have hΘ_ge : (4 : ℝ) ≤ shannonCapacity G15 := by
    simpa [hα] using le_shannonCapacity G15
  have hΘ_le : shannonCapacity G15 ≤ 4 := by
    simpa [hmr] using capacity_le_haemers (ZMod 3) G15
  exact ⟨hα, le_antisymm hΘ_le hΘ_ge, hmr⟩

/-! ## Induced subgraphs `G₁₄` and `G₁₃` -/

private def left14 : Matrix (Fin 14) (Fin 4) (ZMod 3) :=
  Matrix.of fun u k => vec15 (fin14To15 u) k

private def right14 : Matrix (Fin 4) (Fin 14) (ZMod 3) :=
  Matrix.of fun k v => (if k = 3 then (-1 : ZMod 3) else 1) * vec15 (fin14To15 v) k

theorem matrixFits_G14 : MatrixFits G14 (left14 * right14) := by
  refine ⟨fun u => ?_, fun u v hne hna => ?_⟩
  · have h : (left14 * right14) u u = (left15 * right15) (fin14To15 u) (fin14To15 u) := by
      simp [Matrix.mul_apply, left14, right14, left15, right15]
    rw [h]; exact matrixFits_G15.1 (fin14To15 u)
  · have h : (left14 * right14) u v = (left15 * right15) (fin14To15 u) (fin14To15 v) := by
      simp [Matrix.mul_apply, left14, right14, left15, right15]
    rw [h]
    exact matrixFits_G15.2 (fin14To15 u) (fin14To15 v) (by
      intro heq; apply hne; ext; have := congrArg Fin.val heq; simp [fin14To15] at this; omega) hna

theorem minrank_G14_le : haemersMinrank (ZMod 3) G14 ≤ 4 := by
  simpa only [Fintype.card_fin] using
    (minrank_le_matrixRank matrixFits_G14).trans <|
      (Matrix.rank_mul_le_left left14 right14).trans (Matrix.rank_le_card_width left14)

theorem indepNumber_G14_ge : 4 ≤ indepNumber G14 :=
  le_indepNumber_iff.2 ⟨{0, 8, 9, 10}, by decide, by decide⟩

/-- Theorem 2(a): `α(G₁₄) = Θ(G₁₄) = minrk_{𝔽₃}(G₁₄) = 4`. -/
theorem G14_alpha_capacity_minrank :
    indepNumber G14 = 4 ∧ shannonCapacity G14 = 4 ∧ haemersMinrank (ZMod 3) G14 = 4 := by
  have hα_ge : 4 ≤ indepNumber G14 := indepNumber_G14_ge
  have hmr_le : haemersMinrank (ZMod 3) G14 ≤ 4 := minrank_G14_le
  have hα_le_mr : indepNumber G14 ≤ haemersMinrank (ZMod 3) G14 := indep_le_haemers (ZMod 3) G14
  have hα : indepNumber G14 = 4 := by omega
  have hmr : haemersMinrank (ZMod 3) G14 = 4 := by omega
  have hΘ_ge : (4 : ℝ) ≤ shannonCapacity G14 := by
    simpa [hα] using le_shannonCapacity G14
  have hΘ_le : shannonCapacity G14 ≤ 4 := by
    simpa [hmr] using capacity_le_haemers (ZMod 3) G14
  exact ⟨hα, le_antisymm hΘ_le hΘ_ge, hmr⟩

private def left13 : Matrix (Fin 13) (Fin 4) (ZMod 3) :=
  Matrix.of fun u k => vec15 (fin13To15 u) k

private def right13 : Matrix (Fin 4) (Fin 13) (ZMod 3) :=
  Matrix.of fun k v => (if k = 3 then (-1 : ZMod 3) else 1) * vec15 (fin13To15 v) k

private theorem fin13To15_inj : Function.Injective fin13To15 := by decide

theorem matrixFits_G13 : MatrixFits G13 (left13 * right13) := by
  refine ⟨fun u => ?_, fun u v hne hna => ?_⟩
  · have h : (left13 * right13) u u = (left15 * right15) (fin13To15 u) (fin13To15 u) := by
      simp [Matrix.mul_apply, left13, right13, left15, right15]
    rw [h]; exact matrixFits_G15.1 (fin13To15 u)
  · have h : (left13 * right13) u v = (left15 * right15) (fin13To15 u) (fin13To15 v) := by
      simp [Matrix.mul_apply, left13, right13, left15, right15]
    rw [h]
    exact matrixFits_G15.2 (fin13To15 u) (fin13To15 v) (fin13To15_inj.ne hne) hna

theorem minrank_G13_le : haemersMinrank (ZMod 3) G13 ≤ 4 := by
  simpa only [Fintype.card_fin] using
    (minrank_le_matrixRank matrixFits_G13).trans <|
      (Matrix.rank_mul_le_left left13 right13).trans (Matrix.rank_le_card_width left13)

theorem indepNumber_G13_ge : 4 ≤ indepNumber G13 :=
  le_indepNumber_iff.2 ⟨{0, 7, 9, 10}, by decide, by decide⟩

/-- Proposition 1 (capacity part): `α(G₁₃) = Θ(G₁₃) = minrk_{𝔽₃}(G₁₃) = 4`. -/
theorem G13_alpha_capacity_minrank :
    indepNumber G13 = 4 ∧ shannonCapacity G13 = 4 ∧ haemersMinrank (ZMod 3) G13 = 4 := by
  have hα_ge : 4 ≤ indepNumber G13 := indepNumber_G13_ge
  have hmr_le : haemersMinrank (ZMod 3) G13 ≤ 4 := minrank_G13_le
  have hα_le_mr : indepNumber G13 ≤ haemersMinrank (ZMod 3) G13 := indep_le_haemers (ZMod 3) G13
  have hα : indepNumber G13 = 4 := by omega
  have hmr : haemersMinrank (ZMod 3) G13 = 4 := by omega
  have hΘ_ge : (4 : ℝ) ≤ shannonCapacity G13 := by
    simpa [hα] using le_shannonCapacity G13
  have hΘ_le : shannonCapacity G13 ≤ 4 := by
    simpa [hmr] using capacity_le_haemers (ZMod 3) G13
  exact ⟨hα, le_antisymm hΘ_le hΘ_ge, hmr⟩

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
