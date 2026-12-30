import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Canonical

/-! Theorem 4, Part 3 (`eq:universal-phi`): every total Boolean `f` that depends on both inputs
has `Φ^{Both}_f(1/2) ≥ log₂ φ`, hence `E^{Both}_f(r) ≥ log₂ φ - r/2` and `r_0^{Both}(f) ≥ 2 log₂ φ`.

The proof embeds the AND optimizer `μ*` into a `2 × 2` submatrix `{p, p'} × {q, q'}` whose cell
`(p, q)` differs from `(p', q)` and from `(p, q')`; the cell `(p', q')` carries no mass, so its
value is irrelevant. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {𝒳 𝒴 𝒳' 𝒴' : Type} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒳'] [Fintype 𝒴']

lemma HFY_relabel (g : 𝒳 → 𝒴 → Bool) (σ : 𝒳' → 𝒳) (τ : 𝒴' → 𝒴) (hτ : Function.Injective τ)
    (ν : ProbDist (𝒳' × 𝒴')) :
    HFY g (ν.map fun p => (σ p.1, τ p.2)) = HFY (fun a b => g (σ a) (τ b)) ν := by
  unfold HFY
  rw [map_comp_eq]
  exact condEntropy_relabel ν (fun p => g (σ p.1) (τ p.2)) (fun p => p.2) id τ
    Function.injective_id hτ

lemma HFX_relabel (g : 𝒳 → 𝒴 → Bool) (σ : 𝒳' → 𝒳) (τ : 𝒴' → 𝒴) (hσ : Function.Injective σ)
    (ν : ProbDist (𝒳' × 𝒴')) :
    HFX g (ν.map fun p => (σ p.1, τ p.2)) = HFX (fun a b => g (σ a) (τ b)) ν := by
  unfold HFX
  rw [map_comp_eq]
  exact condEntropy_relabel ν (fun p => g (σ p.1) (τ p.2)) (fun p => p.1) id σ
    Function.injective_id hσ

lemma HFY_not (g : 𝒳 → 𝒴 → Bool) (ν : ProbDist (𝒳 × 𝒴)) :
    HFY (fun a b => !g a b) ν = HFY g ν :=
  condEntropy_relabel ν (fun p => g p.1 p.2) (fun p => p.2) (fun b => !b) id
    (fun a b h => by simpa using h) Function.injective_id

lemma HFX_not (g : 𝒳 → 𝒴 → Bool) (ν : ProbDist (𝒳 × 𝒴)) :
    HFX (fun a b => !g a b) ν = HFX g ν :=
  condEntropy_relabel ν (fun p => g p.1 p.2) (fun p => p.1) (fun b => !b) id
    (fun a b h => by simpa using h) Function.injective_id

lemma muStar_ff : muStar.pmf (false, false) = 0 := rfl

/-- On `{0,1}²`, a `g` whose cell `(1,1)` differs from `(0,1)` and `(1,0)` has the AND values of
`H(F|Y)` and `H(F|X)` under `μ*`. -/
lemma cell_values (g : Bool → Bool → Bool) (h1 : g true true ≠ g false true)
    (h2 : g true true ≠ g true false) :
    HFY g muStar = HFY andB muStar ∧ HFX g muStar = HFX andB muStar := by
  set w := g true true with hw
  set g' : Bool → Bool → Bool := fun a b => if a && b then w else !w
  have hsupp : ∀ xy : Bool × Bool, muStar.pmf xy ≠ 0 → g xy.1 xy.2 = g' xy.1 xy.2 := by
    rintro ⟨_ | _, _ | _⟩ hne
    · exact absurd muStar_ff hne
    · show g false true = (if (false && true) then w else !w)
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hg : g false true <;> cases hw' : w <;> simp_all
    · show g true false = (if (true && false) then w else !w)
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases hg : g true false <;> cases hw' : w <;> simp_all
    · show g true true = (if (true && true) then w else !w)
      simp [hw]
  have eY : HFY g muStar = HFY g' muStar := by
    unfold HFY
    rw [map_congr_supp muStar _ (fun xy => (g' xy.1 xy.2, xy.2))
      (fun xy hxy => by rw [hsupp xy hxy])]
  have eX : HFX g muStar = HFX g' muStar := by
    unfold HFX
    rw [map_congr_supp muStar _ (fun xy => (g' xy.1 xy.2, xy.1))
      (fun xy hxy => by rw [hsupp xy hxy])]
  rw [eY, eX]
  cases hwv : w
  · have : g' = fun a b => !andB a b := by
      funext a b; simp only [g', hwv, andB]; cases a <;> cases b <;> rfl
    rw [this, HFY_not, HFX_not]
    exact ⟨rfl, rfl⟩
  · have : g' = andB := by
      funext a b; simp only [g', hwv, andB]; cases a <;> cases b <;> rfl
    rw [this]
    exact ⟨rfl, rfl⟩

/-- A `2 × 2` submatrix with a cell that differs from its row- and column-neighbour. -/
lemma exists_cell [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool)
    (hx : ∃ x x' y, f x y ≠ f x' y) (hy : ∃ x y y', f x y ≠ f x y') :
    ∃ p p' : 𝒳, ∃ q q' : 𝒴, f p q ≠ f p' q ∧ f p q ≠ f p q' := by
  obtain ⟨x₀, x₁, y₀, h01⟩ := hx
  obtain ⟨x₂, y₁, y₂, h12⟩ := hy
  by_cases hA : ∃ q', f x₀ y₀ ≠ f x₀ q'
  · obtain ⟨q', hq'⟩ := hA
    exact ⟨x₀, x₁, y₀, q', h01, hq'⟩
  by_cases hB : ∃ q', f x₁ y₀ ≠ f x₁ q'
  · obtain ⟨q', hq'⟩ := hB
    exact ⟨x₁, x₀, y₀, q', Ne.symm h01, hq'⟩
  push Not at hA hB
  by_cases hC : f x₂ y₁ = f x₀ y₁
  · refine ⟨x₂, x₁, y₁, y₂, ?_, h12⟩
    rw [hC, ← hA y₁, ← hB y₁]
    exact h01
  · exact ⟨x₂, x₀, y₁, y₂, hC, h12⟩

/-- **Theorem 4, Part 3 (`eq:universal-phi`).** If `f` depends on both inputs, then
`Φ^{Both}_f(1/2) ≥ log₂ φ`. -/
theorem universal_phi_half [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool)
    (hx : ∃ x x' y, f x y ≠ f x' y) (hy : ∃ x y y', f x y ≠ f x y') :
    log2 goldenRatio' ≤ Phi f .bothLocal (1 / 2) := by
  obtain ⟨p, p', q, q', h1, h2⟩ := exists_cell f hx hy
  have hpp : p ≠ p' := fun h => h1 (by rw [h])
  have hqq : q ≠ q' := fun h => h2 (by rw [h])
  set σ : Bool → 𝒳 := fun a => if a then p else p'
  set τ : Bool → 𝒴 := fun b => if b then q else q'
  have hσ : Function.Injective σ := by
    intro a b h; cases a <;> cases b <;> simp_all [σ, eq_comm]
  have hτ : Function.Injective τ := by
    intro a b h; cases a <;> cases b <;> simp_all [τ, eq_comm]
  obtain ⟨eY, eX⟩ := cell_values (fun a b => f (σ a) (τ b)) h1 h2
  set ν := muStar.map fun xy => (σ xy.1, τ xy.2)
  have hval : (1 / 2 : ℝ) * (HFY f ν + HFX f ν) = log2 goldenRatio' := by
    rw [HFY_relabel f σ τ hτ, HFX_relabel f σ τ hσ, eY, eX]
    exact and_muStar_attains
  rw [phi_half_both]
  have hbdd : BddAbove (Set.range fun μ : ProbDist (𝒳 × 𝒴) =>
      (1 / 2 : ℝ) * (HFY f μ + HFX f μ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨μ, rfl⟩
    show (1 / 2 : ℝ) * (HFY f μ + HFX f μ) ≤ 1
    rw [← phiMu_half_both]
    exact PhiMu_le_one f _ μ (by norm_num) (by norm_num)
  exact le_trans (le_of_eq hval.symm) (le_csSup hbdd ⟨ν, rfl⟩)

/-- **Theorem 4, Part 3.** `E^{Both}_f(r) ≥ log₂ φ - r/2` and `r_0^{Both}(f) ≥ 2 log₂ φ`. -/
theorem universal_exponent [Nonempty 𝒳] [Nonempty 𝒴] (f : 𝒳 → 𝒴 → Bool)
    (hx : ∃ x x' y, f x y ≠ f x' y) (hy : ∃ x y y', f x y ≠ f x y') :
    (∀ r : ℝ, 0 ≤ r → log2 goldenRatio' - r / 2 ≤ Ef f .bothLocal r) ∧
      2 * log2 goldenRatio' ≤ r0 f .bothLocal := by
  have hP := universal_phi_half f hx hy
  refine ⟨fun r hr => ?_, ?_⟩
  · have := Phi_sub_le_Ef f .bothLocal (lam := 1 / 2) (by norm_num) (by norm_num) hr
    linarith
  · rw [(r0_formula f .bothLocal).1]
    refine le_trans ?_ (le_csSup (ratio_bdd f .bothLocal)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
    show 2 * log2 goldenRatio' ≤ Phi f .bothLocal (1 / 2) / (1 / 2)
    rw [div_div_eq_mul_div, div_one]
    linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
