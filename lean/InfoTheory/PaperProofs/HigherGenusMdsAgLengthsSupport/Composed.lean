module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Twist
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Euler
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.GenusThree
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Density

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Composed
open Finset Module Polynomial Quadratic Twist Real
open scoped Classical Pointwise
noncomputable section

section Helpers
variable {J F V : Type*} [AddCommGroup J] [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n g k : ℕ}

def transportSpaces {x y : Fin n → J} {rat θ : Set J}
    (S : DivisorSpaces F V x rat θ g k) (hxy : x = y) :
    DivisorSpaces F V y rat θ g k where
  eval := S.eval
  sections := S.sections
  rank := S.rank
  vanish := S.vanish
  negative := S.negative
  effective b hb s hs := by rw [← hxy]; exact S.effective b hb s hs

def transportEvaluations {x : Fin n → J} {rat θ₁ θ₂ : Set J}
    (E : Evaluations F k x rat θ₁) (hθ : θ₁ = θ₂) :
    Evaluations F k x rat θ₂ where
  space := E.space
  rank := E.rank
  vanish b hb v hv hne s hs hz := hθ ▸ E.vanish b hb v hv hne s hs hz
end Helpers

section UpperAtlas
variable {J D W F V K : Type*} [AddCommGroup J] [Fintype J] [AddCommGroup D]
  [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [Field K] [Algebra F K] {n g k : ℕ} {r : ℝ}

/-- End-to-end Theorem 1 directly from a `PointedCurve` (e.g. `Euler.ofEuler`)
and a `Divisors.Atlas` whose evaluation image at `b` meets the Singleton bound. -/
theorem atlas_explicit_formula (X : PointedCurve J n g r)
    (A : Divisors J D W K) {rat : Set J} (T : A.Atlas F V rat n g k)
    (hx : T.x = X.x) {b : J} (hb : b ∈ rat)
    (hg : 4 ≤ g) (hk : 1 ≤ k) (hn : k + g - 1 < n)
    (hmds : MeetsSingleton (LinearMap.range (T.ev b)) k)
    (eff : ∀ f : Fin (g - 1) → Fin (X.size 0), ∑ i, X.N 0 (f i) ∈ A.theta g)
    (hr : Large g r)
    (hh : 4 * ((g : ℝ) + 5) * log (r ^ 2) < (min k (n - k) : ℕ)) :
    (n : ℝ) ≤ (1 - penalty g n k r)⁻¹ * (lead g * r + residual g) := by
  let S := transportSpaces T.toSpaces hx
  let C := X.toCodeData S (by omega) hk hn hb hmds eff
  simpa using explicit_formula C hg hr (by simpa using hh)

/-- End-to-end Theorem 2 directly from a `PointedCurve` and `Divisors.Atlas`. -/
theorem atlas_dichotomy (X : PointedCurve J n g r)
    (A : Divisors J D W K) {rat : Set J} (T : A.Atlas F V rat n g k)
    (hx : T.x = X.x) {b : J} (hb : b ∈ rat)
    (hg : 3 ≤ g) (hk : 1 ≤ k) (hn : k + g - 1 < n)
    (hmds : MeetsSingleton (LinearMap.range (T.ev b)) k)
    (eff : ∀ f : Fin (g - 1) → Fin (X.size 0), ∑ i, X.N 0 (f i) ∈ A.theta g)
    (hr : Large g r) (hl : 1 ≤ log (r ^ 2))
    (hh : 8 * ((g : ℝ) + 5) * log (r ^ 2) ≤ (min k (n - k) : ℕ)) :
    let m := radius g n k r
    let B := spectrum (dualAt ∘ X.x) (threshold g n k r)
    let H := (Subgroup.closure B : Set (AddChar J ℂ))
    let P := subgroupRatio g r H.ncard
    1 ≤ m ∧ (1 - loss g / r) * r ^ (g - 1) / weilFactor g ^ (g - 1) ≤ H.ncard ∧
    P ≤ weilFactor g ^ (g - 1) + groupFactor g * loss g / r ∧
    (B ^ m ≠ H → (n : ℝ) ≤ nextLead g * r + (nextLead g + 2 * shellCost g) * rootConstant g *
      (rootError n k r * r)) ∧
    (B ^ m = H → (n : ℝ) ≤ phi g P * r + (lead g + 2 * stableCost g) * rootConstant g *
      (rootError n k r * r)) := by
  let S := transportSpaces T.toSpaces hx
  let C := X.toCodeData S (by omega) hk hn hb hmds eff
  simpa using dichotomy C hg hr hl (by simpa using hh)

/-- End-to-end Corollary 1 (genus 3) directly from `PointedCurve`, `PointedCurve.Pairs`
(e.g. `Euler.pairs`), and `Divisors.Atlas`. -/
theorem atlas_genus_three (Y : PointedCurve J n 3 r) (P : PointedCurve.Pairs Y)
    (A : Divisors J D W K) {rat : Set J} (T : A.Atlas F V rat n 3 k)
    (hx : T.x = Y.x) {b : J} (hb : b ∈ rat)
    (hk : 1 ≤ k) (hn : k + 3 - 1 < n)
    (hmds : MeetsSingleton (LinearMap.range (T.ev b)) k)
    (hA : ∀ v, P.cls v ∈ A.theta 3)
    (hr : 30000 ≤ r) (hl : 1 ≤ log (r ^ 2))
    (hh : 64 * log (r ^ 2) ≤ (min k (n - k) : ℕ)) :
    (n : ℝ) ≤ √10 * r + threeCost * (rootError n k r * r) := by
  let S := transportSpaces T.toSpaces hx
  let G3 := P.toGenusThree S hk hn hb hmds hA
  simpa using genus_three G3 hr hl (by simpa using hh)
end UpperAtlas

section SquareCharTwo
variable {F E K J D W V L : Type*}
  [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E] [Algebra F E] [IsScalarTower (ZMod 2) F E]
  [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] [Algebra E K] [IsScalarTower (ZMod 2) E K]
  [AddCommGroup J] [AddCommGroup D] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Field L] [Algebra K L]

/-- Concrete Corollary 2 code realization: combines `Binary.maximal_sum`,
`Twist.maximal_twist_point_char2`, `Twist.FunctionGeometry`, and `Divisors.Atlas`
to obtain an MDS AG code on `y² + y = x^(2g+1)` over `K` (`|K| = |F|⁴`) of length
`n = |F|² + 2g|F| + 1`, with no separate twist-point or function-field hypotheses. -/
theorem maximal_code_char2 {g k : ℕ} (hg : 2 ≤ g)
    (hFE : finrank F E = 2) (hEcard : Fintype.card E = Fintype.card F ^ 2)
    (hEK : finrank E K = 2) (hd : 2 * g + 1 ∣ Fintype.card F + 1) (hs : 2 * g < Fintype.card F)
    (hk : let n := Fintype.card (Model (1 : E) (fun x => x ^ (2 * g + 1)))
          g + 2 ≤ min k (n - k))
    (G : FunctionGeometry (1 : K) (X ^ (2 * g + 1) : K[X]) J g)
    (hfr : G.fr = (FiniteField.frobeniusAlgEquivOfAlgebraic E K).toRingHom)
    (A : Divisors J D W L)
    (T : A.Atlas K V {b | G.phi (G.phi b) = b}
      (Fintype.card (Model (1 : E) (fun x => x ^ (2 * g + 1)))) g k)
    (hθ : A.theta g = effectiveClasses g G.j)
    (hx : ∀ i, G.phi (T.x i) = T.x i) :
    (Fintype.card (Model (1 : E) (fun x => x ^ (2 * g + 1))) : ℝ) =
      (Fintype.card F : ℝ) ^ 2 + 2 * g * (Fintype.card F : ℝ) + 1 ∧
    ∃ b, G.phi (G.phi b) = b ∧ MeetsSingleton (LinearMap.range (T.ev b)) k := by
  have hlen : (Fintype.card (Model (1 : E) (fun x => x ^ (2 * g + 1))) : ℝ) =
      (Fintype.card F : ℝ) ^ 2 + 2 * g * (Fintype.card F : ℝ) + 1 := by
    have h1 := Model.card (b := (1 : E)) (f := fun x => x ^ (2 * g + 1))
    have h2 := Fibers.maximal (F := F) (E := E) (g := g) hFE hEcard hd
    have h3 : Fibers.points (fun y : E => y ^ 2 + 1 * y) (fun x => x ^ (2 * g + 1)) =
        Fibers.points Fibers.AS (fun x : E => x ^ (2 * g + 1)) := by
      unfold Fibers.points Fibers.AS
      simp only [one_mul]
    rw [h1, h3, h2]
    ring
  refine ⟨hlen, ?_⟩
  have hpoly : ∀ x : K, (X ^ (2 * g + 1) : E[X]).eval₂ (algebraMap E K) x =
      (X ^ (2 * g + 1) : K[X]).eval x := fun x => by simp
  obtain ⟨q, hqtau, hqne⟩ := maximal_twist_point_char2 (F := F) (E := E) (K := K)
    hFE hEcard hEK hd hs
  let q' : Model (1 : K) (fun x => (X ^ (2 * g + 1) : K[X]).eval x) :=
    match q with
    | none => none
    | some r => some ⟨r.val, by simpa [hpoly] using r.property⟩
  let H := G.toHyperelliptic
  have htau' : H.tau q' = q' := by
    change Model.flip (Model.frob G.fr G.fb G.ff q') = q'
    cases q with
    | none => rfl
    | some r =>
      have h1 := congrArg (Option.map fun u : {p : K × K // _} => u.val) hqtau
      simp only [Model.frob, Model.flip, Option.map_some] at h1
      have h1' := Option.some_injective _ h1
      apply congrArg Option.some
      apply Subtype.ext
      change (G.fr r.val.1, -1 - G.fr r.val.2) = r.val
      rw [hfr]
      exact h1'
  have hne' : H.inv q' ≠ q' := by
    cases q with
    | none => exact absurd rfl hqne
    | some r =>
      intro heq
      apply hqne
      have h1 := congrArg (Option.map fun u : {p : K × K // _} => u.val) heq
      simp only [H, FunctionGeometry.toHyperelliptic, Model.Geometry.toHyperelliptic,
        Model.flip] at h1
      exact congrArg Option.some (Subtype.ext (Option.some_injective _ h1))
  dsimp only at hk
  let hsp := transportEvaluations (T.toSpaces.codes (by omega) (by omega)) hθ
  exact H.square_code hg htau' hne' hx hsp (by omega)

end SquareCharTwo

section GenusThreeCharTwo
variable {E K J D W V L : Type*}
  [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]
  [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] [Algebra E K] [IsScalarTower (ZMod 2) E K]
  [AddCommGroup J] [AddCommGroup D] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Field L] [Algebra K L]

/-- Concrete Corollary 3 code realization at any `t ≥ 1` with `|E| = 2^(6t)`,
`[K : E] = 2`, and Hasse–Weil upper bound on `y² + y = x⁷` over `E`:
constructs the non-Weierstrass `τ`-fixed point directly via `genus_three_twist_point_char2`
and outputs an MDS AG code on `y² + y = x⁷` over `K`. -/
theorem genus_three_code_char2 {t n k : ℕ} (ht : 1 ≤ t)
    (hEcard : Fintype.card E = 2 ^ (6 * t)) (hEK : finrank E K = 2)
    (hupper : Fibers.points Fibers.AS (fun x : E => x ^ 7) ≤ (2 : ℝ) ^ (6 * t) + 1 + 6 * 2 ^ (3 * t))
    (hk : 5 ≤ min k (n - k))
    (G : FunctionGeometry (1 : K) (X ^ 7 : K[X]) J 3)
    (hfr : G.fr = (FiniteField.frobeniusAlgEquivOfAlgebraic E K).toRingHom)
    (A : Divisors J D W L)
    (T : A.Atlas K V {b | G.phi (G.phi b) = b} n 3 k)
    (hθ : A.theta 3 = effectiveClasses 3 G.j)
    (hx : ∀ i, G.phi (T.x i) = T.x i) :
    ∃ b, G.phi (G.phi b) = b ∧ MeetsSingleton (LinearMap.range (T.ev b)) k := by
  have hpoly : ∀ x : K, (X ^ 7 : E[X]).eval₂ (algebraMap E K) x =
      (X ^ 7 : K[X]).eval x := fun x => by simp
  obtain ⟨q, hqtau, hqne⟩ := genus_three_twist_point_char2 (E := E) (K := K)
    ht hEcard hEK hupper
  let q' : Model (1 : K) (fun x => (X ^ 7 : K[X]).eval x) :=
    match q with
    | none => none
    | some r => some ⟨r.val, by simpa [hpoly] using r.property⟩
  let H := G.toHyperelliptic
  have htau' : H.tau q' = q' := by
    change Model.flip (Model.frob G.fr G.fb G.ff q') = q'
    cases q with
    | none => rfl
    | some r =>
      have h1 := congrArg (Option.map fun u : {p : K × K // _} => u.val) hqtau
      simp only [Model.frob, Model.flip, Option.map_some] at h1
      have h1' := Option.some_injective _ h1
      apply congrArg Option.some
      apply Subtype.ext
      change (G.fr r.val.1, -1 - G.fr r.val.2) = r.val
      rw [hfr]
      exact h1'
  have hne' : H.inv q' ≠ q' := by
    cases q with
    | none => exact absurd rfl hqne
    | some r =>
      intro heq
      apply hqne
      have h1 := congrArg (Option.map fun u : {p : K × K // _} => u.val) heq
      simp only [H, FunctionGeometry.toHyperelliptic, Model.Geometry.toHyperelliptic,
        Model.flip] at h1
      exact congrArg Option.some (Subtype.ext (Option.some_injective _ h1))
  let hsp := transportEvaluations (T.toSpaces.codes (by omega) (by omega)) hθ
  exact H.square_code (by decide) htau' hne' hx hsp (by omega)

end GenusThreeCharTwo

section NonsquareAtlas
variable {F J D W V L : Type*} [Field F] [Fintype F]
  [AddCommGroup J] [Fintype J] [AddCommGroup D]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Field L] [Algebra F L]

/-- End-to-end Theorem 4 in characteristic 2 directly from `Quadratic.positive_even`
(Lemma 6) and `Divisors.Atlas`, returning an explicit Artin–Schreier model `(u, v)`
and an admissible MDS AG code of length `n = |Model 1 (x^(2g+1) + u x + v)|`. -/
theorem nonsquare_even_atlas [CharP F 2] [Algebra (ZMod 2) F]
    {g d : ℕ} {ρ : ℝ} (hg : 2 ≤ g) (hd : g ≤ d)
    (hr6 : 6 * (g : ℝ) ^ 2 < Fintype.card F)
    (hbig : extensionThreshold g ≤ √(Fintype.card F : ℝ))
    (hrange : LowerRange g ρ (√(Fintype.card F : ℝ)))
    (modelData : ∀ u v : F,
      let n := Fintype.card (Model (1 : F) (fun x => x ^ (2 * g + 1) + u * x + v))
      let a : ℝ := (Fintype.card F : ℝ) + 1 - n
      a ≤ 2 * g * √(Fintype.card F : ℝ) ∧
      ∃ (H : AddSubgroup J) (_ : BaseJacobian g (√(Fintype.card F : ℝ)) a (Fintype.card H))
        (Z : ZetaData g (√(Fintype.card F : ℝ) ^ d))
        (θ : Finset J) (A : Divisors J D W L)
        (T : A.Atlas F V Set.univ n g ⌊ρ * n⌋₊),
        Fintype.card J = Z.classes ∧
        θ.card = (univ.image Z.effective).card ∧
        A.theta g = (θ : Set J) ∧
        ∀ i, T.x i ∈ H) :
    ∃ (u v : F),
      let n := Fintype.card (Model (1 : F) (fun x => x ^ (2 * g + 1) + u * x + v))
      Irreducible (equation 1 (algebraMap F[X] (RatFunc F) (X ^ (2 * g + 1) + C u * X + C v))) ∧
      g + 2 ≤ min ⌊ρ * n⌋₊ (n - ⌊ρ * n⌋₊) ∧
      (Fintype.card F : ℝ) + 1 - 2 * g * √(Fintype.card F : ℝ) ≤ (n : ℝ) ∧
      (g < d → (Fintype.card F : ℝ) + 1 + √(Fintype.card F : ℝ) / 2 ≤ (n : ℝ)) ∧
      ∃ (A : Divisors J D W L) (T : A.Atlas F V Set.univ n g ⌊ρ * n⌋₊) (b : J),
        MeetsSingleton (LinearMap.range (T.ev b)) ⌊ρ * n⌋₊ := by
  let σ : ℝ := if d = g then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by by_cases h : d = g <;> simp [σ, h]
  obtain ⟨u, v, hirr, htr⟩ := Quadratic.positive_even (F := F) hg hr6 hσ
  let n := Fintype.card (Model (1 : F) (fun x => x ^ (2 * g + 1) + u * x + v))
  have hcard : (n : ℝ) = Fibers.points Fibers.AS (fun x => x ^ (2 * g + 1) + u * x + v) := by
    have h1 := Model.card (b := (1 : F)) (f := fun x => x ^ (2 * g + 1) + u * x + v)
    convert h1 using 1
    unfold Fibers.points Fibers.AS
    simp only [one_mul]
  let a : ℝ := (Fintype.card F : ℝ) + 1 - n
  obtain ⟨hw, H, BJ, Z, θ, A, T, hJ, hθcard, hθeq, hxH⟩ := modelData u v
  have hR2 : √(Fintype.card F : ℝ) ^ 2 = (Fintype.card F : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ha_eq : d = g → √(Fintype.card F : ℝ) / 2 ≤ a := fun hdg => by
    have : σ = 1 := by simp [σ, hdg]
    rw [this, one_mul, ← hcard] at htr
    exact htr
  have hb_gt : g < d → a ≤ -√(Fintype.card F : ℝ) / 2 := fun hlt => by
    have : σ = -1 := by simp [σ, hlt.ne']
    rw [this, ← hcard] at htr
    linarith
  have hn_eq : (n : ℝ) = √(Fintype.card F : ℝ) ^ 2 + 1 - a := by rw [hR2]; ring
  have hdim_pre : g + 2 ≤ min ⌊ρ * n⌋₊ (n - ⌊ρ * n⌋₊) := hrange.dimension (by rw [hR2]; linarith)
  have hk1 : 1 ≤ ⌊ρ * n⌋₊ := by omega
  have hkn : ⌊ρ * n⌋₊ + g - 1 < n := by omega
  let hEv := transportEvaluations (T.toSpaces.codes hk1 hkn) hθeq
  obtain ⟨hdim, hlow, hhigh, b, hmds⟩ := extension_code H BJ Z hg hrange hbig hd
    ha_eq hb_gt hw hn_eq hJ hθcard hxH hEv
  rw [hR2] at hlow hhigh
  exact ⟨u, v, hirr, hdim, hlow, hhigh, A, T, b, hmds⟩

/-- End-to-end Theorem 4 in odd characteristic directly from `Quadratic.positive_odd`
(Lemma 6) and `Divisors.Atlas`, returning a squarefree degree-`2g+1` polynomial `p`
and an admissible MDS AG code of length `n = |Model 0 (p.eval)|`. -/
theorem nonsquare_odd_atlas (ho : ringChar F ≠ 2)
    {g d : ℕ} {ρ : ℝ} (hg : 2 ≤ g) (hd : g ≤ d)
    (hr6 : 6 * (g : ℝ) ^ 2 < Fintype.card F)
    (weil : ∀ v : F[X], v.Monic → Squarefree v → Odd v.natDegree → v.natDegree ≤ 2 * g - 1 →
      |Families.charSum v| ≤ ((v.natDegree : ℝ) - 1) * √(Fintype.card F : ℝ))
    (hbig : extensionThreshold g ≤ √(Fintype.card F : ℝ))
    (hrange : LowerRange g ρ (√(Fintype.card F : ℝ)))
    (modelData : ∀ p : F[X], Squarefree p → p.natDegree = 2 * g + 1 →
      let n := Fintype.card (Model (0 : F) (fun x => p.eval x))
      let a : ℝ := (Fintype.card F : ℝ) + 1 - n
      a ≤ 2 * g * √(Fintype.card F : ℝ) ∧
      ∃ (H : AddSubgroup J) (_ : BaseJacobian g (√(Fintype.card F : ℝ)) a (Fintype.card H))
        (Z : ZetaData g (√(Fintype.card F : ℝ) ^ d))
        (θ : Finset J) (A : Divisors J D W L)
        (T : A.Atlas F V Set.univ n g ⌊ρ * n⌋₊),
        Fintype.card J = Z.classes ∧
        θ.card = (univ.image Z.effective).card ∧
        A.theta g = (θ : Set J) ∧
        ∀ i, T.x i ∈ H) :
    ∃ p : F[X], Squarefree p ∧ p.natDegree = 2 * g + 1 ∧
      let n := Fintype.card (Model (0 : F) (fun x => p.eval x))
      Irreducible (equation 0 (algebraMap F[X] (RatFunc F) p)) ∧
      g + 2 ≤ min ⌊ρ * n⌋₊ (n - ⌊ρ * n⌋₊) ∧
      (Fintype.card F : ℝ) + 1 - 2 * g * √(Fintype.card F : ℝ) ≤ (n : ℝ) ∧
      (g < d → (Fintype.card F : ℝ) + 1 + √(Fintype.card F : ℝ) / 2 ≤ (n : ℝ)) ∧
      ∃ (A : Divisors J D W L) (T : A.Atlas F V Set.univ n g ⌊ρ * n⌋₊) (b : J),
        MeetsSingleton (LinearMap.range (T.ev b)) ⌊ρ * n⌋₊ := by
  let σ : ℝ := if d = g then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by by_cases h : d = g <;> simp [σ, h]
  obtain ⟨p, hsq, hdeg, hirr, htr⟩ := Quadratic.positive_odd (F := F) ho hg hr6 weil hσ
  let n := Fintype.card (Model (0 : F) (fun x => p.eval x))
  have hcard : (n : ℝ) = Fibers.points (· ^ 2) (fun x => p.eval x) := by
    have h1 := Model.card (b := (0 : F)) (f := fun x => p.eval x)
    convert h1 using 1
    unfold Fibers.points
    simp only [zero_mul, add_zero]
  let a : ℝ := (Fintype.card F : ℝ) + 1 - n
  obtain ⟨hw, H, BJ, Z, θ, A, T, hJ, hθcard, hθeq, hxH⟩ := modelData p hsq hdeg
  have hR2 : √(Fintype.card F : ℝ) ^ 2 = (Fintype.card F : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ha_eq : d = g → √(Fintype.card F : ℝ) / 2 ≤ a := fun hdg => by
    have : σ = 1 := by simp [σ, hdg]
    rw [this, one_mul, ← hcard] at htr
    exact htr
  have hb_gt : g < d → a ≤ -√(Fintype.card F : ℝ) / 2 := fun hlt => by
    have : σ = -1 := by simp [σ, hlt.ne']
    rw [this, ← hcard] at htr
    linarith
  have hn_eq : (n : ℝ) = √(Fintype.card F : ℝ) ^ 2 + 1 - a := by rw [hR2]; ring
  have hdim_pre : g + 2 ≤ min ⌊ρ * n⌋₊ (n - ⌊ρ * n⌋₊) := hrange.dimension (by rw [hR2]; linarith)
  have hk1 : 1 ≤ ⌊ρ * n⌋₊ := by omega
  have hkn : ⌊ρ * n⌋₊ + g - 1 < n := by omega
  let hEv := transportEvaluations (T.toSpaces.codes hk1 hkn) hθeq
  obtain ⟨hdim, hlow, hhigh, b, hmds⟩ := extension_code H BJ Z hg hrange hbig hd
    ha_eq hb_gt hw hn_eq hJ hθcard hxH hEv
  rw [hR2] at hlow hhigh
  exact ⟨p, hsq, hdeg, hirr, hdim, hlow, hhigh, A, T, b, hmds⟩

end NonsquareAtlas

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Composed
