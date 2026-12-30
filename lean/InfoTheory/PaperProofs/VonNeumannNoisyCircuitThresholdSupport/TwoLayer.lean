import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MixtureSdpi
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.PeelSteps

/-!
# Two-Layer Majority Peeling

The rule that replaces a majority gate `v`, all of whose parents are fresh majority gates with nine
distinct fresh parents, by a random subset of those nine grandparents (Theorem 6, eq. (6bucket)).
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Expected spins on the product space -/

lemma bias_map {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) (F : Ω → Bool) :
    2 * (P.map F).pmf true - 1 = ∑ ω, P.pmf ω * sp (F ω) := by
  rw [← sum_map_mul P F sp, Fintype.sum_bool, pmf_false_eq]
  simp only [sp_true, sp_false]; ring

/-- Noise sign of the coordinate `k`: `1` if there is no flip and `-1` otherwise. -/
def nu {κ : Type*} (k : κ) (ω : κ → Bool) : ℝ := -sp (ω k)

lemma sp_xor_nu {κ : Type*} (a : Bool) (k : κ) (ω : κ → Bool) :
    sp (xor a (ω k)) = sp a * nu k ω := by rw [sp_xor, nu]; ring

lemma ex_prod_nu {κ : Type*} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k)
    (h1 : ∀ k, θ k ≤ 1) (T : Finset κ) :
    ∑ ω, (prodBern θ h0 h1).pmf ω * ∏ k ∈ T, nu k ω = ∏ k ∈ T, (1 - 2 * θ k) := by
  have e1 : ∀ ω : κ → Bool, (prodBern θ h0 h1).pmf ω * ∏ k ∈ T, nu k ω =
      ∏ k, (if ω k then θ k else 1 - θ k) * (if k ∈ T then -sp (ω k) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun (k : κ) (b : Bool) =>
    (if b then θ k else 1 - θ k) * (if k ∈ T then -sp b else 1))]
  have e2 : ∏ k ∈ T, (1 - 2 * θ k) = ∏ k, if k ∈ T then (1 - 2 * θ k) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [e2]
  apply Finset.prod_congr rfl; intro k _
  rw [Fintype.sum_bool]
  by_cases hk : k ∈ T
  · simp only [hk, if_true, sp_true, sp_false]; norm_num; ring
  · simp only [hk, if_false, if_true]; norm_num

lemma ex_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k)
    (h1 : ∀ k, θ k ≤ 1) (S T : Set κ) (hST : Disjoint S T) (F G : (κ → Bool) → ℝ)
    (hF : DependsOnlyOn S F) (hG : DependsOnlyOn T G) :
    ∑ ω, (prodBern θ h0 h1).pmf ω * (F ω * G ω) =
      (∑ ω, (prodBern θ h0 h1).pmf ω * F ω) * ∑ ω, (prodBern θ h0 h1).pmf ω * G ω :=
  prodBern_indep θ h0 h1 T F G (fun ω ω' h => hF ω ω' (fun k hk =>
    h k (Set.disjoint_left.mp hST hk))) hG

/-- Output of a gate `φ` with input flips `κ k` and two output flips `c₁, c₂`. -/
def noisyOut {κ : Type*} (φ : (Fin 3 → Bool) → Bool) (e : Fin 3 → κ) (c₁ c₂ : κ) (y : Fin 3 → Bool)
    (ω : κ → Bool) : Bool :=
  xor (xor (φ (fun k => xor (y k) (ω (e k)))) (ω c₁)) (ω c₂)

lemma noisyOut_congr {κ : Type*} (φ : (Fin 3 → Bool) → Bool) (e : Fin 3 → κ) (c₁ c₂ : κ)
    (y : Fin 3 → Bool) (ω ω' : κ → Bool) (h1 : ω c₁ = ω' c₁) (h2 : ω c₂ = ω' c₂)
    (h : ∀ k, ω (e k) = ω' (e k)) : noisyOut φ e c₁ c₂ y ω = noisyOut φ e c₁ c₂ y ω' := by
  unfold noisyOut; rw [h1, h2]; simp only [h]

lemma xor_gate_congr {φ : (Fin 3 → Bool) → Bool} {a a' : Fin 3 → Bool} {c c' : Bool}
    (h : ∀ j, a j = a' j) (hc : c = c') : xor (φ a) c = xor (φ a') c' := by
  rw [funext h, hc]

lemma sp_isMaj {φ : (Fin 3 → Bool) → Bool} {a : Fin 3 → Bool} {b : Bool}
    (h : ∀ u, φ u = xor (maj3Fn (fun j => xor (u j) (a j))) b) (u : Fin 3 → Bool) :
    sp (φ u) = -sp b * ((sp (xor (u 0) (a 0)) + sp (xor (u 1) (a 1)) + sp (xor (u 2) (a 2)) -
      sp (xor (u 0) (a 0)) * sp (xor (u 1) (a 1)) * sp (xor (u 2) (a 2))) / 2) := by
  rw [h, sp_xor, sp_maj3]; ring

/-- Expected output spin of a majority-type gate with independent input and output flips. -/
lemma ex_noisyOut {κ : Type*} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k)
    (h1 : ∀ k, θ k ≤ 1) {φ : (Fin 3 → Bool) → Bool} {a : Fin 3 → Bool} {b : Bool}
    (h : ∀ u, φ u = xor (maj3Fn (fun j => xor (u j) (a j))) b) (e : Fin 3 → κ) (c₁ c₂ : κ)
    (hinj : Function.Injective e) (hc : c₁ ≠ c₂) (h₁ : ∀ k, e k ≠ c₁) (h₂ : ∀ k, e k ≠ c₂)
    {r r₁ r₂ : ℝ} (hr : ∀ k, 1 - 2 * θ (e k) = r) (hr₁ : 1 - 2 * θ c₁ = r₁) (hr₂ : 1 - 2 * θ c₂ = r₂)
    (y : Fin 3 → Bool) :
    ∑ ω, (prodBern θ h0 h1).pmf ω * sp (noisyOut φ e c₁ c₂ y ω) =
      r₁ * r₂ * (-sp b * ((r * (sp (xor (y 0) (a 0)) + sp (xor (y 1) (a 1)) + sp (xor (y 2) (a 2))) -
        r ^ 3 * (sp (xor (y 0) (a 0)) * sp (xor (y 1) (a 1)) * sp (xor (y 2) (a 2)))) / 2)) := by
  have e01 : e 0 ≠ e 1 := fun hh => absurd (hinj hh) (by decide)
  have e02 : e 0 ≠ e 2 := fun hh => absurd (hinj hh) (by decide)
  have e12 : e 1 ≠ e 2 := fun hh => absurd (hinj hh) (by decide)
  have hx : ∀ k (ω : κ → Bool), sp (xor (xor (y k) (ω (e k))) (a k)) = sp (xor (y k) (a k)) * nu (e k) ω := by
    intro k ω
    rw [Bool.xor_assoc, Bool.xor_comm (ω (e k)) (a k), ← Bool.xor_assoc, sp_xor_nu]
  have p1 : ∀ k, ∑ ω, (prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu c₂ ω * nu (e k) ω) = r₁ * r₂ * r := by
    intro k
    have := ex_prod_nu θ h0 h1 {c₁, c₂, e k}
    rw [Finset.prod_insert (by simp [hc, (h₁ k).symm]), Finset.prod_insert (by simp [(h₂ k).symm]),
      Finset.prod_singleton, hr₁, hr₂, hr] at this
    rw [mul_assoc, ← this]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.prod_insert (by simp [hc, (h₁ k).symm]), Finset.prod_insert (by simp [(h₂ k).symm]),
      Finset.prod_singleton]; ring
  have p3 : ∑ ω, (prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu c₂ ω * (nu (e 0) ω * nu (e 1) ω * nu (e 2) ω)) =
      r₁ * r₂ * r ^ 3 := by
    have := ex_prod_nu θ h0 h1 {c₁, c₂, e 0, e 1, e 2}
    rw [Finset.prod_insert (by simp [hc, (h₁ _).symm]), Finset.prod_insert (by simp [(h₂ _).symm]),
      Finset.prod_insert (by simp [e01, e02]), Finset.prod_insert (by simp [e12]),
      Finset.prod_singleton, hr₁, hr₂, hr, hr, hr] at this
    rw [show r₁ * r₂ * r ^ 3 = r₁ * (r₂ * (r * (r * r))) by ring, ← this]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.prod_insert (by simp [hc, (h₁ _).symm]), Finset.prod_insert (by simp [(h₂ _).symm]),
      Finset.prod_insert (by simp [e01, e02]), Finset.prod_insert (by simp [e12]),
      Finset.prod_singleton]; ring
  set t0 := sp (xor (y 0) (a 0))
  set t1 := sp (xor (y 1) (a 1))
  set t2 := sp (xor (y 2) (a 2))
  have hterm : ∀ ω, (prodBern θ h0 h1).pmf ω * sp (noisyOut φ e c₁ c₂ y ω) =
      (-sp b / 2 * t0) * ((prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu c₂ ω * nu (e 0) ω)) +
      (-sp b / 2 * t1) * ((prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu c₂ ω * nu (e 1) ω)) +
      (-sp b / 2 * t2) * ((prodBern θ h0 h1).pmf ω * (nu c₁ ω * nu c₂ ω * nu (e 2) ω)) -
      (-sp b / 2 * (t0 * t1 * t2)) * ((prodBern θ h0 h1).pmf ω *
        (nu c₁ ω * nu c₂ ω * (nu (e 0) ω * nu (e 1) ω * nu (e 2) ω))) := by
    intro ω
    unfold noisyOut
    rw [sp_xor_nu, sp_xor_nu, sp_isMaj h]
    simp only [hx]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, p1, p1, p1, p3]
  ring

/-! ## Factoring the nine-leaf polynomial -/

lemma sum_triple_factor (q x y z : Option (Fin 3) → ℝ) :
    ∑ c₀, ∑ c₁, ∑ c₂, q c₀ * q c₁ * q c₂ * ((x c₀ + y c₁ + z c₂ - x c₀ * y c₁ * z c₂) / 2) =
      ((∑ c, q c * x c) * (∑ c, q c) ^ 2 + (∑ c, q c * y c) * (∑ c, q c) ^ 2 +
        (∑ c, q c * z c) * (∑ c, q c) ^ 2 -
        (∑ c, q c * x c) * (∑ c, q c * y c) * (∑ c, q c * z c)) / 2 := by
  have h : ∀ f g k : Option (Fin 3) → ℝ, ∑ c₀, ∑ c₁, ∑ c₂, f c₀ * g c₁ * k c₂ =
      (∑ c, f c) * (∑ c, g c) * ∑ c, k c := by
    intro f g k
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_mul_sum]
  have e : ∀ c₀ c₁ c₂, q c₀ * q c₁ * q c₂ * ((x c₀ + y c₁ + z c₂ - x c₀ * y c₁ * z c₂) / 2) =
      (q c₀ * x c₀ / 2) * q c₁ * q c₂ + (q c₀ / 2) * (q c₁ * y c₁) * q c₂ +
      (q c₀ / 2) * q c₁ * (q c₂ * z c₂) - (q c₀ * x c₀ / 2) * (q c₁ * y c₁) * (q c₂ * z c₂) := by
    intro c₀ c₁ c₂; ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h, h, h, h]
  simp_rw [← Finset.sum_div]
  ring

/-! ## The two-layer channel -/

/-- Branch index: a leaf choice `some k` or the whole group `none` in each of the three groups, or
a single group with such a choice. -/
abbrev Br : Type := (Option (Fin 3) × Option (Fin 3) × Option (Fin 3)) ⊕ (Fin 3 × Option (Fin 3))

/-- Choice of group `j` in a triple. -/
def trip (c : Option (Fin 3) × Option (Fin 3) × Option (Fin 3)) (j : Fin 3) : Option (Fin 3) :=
  match j with
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2

/-- Leaves used by a branch. -/
def brSupp : Br → Finset (Fin 3 × Fin 3)
  | .inl c => Finset.univ.filter (fun e => trip c e.1 = none ∨ trip c e.1 = some e.2)
  | .inr (j, c) => Finset.univ.filter (fun e => e.1 = j ∧ (c = none ∨ c = some e.2))

/-- Amplitudes of one group: `a/3 = ρ²(1-ρ²)/2` on each leaf and `b = ρ⁴` on the whole group. -/
def grpAmp {F : Type*} [Field F] (ρ : F) : Option (Fin 3) → F
  | some _ => ρ ^ 2 * (1 - ρ ^ 2) / 2
  | none => ρ ^ 4

/-- Branch amplitudes. -/
def brAmp {F : Type*} [Field F] (ρ : F) : Br → F
  | .inl c => grpAmp ρ c.1 * grpAmp ρ c.2.1 * grpAmp ρ c.2.2
  | .inr (_, c) => (1 - (3 * (ρ ^ 2 * (1 - ρ ^ 2) / 2) + ρ ^ 4) ^ 2) / 2 * grpAmp ρ c

section Channel

variable (φv : (Fin 3 → Bool) → Bool) (av : Fin 3 → Bool) (bv : Bool)
  (φu : Fin 3 → (Fin 3 → Bool) → Bool) (au : Fin 3 → Fin 3 → Bool) (bu : Fin 3 → Bool)

/-- Deterministic function of group `j` for a choice `c`. -/
def grpFn (j : Fin 3) (c : Option (Fin 3)) (y : Fin 3 × Fin 3 → Bool) : Bool :=
  match c with
  | some k => xor (xor (y (j, k)) (au j k)) (bu j)
  | none => φu j (fun k => y (j, k))

/-- Deterministic function of a branch. -/
def brFn : Br → (Fin 3 × Fin 3 → Bool) → Bool
  | .inl c, y => φv (fun j => grpFn φu au bu j (trip c j) y)
  | .inr (j, c), y => xor (xor (grpFn φu au bu j c y) (av j)) bv

variable {φv av bv φu au bu}

lemma sp_grpSum (hu : ∀ j u, φu j u = xor (maj3Fn (fun k => xor (u k) (au j k))) (bu j)) (ρ : ℝ)
    (j : Fin 3) (y : Fin 3 × Fin 3 → Bool) :
    ∑ c, grpAmp ρ c * sp (grpFn φu au bu j c y) =
      ρ * (-sp (bu j) * ((ρ * (sp (xor (y (j, 0)) (au j 0)) + sp (xor (y (j, 1)) (au j 1)) +
        sp (xor (y (j, 2)) (au j 2))) - ρ ^ 3 * (sp (xor (y (j, 0)) (au j 0)) *
        sp (xor (y (j, 1)) (au j 1)) * sp (xor (y (j, 2)) (au j 2)))) / 2)) := by
  rw [Fintype.sum_option, Fin.sum_univ_three]
  simp only [grpAmp, grpFn]
  rw [sp_isMaj (hu j)]
  simp only [sp_xor _ (bu j)]
  ring

lemma sum_grpAmp (ρ : ℝ) : ∑ c, grpAmp ρ c = 3 * (ρ ^ 2 * (1 - ρ ^ 2) / 2) + ρ ^ 4 := by
  rw [Fintype.sum_option, Fin.sum_univ_three]; simp only [grpAmp]; ring

/-- The two-layer majority identity: the output spin mean is the mixture of the branch spins. -/
lemma two_layer_identity
    (hv : ∀ u, φv u = xor (maj3Fn (fun j => xor (u j) (av j))) bv) (ρ : ℝ)
    (y : Fin 3 × Fin 3 → Bool) :
    ∑ i, brAmp ρ i * sp (brFn φv av bv φu au bu i y) =
      -sp bv * ((-sp (av 0) * (∑ c, grpAmp ρ c * sp (grpFn φu au bu 0 c y)) +
        -sp (av 1) * (∑ c, grpAmp ρ c * sp (grpFn φu au bu 1 c y)) +
        -sp (av 2) * (∑ c, grpAmp ρ c * sp (grpFn φu au bu 2 c y)) -
        (-sp (av 0) * (∑ c, grpAmp ρ c * sp (grpFn φu au bu 0 c y))) *
        (-sp (av 1) * (∑ c, grpAmp ρ c * sp (grpFn φu au bu 1 c y))) *
        (-sp (av 2) * (∑ c, grpAmp ρ c * sp (grpFn φu au bu 2 c y)))) / 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have e1 : ∀ c₀ c₁ c₂, brAmp ρ (.inl (c₀, c₁, c₂)) * sp (brFn φv av bv φu au bu (.inl (c₀, c₁, c₂)) y) =
      -sp bv * (grpAmp ρ c₀ * grpAmp ρ c₁ * grpAmp ρ c₂ *
        ((-sp (av 0) * sp (grpFn φu au bu 0 c₀ y) + -sp (av 1) * sp (grpFn φu au bu 1 c₁ y) +
          -sp (av 2) * sp (grpFn φu au bu 2 c₂ y) - (-sp (av 0) * sp (grpFn φu au bu 0 c₀ y)) *
          (-sp (av 1) * sp (grpFn φu au bu 1 c₁ y)) * (-sp (av 2) * sp (grpFn φu au bu 2 c₂ y))) / 2)) := by
    intro c₀ c₁ c₂
    simp only [brAmp, brFn, trip]
    rw [sp_isMaj hv]
    simp only [sp_xor]
    ring
  have e2 : ∀ (j : Fin 3) c, brAmp ρ (.inr (j, c)) * sp (brFn φv av bv φu au bu (.inr (j, c)) y) =
      -sp bv * ((1 - (∑ c, grpAmp ρ c) ^ 2) / 2 * (-sp (av j) * (grpAmp ρ c * sp (grpFn φu au bu j c y)))) := by
    intro j c
    rw [sum_grpAmp]
    simp only [brAmp, brFn, sp_xor]
    ring
  simp_rw [e1, e2, ← Finset.mul_sum]
  rw [sum_triple_factor (grpAmp ρ) (fun c => -sp (av 0) * sp (grpFn φu au bu 0 c y))
    (fun c => -sp (av 1) * sp (grpFn φu au bu 1 c y)) (fun c => -sp (av 2) * sp (grpFn φu au bu 2 c y)),
    Fin.sum_univ_three]
  have e3 : ∀ j, ∑ c, grpAmp ρ c * (-sp (av j) * sp (grpFn φu au bu j c y)) =
      -sp (av j) * ∑ c, grpAmp ρ c * sp (grpFn φu au bu j c y) := by
    intro j; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
  rw [e3, e3, e3]
  ring

lemma brFn_congr (i : Br) (y y' : Fin 3 × Fin 3 → Bool)
    (h : (fun e : brSupp i => y e.1) = fun e : brSupp i => y' e.1) :
    brFn φv av bv φu au bu i y = brFn φv av bv φu au bu i y' := by
  have key : ∀ e ∈ brSupp i, y e = y' e := fun e he => congrFun h ⟨e, he⟩
  have hg : ∀ j c, (∀ k, (c = none ∨ c = some k) → y (j, k) = y' (j, k)) →
      grpFn φu au bu j c y = grpFn φu au bu j c y' := by
    intro j c hc
    rcases c with _ | k
    · simp only [grpFn]; congr 1; funext k; exact hc k (Or.inl rfl)
    · simp only [grpFn]; rw [hc k (Or.inr rfl)]
  rcases i with c | ⟨j, c⟩
  · simp only [brFn]; congr 1; funext j
    exact hg j _ (fun k hk => key (j, k) (by simp only [brSupp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk))
  · simp only [brFn]
    rw [hg j c (fun k hk => key (j, k) (by simp only [brSupp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk))]

end Channel

/-! ## The peeling rule -/

/-- Freshness data for a two-layer step at `v`: parents `u j`, grandparents `g j k`. -/
structure Fresh2 {n G : ℕ} (C : BoolCircuit n 3 G) (σ : FrontierState n G) (v : Fin G)
    (u : Fin 3 → Fin G) (g : Fin 3 × Fin 3 → Fin G) : Prop where
  wire1 : ∀ j, pw C v j = gw (u j)
  wire2 : ∀ j k, pw C (u j) k = gw (g (j, k))
  injU : Function.Injective u
  injG : Function.Injective g
  hU : ∀ j, gateHeight C (u j) + 1 = gateHeight C v
  hG : ∀ e, gateHeight C (g e) + 2 = gateHeight C v
  uNe : ∀ j, ∀ w ∈ σ.A.erase v ∪ σ.B, w ≠ u j
  uDesc : ∀ j, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C (u j) w
  gNe : ∀ e, g e ∉ σ.B
  gDesc : ∀ e, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C (g e) w

/-- The successor state on a branch. -/
def st2 {n G : ℕ} (σ : FrontierState n G) (v : Fin G) (g : Fin 3 × Fin 3 → Fin G)
    (T : Finset (Fin 3 × Fin 3)) : FrontierState n G :=
  ⟨σ.A.erase v ∪ T.image g, σ.B, σ.I⟩

/-- **Two-layer majority peeling** with input noise only (`d₁ = 0`). The weights `lam i ≥ 1` allocate
the mixture; branch `i` is taken with weight `p_i / lam_i`. -/
theorem tM_two_layer {n G : ℕ} (s : NoiseSplit) (hd₁ : s.d₁ = 0) (C : BoolCircuit n 3 G)
    (x : Fin n → Bool) {σ : FrontierState n G} {v : Fin G} (hv : v ∈ σ.A) (hvB : v ∉ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) {u : Fin 3 → Fin G} {g : Fin 3 × Fin 3 → Fin G}
    (hF : Fresh2 C σ v u g) (hMv : IsMaj (C.gateFn v)) (hMu : ∀ j, IsMaj (C.gateFn (u j)))
    (lam : Br → ℝ) (hlam : ∀ i, 1 ≤ lam i)
    (hsum : ∑ i, lam i * brAmp (1 - 2 * s.d₂) i = 1) (hamp : ∀ i, 0 ≤ brAmp (1 - 2 * s.d₂) i) :
    tM s C x σ ≤ (1 - ∑ i, brAmp (1 - 2 * s.d₂) i ^ 2 / (lam i * brAmp (1 - 2 * s.d₂) i)) *
        tM s C x (dropSt σ v) +
      ∑ i, brAmp (1 - 2 * s.d₂) i ^ 2 / (lam i * brAmp (1 - 2 * s.d₂) i) *
        tM s C x (st2 σ v g (brSupp i)) := by
  obtain ⟨av, bv, hMv⟩ := hMv
  choose au bu hMu using hMu
  set ρ := 1 - 2 * s.d₂ with hρ
  set Nj : Fin 3 → Set (NC G) := fun j => {k | k = .n1 (u j) ∨ k = .n2 (u j) ∨ ∃ l, k = .n2 (g (j, l))} with hNj
  set N : Set (NC G) := {k | k = .n1 v ∨ ∃ j, k ∈ Nj j} with hN
  have huv : ∀ j, u j ≠ v := fun j h => by have := hF.hU j; rw [h] at this; omega
  have hgu : ∀ e j, g e ≠ u j := fun e j h => by have := hF.hU j; have := hF.hG e; rw [h] at this; omega
  have hgv : ∀ e, g e ≠ v := fun e h => by have := hF.hG e; rw [h] at this; omega
  have hsel : (.sel : NC G) ∉ N := by simp [hN, hNj]
  have hn1 : ∀ w, (.n1 w : NC G) ∉ N ↔ w ≠ v ∧ ∀ j, w ≠ u j := by intro w; simp [hN, hNj]
  have hn2 : ∀ w, (.n2 w : NC G) ∉ N ↔ (∀ j, w ≠ u j) ∧ ∀ e, w ≠ g e := by
    intro w; simp only [hN, hNj, Set.mem_setOf_eq]; simp [forall_and]
  -- the local output function
  let out : (Fin 3 × Fin 3 → Bool) → (NC G → Bool) → Bool := fun y ω =>
    xor (C.gateFn v (fun j => noisyOut (C.gateFn (u j)) (fun k => (.n2 (g (j, k)) : NC G)) (.n1 (u j))
      (.n2 (u j)) (fun k => y (j, k)) ω)) (ω (.n1 v))
  have hdep : ∀ (j : Fin 3) (y : Fin 3 × Fin 3 → Bool), DependsOnlyOn (Nj j) (fun ω => noisyOut (C.gateFn (u j))
      (fun k => (.n2 (g (j, k)) : NC G)) (.n1 (u j)) (.n2 (u j)) (fun k => y (j, k)) ω) := by
    intro j y ω ω' h
    exact noisyOut_congr _ _ _ _ _ ω ω' (h (.n1 (u j)) (Or.inl rfl)) (h (.n2 (u j)) (Or.inr (Or.inl rfl)))
      (fun k => h (.n2 (g (j, k))) (Or.inr (Or.inr ⟨k, rfl⟩)))
  have hsdpi : FamilySdpi (fun y => (circP s).map (out y))
      (fun i => brAmp ρ i ^ 2 / (lam i * brAmp ρ i)) (fun i y => fun e : brSupp i => y e.1) := by
    refine familySdpi_of_mixture (𝒲 := fun i => (brSupp i) → Bool) _ (brAmp ρ) (fun i => lam i * brAmp ρ i)
      (brFn (C.gateFn v) av bv (fun j => C.gateFn (u j)) au bu) _ (fun i y y' h => brFn_congr i y y' h)
      hamp (fun i => by have := mul_le_mul_of_nonneg_right (hlam i) (hamp i); linarith) hsum (fun y => ?_)
    rw [two_layer_identity hMv ρ y]
    unfold bias
    rw [bias_map]
    -- expected spins of the three parents
    set R : Fin 3 → (NC G → Bool) → ℝ := fun j ω => sp (noisyOut (C.gateFn (u j))
      (fun k => (.n2 (g (j, k)) : NC G)) (.n1 (u j)) (.n2 (u j)) (fun k => y (j, k)) ω) with hR
    have hRdep : ∀ j, DependsOnlyOn (Nj j) (R j) := fun j ω ω' h => by
      simp only [hR]; exact congrArg sp (hdep j y ω ω' h)
    have hmean : ∀ j, ∑ ω, (circP s).pmf ω * R j ω =
        ∑ c, grpAmp ρ c * sp (grpFn (fun j => C.gateFn (u j)) au bu j c y) := by
      intro j
      rw [sp_grpSum hMu ρ j y]
      have h := ex_noisyOut (ncθ s) (ncθ_nonneg s) (ncθ_le_one s) (hMu j)
        (fun k => (.n2 (g (j, k)) : NC G)) (.n1 (u j)) (.n2 (u j))
        (fun k k' h => by simp only [NC.n2.injEq] at h; exact (Prod.ext_iff.mp (hF.injG h)).2)
        (by simp) (by simp) (fun k => by simp only [ne_eq, NC.n2.injEq]; exact hgu _ _)
        (r := ρ) (r₁ := 1) (r₂ := ρ) (fun k => by simp [ncθ, hρ]) (by simp [ncθ, hd₁])
        (by simp [ncθ, hρ]) (fun k => y (j, k))
      refine Eq.trans h ?_
      ring
    have hd01 : Disjoint (Nj 0) (Nj 1) := by
      rw [Set.disjoint_left]; rintro k (rfl | rfl | ⟨l, rfl⟩) h <;>
        simp only [hNj, Set.mem_setOf_eq, NC.n1.injEq, NC.n2.injEq, reduceCtorEq, false_or, or_false,
          exists_false] at h
      · exact absurd (hF.injU h) (by decide)
      · rcases h with h | ⟨l, h⟩
        · exact absurd (hF.injU h) (by decide)
        · exact hgu _ _ h.symm
      · rcases h with h | ⟨l', h⟩
        · exact hgu _ _ h
        · exact absurd (Prod.ext_iff.mp (hF.injG h)).1 (by simp)
    have hd2 : Disjoint (Nj 0 ∪ Nj 1) (Nj 2) := by
      rw [Set.disjoint_left]
      rintro k ((rfl | rfl | ⟨l, rfl⟩) | (rfl | rfl | ⟨l, rfl⟩)) h <;>
        simp only [hNj, Set.mem_setOf_eq, NC.n1.injEq, NC.n2.injEq, reduceCtorEq, false_or, or_false,
          exists_false] at h
      · exact absurd (hF.injU h) (by decide)
      · rcases h with h | ⟨l, h⟩
        · exact absurd (hF.injU h) (by decide)
        · exact hgu _ _ h.symm
      · rcases h with h | ⟨l', h⟩
        · exact hgu _ _ h
        · exact absurd (Prod.ext_iff.mp (hF.injG h)).1 (by simp)
      · exact absurd (hF.injU h) (by decide)
      · rcases h with h | ⟨l, h⟩
        · exact absurd (hF.injU h) (by decide)
        · exact hgu _ _ h.symm
      · rcases h with h | ⟨l', h⟩
        · exact hgu _ _ h
        · exact absurd (Prod.ext_iff.mp (hF.injG h)).1 (by simp)
    have hdv : ∀ S : Set (NC G), S ⊆ {k | ∃ j, k ∈ Nj j} → Disjoint {(.n1 v : NC G)} S := by
      intro S hS
      rw [Set.disjoint_left]; rintro k rfl h
      obtain ⟨j, hj⟩ := hS h
      simp only [hNj, Set.mem_setOf_eq, NC.n1.injEq, reduceCtorEq, false_or, exists_false, or_false] at hj
      exact huv j hj.symm
    have hnuv : ∑ ω, (circP s).pmf ω * nu (.n1 v) ω = 1 := by
      have := ex_prod_nu (ncθ s) (ncθ_nonneg s) (ncθ_le_one s) {(.n1 v : NC G)}
      simp only [Finset.prod_singleton] at this
      refine Eq.trans this ?_
      simp [ncθ, hd₁]
    have hnudep : DependsOnlyOn {(.n1 v : NC G)} (nu (.n1 v)) := fun ω ω' h => by
      unfold nu; rw [h _ rfl]
    have hsing : ∀ j, ∑ ω, (circP s).pmf ω * (nu (.n1 v) ω * R j ω) = ∑ ω, (circP s).pmf ω * R j ω := by
      intro j
      refine (ex_mul (ncθ s) (ncθ_nonneg s) (ncθ_le_one s) _ _ (hdv (Nj j) (fun k hk => ⟨j, hk⟩)) _ _
        hnudep (hRdep j)).trans ?_
      change (∑ ω, (circP s).pmf ω * nu (.n1 v) ω) * _ = _
      rw [hnuv, one_mul]; rfl
    have hprod : ∑ ω, (circP s).pmf ω * (nu (.n1 v) ω * (R 0 ω * R 1 ω * R 2 ω)) =
        (∑ ω, (circP s).pmf ω * R 0 ω) * (∑ ω, (circP s).pmf ω * R 1 ω) *
          ∑ ω, (circP s).pmf ω * R 2 ω := by
      have d01 : DependsOnlyOn (Nj 0 ∪ Nj 1) (fun ω => R 0 ω * R 1 ω) := fun ω ω' h => by
        dsimp only
        rw [hRdep 0 ω ω' (fun k hk => h k (Or.inl hk)), hRdep 1 ω ω' (fun k hk => h k (Or.inr hk))]
      have d012 : DependsOnlyOn ((Nj 0 ∪ Nj 1) ∪ Nj 2) (fun ω => R 0 ω * R 1 ω * R 2 ω) := fun ω ω' h => by
        have a := d01 ω ω' (fun k hk => h k (Or.inl hk))
        dsimp only at a ⊢
        rw [a, hRdep 2 ω ω' (fun k hk => h k (Or.inr hk))]
      have s1 := ex_mul (ncθ s) (ncθ_nonneg s) (ncθ_le_one s) _ _ (hdv ((Nj 0 ∪ Nj 1) ∪ Nj 2) (by
        rintro k ((h | h) | h)
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩])) _ _ hnudep d012
      have s2 := ex_mul (ncθ s) (ncθ_nonneg s) (ncθ_le_one s) _ _ hd2 _ _ d01 (hRdep 2)
      have s3 := ex_mul (ncθ s) (ncθ_nonneg s) (ncθ_le_one s) _ _ hd01 _ _ (hRdep 0) (hRdep 1)
      refine s1.trans ?_
      change (∑ ω, (circP s).pmf ω * nu (.n1 v) ω) * _ = _
      rw [hnuv, one_mul]
      refine s2.trans ?_
      rw [s3]; rfl
    rw [← hmean 0, ← hmean 1, ← hmean 2]
    have hterm : ∀ ω, (circP s).pmf ω * sp (out y ω) =
        (-sp bv * (-sp (av 0)) / 2) * ((circP s).pmf ω * (nu (.n1 v) ω * R 0 ω)) +
        (-sp bv * (-sp (av 1)) / 2) * ((circP s).pmf ω * (nu (.n1 v) ω * R 1 ω)) +
        (-sp bv * (-sp (av 2)) / 2) * ((circP s).pmf ω * (nu (.n1 v) ω * R 2 ω)) -
        (-sp bv * ((-sp (av 0)) * (-sp (av 1)) * (-sp (av 2))) / 2) *
          ((circP s).pmf ω * (nu (.n1 v) ω * (R 0 ω * R 1 ω * R 2 ω))) := by
      intro ω
      simp only [out]
      rw [sp_xor_nu, sp_isMaj hMv]
      simp only [sp_xor _ (av _), hR]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsing, hsing, hsing, hprod]
    ring
  refine tM_peel s C x (𝒴 := Fin 3 × Fin 3 → Bool) (𝒱 := Bool) (ι := Br)
    (𝒲 := fun i => (brSupp i) → Bool) σ (dropSt σ v) (fun i => st2 σ v g (brSupp i)) N hsel
    (fun i ω e => halfV C x i ω (g e)) (fun i ω => halfV C x i ω v) (fun _ _ y ω => out y ω)
    ?_ ?_ ?_ ?_ _ (fun i => div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [hlam i]) (hamp i)))
    (fun i y => fun e : brSupp i => y e.1) (fun _ _ => hsdpi) ?_ ?_
  · intro i
    refine obs_indep C x i _ N hsel (fun a ha => ⟨(hn1 a).mpr ⟨(Finset.mem_erase.mp ha).1,
      fun j => hF.uNe j a (Finset.mem_union_left _ ha)⟩, fun w hw => ⟨(hn1 w).mpr ⟨?_, fun j => ?_⟩,
      (hn2 w).mpr ⟨fun j => ?_, fun e => ?_⟩⟩⟩) (fun b hb w hw => ⟨(hn1 w).mpr ⟨?_, fun j => ?_⟩,
      (hn2 w).mpr ⟨fun j => ?_, fun e => ?_⟩⟩)
    · rintro rfl; exact hmax a (Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)) hw
    · rintro rfl; exact hF.uDesc j a (Finset.mem_union_left _ ha) hw
    · rintro rfl; exact hF.uDesc j a (Finset.mem_union_left _ ha) hw
    · rintro rfl; exact hF.gDesc e a (Finset.mem_union_left _ ha) hw
    · rintro rfl
      rcases ancW_gate.mp hw with h | h
      · exact hvB (h ▸ hb)
      · exact hmax b (Finset.mem_union_right _ hb) h
    · rintro rfl
      rcases ancW_gate.mp hw with h | h
      · exact hF.uNe j b (Finset.mem_union_right _ hb) h.symm
      · exact hF.uDesc j b (Finset.mem_union_right _ hb) h
    · rintro rfl
      rcases ancW_gate.mp hw with h | h
      · exact hF.uNe j b (Finset.mem_union_right _ hb) h.symm
      · exact hF.uDesc j b (Finset.mem_union_right _ hb) h
    · rintro rfl
      rcases ancW_gate.mp hw with h | h
      · exact hF.gNe e (h ▸ hb)
      · exact hF.gDesc e b (Finset.mem_union_right _ hb) h
  · intro i ω ω' hω
    funext e
    refine halfV_indep C x i N hsel (g e) ((hn1 _).mpr ⟨hgv e, fun j => hgu e j⟩)
      (fun w hw => ⟨(hn1 w).mpr ⟨?_, fun j => ?_⟩, (hn2 w).mpr ⟨fun j => ?_, fun e' => ?_⟩⟩) ω ω' hω <;>
    · rintro rfl
      have h1 := gateHeight_lt_of_properAnc C hw
      have h2 := hF.hG e
      first
        | omega
        | (have h3 := hF.hU j; omega)
        | (have h3 := hF.hG e'; omega)
  · intro i z y ω ω' hω
    exact xor_gate_congr (fun j => hdep j y ω ω' (fun k hk => hω k (Or.inr ⟨j, hk⟩)))
      (hω (.n1 v) (Or.inl rfl))
  · intro i ω
    refine xor_gate_congr (fun j => ?_) rfl
    rw [hF.wire1 j, wireV_gate]
    refine congrArg (fun b => xor b (ω (.n2 (u j)))) ?_
    refine xor_gate_congr (fun k => ?_) rfl
    rw [hF.wire2 j k, wireV_gate]
  · intro i ω ω' h1 h2
    rw [obs_eq_iff] at h1 ⊢
    refine ⟨fun a ha => ?_, h1.2.1, h1.2.2⟩
    by_cases hav : a = v
    · rw [hav]; exact h2
    · exact h1.1 a (Finset.mem_erase.mpr ⟨hav, ha⟩)
  · intro k i ω ω' h
    rw [obs_eq_iff] at h ⊢
    refine ⟨⟨fun a ha => h.1 a (Finset.mem_union_left _ ha), h.2.1, h.2.2⟩, ?_⟩
    funext e
    exact h.1 (g e.1) (Finset.mem_union_right _ (Finset.mem_image_of_mem g e.2))

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
