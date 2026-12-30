import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Sdpi

/-!
# Peeling Inequalities for Mutual Information on Finite Probability Spaces

Generic finite-alphabet layer used by the circuit converses. For random variables on a finite
probability space, `miRV P U Z` is `I(U; Z)` in nats. The main results are data processing
(`miRV_mono`), invariance of a product Bernoulli space under resampling (`prodBern_indep`), and
the master peeling inequality `miRV_peel`: if a bit `V` is produced from `(Z, Y)` by a channel
whose noise is independent of `(U, Z, Y)`, and that channel obeys a subset mutual-information
inequality for every conditioning value of `Z`, then
`I(U; Z, V) ≤ (1 - ∑ α_k) I(U; Z) + ∑ α_k I(U; Z, f_k(Y))`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## The homogeneous mutual-information functional -/

/-- Mutual-information functional of a nonnegative (not necessarily normalized) matrix. -/
noncomputable def lmi {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℝ) : ℝ :=
  (∑ a, ∑ b, m a b * Real.log (m a b)) - (∑ a, (∑ b, m a b) * Real.log (∑ b, m a b)) -
    (∑ b, (∑ a, m a b) * Real.log (∑ a, m a b)) +
    (∑ a, ∑ b, m a b) * Real.log (∑ a, ∑ b, m a b)

lemma log2_mul_shannonEntropy {α : Type*} [Fintype α] (P : ProbDist α) :
    Real.log 2 * shannonEntropy P = -∑ a, P.pmf a * Real.log (P.pmf a) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold shannonEntropy negPLogP log2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro a _
  split_ifs with h
  · have : P.pmf a = 0 := le_antisymm h (P.nonneg a)
    simp [this]
  · field_simp

lemma miNats_eq_lmi {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    miNats P = lmi (fun a b => P.pmf (a, b)) := by
  have hone : ∑ a, ∑ b, P.pmf (a, b) = 1 := by
    rw [← Fintype.sum_prod_type']; exact P.sum_one
  unfold miNats mutualInfo lmi
  rw [mul_sub, mul_add, log2_mul_shannonEntropy, log2_mul_shannonEntropy,
    log2_mul_shannonEntropy, hone, Real.log_one, Fintype.sum_prod_type]
  simp only [ProbDist.fst, ProbDist.snd]
  ring

lemma lmi_smul {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℝ) {c : ℝ} (hc : 0 < c) :
    lmi (fun a b => c * m a b) = c * lmi m := by
  have key : ∀ x : ℝ, c * x * Real.log (c * x) = c * (x * Real.log x) + c * Real.log c * x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_mul hc.ne' hx]; ring
  unfold lmi
  simp_rw [← Finset.mul_sum, key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b a => m a b)]
  ring

/-- Every nonnegative matrix is zero or a positive multiple of a probability matrix. -/
lemma exists_probDist_of_nonneg {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℝ)
    (hm : ∀ a b, 0 ≤ m a b) :
    (∀ a b, m a b = 0) ∨
      ∃ (c : ℝ) (P : ProbDist (α × β)), 0 < c ∧ ∀ a b, m a b = c * P.pmf (a, b) := by
  by_cases h0 : ∑ a, ∑ b, m a b = 0
  · left
    intro a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg (fun b _ => hm a b))).mp h0 a (Finset.mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hm a b)).mp h1 b (Finset.mem_univ b)
  · right
    have hnn : 0 ≤ ∑ a, ∑ b, m a b :=
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hm a b))
    have hpos : 0 < ∑ a, ∑ b, m a b := lt_of_le_of_ne hnn (Ne.symm h0)
    refine ⟨∑ a, ∑ b, m a b, ⟨fun ab => m ab.1 ab.2 / ∑ a, ∑ b, m a b,
      fun ab => div_nonneg (hm _ _) hnn, ?_⟩, hpos, fun a b => ?_⟩
    · rw [← Finset.sum_div, Fintype.sum_prod_type]
      exact div_self h0
    · field_simp

lemma lmi_zero {α β : Type*} [Fintype α] [Fintype β] : lmi (fun (_ : α) (_ : β) => (0 : ℝ)) = 0 := by
  simp [lmi]

lemma lmi_nonneg {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℝ)
    (hm : ∀ a b, 0 ≤ m a b) : 0 ≤ lmi m := by
  rcases exists_probDist_of_nonneg m hm with h | ⟨c, P, hc, h⟩
  · have : m = fun _ _ => 0 := by funext a b; exact h a b
    rw [this, lmi_zero]
  · have : m = fun a b => c * P.pmf (a, b) := by funext a b; exact h a b
    rw [this, lmi_smul _ hc, ← miNats_eq_lmi]
    exact mul_nonneg hc.le (mul_nonneg (Real.log_nonneg (by norm_num)) (Bridge.mutualInfo_nonneg P))

/-- Chain rule `I(A; B, C) = I(A; B) + ∑_b I(A; C | B = b)` for the homogeneous functional. -/
lemma lmi_chain {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (m : α → β → γ → ℝ) :
    lmi (fun a (bc : β × γ) => m a bc.1 bc.2) =
      lmi (fun a b => ∑ c, m a b c) + ∑ b, lmi (fun a c => m a b c) := by
  unfold lmi
  simp_rw [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun b a => ∑ c, m a b c * Real.log (m a b c)),
    Finset.sum_comm (f := fun b a => (∑ c, m a b c) * Real.log (∑ c, m a b c))]
  have h1 : ∀ b, ∑ a, ∑ c, m a b c = ∑ c, ∑ a, m a b c := fun b => Finset.sum_comm
  simp_rw [h1]
  ring

/-! ## Random variables on a finite probability space -/

lemma map_pmf {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (P : ProbDist α) (f : α → β)
    (b : β) : (P.map f).pmf b = ∑ a, if f a = b then P.pmf a else 0 := by
  simp only [ProbDist.map]
  congr!

lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) :
    P = Q := by
  cases P; cases Q; congr; funext a; exact h a

lemma map_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (P : ProbDist α)
    (f : α → β) (g : β → γ) : (P.map f).map g = P.map (fun a => g (f a)) := by
  classical
  apply probDist_ext; intro c
  simp_rw [map_pmf, ← Finset.sum_filter]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  have : ∀ b, (if g b = c then ∑ a, (if f a = b then P.pmf a else 0) else 0) =
      ∑ a, if f a = b then (if g (f a) = c then P.pmf a else 0) else 0 := by
    intro b
    by_cases hb : g b = c
    · simp only [hb, ↓reduceIte]
      apply Finset.sum_congr rfl; intro a _
      by_cases hab : f a = b
      · simp [hab, hb]
      · simp [hab]
    · simp only [hb, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro a _
      by_cases hab : f a = b
      · simp [hab, hb]
      · simp [hab]
  simp_rw [this]
  rw [Finset.sum_comm]
  simp

/-- Expectation of a function of a random variable. -/
lemma sum_map_mul {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (f : α → β) (g : β → ℝ) :
    ∑ b, (P.map f).pmf b * g b = ∑ a, P.pmf a * g (f a) := by
  classical
  simp_rw [map_pmf, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  simp [ite_mul]

/-- Mutual information `I(U; Z)` in nats of two random variables on `(Ω, P)`. -/
noncomputable def miRV {Ω 𝒰 𝒵 : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype 𝒵] (P : ProbDist Ω)
    (U : Ω → 𝒰) (Z : Ω → 𝒵) : ℝ :=
  miNats (P.map (fun ω => (U ω, Z ω)))

lemma miRV_nonneg {Ω 𝒰 𝒵 : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype 𝒵] (P : ProbDist Ω)
    (U : Ω → 𝒰) (Z : Ω → 𝒵) : 0 ≤ miRV P U Z :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Bridge.mutualInfo_nonneg _)

/-- Data processing: if `Z` is a function of `Z'`, then `I(U; Z) ≤ I(U; Z')`. -/
lemma miRV_mono {Ω 𝒰 𝒵 𝒵' : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype 𝒵] [Fintype 𝒵']
    (P : ProbDist Ω) (U : Ω → 𝒰) {Z : Ω → 𝒵} {Z' : Ω → 𝒵'}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') : miRV P U Z ≤ miRV P U Z' := by
  have hne : Nonempty Ω := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have := P.sum_one
    simp at this
  obtain ⟨ω₀⟩ := hne
  have hfac : Function.FactorsThrough Z Z' := fun ω ω' hω => h ω ω' hω
  let g : 𝒵' → 𝒵 := Function.extend Z' Z (fun _ => Z ω₀)
  have hg : ∀ ω, g (Z' ω) = Z ω := fun ω => hfac.extend_apply _ ω
  have hmap : P.map (fun ω => (U ω, Z ω)) =
      (P.map (fun ω => (U ω, Z' ω))).map (Prod.map id g) := by
    rw [map_map]
    congr 1; funext ω
    simp [hg]
  unfold miRV miNats
  rw [hmap]
  exact mul_le_mul_of_nonneg_left (Bridge.mutualInfo_map_right_le _ g)
    (Real.log_nonneg (by norm_num))

lemma miRV_congr {Ω 𝒰 𝒵 𝒵' : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype 𝒵] [Fintype 𝒵']
    (P : ProbDist Ω) (U : Ω → 𝒰) {Z : Ω → 𝒵} {Z' : Ω → 𝒵'}
    (h : ∀ ω ω', Z' ω = Z' ω' ↔ Z ω = Z ω') : miRV P U Z = miRV P U Z' :=
  le_antisymm (miRV_mono P U (fun ω ω' => (h ω ω').mp)) (miRV_mono P U (fun ω ω' => (h ω ω').mpr))

/-- Chain rule `I(U; Z, V) = I(U; Z) + ∑_z P(z) I(U; V | Z = z)`. -/
lemma miRV_chain {Ω 𝒰 𝒵 𝒱 : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype 𝒵] [Fintype 𝒱]
    (P : ProbDist Ω) (U : Ω → 𝒰) (Z : Ω → 𝒵) (V : Ω → 𝒱) :
    miRV P U (fun ω => (Z ω, V ω)) = miRV P U Z +
      ∑ z, lmi (fun u v => (P.map (fun ω => (U ω, Z ω, V ω))).pmf (u, z, v)) := by
  classical
  unfold miRV
  rw [miNats_eq_lmi, miNats_eq_lmi]
  rw [lmi_chain (fun u z v => (P.map (fun ω => (U ω, Z ω, V ω))).pmf (u, z, v))]
  congr 2
  funext u z
  simp_rw [map_pmf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : U ω = u ∧ Z ω = z
  · simp [h.1, h.2]
  · rw [if_neg (by simpa using h)]
    apply Finset.sum_eq_zero; intro v _
    rw [if_neg]
    intro h'
    simp only [Prod.mk.injEq] at h'
    exact h ⟨h'.1, h'.2.1⟩

/-- A family of channel inequalities `I(X; T(Y)) ≤ ∑_k α_k I(X; f_k(Y))` (for every joint law). -/
def FamilySdpi {𝒴 𝒱 ι : Type*} [Fintype 𝒴] [Fintype 𝒱] [Fintype ι] {𝒲 : ι → Type*}
    [∀ k, Fintype (𝒲 k)] (T : Channel 𝒴 𝒱) (α : ι → ℝ) (f : (k : ι) → 𝒴 → 𝒲 k) : Prop :=
  ∀ (X : Type) [Fintype X] (Q : ProbDist (X × 𝒴)),
    miNats (jointWithChannel Q T) ≤ ∑ k, α k * miNats (Q.map (fun xy => (xy.1, f k xy.2)))

lemma FamilySdpi.lmi_le {𝒴 𝒱 ι : Type*} [Fintype 𝒴] [Fintype 𝒱] [Fintype ι] {𝒲 : ι → Type*}
    [∀ k, Fintype (𝒲 k)] [∀ k, DecidableEq (𝒲 k)] {T : Channel 𝒴 𝒱} {α : ι → ℝ}
    {f : (k : ι) → 𝒴 → 𝒲 k} (h : FamilySdpi T α f) {X : Type} [Fintype X] (m : X → 𝒴 → ℝ)
    (hm : ∀ x y, 0 ≤ m x y) :
    lmi (fun x v => ∑ y, m x y * (T y).pmf v) ≤
      ∑ k, α k * lmi (fun x w => ∑ y, if f k y = w then m x y else 0) := by
  classical
  rcases exists_probDist_of_nonneg m hm with h0 | ⟨c, Q, hc, hQ⟩
  · simp [h0, lmi_zero]
  · have h1 := h X Q
    rw [miNats_eq_lmi] at h1
    simp_rw [miNats_eq_lmi] at h1
    have hL : (fun x v => ∑ y, m x y * (T y).pmf v) =
        fun x v => c * (jointWithChannel Q T).pmf (x, v) := by
      funext x v
      simp only [jointWithChannel, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _; rw [hQ]; ring
    have hR : ∀ k, (fun x w => ∑ y, if f k y = w then m x y else 0) =
        fun x w => c * (Q.map (fun xy => (xy.1, f k xy.2))).pmf (x, w) := by
      intro k; funext x w
      rw [map_pmf, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        by_cases hy : f k y = w <;> simp [hy, hQ]
      · intro x' _ hne
        apply Finset.sum_eq_zero; intro y _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, lmi_smul _ hc]
    simp_rw [hR, lmi_smul _ hc]
    calc _ ≤ c * _ := mul_le_mul_of_nonneg_left h1 hc.le
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring

/-- Peeling inequality from a conditional product form of the joint law. -/
theorem miRV_peel_of_condIndep {Ω 𝒰 𝒵 𝒴 𝒱 ι : Type} [Fintype Ω] [Fintype 𝒰] [Fintype 𝒵]
    [Fintype 𝒴] [Fintype 𝒱] [Fintype ι] {𝒲 : ι → Type*} [∀ k, Fintype (𝒲 k)]
    (P : ProbDist Ω) (U : Ω → 𝒰) (Z : Ω → 𝒵) (Y : Ω → 𝒴) (V : Ω → 𝒱) (T : 𝒵 → Channel 𝒴 𝒱)
    (α : ι → ℝ) (f : (k : ι) → 𝒴 → 𝒲 k)
    (hT : ∀ u z y v, (P.map (fun ω => (U ω, Z ω, Y ω, V ω))).pmf (u, z, y, v) =
      (P.map (fun ω => (U ω, Z ω, Y ω))).pmf (u, z, y) * (T z y).pmf v)
    (hS : ∀ z, FamilySdpi (T z) α f) :
    miRV P U (fun ω => (Z ω, V ω)) ≤
      (1 - ∑ k, α k) * miRV P U Z + ∑ k, α k * miRV P U (fun ω => (Z ω, f k (Y ω))) := by
  classical
  simp_rw [miRV_chain]
  have hstep : ∀ z, lmi (fun u v => (P.map (fun ω => (U ω, Z ω, V ω))).pmf (u, z, v)) ≤
      ∑ k, α k * lmi (fun u w => (P.map (fun ω => (U ω, Z ω, f k (Y ω)))).pmf (u, z, w)) := by
    intro z
    have h := (hS z).lmi_le (fun u y => (P.map (fun ω => (U ω, Z ω, Y ω))).pmf (u, z, y))
      (fun u y => (P.map _).nonneg _)
    have hL : (fun u v => (P.map (fun ω => (U ω, Z ω, V ω))).pmf (u, z, v)) =
        fun u v => ∑ y, (P.map (fun ω => (U ω, Z ω, Y ω))).pmf (u, z, y) * ((T z) y).pmf v := by
      funext u v
      simp_rw [← hT, map_pmf]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω _
      rw [Finset.sum_eq_single (Y ω)]
      · simp
      · intro y _ hne; rw [if_neg]; intro h'; simp only [Prod.mk.injEq] at h'
        exact hne h'.2.2.1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∀ k, (fun u w => (P.map (fun ω => (U ω, Z ω, f k (Y ω)))).pmf (u, z, w)) =
        fun u w => ∑ y, if f k y = w then (P.map (fun ω => (U ω, Z ω, Y ω))).pmf (u, z, y) else 0 := by
      intro k; funext u w
      simp_rw [map_pmf]
      have : ∀ y, (if f k y = w then ∑ ω, (if (U ω, Z ω, Y ω) = (u, z, y) then P.pmf ω else 0) else 0) =
          ∑ ω, if Y ω = y then (if (U ω, Z ω, f k (Y ω)) = (u, z, w) then P.pmf ω else 0) else 0 := by
        intro y
        by_cases hy : f k y = w
        · rw [if_pos hy]; apply Finset.sum_congr rfl; intro ω _
          by_cases hY : Y ω = y
          · simp [hY, hy]
          · simp [hY]
        · rw [if_neg hy]; symm; apply Finset.sum_eq_zero; intro ω _
          by_cases hY : Y ω = y
          · simp [hY, hy]
          · simp [hY]
      simp_rw [this]
      rw [Finset.sum_comm]
      simp
    rw [hL]; simp_rw [hR]; exact h
  have hsum : ∑ z, lmi (fun u v => (P.map (fun ω => (U ω, Z ω, V ω))).pmf (u, z, v)) ≤
      ∑ k, α k * ∑ z, lmi (fun u w => (P.map (fun ω => (U ω, Z ω, f k (Y ω)))).pmf (u, z, w)) := by
    calc _ ≤ ∑ z, ∑ k, α k * lmi (fun u w => (P.map (fun ω => (U ω, Z ω, f k (Y ω)))).pmf (u, z, w)) :=
          Finset.sum_le_sum (fun z _ => hstep z)
      _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith

/-! ## Product Bernoulli spaces -/

/-- Product Bernoulli law on `κ → Bool` with success probabilities `θ k`. -/
def prodBern {κ : Type*} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k)
    (h1 : ∀ k, θ k ≤ 1) : ProbDist (κ → Bool) where
  pmf ω := ∏ k, if ω k then θ k else 1 - θ k
  nonneg ω := Finset.prod_nonneg (fun k _ => by split_ifs; exact h0 k; linarith [h1 k])
  sum_one := by
    rw [← Fintype.prod_sum (fun (k : κ) (b : Bool) => if b then θ k else 1 - θ k)]
    simp

/-- `F` does not depend on the coordinates in `N`. -/
def IndepOf {κ γ : Type*} (N : Set κ) (F : (κ → Bool) → γ) : Prop :=
  ∀ ω ω' : κ → Bool, (∀ k, k ∉ N → ω k = ω' k) → F ω = F ω'

/-- `F` depends only on the coordinates in `N`. -/
def DependsOnlyOn {κ γ : Type*} (N : Set κ) (F : (κ → Bool) → γ) : Prop :=
  ∀ ω ω' : κ → Bool, (∀ k, k ∈ N → ω k = ω' k) → F ω = F ω'

/-- Independence of disjoint coordinate blocks of a product Bernoulli space. -/
lemma prodBern_indep {κ : Type*} [Fintype κ] [DecidableEq κ] (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k)
    (h1 : ∀ k, θ k ≤ 1) (N : Set κ) (F G : (κ → Bool) → ℝ) (hF : IndepOf N F)
    (hG : DependsOnlyOn N G) :
    ∑ ω, (prodBern θ h0 h1).pmf ω * (F ω * G ω) =
      (∑ ω, (prodBern θ h0 h1).pmf ω * F ω) * ∑ ω, (prodBern θ h0 h1).pmf ω * G ω := by
  classical
  set W := (prodBern θ h0 h1).pmf with hW
  let sw : ((κ → Bool) × (κ → Bool)) ≃ ((κ → Bool) × (κ → Bool)) :=
    { toFun := fun p => (fun k => if k ∈ N then p.2 k else p.1 k, fun k => if k ∈ N then p.1 k else p.2 k)
      invFun := fun p => (fun k => if k ∈ N then p.2 k else p.1 k, fun k => if k ∈ N then p.1 k else p.2 k)
      left_inv := fun p => by
        ext k <;> dsimp only <;> split_ifs <;> rfl
      right_inv := fun p => by
        ext k <;> dsimp only <;> split_ifs <;> rfl }
  have hWW : ∀ p, W (sw p).1 * W (sw p).2 = W p.1 * W p.2 := by
    intro p
    simp only [hW, prodBern, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro k _
    by_cases hk : k ∈ N
    · simp only [sw, Equiv.coe_fn_mk, hk, ↓reduceIte]; ring
    · simp only [sw, Equiv.coe_fn_mk, hk, ↓reduceIte]
  have hR : (∑ ω, W ω * F ω) * ∑ ω, W ω * G ω =
      ∑ p : (κ → Bool) × (κ → Bool), W p.1 * W p.2 * (F p.1 * G p.2) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; ring
  rw [hR, ← sw.sum_comp]
  have hFG : ∀ p, F (sw p).1 * G (sw p).2 = F p.1 * G p.1 := by
    intro p
    congr 1
    · apply hF; intro k hk; simp [sw, hk]
    · apply hG; intro k hk; simp [sw, hk]
  simp_rw [hWW, hFG]
  rw [Fintype.sum_prod_type]
  have h1' : ∑ ω, W ω = 1 := (prodBern θ h0 h1).sum_one
  apply Finset.sum_congr rfl; intro a _
  dsimp only
  have : ∀ b, W a * W b * (F a * G a) = W a * (F a * G a) * W b := fun b => by ring
  simp_rw [this, ← Finset.mul_sum, h1', mul_one]

/-- **Peeling inequality on a product Bernoulli space.** `U, Z, Y` do not depend on the noise
coordinates `N`, the peeled bit is `V = g(Z, Y, noise on N)`, and for every value `z` the channel
`y ↦ law of g(z, y, noise)` satisfies the subset inequality with common coefficients `α`. -/
theorem miRV_peel {κ 𝒰 𝒵 𝒴 𝒱 ι : Type} [Fintype κ] [DecidableEq κ] [Fintype 𝒰] [Fintype 𝒵]
    [Fintype 𝒴] [Fintype 𝒱] [Fintype ι] {𝒲 : ι → Type*} [∀ k, Fintype (𝒲 k)]
    (θ : κ → ℝ) (h0 : ∀ k, 0 ≤ θ k) (h1 : ∀ k, θ k ≤ 1) (N : Set κ)
    (U : (κ → Bool) → 𝒰) (Z : (κ → Bool) → 𝒵) (Y : (κ → Bool) → 𝒴) (V : (κ → Bool) → 𝒱)
    (g : 𝒵 → 𝒴 → (κ → Bool) → 𝒱) (hU : IndepOf N U) (hZ : IndepOf N Z) (hY : IndepOf N Y)
    (hg : ∀ z y, DependsOnlyOn N (g z y)) (hV : ∀ ω, V ω = g (Z ω) (Y ω) ω)
    (α : ι → ℝ) (f : (k : ι) → 𝒴 → 𝒲 k)
    (hS : ∀ z, FamilySdpi (fun y => (prodBern θ h0 h1).map (g z y)) α f) :
    miRV (prodBern θ h0 h1) U (fun ω => (Z ω, V ω)) ≤
      (1 - ∑ k, α k) * miRV (prodBern θ h0 h1) U Z +
        ∑ k, α k * miRV (prodBern θ h0 h1) U (fun ω => (Z ω, f k (Y ω))) := by
  classical
  apply miRV_peel_of_condIndep (prodBern θ h0 h1) U Z Y V
    (fun z y => (prodBern θ h0 h1).map (g z y)) α f _ hS
  intro u z y v
  have hind := prodBern_indep θ h0 h1 N (fun ω => if (U ω, Z ω, Y ω) = (u, z, y) then (1 : ℝ) else 0)
    (fun ω => if g z y ω = v then (1 : ℝ) else 0)
    (fun ω ω' h => by simp only [hU ω ω' h, hZ ω ω' h, hY ω ω' h])
    (fun ω ω' h => by simp only [hg z y ω ω' h])
  simp only [map_pmf]
  have e1 : ∀ (p : Prop) [Decidable p] (x : ℝ), (if p then x else 0) = x * (if p then 1 else 0) := by
    intro p _ x; split_ifs <;> simp
  simp_rw [e1 _ ((prodBern θ h0 h1).pmf _)]
  rw [← hind]
  apply Finset.sum_congr rfl; intro ω _
  congr 1
  by_cases h : (U ω, Z ω, Y ω) = (u, z, y)
  · simp only [Prod.mk.injEq] at h
    simp [h.1, h.2.1, h.2.2, hV ω]
  · rw [if_neg h, zero_mul, if_neg]
    intro h'; apply h; simp only [Prod.mk.injEq] at h' ⊢
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
