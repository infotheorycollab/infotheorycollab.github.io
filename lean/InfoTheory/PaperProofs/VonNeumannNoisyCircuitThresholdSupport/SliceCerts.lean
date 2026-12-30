import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.PairRules
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CertsK3

/-!
# Slice Inequalities for Three-Input Gates with One Observed Input

Fixing the value of one input slot leaves a two-input gate on the other two (fresh) slots. Every such
gate is constant, unary, a parity or of `AND` type. The coefficient vectors `(η - b₀, a₀, b₀)` and
`(a₀, η - b₀, b₀)` are valid on both slices unless the slices are unary in different slots, in which
case the gate is a selector.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Reduction to two-input channels -/

/-- The two-input gate obtained by fixing slot `j₀` to `c`. -/
def sliceFn (φ : (Fin 3 → Bool) → Bool) (j₀ i : Fin 3) (c : Bool) : (Fin 2 → Bool) → Bool :=
  fun w => φ (fun j => if j = j₀ then c else if j = i then w 0 else w 1)

/-- The two-input gate channel with both inputs fresh. -/
noncomputable def twoChan (s : NoiseSplit) (ψ : (Fin 2 → Bool) → Bool) : Channel (Fin 2 → Bool) Bool :=
  effectiveGateChannel ψ Finset.univ s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'

lemma slice_channel (s : NoiseSplit) (φ : (Fin 3 → Bool) → Bool) {j₀ i k : Fin 3} (h1 : i ≠ j₀)
    (h2 : k ≠ j₀) (h3 : i ≠ k) (c : Bool) (y : Fin 3 → Bool) :
    effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'
      (Function.update y j₀ c) = twoChan s (sliceFn φ j₀ i c) ![y i, y k] := by
  have hcov : ∀ j : Fin 3, j ≠ j₀ → j ≠ i → j = k := by omega
  unfold twoChan
  rw [effectiveGateChannel_eq_map, effectiveGateChannel_eq_map]
  have hik : Function.Injective (![i, k] : Fin 2 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> first | exact h3 hab | exact h3 hab.symm
  refine prodBern_map_match (S := Option (Fin 2)) _ _ _ _ _ _ (Option.map ![i, k]) id
    (Option.map_injective hik) Function.injective_id ?_ _ _
    (fun e => xor (sliceFn φ j₀ i c (fun t => xor (![y i, y k] t) (e (some t)))) (e none)) ?_ ?_
  · rintro (_ | t)
    · rfl
    · fin_cases t <;> simp [gateθ, h1, h2]
  · intro ω hω
    have h0 : ω (some j₀) = false := prodBern_support hω (by simp [gateθ])
    simp only [Option.map_some, Option.map_none, sliceFn]
    congr 2
    funext j
    by_cases hj : j = j₀
    · subst hj; simp [h0]
    · by_cases hi : j = i
      · subst hi; simp [hj]
      · have := hcov j hj hi; subst this; simp [hj, hi]
  · intro ω _; rfl

/-- Two-input inequality `I(X; T(Y)) ≤ A₀ I(X; Y₀) + A₁ I(X; Y₁) + A₂ I(X; Y)`. -/
def Two (T : Channel (Fin 2 → Bool) Bool) (A₀ A₁ A₂ : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] (Q : ProbDist (X × (Fin 2 → Bool))),
    miNats (jointWithChannel Q T) ≤ A₀ * miRV Q (fun p => p.1) (fun p => p.2 0) +
      A₁ * miRV Q (fun p => p.1) (fun p => p.2 1) + A₂ * miRV Q (fun p => p.1) (fun p => p.2)

lemma Two.mono {T : Channel (Fin 2 → Bool) Bool} {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ} (h : Two T A₀ A₁ A₂)
    (h0 : A₀ ≤ B₀) (h1 : A₁ ≤ B₁) (h2 : A₂ ≤ B₂) : Two T B₀ B₁ B₂ := fun X _ Q =>
  (h X Q).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h0 (miRV_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right h1 (miRV_nonneg _ _ _))) (mul_le_mul_of_nonneg_right h2 (miRV_nonneg _ _ _)))

lemma miRV_of_map {Ω Ω' 𝒰 𝒵 : Type*} [Fintype Ω] [Fintype Ω'] [Fintype 𝒰] [Fintype 𝒵] (P : ProbDist Ω)
    (g : Ω → Ω') (U : Ω' → 𝒰) (Z : Ω' → 𝒵) :
    miRV (P.map g) U Z = miRV P (fun ω => U (g ω)) (fun ω => Z (g ω)) := by
  unfold miRV; rw [map_map]

/-- Two-input inequalities valid on both slices give a slice certificate. -/
lemma sliceCert_of_two {s : NoiseSplit} {φ : (Fin 3 → Bool) → Bool} {j₀ i k : Fin 3} (h1 : i ≠ j₀)
    (h2 : k ≠ j₀) (h3 : i ≠ k) {A₀ A₁ A₂ γ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hsum : A₀ + A₁ + A₂ ≤ 1) (hγ : A₀ + A₁ + 2 * A₂ ≤ γ)
    (h : ∀ c, Two (twoChan s (sliceFn φ j₀ i c)) A₀ A₁ A₂) : SliceCert s φ j₀ γ := by
  let A : Fin 3 → Finset (Fin 3) := ![{i}, {k}, {i, k}]
  let w : Fin 3 → ℝ := ![A₀, A₁, A₂]
  have hw : ∀ t, 0 ≤ w t := by intro t; fin_cases t; exacts [hA₀, hA₁, hA₂]
  have hA : ∀ t, j₀ ∉ A t := by
    intro t; fin_cases t <;> simp [A, h1.symm, h2.symm]
  refine ⟨fun S => ∑ t, if A t = S then w t else 0,
    fun S => Finset.sum_nonneg fun t _ => by split_ifs; exacts [hw t, le_rfl], ?_, ?_, ?_, fun c => ?_⟩
  · have := sum_collect w A (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, Fin.sum_univ_three]; exact hsum
  · intro S hS
    refine Finset.sum_eq_zero fun t _ => if_neg fun e => hA t (by rw [e]; exact hS)
  · rw [sum_collect w A (fun S => (S.card : ℝ)), Fin.sum_univ_three]
    have c2 : (({i, k} : Finset (Fin 3)).card : ℝ) = 2 := by rw [Finset.card_pair h3]; norm_num
    simp only [A, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Finset.card_singleton, Nat.cast_one, c2]
    linarith
  · refine FamilySdpi.collect A ?_
    intro X _ Q
    have e : (fun y => effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21'
        (Function.update y j₀ c)) = fun y => twoChan s (sliceFn φ j₀ i c) ((fun y => ![y i, y k]) y) :=
      funext fun y => slice_channel s φ h1 h2 h3 c y
    rw [e, jointWithChannel_comp Q (fun y => ![y i, y k]) (twoChan s (sliceFn φ j₀ i c))]
    refine (h c X _).trans ?_
    rw [miRV_of_map, miRV_of_map, miRV_of_map, Fin.sum_univ_three]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine mul_le_mul_of_nonneg_left ?_ hA₀
      exact miRV_mono Q (fun xy => xy.1) (fun ω ω' hh => congrFun hh ⟨i, Finset.mem_singleton_self i⟩)
    · refine mul_le_mul_of_nonneg_left ?_ hA₁
      exact miRV_mono Q (fun xy => xy.1) (fun ω ω' hh => congrFun hh ⟨k, Finset.mem_singleton_self k⟩)
    · refine mul_le_mul_of_nonneg_left ?_ hA₂
      refine miRV_mono Q (fun xy => xy.1) (fun ω ω' hh => ?_)
      have a := congrFun hh ⟨i, Finset.mem_insert_self i {k}⟩
      have b := congrFun hh ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩
      simp only [restrictTuple] at a b
      dsimp only
      rw [a, b]

/-! ## The four types of two-input gates -/

/-- A channel whose output spin is `q F(y)` contracts information about `F(y)` by `q²`. -/
lemma mi_le_of_bias {𝒴 : Type} [Fintype 𝒴] (T : Channel 𝒴 Bool) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (F : 𝒴 → Bool) (h : ∀ y, bias T y = q * sp (F y)) (X : Type) [Fintype X] (Q : ProbDist (X × 𝒴)) :
    miNats (jointWithChannel Q T) ≤ q ^ 2 * miRV Q (fun p => p.1) (fun p => F p.2) := by
  have := familySdpi_of_mixture (ι := Unit) (𝒲 := fun _ => Bool) T (fun _ => q) (fun _ => 1) (fun _ => F)
    (fun _ => F) (fun _ _ _ hh => hh) (fun _ => hq0) (fun _ => hq1) (by simp) (fun y => by simp [h y]) X Q
  simp only [Finset.univ_unique, Finset.sum_singleton, div_one] at this
  exact this

lemma ex_nu2 {s : NoiseSplit} (hd₁ : s.d₁ = 0) (T : Finset (Fin 2)) (g : ℝ) :
    ∑ e, (prodBern (gateθ (K := 2) Finset.univ s.d₁ s.d₂) (gateθ_nonneg _ s.h10 s.h20)
      (gateθ_le_one _ s.h11' s.h21')).pmf e * (g * (nu none e * ∏ t ∈ T, nu (some t) e)) =
      g * (1 - 2 * s.d₂) ^ T.card := by
  have h := ex_prod_nu (gateθ (K := 2) Finset.univ s.d₁ s.d₂) (gateθ_nonneg _ s.h10 s.h20)
    (gateθ_le_one _ s.h11' s.h21') (insert none (T.map Function.Embedding.some))
  have hn : (none : Option (Fin 2)) ∉ T.map Function.Embedding.some := by simp
  simp only [Finset.prod_insert hn, Finset.prod_map, Function.Embedding.some_apply] at h
  simp only [gateθ, Finset.mem_univ, if_true, hd₁, Finset.prod_const] at h
  have e : ∀ x : ℝ, (1 - 2 * (0 : ℝ)) * x = x := fun x => by ring
  rw [e] at h
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ω _
  simp only [gateθ, Finset.mem_univ, if_true, hd₁]
  ring

section Types

variable {s : NoiseSplit} {ψ : (Fin 2 → Bool) → Bool}

lemma rho_nonneg (s : NoiseSplit) : 0 ≤ 1 - 2 * s.d₂ := by linarith [s.h21]
lemma rho_le_one (s : NoiseSplit) : 1 - 2 * s.d₂ ≤ 1 := by linarith [s.h20]

lemma bias_const (hd₁ : s.d₁ = 0) {b : Bool} (h : ∀ w, ψ w = b) (y : Fin 2 → Bool) :
    bias (twoChan s ψ) y = 1 * sp b := by
  unfold bias twoChan
  rw [effectiveGateChannel_eq_map, bias_map]
  have := ex_nu2 hd₁ ∅ (sp b)
  simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one] at this
  rw [one_mul, ← this]
  apply Finset.sum_congr rfl; intro e _
  rw [h, sp_xor_nu]

lemma bias_un (hd₁ : s.d₁ = 0) (t : Fin 2) {b : Bool} (h : ∀ w, ψ w = xor (w t) b) (y : Fin 2 → Bool) :
    bias (twoChan s ψ) y = (1 - 2 * s.d₂) * sp (ψ y) := by
  unfold bias twoChan
  rw [effectiveGateChannel_eq_map, bias_map]
  have := ex_nu2 hd₁ {t} (sp (ψ y))
  simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at this
  rw [mul_comm, ← this]
  apply Finset.sum_congr rfl; intro e _
  rw [sp_xor_nu, h, h]
  have : xor (xor (y t) (e (some t))) b = xor (xor (y t) b) (e (some t)) := by
    cases y t <;> cases b <;> cases e (some t) <;> rfl
  rw [this, sp_xor_nu]; ring

lemma bias_xor (hd₁ : s.d₁ = 0) {b : Bool} (h : ∀ w, ψ w = xor (xor (w 0) (w 1)) b) (y : Fin 2 → Bool) :
    bias (twoChan s ψ) y = (1 - 2 * s.d₂) ^ 2 * sp (ψ y) := by
  unfold bias twoChan
  rw [effectiveGateChannel_eq_map, bias_map]
  have := ex_nu2 hd₁ Finset.univ (sp (ψ y))
  rw [Finset.card_univ, Fintype.card_fin] at this
  simp only [Fin.prod_univ_two] at this
  rw [mul_comm, ← this]
  apply Finset.sum_congr rfl; intro e _
  rw [sp_xor_nu, h, h]
  have : xor (xor (xor (y 0) (e (some 0))) (xor (y 1) (e (some 1)))) b =
      xor (xor (xor (xor (y 0) (y 1)) b) (e (some 0))) (e (some 1)) := by
    cases y 0 <;> cases y 1 <;> cases b <;> cases e (some 0) <;> cases e (some 1) <;> rfl
  rw [this, sp_xor_nu, sp_xor_nu]; ring

lemma two_const (hd₁ : s.d₁ = 0) {b : Bool} (h : ∀ w, ψ w = b) {A₀ A₁ A₂ : ℝ} (h0 : 0 ≤ A₀)
    (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) : Two (twoChan s ψ) A₀ A₁ A₂ := by
  refine Two.mono (A₀ := 0) (A₁ := 0) (A₂ := 0) (fun X _ Q => ?_) h0 h1 h2
  have := mi_le_of_bias (twoChan s ψ) zero_le_one le_rfl (fun _ => b) (bias_const hd₁ h) X Q
  have h0 := miRV_const Q (fun p => p.1) (fun _ => b) (fun _ _ => rfl)
  linarith

lemma two_un0 (hd₁ : s.d₁ = 0) {b : Bool} (h : ∀ w, ψ w = xor (w 0) b) {A₀ A₁ A₂ : ℝ} (h0 : 0 ≤ A₀)
    (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (hη : s.η₂ ≤ A₀ + A₂) : Two (twoChan s ψ) A₀ A₁ A₂ := by
  intro X _ Q
  have a := mi_le_of_bias (twoChan s ψ) (rho_nonneg s) (rho_le_one s) ψ (bias_un hd₁ 0 h) X Q
  have b1 : miRV Q (fun p => p.1) (fun p => ψ p.2) ≤ miRV Q (fun p => p.1) (fun p => p.2 0) :=
    miRV_mono Q _ (fun ω ω' hh => by simp only [h]; rw [hh])
  have b2 : miRV Q (fun p => p.1) (fun p => p.2 0) ≤ miRV Q (fun p => p.1) (fun p => p.2) :=
    miRV_mono Q _ (fun ω ω' hh => by rw [show ω.2 = ω'.2 from hh])
  have n0 := miRV_nonneg Q (fun p => p.1) (fun p => p.2 0)
  have n1 := miRV_nonneg Q (fun p => p.1) (fun p => p.2 1)
  change _ ≤ s.η₂ * _ at a
  have c1 := mul_le_mul_of_nonneg_left b1 s.η₂_nonneg
  have c2 := mul_le_mul_of_nonneg_right hη n0
  have c3 := mul_le_mul_of_nonneg_left b2 h2
  have c4 := mul_nonneg h1 n1
  linarith

lemma two_un1 (hd₁ : s.d₁ = 0) {b : Bool} (h : ∀ w, ψ w = xor (w 1) b) {A₀ A₁ A₂ : ℝ} (h0 : 0 ≤ A₀)
    (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (hη : s.η₂ ≤ A₁ + A₂) : Two (twoChan s ψ) A₀ A₁ A₂ := by
  intro X _ Q
  have a := mi_le_of_bias (twoChan s ψ) (rho_nonneg s) (rho_le_one s) ψ (bias_un hd₁ 1 h) X Q
  have b1 : miRV Q (fun p => p.1) (fun p => ψ p.2) ≤ miRV Q (fun p => p.1) (fun p => p.2 1) :=
    miRV_mono Q _ (fun ω ω' hh => by simp only [h]; rw [hh])
  have b2 : miRV Q (fun p => p.1) (fun p => p.2 1) ≤ miRV Q (fun p => p.1) (fun p => p.2) :=
    miRV_mono Q _ (fun ω ω' hh => by rw [show ω.2 = ω'.2 from hh])
  have n0 := miRV_nonneg Q (fun p => p.1) (fun p => p.2 0)
  have n1 := miRV_nonneg Q (fun p => p.1) (fun p => p.2 1)
  change _ ≤ s.η₂ * _ at a
  have c1 := mul_le_mul_of_nonneg_left b1 s.η₂_nonneg
  have c2 := mul_le_mul_of_nonneg_right hη n1
  have c3 := mul_le_mul_of_nonneg_left b2 h2
  have c4 := mul_nonneg h0 n0
  linarith

lemma two_xor (hd₁ : s.d₁ = 0) {b : Bool} (h : ∀ w, ψ w = xor (xor (w 0) (w 1)) b) {A₀ A₁ A₂ : ℝ}
    (h0 : 0 ≤ A₀) (h1 : 0 ≤ A₁) (hη : s.η₂ ^ 2 ≤ A₂) : Two (twoChan s ψ) A₀ A₁ A₂ := by
  refine Two.mono (A₀ := 0) (A₁ := 0) (A₂ := s.η₂ ^ 2) (fun X _ Q => ?_) h0 h1 hη
  have a := mi_le_of_bias (twoChan s ψ) (pow_nonneg (rho_nonneg s) 2)
    (pow_le_one₀ (rho_nonneg s) (rho_le_one s)) ψ (bias_xor hd₁ h) X Q
  have b1 : miRV Q (fun p => p.1) (fun p => ψ p.2) ≤ miRV Q (fun p => p.1) (fun p => p.2) :=
    miRV_mono Q _ (fun ω ω' hh => by rw [show ω.2 = ω'.2 from hh])
  have c1 := mul_le_mul_of_nonneg_left b1 (sq_nonneg s.η₂)
  change _ ≤ s.η₂ ^ 2 * _ at a
  linarith

end Types

/-- `AND`-type two-input gate. -/
def andFn (p q b : Bool) : (Fin 2 → Bool) → Bool := fun w => xor ((xor (w 0) p) && (xor (w 1) q)) b

lemma two_classify : ∀ ψ : (Fin 2 → Bool) → Bool, (∃ b, ∀ w, ψ w = b) ∨ (∃ b, ∀ w, ψ w = xor (w 0) b) ∨
    (∃ b, ∀ w, ψ w = xor (w 1) b) ∨ (∃ b, ∀ w, ψ w = xor (xor (w 0) (w 1)) b) ∨
    ∃ p q b, ∀ w, ψ w = andFn p q b w := by decide +kernel

/-- `AND`-type inequality with symmetric coefficients. -/
def AndCert (s : NoiseSplit) (a₀ b₀ : ℝ) : Prop := ∀ p q b, Two (twoChan s (andFn p q b)) a₀ a₀ b₀

/-- The two slots other than `j₀`. -/
def oi : Fin 3 → Fin 3 := ![1, 0, 0]
/-- The two slots other than `j₀`. -/
def ok : Fin 3 → Fin 3 := ![2, 2, 1]

lemma oi_ne : ∀ j, oi j ≠ j := by decide
lemma ok_ne : ∀ j, ok j ≠ j := by decide
lemma oi_ne_ok : ∀ j, oi j ≠ ok j := by decide

section Main

variable {s : NoiseSplit} {a₀ b₀ : ℝ}

/-- A slice that is not unary in the second slot satisfies the inequality `(η - b₀, a₀, b₀)`. -/
lemma two_or_un1 (hd₁ : s.d₁ = 0) (hA : AndCert s a₀ b₀) (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) (hX : s.η₂ ^ 2 ≤ b₀)
    (hab : a₀ + b₀ ≤ s.η₂) (ψ : (Fin 2 → Bool) → Bool) :
    Two (twoChan s ψ) (s.η₂ - b₀) a₀ b₀ ∨ ∃ b, ∀ w, ψ w = xor (w 1) b := by
  have hη : 0 ≤ s.η₂ - b₀ := by linarith
  rcases two_classify ψ with ⟨b, h⟩ | ⟨b, h⟩ | h | ⟨b, h⟩ | ⟨p, q, b, h⟩
  · exact Or.inl (two_const hd₁ h hη ha hb)
  · exact Or.inl (two_un0 hd₁ h hη ha hb (by linarith))
  · exact Or.inr h
  · exact Or.inl (two_xor hd₁ h hη ha hX)
  · left; rw [show ψ = andFn p q b from funext h]
    exact (hA p q b).mono (by linarith) le_rfl le_rfl

/-- A slice that is not unary in the first slot satisfies the inequality `(a₀, η - b₀, b₀)`. -/
lemma two_or_un0 (hd₁ : s.d₁ = 0) (hA : AndCert s a₀ b₀) (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) (hX : s.η₂ ^ 2 ≤ b₀)
    (hab : a₀ + b₀ ≤ s.η₂) (ψ : (Fin 2 → Bool) → Bool) :
    Two (twoChan s ψ) a₀ (s.η₂ - b₀) b₀ ∨ ∃ b, ∀ w, ψ w = xor (w 0) b := by
  have hη : 0 ≤ s.η₂ - b₀ := by linarith
  rcases two_classify ψ with ⟨b, h⟩ | h | ⟨b, h⟩ | ⟨b, h⟩ | ⟨p, q, b, h⟩
  · exact Or.inl (two_const hd₁ h ha hη hb)
  · exact Or.inr h
  · exact Or.inl (two_un1 hd₁ h ha hη hb (by linarith))
  · exact Or.inl (two_xor hd₁ h ha hη hX)
  · left; rw [show ψ = andFn p q b from funext h]
    exact (hA p q b).mono le_rfl (by linarith) le_rfl

lemma not_both_unary {ψ : (Fin 2 → Bool) → Bool} {b b' : Bool} (h0 : ∀ w, ψ w = xor (w 0) b)
    (h1 : ∀ w, ψ w = xor (w 1) b') : False := by
  have e1 := (h0 ![false, false]).symm.trans (h1 ![false, false])
  have e2 := (h0 ![true, false]).symm.trans (h1 ![true, false])
  revert e1 e2; cases b <;> cases b' <;> simp

/-- Unrevealed contraction when both slices are unary. -/
lemma selectorCert_of_unary (hd₁ : s.d₁ = 0) {φ : (Fin 3 → Bool) → Bool} {j₀ : Fin 3}
    (h : ∀ c, ∃ (t : Fin 2) (b : Bool), ∀ w, sliceFn φ j₀ (oi j₀) c w = xor (w t) b) : SelectorCert s φ j₀ := by
  have hb : ∀ y, bias (effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21') y =
      (1 - 2 * s.d₂) * sp (φ y) := by
    intro y
    obtain ⟨t, b, hw⟩ := h (y j₀)
    have e := slice_channel s φ (oi_ne j₀) (ok_ne j₀) (oi_ne_ok j₀) (y j₀) y
    rw [Function.update_eq_self] at e
    have b1 := bias_un hd₁ t hw ![y (oi j₀), y (ok j₀)]
    have b2 : sliceFn φ j₀ (oi j₀) (y j₀) ![y (oi j₀), y (ok j₀)] = φ y := by
      unfold sliceFn; congr 1; funext j
      fin_cases j₀ <;> fin_cases j <;> simp [oi, ok]
    rw [b2] at b1
    rw [← b1]; unfold bias; rw [e]
  have h1 := familySdpi_of_mixture (ι := Unit) (𝒲 := fun _ => (j : (Finset.univ : Finset (Fin 3))) → Bool)
    (effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21')
    (fun _ => 1 - 2 * s.d₂) (fun _ => 1) (fun _ => φ)
    (fun _ => restrictTuple (U := fun _ : Fin 3 => Bool) Finset.univ)
    (fun _ y y' hh => congrArg φ (funext fun j => congrFun hh ⟨j, Finset.mem_univ j⟩))
    (fun _ => rho_nonneg s) (fun _ => rho_le_one s) (by simp) (fun y => by simp [hb y])
  have h2 := h1.collect (fun _ => Finset.univ)
  unfold SelectorCert
  convert h2 using 1
  funext S
  simp only [Finset.univ_unique, Finset.sum_singleton, div_one, eq_comm (a := S), NoiseSplit.η₂]

/-- **Slice dichotomy.** A three-input gate with one observed slot has a slice certificate of cost
`η + a₀ + b₀`, or is a selector. -/
theorem slice_or_selector (hd₁ : s.d₁ = 0) (hA : AndCert s a₀ b₀) (ha : 0 ≤ a₀) (hb : 0 ≤ b₀)
    (hX : s.η₂ ^ 2 ≤ b₀) (hab : a₀ + b₀ ≤ s.η₂) (h1 : s.η₂ + a₀ ≤ 1) (φ : (Fin 3 → Bool) → Bool) (j₀ : Fin 3) :
    SliceCert s φ j₀ (s.η₂ + a₀ + b₀) ∨
      (SelectorCert s φ j₀ ∧ SliceCert s φ j₀ (2 * s.η₂)) := by
  have hη : 0 ≤ s.η₂ - b₀ := by linarith
  by_cases c1 : ∀ c, Two (twoChan s (sliceFn φ j₀ (oi j₀) c)) (s.η₂ - b₀) a₀ b₀
  · exact Or.inl (sliceCert_of_two (oi_ne j₀) (ok_ne j₀) (oi_ne_ok j₀) hη ha hb (by linarith)
      (by linarith) c1)
  by_cases c2 : ∀ c, Two (twoChan s (sliceFn φ j₀ (oi j₀) c)) a₀ (s.η₂ - b₀) b₀
  · exact Or.inl (sliceCert_of_two (oi_ne j₀) (ok_ne j₀) (oi_ne_ok j₀) ha hη hb (by linarith)
      (by linarith) c2)
  right
  push Not at c1 c2
  obtain ⟨c, hc⟩ := c1
  obtain ⟨c', hc'⟩ := c2
  obtain ⟨b, u1⟩ := (two_or_un1 hd₁ hA ha hb hX hab _).resolve_left hc
  obtain ⟨b', u0⟩ := (two_or_un0 hd₁ hA ha hb hX hab _).resolve_left hc'
  have hcc : c ≠ c' := by rintro rfl; exact not_both_unary u0 u1
  have hall : ∀ d, ∃ (t : Fin 2) (b : Bool), ∀ w, sliceFn φ j₀ (oi j₀) d w = xor (w t) b := by
    intro d
    by_cases hd : d = c
    · subst hd; exact ⟨1, b, u1⟩
    · have : d = c' := by revert hd hcc; cases d <;> cases c <;> cases c' <;> simp
      subst this; exact ⟨0, b', u0⟩
  refine ⟨selectorCert_of_unary hd₁ hall, sliceCert_of_two (oi_ne j₀) (ok_ne j₀) (oi_ne_ok j₀)
    (A₀ := 0) (A₁ := 0) (A₂ := s.η₂) le_rfl le_rfl s.η₂_nonneg (by linarith [s.η₂_le_one]) (by linarith)
    (fun d => ?_)⟩
  obtain ⟨t, b₁, hw⟩ := hall d
  fin_cases t
  · exact two_un0 hd₁ hw le_rfl le_rfl s.η₂_nonneg (by linarith)
  · exact two_un1 hd₁ hw le_rfl le_rfl s.η₂_nonneg (by linarith)

lemma SliceCert.mono {φ : (Fin 3 → Bool) → Bool} {j₀ : Fin 3} {γ γ' : ℝ} (h : SliceCert s φ j₀ γ)
    (hγ : γ ≤ γ') : SliceCert s φ j₀ γ' := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := h; exact ⟨α, h1, h2, h3, h4.trans hγ, h5⟩

lemma maj_slices : ∀ (j₀ : Fin 3) (a : Fin 3 → Bool) (b c : Bool), ∃ p q b', ∀ w : Fin 2 → Bool,
    sliceFn (fun u => xor (maj3Fn (fun j => xor (u j) (a j))) b) j₀ (oi j₀) c w = andFn p q b' w := by
  decide +kernel

/-- A majority-type gate with one observed slot is of `AND` type on both slices. -/
theorem maj_sliceCert (hA : AndCert s a₀ b₀) (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) (h1 : 2 * a₀ + b₀ ≤ 1)
    {φ : (Fin 3 → Bool) → Bool} (hφ : IsMaj φ) (j₀ : Fin 3) : SliceCert s φ j₀ (2 * a₀ + 2 * b₀) := by
  obtain ⟨a, b, hφ⟩ := hφ
  rw [show φ = _ from funext hφ]
  refine sliceCert_of_two (oi_ne j₀) (ok_ne j₀) (oi_ne_ok j₀) ha ha hb (by linarith) (by linarith)
    (fun c => ?_)
  obtain ⟨p, q, b', h⟩ := maj_slices j₀ a b c
  rw [show sliceFn _ j₀ (oi j₀) c = andFn p q b' from funext h]
  exact hA p q b'

end Main

/-! ## From copositive certificates to the two-input inequality -/

/-- A two-input subset inequality with zero weight on the empty set. -/
lemma two_of_family {T : Channel (Fin 2 → Bool) Bool} {α : List ℚ} (h0 : lk α 0 = 0)
    (h1 : 0 ≤ lk α 1) (h2 : 0 ≤ lk α 2) (h3 : 0 ≤ lk α 3)
    (h : FamilySdpi T (codeα 2 α) (fun S => restrictTuple (U := fun _ : Fin 2 => Bool) S)) :
    Two T ((lk α 1 : ℚ) : ℝ) ((lk α 2 : ℚ) : ℝ) ((lk α 3 : ℚ) : ℝ) := by
  intro X _ Q
  have hh := h X Q
  rw [← (setEquiv 2).sum_comp] at hh
  have e4 : ∀ f : Fin (2 ^ 2) → ℝ, ∑ m, f m = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [e4] at hh
  simp only [setEquiv_apply, codeα_setOf] at hh
  have m1 : (0 : Fin 2) ∈ setOf 2 1 := by decide
  have m2 : (1 : Fin 2) ∈ setOf 2 2 := by decide
  have a1 : miNats (Q.map (fun xy => (xy.1, restrictTuple (U := fun _ : Fin 2 => Bool) (setOf 2 1) xy.2))) ≤
      miRV Q (fun p => p.1) (fun p => p.2 0) := by
    refine miRV_mono Q (fun p => p.1) (fun ω ω' hh => ?_)
    funext ⟨j, hj⟩
    have : j = 0 := by revert hj; fin_cases j <;> decide
    subst this; exact hh
  have a2 : miNats (Q.map (fun xy => (xy.1, restrictTuple (U := fun _ : Fin 2 => Bool) (setOf 2 2) xy.2))) ≤
      miRV Q (fun p => p.1) (fun p => p.2 1) := by
    refine miRV_mono Q (fun p => p.1) (fun ω ω' hh => ?_)
    funext ⟨j, hj⟩
    have : j = 1 := by revert hj; fin_cases j <;> decide
    subst this; exact hh
  have a3 : miNats (Q.map (fun xy => (xy.1, restrictTuple (U := fun _ : Fin 2 => Bool) (setOf 2 3) xy.2))) ≤
      miRV Q (fun p => p.1) (fun p => p.2) :=
    miRV_mono Q (fun p => p.1) (fun ω ω' hh => by rw [show ω.2 = ω'.2 from hh])
  have c1 := mul_le_mul_of_nonneg_left a1 (Rat.cast_nonneg (K := ℝ).mpr h1)
  have c2 := mul_le_mul_of_nonneg_left a2 (Rat.cast_nonneg (K := ℝ).mpr h2)
  have c3 := mul_le_mul_of_nonneg_left a3 (Rat.cast_nonneg (K := ℝ).mpr h3)
  have z : ((lk α (0 : Fin (2 ^ 2)) : ℚ) : ℝ) = 0 := by exact_mod_cast h0
  rw [z, zero_mul, zero_add] at hh
  exact hh.trans (add_le_add (add_le_add c1 c2) c3)

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
