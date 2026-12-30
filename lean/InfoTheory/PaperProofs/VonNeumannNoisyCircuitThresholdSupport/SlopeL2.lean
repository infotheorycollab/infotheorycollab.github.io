import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.NandSim

/-!
# The `L²` Slope Bound (Proposition 2)

For uniform inputs with spin sum `S`, `L2Bd O K` says `E[S f]² ≤ K E[f²]` for every function `f` of the wires
in `O`. Peeling a maximal noisy gate combines the bounds of the frontier without the gate (weight `1 - η`)
and with its parents (weight `η`), so `K = |O|` works whenever `3 η ≤ 1`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold
open InfoTheory.PaperProofs.NoisyCircuitLinearResponse (spinSum)
open InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport (uniformInputSlope)

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

lemma properAnc_lt {n K G : ℕ} {C : BoolCircuit n K G} {g v : Fin G} (h : ProperAnc C g v) : g.1 < v.1 := by
  have h1 : ∀ a b : Fin G, IsDirectGateParent C a b → a.1 < b.1 := by
    rintro a b ⟨j, hj⟩
    have := (C.inputs b j).2; omega
  induction h with
  | single h => exact h1 _ _ h
  | tail _ h ih => exact ih.trans (h1 _ _ h)

section
variable {n G : ℕ} (C : BoolCircuit n 3 G) (δ : ℝ)

/-- Uniform inputs and `Bern(δ)` gate flips. -/
noncomputable def uw (n G : ℕ) (δ : ℝ) : Fin n ⊕ Fin G → Bool → ℝ :=
  Sum.elim (fun _ _ => 1 / 2) (nwt δ)

lemma uw_sum (i : Fin n ⊕ Fin G) : uw n G δ i true + uw n G δ i false = 1 := by
  rcases i with i | g
  · simp [uw]; norm_num
  · exact nwt_sum δ g

/-- Expectation. -/
noncomputable def uE (n G : ℕ) (δ : ℝ) (f : (Fin n ⊕ Fin G → Bool) → ℝ) : ℝ := ∑ ω, pwt (uw n G δ) ω * f ω

/-- Wire value. -/
def uW (ω : Fin n ⊕ Fin G → Bool) (w : Fin (n + G)) : Bool := wv C (fun i => ω (.inl i)) (fun g => ω (.inr g)) w

/-- Noiseless output of gate `v`. -/
def uV (ω : Fin n ⊕ Fin G → Bool) (v : Fin G) : Bool := C.gateFn v fun j => uW C ω (pw C v j)

/-- Spin sum of the inputs. -/
noncomputable def uS (ω : Fin n ⊕ Fin G → Bool) : ℝ := ∑ i : Fin n, sgn (ω (.inl i))

/-- `f` is a function of the wires in `O`. -/
def Meas (O : Finset (Fin (n + G))) (f : (Fin n ⊕ Fin G → Bool) → ℝ) : Prop :=
  ∀ ω ω', (∀ w ∈ O, uW C ω w = uW C ω' w) → f ω = f ω'

/-- `E[S f]² ≤ K E[f²]` for all functions of the wires in `O`. -/
def L2Bd (O : Finset (Fin (n + G))) (K : ℝ) : Prop :=
  ∀ f, Meas C O f → (uE n G δ fun ω => uS ω * f ω) ^ 2 ≤ K * uE n G δ fun ω => f ω ^ 2

lemma uW_gate (ω : Fin n ⊕ Fin G → Bool) (v : Fin G) : uW C ω (gw v) = xor (uV C ω v) (ω (.inr v)) :=
  wv_gate C _ _ v

/-- Wires below gate `v` do not read its flip. -/
lemma uW_update {v : Fin G} (ω : Fin n ⊕ Fin G → Bool) (c : Bool) {w : Fin (n + G)} (h : w.1 < n + v.1) :
    uW C (Function.update ω (.inr v) c) w = uW C ω w := by
  unfold uW
  have h1 : (fun i : Fin n => Function.update ω (.inr v) c (.inl i)) = fun i => ω (.inl i) := by
    funext i; exact Function.update_of_ne (by simp) _ _
  rw [h1]
  apply wv_congr
  intro g hg
  refine Function.update_of_ne ?_ _ _
  rintro h2
  rw [Sum.inr.injEq] at h2; subst h2
  rcases hg with hg | ⟨g', hg, ha⟩
  · rw [hg] at h; simp only [gw] at h; omega
  · have := properAnc_lt ha
    rw [hg] at h; simp only [gw] at h; omega

lemma uV_update {v : Fin G} (ω : Fin n ⊕ Fin G → Bool) (c : Bool) :
    uV C (Function.update ω (.inr v) c) v = uV C ω v := by
  unfold uV
  congr 1; funext j
  exact uW_update C ω c (C.inputs v j).2

lemma uS_update {v : Fin G} (ω : Fin n ⊕ Fin G → Bool) (c : Bool) :
    uS (Function.update ω (.inr v) c) = uS ω := by
  unfold uS
  apply Finset.sum_congr rfl; intro i _
  rw [Function.update_of_ne (by simp)]

lemma uE_add (f g : (Fin n ⊕ Fin G → Bool) → ℝ) : uE n G δ (fun ω => f ω + g ω) = uE n G δ f + uE n G δ g := by
  unfold uE; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _

lemma uE_smul (c : ℝ) (f : (Fin n ⊕ Fin G → Bool) → ℝ) : uE n G δ (fun ω => c * f ω) = c * uE n G δ f := by
  unfold uE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring

lemma uE_nonneg (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {f : (Fin n ⊕ Fin G → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ uE n G δ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (pwt_nonneg (fun i b => by
    rcases i with i | g
    · simp [uw]
    · simp only [uw, Sum.elim_inr, nwt]; split_ifs <;> linarith) ω) (hf ω)

/-- The flip of gate `v` is independent of functions that do not read it. -/
lemma uE_flip (v : Fin G) {f : (Fin n ⊕ Fin G → Bool) → ℝ}
    (hf : ∀ ω c, f (Function.update ω (.inr v) c) = f ω) :
    uE n G δ (fun ω => -sgn (ω (.inr v)) * f ω) = (1 - 2 * δ) * uE n G δ f := by
  unfold uE
  have hdep : ∀ a b : Fin n ⊕ Fin G → Bool, (∀ i, i ∉ ({.inr v} : Finset (Fin n ⊕ Fin G)) → a i = b i) → f a = f b := by
    intro a b h
    have : a = Function.update b (.inr v) (a (.inr v)) := by
      funext i
      by_cases hi : i = .inr v
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact h i (by simpa using hi)
    rw [this, hf]
  rw [sum_pwt_mul (uw_sum δ) {.inr v} (f := fun ω => -sgn (ω (.inr v))) (g := f)
    (fun a b h => by rw [h _ (Finset.mem_singleton_self _)]) hdep,
    sum_pwt_single (uw_sum δ) (.inr v) (fun c => -sgn c), Fintype.sum_bool]
  congr 1
  simp only [uw, Sum.elim_inr, nwt, sgn_true, sgn_false]; norm_num; ring

/-- **Peeling a maximal gate.** -/
lemma l2bd_peel (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) {O : Finset (Fin (n + G))} {v : Fin G} (hv : ∀ w ∈ O, w.1 < n + v.1)
    {K₀ K₁ : ℝ} (hK0 : 0 ≤ K₀) (hK1 : 0 ≤ K₁) (hO : L2Bd C δ O K₀)
    (hP : L2Bd C δ (O ∪ Finset.univ.image (pw C v)) K₁) :
    L2Bd C δ (insert (gw v) O) ((1 - (1 - 2 * δ) ^ 2) * K₀ + (1 - 2 * δ) ^ 2 * K₁) := by
  intro f hf
  set ρ := 1 - 2 * δ with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ]; linarith
  have hη : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  -- value of `f` when the wire of `v` is forced to `c`
  let F : Bool → (Fin n ⊕ Fin G → Bool) → ℝ := fun c ω => f (Function.update ω (.inr v) (xor (uV C ω v) c))
  have hFO : ∀ c, Meas C O (F c) := by
    intro c ω ω' h
    apply hf
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [uW_gate, uW_gate, uV_update, uV_update]; simp
    · rw [uW_update C _ _ (hv w hw), uW_update C _ _ (hv w hw)]; exact h w hw
  have hfF : ∀ ω, f ω = F (uW C ω (gw v)) ω := by
    intro ω
    change f ω = f _
    congr 1
    rw [uW_gate, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, Function.update_eq_self]
  have hFu : ∀ c ω d, F c (Function.update ω (.inr v) d) = F c ω := by
    intro c ω d
    change f _ = f _
    rw [uV_update, Function.update_idem]
  let a : (Fin n ⊕ Fin G → Bool) → ℝ := fun ω => (F true ω + F false ω) / 2
  let b : (Fin n ⊕ Fin G → Bool) → ℝ := fun ω => (F true ω - F false ω) / 2
  have hfab : ∀ ω, f ω = a ω + -sgn (ω (.inr v)) * (b ω * sgn (uV C ω v)) := by
    intro ω
    rw [hfF ω, uW_gate]
    change _ = (F true ω + F false ω) / 2 + -sgn (ω (.inr v)) * ((F true ω - F false ω) / 2 * sgn (uV C ω v))
    cases uV C ω v <;> cases ω (.inr v) <;> simp [sgn] <;> ring
  have hau : ∀ ω d, a (Function.update ω (.inr v) d) = a ω := fun ω d => by
    change (_ + _) / 2 = (_ + _) / 2; rw [hFu, hFu]
  have hbu : ∀ ω d, b (Function.update ω (.inr v) d) = b ω := fun ω d => by
    change (_ - _) / 2 = (_ - _) / 2; rw [hFu, hFu]
  let k : (Fin n ⊕ Fin G → Bool) → ℝ := fun ω => a ω + b ω * sgn (uV C ω v) / ρ
  have ha : Meas C O a := fun ω ω' h => by
    change (_ + _) / 2 = (_ + _) / 2; rw [hFO true ω ω' h, hFO false ω ω' h]
  have hk : Meas C (O ∪ Finset.univ.image (pw C v)) k := by
    intro ω ω' h
    have h2 : ∀ w ∈ O, uW C ω w = uW C ω' w := fun w hw => h w (Finset.mem_union_left _ hw)
    have h3 : uV C ω v = uV C ω' v := by
      unfold uV; congr 1; funext j
      exact h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have h4 : b ω = b ω' := by
      change (_ - _) / 2 = (_ - _) / 2; rw [hFO true ω ω' h2, hFO false ω ω' h2]
    change a ω + b ω * sgn (uV C ω v) / ρ = a ω' + b ω' * sgn (uV C ω' v) / ρ
    rw [ha ω ω' h2, h4, h3]
  -- first moment
  have hsq : ∀ c : Bool, sgn c * sgn c = 1 := by intro c; cases c <;> simp [sgn]
  have e1 : uE n G δ (fun ω => uS ω * f ω) =
      (1 - ρ ^ 2) * uE n G δ (fun ω => uS ω * a ω) + ρ ^ 2 * uE n G δ (fun ω => uS ω * k ω) := by
    have h2 : ∀ ω, uS ω * f ω = uS ω * a ω + -sgn (ω (.inr v)) * (uS ω * (b ω * sgn (uV C ω v))) := by
      intro ω; rw [hfab ω]; ring
    have h3 : ∀ ω, uS ω * k ω = uS ω * a ω + 1 / ρ * (uS ω * (b ω * sgn (uV C ω v))) := by
      intro ω; change uS ω * (a ω + b ω * sgn (uV C ω v) / ρ) = _; ring
    simp only [h2, h3]
    rw [uE_add, uE_add, uE_smul, uE_flip δ v (fun ω c => by rw [uS_update, hbu, uV_update])]
    rw [← hρ]; field_simp; ring
  have e2 : uE n G δ (fun ω => f ω ^ 2) =
      (1 - ρ ^ 2) * uE n G δ (fun ω => a ω ^ 2) + ρ ^ 2 * uE n G δ (fun ω => k ω ^ 2) := by
    have h2 : ∀ ω, f ω ^ 2 = (a ω ^ 2 + b ω ^ 2) + -sgn (ω (.inr v)) * (2 * (a ω * b ω * sgn (uV C ω v))) := by
      intro ω; rw [hfab ω]
      have p1 := hsq (ω (.inr v)); have p2 := hsq (uV C ω v)
      calc (a ω + -sgn (ω (.inr v)) * (b ω * sgn (uV C ω v))) ^ 2 = a ω ^ 2 +
            (sgn (ω (.inr v)) * sgn (ω (.inr v))) * (sgn (uV C ω v) * sgn (uV C ω v)) * b ω ^ 2 +
            -sgn (ω (.inr v)) * (2 * (a ω * b ω * sgn (uV C ω v))) := by ring
        _ = _ := by rw [p1, p2]; ring
    have h3 : ∀ ω, k ω ^ 2 = a ω ^ 2 + (2 / ρ * (a ω * b ω * sgn (uV C ω v)) + 1 / ρ ^ 2 * b ω ^ 2) := by
      intro ω
      have p2 := hsq (uV C ω v)
      calc k ω ^ 2 = a ω ^ 2 + (2 / ρ * (a ω * b ω * sgn (uV C ω v)) +
            1 / ρ ^ 2 * ((sgn (uV C ω v) * sgn (uV C ω v)) * b ω ^ 2)) := by
              change (a ω + b ω * sgn (uV C ω v) / ρ) ^ 2 = _; ring
        _ = _ := by rw [p2, one_mul]
    simp only [h2, h3]
    rw [uE_add δ (fun ω => a ω ^ 2 + b ω ^ 2), uE_flip δ v (fun ω c => by rw [hau, hbu, uV_update]), uE_add, uE_smul,
      uE_add, uE_add, uE_smul, uE_smul, ← hρ]
    field_simp; ring
  rw [e1, e2]
  have b0 := hO a ha
  have b1 := hP k hk
  have n0 : 0 ≤ uE n G δ (fun ω => a ω ^ 2) := uE_nonneg δ h0 (by linarith) fun ω => sq_nonneg _
  have n1 : 0 ≤ uE n G δ (fun ω => k ω ^ 2) := uE_nonneg δ h0 (by linarith) fun ω => sq_nonneg _
  generalize uE n G δ (fun ω => uS ω * a ω) = x at *
  generalize uE n G δ (fun ω => uS ω * k ω) = y at *
  generalize uE n G δ (fun ω => a ω ^ 2) = A at *
  generalize uE n G δ (fun ω => k ω ^ 2) = B at *
  have hη1 : 0 ≤ ρ ^ 2 := sq_nonneg _
  generalize ρ ^ 2 = η at *
  -- Cauchy-Schwarz for the two-point mixture
  have hη0 : 0 ≤ 1 - η := by linarith
  have hcross : 2 * (x * y) ≤ K₀ * B + K₁ * A := by
    have h2 : (x * y) ^ 2 ≤ (K₀ * A) * (K₁ * B) := by
      rw [mul_pow]; exact mul_le_mul b0 b1 (sq_nonneg _) (mul_nonneg hK0 n0)
    have h3 : (2 * (x * y)) ^ 2 ≤ (K₀ * B + K₁ * A) ^ 2 := by nlinarith [sq_nonneg (K₀ * B - K₁ * A)]
    exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2
  nlinarith [mul_nonneg hη0 hη1, mul_nonneg hη0 hη0, mul_nonneg hη1 hη1,
    mul_le_mul_of_nonneg_left hcross (mul_nonneg hη0 hη1),
    mul_le_mul_of_nonneg_left b0 (mul_nonneg hη0 hη0), mul_le_mul_of_nonneg_left b1 (mul_nonneg hη1 hη1)]

lemma uW_prim (ω : Fin n ⊕ Fin G → Bool) (k : Fin n) : uW C ω (primW k) = ω (.inl k) := wv_prim C _ _ k

/-- Primary frontiers. -/
lemma l2bd_primary (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {O : Finset (Fin (n + G))} (hO : ∀ w ∈ O, w.1 < n) :
    L2Bd C δ O O.card := by
  classical
  intro f hf
  set I : Finset (Fin n) := Finset.univ.filter fun i => (primW i : Fin (n + G)) ∈ O with hI
  have hcard : I.card ≤ O.card := by
    have : I.image (primW : Fin n → Fin (n + G)) ⊆ O := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hi).2
    rw [← Finset.card_image_of_injective I (fun a b h => primW_inj (G := G) h)]
    exact Finset.card_le_card this
  -- inputs outside `O` are uncorrelated with `f`
  have hout : ∀ i ∉ I, uE n G δ (fun ω => sgn (ω (.inl i)) * f ω) = 0 := by
    intro i hi
    have hdep : ∀ a b : Fin n ⊕ Fin G → Bool,
        (∀ k, k ∉ ({.inl i} : Finset (Fin n ⊕ Fin G)) → a k = b k) → f a = f b := by
      intro a b h
      apply hf
      intro w hw
      obtain ⟨k, rfl⟩ : ∃ k : Fin n, w = primW k := ⟨⟨w.1, hO w hw⟩, rfl⟩
      rw [uW_prim, uW_prim]
      apply h
      rw [Finset.mem_singleton]; intro hk
      rw [Sum.inl.injEq] at hk; subst hk
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
    unfold uE
    rw [sum_pwt_mul (uw_sum δ) {.inl i} (f := fun ω => sgn (ω (.inl i))) (g := f)
      (fun a b h => by rw [h _ (Finset.mem_singleton_self _)]) hdep,
      sum_pwt_single (uw_sum δ) (.inl i) sgn, Fintype.sum_bool]
    simp [uw]
  have e1 : uE n G δ (fun ω => uS ω * f ω) = uE n G δ (fun ω => (∑ i ∈ I, sgn (ω (.inl i))) * f ω) := by
    have h2 : ∀ J : Finset (Fin n), uE n G δ (fun ω => (∑ i ∈ J, sgn (ω (.inl i))) * f ω) =
        ∑ i ∈ J, uE n G δ (fun ω => sgn (ω (.inl i)) * f ω) := by
      intro J
      unfold uE
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω _
      dsimp only
      rw [Finset.sum_mul, Finset.mul_sum]
    have h3 := h2 Finset.univ
    have h4 := h2 I
    unfold uS
    rw [h3, h4]
    symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi; exact hout i hi
  set t : Fin n ⊕ Fin G → ℝ := Sum.elim (fun _ => 0) (fun _ => 2 * δ - 1) with ht
  have hw : uw n G δ = fun k => bpr (t k) := by
    funext k b
    rcases k with k | k <;> cases b <;> simp [uw, t, bpr, nwt] <;> ring
  have hsm := second_moment t (I.image Sum.inl)
  rw [Finset.card_image_of_injective _ Sum.inl_injective] at hsm
  have e2 : uE n G δ (fun ω => (∑ i ∈ I, sgn (ω (.inl i))) ^ 2) ≤ I.card := by
    refine le_trans (le_of_eq ?_) hsm
    unfold uE; rw [hw]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.sum_image (fun a _ b _ h => Sum.inl_injective h)]
    simp only [ht, Sum.elim_inl, sub_zero]
  have hp : ∀ ω, 0 ≤ pwt (uw n G δ) ω := pwt_nonneg fun i b => by
    rcases i with i | g
    · simp [uw]
    · simp only [uw, Sum.elim_inr, nwt]; split_ifs <;> linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n ⊕ Fin G → Bool))
    (fun ω => Real.sqrt (pwt (uw n G δ) ω) * ∑ i ∈ I, sgn (ω (.inl i)))
    (fun ω => Real.sqrt (pwt (uw n G δ) ω) * f ω)
  have f1 : ∀ ω, Real.sqrt (pwt (uw n G δ) ω) * (∑ i ∈ I, sgn (ω (.inl i))) *
      (Real.sqrt (pwt (uw n G δ) ω) * f ω) = pwt (uw n G δ) ω * ((∑ i ∈ I, sgn (ω (.inl i))) * f ω) := by
    intro ω
    have := Real.mul_self_sqrt (hp ω)
    calc _ = (Real.sqrt (pwt (uw n G δ) ω) * Real.sqrt (pwt (uw n G δ) ω)) *
        ((∑ i ∈ I, sgn (ω (.inl i))) * f ω) := by ring
      _ = _ := by rw [this]
  have f2 : ∀ (h : (Fin n ⊕ Fin G → Bool) → ℝ) ω, (Real.sqrt (pwt (uw n G δ) ω) * h ω) ^ 2 =
      pwt (uw n G δ) ω * h ω ^ 2 := by intro h ω; rw [mul_pow, Real.sq_sqrt (hp ω)]
  simp only [f1, f2 (fun ω => ∑ i ∈ I, sgn (ω (.inl i))), f2 f] at hcs
  rw [e1]
  have nf : 0 ≤ uE n G δ (fun ω => f ω ^ 2) := uE_nonneg δ h0 h1 fun ω => sq_nonneg _
  refine le_trans hcs (mul_le_mul_of_nonneg_right (e2.trans ?_) nf)
  exact_mod_cast hcard

/-- `K = |O|` works for every frontier when `3 η ≤ 1`. -/
lemma l2bd_card (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) (hη : 3 * (1 - 2 * δ) ^ 2 ≤ 1) (O : Finset (Fin (n + G))) :
    L2Bd C δ O O.card := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, ∑ w ∈ O, 4 ^ w.1 = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing O with
  | ind m ih =>
    by_cases hO : ∀ w ∈ O, w.1 < n
    · exact l2bd_primary C δ h0 (by linarith) hO
    · push Not at hO
      obtain ⟨w₀, hw₀, hge⟩ := hO
      have hne : O.Nonempty := ⟨w₀, hw₀⟩
      obtain ⟨v, hv⟩ : ∃ v : Fin G, O.max' hne = gw v := by
        have h2 : w₀ ≤ O.max' hne := Finset.le_max' O w₀ hw₀
        rcases wire_cases (O.max' hne) with ⟨k, hk⟩ | h
        · rw [hk] at h2
          have := Fin.le_def.mp h2; simp only [primW] at this; omega
        · exact h
      have hmem : gw v ∈ O := hv ▸ Finset.max'_mem O hne
      set O' := O.erase (gw v) with hO'
      have hlt : ∀ w ∈ O', w.1 < n + v.1 := by
        intro w hw
        obtain ⟨hne', hwO⟩ := Finset.mem_erase.mp hw
        have h2 := Finset.le_max' O w hwO
        rw [hv] at h2
        have h3 := Fin.le_def.mp h2
        have h4 : w.1 ≠ (gw v : Fin (n + G)).1 := fun h => hne' (Fin.ext h)
        simp only [gw] at h3 h4; omega
      have hsum : ∑ w ∈ O', 4 ^ w.1 + 4 ^ (n + v.1) = m := by
        rw [← hm]; exact Finset.sum_erase_add O (fun w : Fin (n + G) => 4 ^ w.1) hmem
      have hpos : 0 < 4 ^ (n + v.1) := by positivity
      have hP : ∑ w ∈ O' ∪ Finset.univ.image (pw C v), 4 ^ w.1 < m := by
        have h2 : ∑ w ∈ Finset.univ.image (pw C v), 4 ^ w.1 ≤ ∑ j, 4 ^ (pw C v j).1 :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
        have h3 : ∀ j, 4 * 4 ^ (pw C v j).1 ≤ 4 ^ (n + v.1) := by
          intro j
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (C.inputs v j).2
        have h4 : 4 * ∑ j, 4 ^ (pw C v j).1 ≤ 3 * 4 ^ (n + v.1) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
          simp
        have h5 := Finset.sum_union_inter (s₁ := O') (s₂ := Finset.univ.image (pw C v))
          (f := fun w : Fin (n + G) => 4 ^ w.1)
        omega
      have b0 := ih _ (by omega) O' rfl
      have b1 := ih _ hP (O' ∪ Finset.univ.image (pw C v)) rfl
      have h6 := l2bd_peel C δ h0 h1 hlt (Nat.cast_nonneg _) (Nat.cast_nonneg _) b0 b1
      rw [hO', Finset.insert_erase hmem] at h6
      intro f hf
      refine (h6 f hf).trans (mul_le_mul_of_nonneg_right ?_ (uE_nonneg δ h0 (by linarith) fun ω => sq_nonneg _))
      have c1 : ((O.erase (gw v)).card : ℝ) = O.card - 1 := by
        rw [Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr hne)]; simp
      have c2 : ((O.erase (gw v) ∪ Finset.univ.image (pw C v)).card : ℝ) ≤ O.card - 1 + 3 := by
        rw [← c1]
        have h7 : (Finset.univ.image (pw C v)).card ≤ 3 := Finset.card_image_le.trans (by simp)
        have h8 := Finset.card_union_le (O.erase (gw v)) (Finset.univ.image (pw C v))
        exact_mod_cast (h8.trans (by omega : _ ≤ (O.erase (gw v)).card + 3))
      rw [c1]
      have hη0 : 0 ≤ (1 - 2 * δ) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left c2 hη0]

end

/-- **Proposition 2.** For `δ ∈ [δ_ES(3), 1/2)` every three-input circuit has uniform-input slope at most one
in absolute value. -/
theorem es_l2_slope {n G : ℕ} (C : BoolCircuit n 3 G) {δ : ℝ} (h : 1 / 2 - 1 / (2 * Real.sqrt 3) ≤ δ)
    (h1 : δ < 1 / 2) : |uniformInputSlope C δ| ≤ 1 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hρ : 1 - 2 * δ ≤ 1 / Real.sqrt 3 := by
    have : 1 / (2 * Real.sqrt 3) = 1 / Real.sqrt 3 / 2 := by field_simp
    rw [this] at h; linarith
  have hη : 3 * (1 - 2 * δ) ^ 2 ≤ 1 := by
    have h2 : (1 - 2 * δ) ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (by linarith) hρ 2
    have h4 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, sq (Real.sqrt 3), hs]; norm_num
    rw [h4] at h2; linarith
  have h0 : 0 ≤ δ := by
    by_contra hcon; push Not at hcon
    nlinarith
  have hb := l2bd_card C δ h0 h1 hη {C.outWire} (fun ω => sgn (uW C ω C.outWire))
    (fun ω ω' h => congrArg sgn (h _ (Finset.mem_singleton_self _)))
  have e2 : uE n G δ (fun ω => sgn (uW C ω C.outWire) ^ 2) = 1 := by
    have : ∀ b : Bool, sgn b ^ 2 = 1 := by intro b; cases b <;> simp [sgn]
    simp only [this]; unfold uE; simp only [mul_one]; exact sum_pwt (uw_sum δ)
  have e1 : uE n G δ (fun ω => uS ω * sgn (uW C ω C.outWire)) = uniformInputSlope C δ := by
    unfold uE uniformInputSlope
    rw [← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin G) Bool).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    have h5 : ∀ e : Fin G → Bool, pwt (uw n G δ) ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin G) Bool).symm (x, e)) =
        (1 / 2) ^ n * pwt (nwt δ) e := by
      intro e
      unfold pwt
      rw [Fintype.prod_sum_type]
      simp [uw, Equiv.sumArrowEquivProdArrow]
    simp only [h5]
    have h6 : ∀ e : Fin G → Bool, (1 / 2 : ℝ) ^ n * pwt (nwt δ) e *
        (uS ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin G) Bool).symm (x, e)) *
          sgn (uW C ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin G) Bool).symm (x, e)) C.outWire)) =
        spinSum x / 2 ^ n * (2 * (pwt (nwt δ) e * if evalWire C x e C.outWire.1 C.outWire.2 then 1 else 0) -
          pwt (nwt δ) e) := by
      intro e
      have a1 : uS ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin G) Bool).symm (x, e)) = spinSum x := rfl
      have a2 : uW C ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin G) Bool).symm (x, e)) C.outWire =
          evalWire C x e C.outWire.1 C.outWire.2 := rfl
      rw [a1, a2, one_div, inv_pow]
      cases evalWire C x e C.outWire.1 C.outWire.2 <;> simp [sgn] <;> ring
    simp only [h6]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pwt (nwt_sum δ (G := G)),
      ← circuitOutputProb_eq]
    ring
  rw [e1, e2] at hb
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hb
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
