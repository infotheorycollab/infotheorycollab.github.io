import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CircuitBounds

/-!
# Mixture Representations and KL-SDPI

A binary-output channel whose output spin is a convex mixture of damped deterministic spins
satisfies the subset mutual-information inequality with coefficients `p_i² / s_i`. This is the
common principle behind the one-layer and two-layer majority identities.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

lemma lmi_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (m : α → β → γ → ℝ) :
    lmi (fun a (p : γ × β) => m a p.2 p.1) = lmi (fun a (p : β × γ) => m a p.1 p.2) := by
  unfold lmi
  have h1 : ∀ g : β × γ → ℝ, ∑ p : γ × β, g (p.2, p.1) = ∑ p : β × γ, g p := fun g =>
    (Equiv.prodComm γ β).sum_comp g
  have e1 : ∀ a, ∑ b : γ × β, m a b.2 b.1 = ∑ b : β × γ, m a b.1 b.2 := fun a =>
    h1 (fun p => m a p.1 p.2)
  have e2 : ∀ a, ∑ b : γ × β, m a b.2 b.1 * Real.log (m a b.2 b.1) =
      ∑ b : β × γ, m a b.1 b.2 * Real.log (m a b.1 b.2) := fun a =>
    h1 (fun p => m a p.1 p.2 * Real.log (m a p.1 p.2))
  have e3 : ∑ b : γ × β, (∑ a, m a b.2 b.1) * Real.log (∑ a, m a b.2 b.1) =
      ∑ b : β × γ, (∑ a, m a b.1 b.2) * Real.log (∑ a, m a b.1 b.2) :=
    h1 (fun p => (∑ a, m a p.1 p.2) * Real.log (∑ a, m a p.1 p.2))
  simp only [e1, e2, e3]

/-- Revealing the mixture index: `I(X; V) ≤ I(X; W) + ∑_w I(X; V, W = w)`. -/
lemma lmi_sum_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (m : α → β → γ → ℝ)
    (hm : ∀ a b c, 0 ≤ m a b c) :
    lmi (fun a c => ∑ b, m a b c) ≤ lmi (fun a b => ∑ c, m a b c) + ∑ b, lmi (fun a c => m a b c) := by
  have h1 := lmi_chain m
  have h2 := lmi_chain (fun a c b => m a b c)
  rw [← h1, ← lmi_swap m, h2]
  have : 0 ≤ ∑ c, lmi (fun a b => m a b c) :=
    Finset.sum_nonneg (fun c _ => lmi_nonneg _ (fun a b => hm a b c))
  linarith

lemma lmi_product {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) : lmi (fun a b => p a * q b) = 0 := by
  have key : ∀ x y : ℝ, x * y * Real.log (x * y) = y * (x * Real.log x) + x * (y * Real.log y) := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [Real.log_mul hx hy]; ring
  have a1 : ∀ a, ∑ b, p a * q b = p a := fun a => by rw [← Finset.mul_sum, hq, mul_one]
  have a2 : ∀ b, ∑ a, p a * q b = q b := fun b => by rw [← Finset.sum_mul, hp, one_mul]
  unfold lmi
  simp only [a1, a2, key, hp, Real.log_one, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hq, ← Finset.sum_mul, hp]; ring

/-- **Convexity of mutual information in the channel**, for a finite mixture. -/
theorem miNats_mixture_le {X 𝒴 𝒱 J : Type*} [Fintype X] [Fintype 𝒴] [Fintype 𝒱] [Fintype J]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (T : Channel 𝒴 𝒱)
    (Tj : J → Channel 𝒴 𝒱) (hT : ∀ y v, (T y).pmf v = ∑ j, w j * (Tj j y).pmf v)
    (Q : ProbDist (X × 𝒴)) :
    miNats (jointWithChannel Q T) ≤ ∑ j, w j * miNats (jointWithChannel Q (Tj j)) := by
  set m : X → J → 𝒱 → ℝ := fun a j v => w j * (jointWithChannel Q (Tj j)).pmf (a, v) with hm
  have hm0 : ∀ a j v, 0 ≤ m a j v := fun a j v =>
    mul_nonneg (hw j) ((jointWithChannel Q (Tj j)).nonneg _)
  have h := lmi_sum_le m hm0
  have e1 : miNats (jointWithChannel Q T) = lmi (fun a v => ∑ j, m a j v) := by
    rw [miNats_eq_lmi]; congr 1; funext a v
    simp only [hm, jointWithChannel, hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro u _; ring
  have e2 : lmi (fun a j => ∑ v, m a j v) = 0 := by
    have : (fun a j => ∑ v, m a j v) = fun a j => Q.fst.pmf a * w j := by
      funext a j
      simp only [hm]
      rw [← Finset.mul_sum, mul_comm]
      congr 1
      have := congrArg (fun P => P.pmf a) (jointWithChannel_fst Q (Tj j))
      exact this
    rw [this]; exact lmi_product _ _ Q.fst.sum_one hw1
  have e3 : ∀ j, lmi (fun a v => m a j v) = w j * miNats (jointWithChannel Q (Tj j)) := by
    intro j
    rw [miNats_eq_lmi]
    rcases (hw j).lt_or_eq with h0 | h0
    · exact lmi_smul _ h0
    · simp only [hm, ← h0, zero_mul]; exact lmi_zero
  rw [e1]
  refine h.trans (le_of_eq ?_)
  rw [e2, zero_add]
  exact Finset.sum_congr rfl (fun j _ => e3 j)

lemma jointWithChannel_comp {X 𝒴 𝒵 𝒱 : Type*} [Fintype X] [Fintype 𝒴] [Fintype 𝒵] [Fintype 𝒱]
    (Q : ProbDist (X × 𝒴)) (g : 𝒴 → 𝒵) (T : Channel 𝒵 𝒱) :
    jointWithChannel Q (fun y => T (g y)) =
      jointWithChannel (Q.map (fun xy => (xy.1, g xy.2))) T := by
  classical
  apply probDist_ext; rintro ⟨a, v⟩
  simp only [jointWithChannel]
  have h : ∀ z, (Q.map (fun xy => (xy.1, g xy.2))).pmf (a, z) =
      ∑ y, if g y = z then Q.pmf (a, y) else 0 := by
    intro z
    rw [map_pmf, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro y _
      by_cases hy : g y = z <;> simp [hy]
    · intro a' _ ha; apply Finset.sum_eq_zero; intro y _
      rw [if_neg]; intro hh; exact ha (congrArg Prod.fst hh)
    · intro hh; exact absurd (Finset.mem_univ _) hh
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_eq_single (g y)]
  · simp
  · intro z _ hz; rw [if_neg (Ne.symm hz), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- The spin of a bit: `true ↦ 1`, `false ↦ -1`. -/
def sp (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sp_true : sp true = 1 := rfl
@[simp] lemma sp_false : sp false = -1 := rfl

lemma sp_xor (a b : Bool) : sp (xor a b) = -(sp a * sp b) := by cases a <;> cases b <;> simp [sp]

lemma sp_not (a : Bool) : sp (!a) = -sp a := by cases a <;> simp [sp]

lemma sp_sq (a : Bool) : sp a * sp a = 1 := by cases a <;> simp [sp]

/-- Expected output spin of a binary-output channel. -/
def bias {𝒴 : Type*} [Fintype 𝒴] (T : Channel 𝒴 Bool) (y : 𝒴) : ℝ := 2 * (T y).pmf true - 1

lemma pmf_false_eq (P : ProbDist Bool) : P.pmf false = 1 - P.pmf true := by
  have := P.sum_one; rw [Fintype.sum_bool] at this; linarith

/-- **Mixture KL-SDPI.** If the output spin of `T` is `∑_i p_i F_i(y)` with deterministic spins
`F_i` that are functions of `f_i(y)`, and `0 ≤ p_i ≤ s_i`, `∑ s_i = 1`, then
`I(X; T(Y)) ≤ ∑_i (p_i² / s_i) I(X; f_i(Y))`. -/
theorem familySdpi_of_mixture {𝒴 ι : Type} [Fintype 𝒴] [Fintype ι] {𝒲 : ι → Type}
    [∀ i, Fintype (𝒲 i)] (T : Channel 𝒴 Bool) (p s : ι → ℝ) (F : ι → 𝒴 → Bool)
    (f : (i : ι) → 𝒴 → 𝒲 i) (hF : ∀ i y y', f i y = f i y' → F i y = F i y')
    (hp : ∀ i, 0 ≤ p i) (hps : ∀ i, p i ≤ s i) (hs : ∑ i, s i = 1)
    (hbias : ∀ y, bias T y = ∑ i, p i * sp (F i y)) :
    FamilySdpi T (fun i => p i ^ 2 / s i) f := by
  intro X _ Q
  have hs0 : ∀ i, 0 ≤ s i := fun i => (hp i).trans (hps i)
  have hr0 : ∀ i, 0 ≤ p i / s i := fun i => div_nonneg (hp i) (hs0 i)
  have hr1 : ∀ i, p i / s i ≤ 1 := fun i => div_le_one_of_le₀ (hps i) (hs0 i)
  have hd0 : ∀ i, 0 ≤ (1 - p i / s i) / 2 := fun i => by linarith [hr1 i]
  have hd1 : ∀ i, (1 - p i / s i) / 2 ≤ 1 / 2 := fun i => by linarith [hr0 i]
  let Tj : ι → Channel 𝒴 Bool := fun i y =>
    bscChannel ((1 - p i / s i) / 2) (hd0 i) (by linarith [hd1 i]) (F i y)
  have hmul : ∀ i, s i * (p i / s i) = p i := fun i => by
    by_cases h : s i = 0
    · have := hps i; have := hp i; rw [h] at *; rw [zero_mul]; linarith
    · field_simp
  have hTt : ∀ i y, (Tj i y).pmf true = (1 + p i / s i * sp (F i y)) / 2 := fun i y => by
    simp only [Tj, bscChannel, ProbDist.bernoulli]
    cases F i y <;> simp [sp] <;> ring
  have hmixt : ∀ y, (T y).pmf true = ∑ i, s i * (Tj i y).pmf true := fun y => by
    have h1 := hbias y
    have h2 : ∑ i, s i * (Tj i y).pmf true = (∑ i, s i) / 2 + (∑ i, p i * sp (F i y)) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hTt]
      have := hmul i
      calc s i * ((1 + p i / s i * sp (F i y)) / 2)
          = s i / 2 + (s i * (p i / s i)) * sp (F i y) / 2 := by ring
        _ = _ := by rw [this]
    rw [h2, hs, ← h1]; unfold bias; ring
  have hmix : ∀ y v, (T y).pmf v = ∑ i, s i * (Tj i y).pmf v := fun y v => by
    cases v
    · rw [pmf_false_eq, hmixt y]
      simp_rw [pmf_false_eq, mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hs]
    · exact hmixt y
  refine (miNats_mixture_le s hs0 hs T Tj hmix Q).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : miNats (jointWithChannel Q (Tj i)) ≤
      (p i / s i) ^ 2 * miNats (Q.map (fun xy => (xy.1, f i xy.2))) := by
    have e : jointWithChannel Q (Tj i) = jointWithChannel (Q.map (fun xy => (xy.1, F i xy.2)))
        (bscChannel ((1 - p i / s i) / 2) (hd0 i) (by linarith [hd1 i])) :=
      jointWithChannel_comp Q (F i) _
    rw [e]
    refine (bsc_kl_sdpi (hd0 i) (hd1 i) _).trans ?_
    rw [show 1 - 2 * ((1 - p i / s i) / 2) = p i / s i by ring]
    exact mul_le_mul_of_nonneg_left (miRV_mono Q (fun xy => xy.1) (Z := fun xy => F i xy.2)
      (Z' := fun xy => f i xy.2) (fun ω ω' h => hF i _ _ h)) (sq_nonneg _)
  calc _ ≤ s i * ((p i / s i) ^ 2 * miNats (Q.map (fun xy => (xy.1, f i xy.2)))) :=
        mul_le_mul_of_nonneg_left h1 (hs0 i)
    _ = _ := by
        have : s i * (p i / s i) ^ 2 = p i ^ 2 / s i := by
          by_cases h : s i = 0
          · simp [h]
          · field_simp
        rw [← mul_assoc, this]

/-- Collecting equal subsets: a subset inequality indexed by a family `A i` of subsets is one
indexed by all subsets. -/
lemma FamilySdpi.collect {K : ℕ} {𝒱 ι : Type} [Fintype 𝒱] [Fintype ι]
    {T : Channel (Fin K → Bool) 𝒱} {α : ι → ℝ} (A : ι → Finset (Fin K))
    (h : FamilySdpi T α (fun i => restrictTuple (U := fun _ : Fin K => Bool) (A i))) :
    FamilySdpi T (fun S => ∑ i, if A i = S then α i else 0)
      (fun S => restrictTuple (U := fun _ : Fin K => Bool) S) := by
  intro X _ Q
  refine (h X Q).trans (le_of_eq ?_)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single (A i)]
  · rw [if_pos rfl]
  · intro S _ hS; rw [if_neg (Ne.symm hS), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

lemma sum_collect {K : ℕ} {ι : Type} [Fintype ι] (α : ι → ℝ) (A : ι → Finset (Fin K))
    (g : Finset (Fin K) → ℝ) :
    ∑ S, (∑ i, if A i = S then α i else 0) * g S = ∑ i, α i * g (A i) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single (A i)]
  · rw [if_pos rfl]
  · intro S _ hS; rw [if_neg (Ne.symm hS), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-! ## Majority-type gates -/

/-- A majority-type gate: `MAJ_3` with input and output negations. -/
def IsMaj (φ : (Fin 3 → Bool) → Bool) : Prop :=
  ∃ (a : Fin 3 → Bool) (b : Bool), ∀ u, φ u = xor (maj3Fn (fun j => xor (u j) (a j))) b

lemma sp_maj3 (u : Fin 3 → Bool) :
    sp (maj3Fn u) = (sp (u 0) + sp (u 1) + sp (u 2) - sp (u 0) * sp (u 1) * sp (u 2)) / 2 := by
  unfold maj3Fn sp
  rcases Bool.eq_false_or_eq_true (u 0) with h0 | h0 <;>
  rcases Bool.eq_false_or_eq_true (u 1) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (u 2) with h2 | h2 <;>
  simp [h0, h1, h2] <;> norm_num

lemma maj3Fn_perm : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → Bool),
    maj3Fn (fun j => w (σ j)) = maj3Fn w := by decide +kernel

lemma isMaj_iff {φ : (Fin 3 → Bool) → Bool} : IsMaj φ ↔ φ ∈ maj3Class := by
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨1, a, b, h⟩
  · rintro ⟨σ, a, b, h⟩
    refine ⟨fun j => a (σ.symm j), b, fun u => ?_⟩
    have e : maj3Fn (fun j => xor (u (σ j)) (a j)) = maj3Fn (fun k => xor (u k) (a (σ.symm k))) := by
      rw [← maj3Fn_perm σ (fun k => xor (u k) (a (σ.symm k)))]
      simp
    rw [h, e]

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
