import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Permutation trees with uniformly small lists

A family `w : ι → (Fin m → X)` of slice words is arranged along a tree with `B` levels.  Every
node applies its own coordinate permutation to all the slice words of its children.  Two leaves
that part at a node therefore see the *same* permutation there, which keeps any pairwise
separation of the words `w a`; the slices below the node are permuted independently.  An
exponential-moment recursion over the levels bounds the number of leaves compatible with every
output word at once.
-/

open scoped BigOperators
open Classical

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

universe u

variable {ι : Type u} [Fintype ι] {X Y : Type*} {m : ℕ}

/-- Number of leaves all of whose slices are compatible with the received slices. -/
noncomputable def hits {B : ℕ} (D : (Fin m → Y) → (Fin m → X) → Prop)
    (C : (Fin B → ι) → Fin B → Fin m → X) (y : Fin B → Fin m → Y) : ℝ :=
  ∑ l, ∏ t, if D (y t) (C l t) then (1 : ℝ) else 0

lemma hits_nonneg {B : ℕ} (D : (Fin m → Y) → (Fin m → X) → Prop)
    (C : (Fin B → ι) → Fin B → Fin m → X) (y : Fin B → Fin m → Y) : 0 ≤ hits D C y :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

lemma pow_interp {φ : ℝ} (hφ : 1 ≤ φ) {Z K : ℕ} (hK : 0 < K) (hZ : Z ≤ K) :
    φ ^ Z ≤ 1 + (Z : ℝ) / K * (φ ^ K - 1) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : 1 ≤ φ ^ K := one_le_pow₀ hφ
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := φ ^ K - 1) (by linarith)
    (p := (Z : ℝ) / K) (by positivity) (by rw [div_le_one hK']; exact_mod_cast hZ)
  have h2 : (1 + (φ ^ K - 1)) ^ ((Z : ℝ) / K) = φ ^ Z := by
    rw [add_sub_cancel, ← Real.rpow_natCast φ K, ← Real.rpow_mul (by linarith),
      mul_div_cancel₀ _ hK'.ne', Real.rpow_natCast]
  rwa [h2] at h

lemma level_growth {x z : ℝ} {K B0 : ℕ} (hx0 : 0 ≤ x) (hxz : x ≤ 2 * z) (hK : 0 < K)
    (hB : 0 < B0) (hz : 4 * K * B0 * z ≤ 1) :
    ((1 + x) ^ K - 1) / K ≤ x + z / B0 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hB' : (1 : ℝ) ≤ B0 := by exact_mod_cast hB
  have hz0 : 0 ≤ z := by linarith
  have hKz : 4 * (K : ℝ) * z ≤ 1 := by
    refine le_trans ?_ hz
    nlinarith [mul_nonneg hK'.le hz0]
  have hKx : (K : ℝ) * x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hxz hK'.le]
  have hKx0 : 0 ≤ (K : ℝ) * x := by positivity
  have h1 : (1 + x) ^ K ≤ Real.exp (K * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) K
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (by rw [abs_of_nonneg hKx0]; exact hKx : |(K : ℝ) * x| ≤ 1))).2
  have h3 : (K : ℝ) * x ^ 2 ≤ z / B0 := by
    rw [le_div_iff₀ (by linarith)]
    have h4 : x ^ 2 ≤ (2 * z) ^ 2 := pow_le_pow_left₀ hx0 hxz 2
    calc (K : ℝ) * x ^ 2 * B0 ≤ K * (2 * z) ^ 2 * B0 := by gcongr
      _ = (4 * K * B0 * z) * z := by ring
      _ ≤ 1 * z := by gcongr
      _ = z := one_mul z
  rw [div_le_iff₀ hK']
  nlinarith [mul_le_mul_of_nonneg_left h3 hK'.le]

/-- The child word list of a node with permutation `σ` and sub-trees `g a`. -/
def nodeCode {B : ℕ} (w : ι → Fin m → X) (σ : Equiv.Perm (Fin m))
    (c : ι → (Fin B → ι) → Fin B → Fin m → X) : (Fin (B + 1) → ι) → Fin (B + 1) → Fin m → X :=
  fun l => Fin.cons (α := fun _ => Fin m → X) (w (l 0) ∘ σ) (c (l 0) (Fin.tail l))

lemma hits_nodeCode {B : ℕ} (D : (Fin m → Y) → (Fin m → X) → Prop) (w : ι → Fin m → X)
    (σ : Equiv.Perm (Fin m)) (c : ι → (Fin B → ι) → Fin B → Fin m → X)
    (y : Fin (B + 1) → Fin m → Y) :
    hits D (nodeCode w σ c) y =
      ∑ a, (if D (y 0) (w a ∘ σ) then (1 : ℝ) else 0) * hits D (c a) (Fin.tail y) := by
  unfold hits
  rw [← (Fin.consEquiv (fun _ : Fin (B + 1) => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.prod_univ_succ]
  simp [nodeCode, Fin.consEquiv, Fin.tail]
  rfl

/-- The random tree: structure and exponential moment. -/
theorem tree_ensemble (w : ι → Fin m → X) (D : (Fin m → Y) → (Fin m → X) → Prop)
    [Nonempty ι]
    (hhit : ∀ a y, ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => D y (w a ∘ σ)).card : ℝ) *
      Fintype.card ι ≤ Fintype.card (Equiv.Perm (Fin m)))
    {z : ℝ} (hz0 : 0 ≤ z) {B0 : ℕ} (hB0 : 0 < B0)
    (hz : 4 * (Fintype.card ι : ℝ) * B0 * z ≤ 1) :
    ∀ B ≤ B0, ∃ (Ω : Type u) (_ : Fintype Ω) (_ : Nonempty Ω)
      (C : Ω → (Fin B → ι) → Fin B → Fin m → X),
      (∀ ω l t, ∃ a, ∃ σ : Equiv.Perm (Fin m), C ω l t = w a ∘ σ) ∧
      (∀ ω l l', l ≠ l' → ∃ t a a', ∃ σ : Equiv.Perm (Fin m), a ≠ a' ∧
        C ω l t = w a ∘ σ ∧ C ω l' t = w a' ∘ σ) ∧
      (∀ y, ∑ ω, Real.exp (Real.log (1 + z) * hits D (C ω) y) ≤
        Fintype.card Ω * (1 + z * (1 + (B : ℝ) / B0))) := by
  have hB0' : (0 : ℝ) < B0 := by exact_mod_cast hB0
  have hK : 0 < Fintype.card ι := Fintype.card_pos
  have hK' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hK
  set lam := Real.log (1 + z) with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  intro B
  induction B with
  | zero =>
    intro _
    refine ⟨PUnit, inferInstance, inferInstance, fun _ _ t => t.elim0, fun _ _ t => t.elim0,
      fun _ l l' h => absurd (Subsingleton.elim l l') h, fun y => ?_⟩
    simp only [hits, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Fintype.card_punit, Nat.cast_one, one_mul, Nat.cast_zero,
      zero_div, add_zero]
    rw [hlam, Real.exp_log (by linarith)]
  | succ B ih =>
    intro hB
    obtain ⟨Ω, _, _, C, h1, h2, h3⟩ := ih (by omega)
    refine ⟨Equiv.Perm (Fin m) × (ι → Ω), inferInstance, inferInstance,
      fun ω => nodeCode w ω.1 fun a => C (ω.2 a), ?_, ?_, ?_⟩
    · intro ω l t
      refine Fin.cases ?_ (fun t => ?_) t
      · exact ⟨l 0, ω.1, by simp [nodeCode]⟩
      · obtain ⟨a, σ, h⟩ := h1 (ω.2 (l 0)) (Fin.tail l) t
        exact ⟨a, σ, by simpa [nodeCode] using h⟩
    · intro ω l l' hne
      by_cases h0 : l 0 = l' 0
      · have ht : Fin.tail l ≠ Fin.tail l' := by
          intro h
          apply hne
          rw [← Fin.cons_self_tail l, ← Fin.cons_self_tail l', h0, h]
        obtain ⟨t, a, a', σ, haa, e1, e2⟩ := h2 (ω.2 (l 0)) _ _ ht
        refine ⟨t.succ, a, a', σ, haa, by simpa [nodeCode] using e1, ?_⟩
        simpa [nodeCode, ← h0] using e2
      · exact ⟨0, l 0, l' 0, ω.1, h0, by simp [nodeCode], by simp [nodeCode]⟩
    · intro y
      set x := z * (1 + (B : ℝ) / B0) with hx
      have hBle : (B : ℝ) / B0 ≤ 1 := by
        rw [div_le_one hB0']; exact_mod_cast (by omega : B ≤ B0)
      have hx0 : 0 ≤ x := by positivity
      have hx2 : x ≤ 2 * z := by rw [hx]; nlinarith
      have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
      let hit : Equiv.Perm (Fin m) → ι → Prop := fun σ a => D (y 0) (w a ∘ σ)
      let Zc : Equiv.Perm (Fin m) → ℕ := fun σ => (Finset.univ.filter fun a => hit σ a).card
      have hinner : ∀ σ, ∑ g : ι → Ω,
          Real.exp (lam * hits D (nodeCode w σ fun a => C (g a)) y) ≤
          (Fintype.card Ω : ℝ) ^ Fintype.card ι *
            (1 + (Zc σ : ℝ) / Fintype.card ι * ((1 + x) ^ Fintype.card ι - 1)) := by
        intro σ
        calc ∑ g : ι → Ω, Real.exp (lam * hits D (nodeCode w σ fun a => C (g a)) y)
            = ∑ g : ι → Ω, ∏ a, (if hit σ a then
                Real.exp (lam * hits D (C (g a)) (Fin.tail y)) else 1) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [hits_nodeCode, Finset.mul_sum, Real.exp_sum]
              refine Finset.prod_congr rfl fun a _ => ?_
              by_cases h : D (y 0) (w a ∘ σ) <;> simp [hit, h]
          _ = ∏ a, ∑ ω, (if hit σ a then
                Real.exp (lam * hits D (C ω) (Fin.tail y)) else 1) := by
              rw [Fintype.prod_sum]
          _ ≤ ∏ a, ((Fintype.card Ω : ℝ) * (if hit σ a then 1 + x else 1)) := by
              refine Finset.prod_le_prod₀ (fun a _ => Finset.sum_nonneg fun ω _ => by
                split_ifs <;> positivity) fun a _ => ?_
              by_cases h : hit σ a
              · simp only [h, ite_true]; exact h3 (Fin.tail y)
              · simp [h]
          _ = (Fintype.card Ω : ℝ) ^ Fintype.card ι * (1 + x) ^ Zc σ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_interp (by linarith) hK (Finset.card_le_univ _)
      have hZ : ∑ σ, (Zc σ : ℝ) ≤ Fintype.card (Equiv.Perm (Fin m)) := by
        have hswap : ∑ σ, (Zc σ : ℝ) = ∑ a : ι,
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => hit σ a).card : ℝ) := by
          simp only [Zc, Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_comm
        rw [hswap]
        calc _ ≤ ∑ _a : ι, (Fintype.card (Equiv.Perm (Fin m)) : ℝ) / Fintype.card ι :=
              Finset.sum_le_sum fun a _ => by rw [le_div_iff₀ hK']; exact hhit a (y 0)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; field_simp
      have hgrow := level_growth hx0 hx2 hK hB0 hz
      have hpow1 : 0 ≤ (1 + x) ^ Fintype.card ι - 1 := by
        linarith [one_le_pow₀ (n := Fintype.card ι) (by linarith : 1 ≤ 1 + x)]
      rw [Fintype.sum_prod_type]
      calc _ ≤ ∑ σ, (Fintype.card Ω : ℝ) ^ Fintype.card ι *
            (1 + (Zc σ : ℝ) / Fintype.card ι * ((1 + x) ^ Fintype.card ι - 1)) :=
            Finset.sum_le_sum fun σ _ => hinner σ
        _ = (Fintype.card Ω : ℝ) ^ Fintype.card ι * (Fintype.card (Equiv.Perm (Fin m)) +
              (∑ σ, (Zc σ : ℝ)) * (((1 + x) ^ Fintype.card ι - 1) / Fintype.card ι)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const,
              nsmul_eq_mul, mul_one, Finset.card_univ]
            congr 2
            exact Finset.sum_congr rfl fun σ _ => by ring
        _ ≤ (Fintype.card Ω : ℝ) ^ Fintype.card ι * (Fintype.card (Equiv.Perm (Fin m)) +
              Fintype.card (Equiv.Perm (Fin m)) * (x + z / B0)) := by
            gcongr
        _ = _ := by
            rw [Fintype.card_prod, Fintype.card_fun, hx]
            push_cast
            ring

/-- One permutation tree whose lists are small for every received word. -/
theorem tree_code [Fintype Y] [Nonempty Y] [Nonempty ι] (w : ι → Fin m → X)
    (D : (Fin m → Y) → (Fin m → X) → Prop)
    (hhit : ∀ a y, ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => D y (w a ∘ σ)).card : ℝ) *
      Fintype.card ι ≤ Fintype.card (Equiv.Perm (Fin m)))
    {B : ℕ} (hB : 0 < B) :
    ∃ C : (Fin B → ι) → Fin B → Fin m → X,
      (∀ l t, ∃ a, ∃ σ : Equiv.Perm (Fin m), C l t = w a ∘ σ) ∧
      (∀ l l', l ≠ l' → ∃ t a a', ∃ σ : Equiv.Perm (Fin m), a ≠ a' ∧
        C l t = w a ∘ σ ∧ C l' t = w a' ∘ σ) ∧
      (∀ y, hits D C y ≤ 8 * Fintype.card ι * B * (1 + B * m * Real.log (Fintype.card Y))) := by
  have hK' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Y)
  set z : ℝ := 1 / (4 * Fintype.card ι * B) with hz
  have hz0 : 0 < z := by positivity
  have hzB : 4 * (Fintype.card ι : ℝ) * B * z ≤ 1 := by rw [hz]; field_simp; exact le_refl _
  have hz1 : z ≤ 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    rw [hz, div_le_one (by positivity)]; nlinarith
  obtain ⟨Ω, _, _, C, h1, h2, h3⟩ := tree_ensemble w D hhit hz0.le hB hzB B le_rfl
  set lam := Real.log (1 + z) with hlam
  have hlamz : z / 2 ≤ lam := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + z)
    refine le_trans ?_ this
    rw [div_le_iff₀ two_pos]
    have h : (1 + z)⁻¹ * (1 + z) = 1 := inv_mul_cancel₀ (by linarith)
    have hi : 0 < (1 + z)⁻¹ := by positivity
    nlinarith
  have hsum : ∑ ω, ∑ y : Fin B → Fin m → Y, Real.exp (lam * hits D (C ω) y) ≤
      ∑ _ω : Ω, (Fintype.card (Fin B → Fin m → Y) : ℝ) * (1 + 2 * z) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _y : Fin B → Fin m → Y, (Fintype.card Ω : ℝ) * (1 + 2 * z) :=
          Finset.sum_le_sum fun y _ => (h3 y).trans (by
            rw [div_self hB'.ne']; exact le_of_eq (by ring))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨C ω, h1 ω, h2 ω, fun y => ?_⟩
  have hle : Real.exp (lam * hits D (C ω) y) ≤ (Fintype.card (Fin B → Fin m → Y) : ℝ) * (1 + 2 * z) :=
    (Finset.single_le_sum (f := fun y => Real.exp (lam * hits D (C ω) y))
      (fun _ _ => (Real.exp_nonneg _)) (Finset.mem_univ y)).trans hω
  have hcard : (Fintype.card (Fin B → Fin m → Y) : ℝ) = (Fintype.card Y : ℝ) ^ (B * m) := by
    simp [mul_comm B m, pow_mul]
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp, hcard, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have h5 : Real.log (1 + 2 * z) ≤ 1 := by
    have h6 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * z)
    have : (4 : ℝ) * 1 * 1 * z ≤ 4 * Fintype.card ι * B * z := by
      have : (1 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
      have : (1 : ℝ) ≤ B := by exact_mod_cast hB
      gcongr
    linarith
  have h7 : z / 2 * hits D (C ω) y ≤ 1 + B * m * Real.log (Fintype.card Y) := by
    refine (mul_le_mul_of_nonneg_right hlamz (hits_nonneg _ _ _)).trans (hlog.trans ?_)
    push_cast; linarith
  calc hits D (C ω) y = (8 * Fintype.card ι * B) * (z / 2 * hits D (C ω) y) := by
        rw [hz]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
