import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset

/-!
# Lemma 1: Explicit Interior Ball and Shadow Property of `K_m`

Proves Lemma 1 (`lem:interior-shadow`) of *Secure Network Coding for General Wiretap Collections*:
1. `InAlmostEntropicCone m` is a closed convex cone containing every `r_S` (`S ≠ ∅`).
2. Cancellation of the `v([m])` term in Möbius inversion sharpens the interior ball radius
   from `2^{-(m+1)}` to exact `η_m = 2^{-m}`:
   `∀ A, |v A - u₀ A| ≤ 2^{-m}` (with `v ∅ = 0`) implies `v ∈ cone{r_S} ⊆ K_m`.
3. Shadow property: for any `x` (with `x ∅ = 0`) and `s > 0`, if
   `y = (x + s u₀) / (1 + s) ∉ K_m`, then `B_∞(x, s · 2^{-m}) ∩ K_m = ∅`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### 0. Self-contained Möbius inversion on the Boolean lattice -/

/-- `r S A = 1` iff `A ∩ S ≠ ∅` (entropy vector of one uniform bit shared by `S`). -/
noncomputable def r {m : ℕ} (S A : Finset (Fin m)) : ℝ :=
  if (A ∩ S).Nonempty then 1 else 0

/-- `phi u B = u(univ) - u(univ \ B)`. -/
def phi {m : ℕ} (u : Finset (Fin m) → ℝ) (B : Finset (Fin m)) : ℝ :=
  u Finset.univ - u (Finset.univ \ B)

/-- Möbius coefficients `λ_S(u) = ∑_{B ⊆ S} (-1)^{|S \ B|} φ_u(B)`. -/
def lam {m : ℕ} (u : Finset (Fin m) → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * phi u B

/-- Centre `u₀(A) = 2^m - 2^{m - |A|} = ∑_{S ≠ ∅} r_S(A)`. -/
def u₀ {m : ℕ} (A : Finset (Fin m)) : ℝ :=
  (2 : ℝ) ^ m - (2 : ℝ) ^ (Finset.univ \ A).card

private lemma alt_sum_powerset {m : ℕ} (X : Finset (Fin m)) :
    ∑ C ∈ X.powerset, (-1 : ℝ) ^ C.card = if X = ∅ then 1 else 0 := by
  have := Finset.sum_powerset_neg_one_pow_card (x := X)
  have h := congrArg (fun z : ℤ => (z : ℝ)) this
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [h]; split_ifs <;> simp

private lemma inner_sum {m : ℕ} {B T : Finset (Fin m)} (h : B ⊆ T) :
    ∑ S ∈ T.powerset.filter (fun S => B ⊆ S), (-1 : ℝ) ^ (S \ B).card =
      if B = T then 1 else 0 := by
  have hbij : ∑ S ∈ T.powerset.filter (fun S => B ⊆ S), (-1 : ℝ) ^ (S \ B).card =
      ∑ C ∈ (T \ B).powerset, (-1 : ℝ) ^ C.card := by
    refine Finset.sum_nbij' (fun S => S \ B) (fun C => B ∪ C) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro C hC
      simp only [mem_filter, mem_powerset] at hC ⊢
      exact ⟨union_subset h (hC.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro C hC
      simp only [mem_powerset] at hC
      show (B ∪ C) \ B = C
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hC disjoint_sdiff_self_left)
    · intro S _; rfl
  rw [hbij, alt_sum_powerset]
  have : (T \ B = ∅) ↔ B = T := by
    constructor
    · intro he; exact Subset.antisymm h (sdiff_eq_empty_iff_subset.mp he)
    · intro he; rw [he, sdiff_self]; rfl
  simp only [this]

private lemma moebius {m : ℕ} (φ : Finset (Fin m) → ℝ) (T : Finset (Fin m)) :
    ∑ S ∈ T.powerset, ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * φ B = φ T := by
  rw [Finset.sum_comm' (t' := T.powerset) (s' := fun B => T.powerset.filter (fun S => B ⊆ S))]
  · have : ∀ B ∈ T.powerset,
        ∑ S ∈ T.powerset.filter (fun S => B ⊆ S), (-1 : ℝ) ^ (S \ B).card * φ B =
          if B = T then φ T else 0 := by
      intro B hB
      rw [← Finset.sum_mul, inner_sum (mem_powerset.mp hB)]
      split_ifs with hBT
      · rw [hBT, one_mul]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' T.powerset T]
    simp
  · intro S B
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩

private lemma r_eq {m : ℕ} (S A : Finset (Fin m)) :
    r S A = 1 - if S ⊆ Finset.univ \ A then 1 else 0 := by
  unfold r
  have : (A ∩ S).Nonempty ↔ ¬ S ⊆ Finset.univ \ A := by
    rw [← not_iff_not, not_nonempty_iff_eq_empty, not_not, subset_sdiff]
    simp [disjoint_iff_inter_eq_empty, inter_comm]
  by_cases h : S ⊆ Finset.univ \ A
  · have : ¬ (A ∩ S).Nonempty := by rw [this]; simpa using h
    simp [this, h]
  · have : (A ∩ S).Nonempty := by rw [this]; exact h
    simp [this, h]

private lemma rep {m : ℕ} (u : Finset (Fin m) → ℝ) (h0 : u ∅ = 0) (A : Finset (Fin m)) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, lam u S * r S A = u A := by
  simp_rw [r_eq, mul_sub, mul_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hf : (Finset.univ : Finset (Fin m)).powerset.filter (fun S => S ⊆ Finset.univ \ A) =
      (Finset.univ \ A).powerset := by ext S; simp
  rw [hf]
  unfold lam
  rw [moebius (phi u) Finset.univ, moebius (phi u) (Finset.univ \ A)]
  unfold phi
  simp [h0, sdiff_sdiff_right_self]

private lemma phi_u₀ {m : ℕ} (B : Finset (Fin m)) : phi u₀ B = 2 ^ B.card - 1 := by
  unfold phi u₀
  simp [sdiff_sdiff_right_self]

private lemma lam_u₀ {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty) : lam u₀ S = 1 := by
  unfold lam
  simp_rw [phi_u₀, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib]
  have hA : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * 2 ^ B.card = 1 := by
    have := Finset.prod_add (fun _ : Fin m => (2 : ℝ)) (fun _ => (-1 : ℝ)) S
    simp only [prod_const] at this
    rw [show (2 : ℝ) + -1 = 1 by norm_num, one_pow] at this
    exact (Finset.sum_congr rfl (fun B _ => mul_comm _ _)).trans this.symm
  have hB : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card = 0 := by
    have := Finset.prod_add (fun _ : Fin m => (1 : ℝ)) (fun _ => (-1 : ℝ)) S
    simp only [prod_const, one_pow, one_mul] at this
    rw [show (1 : ℝ) + -1 = 0 by norm_num, zero_pow (card_ne_zero.mpr hS)] at this
    rw [← this]
  rw [hA, hB, sub_zero]

/-! ### 1. `K_m = InAlmostEntropicCone m` is a closed convex cone containing `r_S` -/

/-- `r_S(A) = 1` if `A ∩ S ≠ ∅` else `0` is an entropic vector in `Γ*_m`. -/
theorem r_isEntropic (m : ℕ) (S : Finset (Fin m)) :
    IsEntropicVector m (r S) := by
  let f : Bool → (Fin m → Fin 2) := fun b i =>
    if i ∈ S then (if b then ⟨1, by omega⟩ else ⟨0, by omega⟩) else ⟨0, by omega⟩
  let P : ProbDist (Fin m → Fin 2) := ProbDist.uniform.map f
  refine ⟨2, P, fun A => ?_⟩
  unfold subsetEntropyVec r
  have hcomp : P.map (fun x (i : A) => x i.1) = ProbDist.uniform.map (fun b (i : A) => f b i.1) := by
    apply probDist_ext; intro y
    simp only [P, ProbDist.map]
    trans (∑ x : Fin m → Fin 2, ∑ b : Bool,
        if (fun i : A => x i.1) = y ∧ f b = x then (ProbDist.uniform : ProbDist Bool).pmf b else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : (fun i : A => x i.1) = y
      · simp only [hx, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun b _ => by by_cases hb : f b = x <;> simp [hb]
      · simp only [hx, ↓reduceIte, false_and, Finset.sum_const_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (f b)]
    · by_cases h : (fun i : A => f b i.1) = y <;> simp [h]
    · intro x _ hx; rw [if_neg (fun h => hx h.2.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomp]
  by_cases hAS : (A ∩ S).Nonempty
  · simp only [hAS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := hAS
    have hiA : i₀ ∈ A := (Finset.mem_inter.mp hi₀).1
    have hiS : i₀ ∈ S := (Finset.mem_inter.mp hi₀).2
    have hinj : Function.Injective (fun b (i : A) => f b i.1) := by
      intro b₁ b₂ hEq
      have h0 := congr_fun hEq ⟨i₀, hiA⟩
      simp only [f, hiS, ↓reduceIte] at h0
      cases b₁ <;> cases b₂ <;> simp at h0 ⊢
    have hpmf_eq : ∀ b : Bool,
        (ProbDist.uniform.map (fun b (i : A) => f b i.1)).pmf (fun i : A => f b i.1) =
        (ProbDist.uniform : ProbDist Bool).pmf b := by
      intro b
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hinj.ne hb']
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hH2 : shannonEntropy (ProbDist.uniform.map (fun b (i : A) => f b i.1)) =
        shannonEntropy (ProbDist.uniform : ProbDist Bool) := by
      unfold shannonEntropy
      have hsub : ∑ y : { x // x ∈ A } → Fin 2,
          negPLogP ((ProbDist.uniform.map (fun b (i : A) => f b i.1)).pmf y) =
          ∑ y ∈ Finset.univ.image (fun b (i : A) => f b i.1),
            negPLogP ((ProbDist.uniform.map (fun b (i : A) => f b i.1)).pmf y) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        have hpmf : (ProbDist.uniform.map (fun b (i : A) => f b i.1)).pmf y = 0 := by
          simp only [ProbDist.map]
          refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs with h
          · exfalso; exact hy (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h⟩)
          · rfl
        rw [hpmf]; simp [negPLogP]
      rw [hsub, Finset.sum_image (fun b₁ _ b₂ _ h => hinj h)]
      refine Finset.sum_congr rfl fun b _ => by rw [hpmf_eq b]
    rw [hH2]
    unfold shannonEntropy ProbDist.uniform
    simp [negPLogP, log2, Fintype.card_bool]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
    norm_num
  · simp only [hAS, ↓reduceIte]
    have hconst : ∀ b : Bool, (fun i : A => f b i.1) = fun _ => ⟨0, by omega⟩ := by
      intro b; funext ⟨i, hiA⟩
      have hiS : i ∉ S := fun h => hAS ⟨i, Finset.mem_inter.mpr ⟨hiA, h⟩⟩
      simp [f, hiS]
    unfold shannonEntropy
    rw [Finset.sum_eq_single (fun _ : A => (⟨0, by omega⟩ : Fin 2))]
    · have hpmf : (ProbDist.uniform.map (fun b (i : A) => f b i.1)).pmf
          (fun _ : A => ⟨0, by omega⟩) = 1 := by
        simp only [ProbDist.map, hconst, ↓reduceIte]
        exact (ProbDist.uniform : ProbDist Bool).sum_one
      rw [hpmf]; simp [negPLogP, log2]
    · intro y _ hy
      have hpmf : (ProbDist.uniform.map (fun b (i : A) => f b i.1)).pmf y = 0 := by
        simp only [ProbDist.map, hconst]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg (Ne.symm hy)]
      rw [hpmf]; simp [negPLogP]
    · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 800000 in
/-- Sum of two entropic vectors is entropic (via independent product). -/
theorem entropic_add {m : ℕ} {h₁ h₂ : Finset (Fin m) → ℝ}
    (h1 : IsEntropicVector m h₁) (h2 : IsEntropicVector m h₂) :
    IsEntropicVector m (fun A => h₁ A + h₂ A) := by
  obtain ⟨k₁, P₁, hP₁⟩ := h1
  obtain ⟨k₂, P₂, hP₂⟩ := h2
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  let pairFn : (Fin m → Fin k₁) × (Fin m → Fin k₂) → (Fin m → Fin (k₁ * k₂)) :=
    fun p i => e (p.1 i, p.2 i)
  let P : ProbDist (Fin m → Fin (k₁ * k₂)) := (P₁.prod P₂).map pairFn
  refine ⟨k₁ * k₂, P, fun A => ?_⟩
  dsimp only
  rw [hP₁ A, hP₂ A]
  unfold subsetEntropyVec
  let eA : (({ i : Fin m // i ∈ A } → Fin k₁) × ({ i : Fin m // i ∈ A } → Fin k₂)) ≃
      ({ i : Fin m // i ∈ A } → Fin (k₁ * k₂)) :=
    { toFun := fun q i => e (q.1 i, q.2 i)
      invFun := fun f => (fun i => (e.symm (f i)).1, fun i => (e.symm (f i)).2)
      left_inv := fun ⟨f₁, f₂⟩ => by ext i <;> simp
      right_inv := fun f => by ext i; simp }
  have hmap : P.map (fun x (i : A) => x i.1) =
      ((P₁.map (fun x (i : A) => x i.1)).prod (P₂.map (fun x (i : A) => x i.1))).map eA := by
    apply probDist_ext; intro y
    simp only [P, ProbDist.map, ProbDist.prod, pairFn, eA]
    have hpull : (∑ x : Fin m → Fin (k₁ * k₂), if (fun i : A => x i.1) = y then
        ∑ ab : (Fin m → Fin k₁) × (Fin m → Fin k₂),
          if (fun i => e (ab.1 i, ab.2 i)) = x then P₁.pmf ab.1 * P₂.pmf ab.2 else 0 else 0) =
        ∑ x : Fin m → Fin (k₁ * k₂), ∑ ab : (Fin m → Fin k₁) × (Fin m → Fin k₂),
          if (fun i : A => x i.1) = y ∧ (fun i => e (ab.1 i, ab.2 i)) = x then P₁.pmf ab.1 * P₂.pmf ab.2 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : (fun i : A => x i.1) = y <;> simp [hx]
    have hstep1 : (∑ x : Fin m → Fin (k₁ * k₂), if (fun i : A => x i.1) = y then
        ∑ ab : (Fin m → Fin k₁) × (Fin m → Fin k₂),
          if (fun i => e (ab.1 i, ab.2 i)) = x then P₁.pmf ab.1 * P₂.pmf ab.2 else 0 else 0) =
        ∑ ab : (Fin m → Fin k₁) × (Fin m → Fin k₂),
          if (fun i : A => e (ab.1 i.1, ab.2 i.1)) = y then P₁.pmf ab.1 * P₂.pmf ab.2 else 0 := by
      rw [hpull, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.sum_eq_single (fun i => e (ab.1 i, ab.2 i))]
      · simp
      · intro x _ hx; rw [if_neg (fun h => hx h.2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ ab : (Fin m → Fin k₁) × (Fin m → Fin k₂),
        if (fun i : A => e (ab.1 i.1, ab.2 i.1)) = y then P₁.pmf ab.1 * P₂.pmf ab.2 else 0)
    · exact (Finset.sum_congr rfl fun x _ => by
        by_cases hx : (fun i : A => x i.1) = y <;> simp [hx]
        exact Finset.sum_congr rfl fun ab _ => by by_cases hab : (fun i => e (ab.1 i, ab.2 i)) = x <;> simp [hab]).trans hstep1
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : Fin m → Fin k₁,
        ∑ b : Fin m → Fin k₂, (if (fun i : A => e (a i.1, b i.1)) = y then P₁.pmf a * P₂.pmf b else 0) =
        (if (fun i : A => a i.1) = (fun i : A => (e.symm (y i)).1) then P₁.pmf a else 0) *
        (∑ b : Fin m → Fin k₂, if (fun i : A => b i.1) = (fun i : A => (e.symm (y i)).2) then P₂.pmf b else 0) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hiff : ((fun i : A => e (a i.1, b i.1)) = y) ↔
          ((fun i : A => a i.1) = (fun i : A => (e.symm (y i)).1) ∧
           (fun i : A => b i.1) = (fun i : A => (e.symm (y i)).2)) := by
        constructor
        · intro h
          constructor <;> funext i <;> have hi := congr_fun h i <;> simp [← hi]
        · rintro ⟨h1, h2⟩
          funext i
          have h1i := congr_fun h1 i
          have h2i := congr_fun h2 i
          simp [h1i, h2i]
      by_cases hA1 : (fun i : A => a i.1) = (fun i : A => (e.symm (y i)).1) <;>
        by_cases hA2 : (fun i : A => b i.1) = (fun i : A => (e.symm (y i)).2)
      · have hAll : (fun i : A => e (a i.1, b i.1)) = y := hiff.mpr ⟨hA1, hA2⟩
        simp [hAll, hA1, hA2]
      · have hNot : (fun i : A => e (a i.1, b i.1)) ≠ y := fun h => hA2 (hiff.mp h).2
        simp [hNot, hA1, hA2]
      · have hNot : (fun i : A => e (a i.1, b i.1)) ≠ y := fun h => hA1 (hiff.mp h).1
        simp [hNot, hA1, hA2]
      · have hNot : (fun i : A => e (a i.1, b i.1)) ≠ y := fun h => hA1 (hiff.mp h).1
        simp [hNot, hA1, hA2]
    simp_rw [h1, ← Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    symm
    simp only [Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single (fun i : A => (e.symm (y i)).1)]
    · rw [Finset.sum_eq_single (fun i : A => (e.symm (y i)).2)]
      · have heq : (fun i : A => e ((e.symm (y i)).1, (e.symm (y i)).2)) = y := by
          funext i; rw [Prod.mk.eta, Equiv.apply_symm_apply]
        rw [if_pos heq]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      · intro x₂ _ hx₂
        have : (fun i : A => e ((e.symm (y i)).1, x₂ i)) ≠ y := by
          intro h; apply hx₂; funext i
          have hi := congrArg e.symm (congr_fun h i)
          rw [Equiv.symm_apply_apply] at hi
          exact congrArg Prod.snd hi
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₁ _ hx₁
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      have : (fun i : A => e (x₁ i, x₂ i)) ≠ y := by
        intro h; apply hx₁; funext i
        have hi := congrArg e.symm (congr_fun h i)
        rw [Equiv.symm_apply_apply] at hi
        exact congrArg Prod.fst hi
      rw [if_neg this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmap, shannonEntropy_map_equiv, shannonEntropy_prod]

/-- The zero vector is entropic. -/
theorem zero_isEntropic (m : ℕ) : IsEntropicVector m (fun _ => 0) := by
  refine ⟨1, ProbDist.uniform, fun A => ?_⟩
  unfold subsetEntropyVec shannonEntropy
  have hsum := (ProbDist.uniform.map (fun (x : Fin m → Fin 1) (i : A) => x i.1)).sum_one
  rw [Fintype.sum_unique] at hsum ⊢
  rw [hsum]; simp [negPLogP, log2]

/-- Natural-number multiple of an entropic vector is entropic. -/
theorem entropic_nsmul {m : ℕ} {h : Finset (Fin m) → ℝ} (hh : IsEntropicVector m h) (N : ℕ) :
    IsEntropicVector m (fun A => (N : ℝ) * h A) := by
  induction N with
  | zero => simpa using zero_isEntropic m
  | succ N ih =>
    have hadd := entropic_add ih hh
    convert hadd using 1
    funext A; push_cast; ring

set_option maxHeartbeats 800000 in
/-- Key scaling lemma (Zhang–Yeung 1997): for `h ∈ Γ*_m` and `p ∈ (0, 1)`, there is an entropic
vector `h'` with `h' ∅ = 0` and `h' A = p * h A + binaryEntropy p` for all nonempty `A`. -/
lemma entropic_bern_scale' {m : ℕ} {h : Finset (Fin m) → ℝ} (hh : IsEntropicVector m h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsEntropicVector m (fun A => if A = ∅ then 0 else p * h A + binaryEntropy p) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, ProbDist.uniform, fun A => ?_⟩
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    simp only [hA, ↓reduceIte]
    unfold subsetEntropyVec shannonEntropy
    have hsum := (ProbDist.uniform.map (fun (x : Fin 0 → Fin 1) (i : (∅ : Finset (Fin 0))) => x i.1)).sum_one
    rw [Fintype.sum_unique] at hsum ⊢
    rw [hsum]; simp [negPLogP, log2]
  · obtain ⟨k, P, hP⟩ := hh
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let z0 : Fin m → Fin (k + 1) := fun _ => ⟨0, Nat.succ_pos k⟩
    let liftX : (Fin m → Fin k) → (Fin m → Fin (k + 1)) := fun x i => (x i).succ
    let Q : ProbDist (Fin m → Fin (k + 1)) :=
      { pmf := fun y =>
          if y = z0 then 1 - p
          else if h : ∃ x : Fin m → Fin k, liftX x = y then p * P.pmf (Classical.choose h) else 0
        nonneg := fun y => by
          split_ifs
          · linarith
          · exact mul_nonneg hp0.le (P.nonneg _)
          · exact le_rfl
        sum_one := by
          have hlift_inj : Function.Injective liftX := by
            intro x₁ x₂ hEq; funext i; exact Fin.succ_injective _ (congr_fun hEq i)
          have hlift_ne : ∀ x, liftX x ≠ z0 := by
            intro x hEq
            have := congr_fun hEq ⟨0, hm_pos⟩
            exact Fin.succ_ne_zero _ this
          -- Split sum over z0 and image of liftX
          have hdisj : z0 ∉ Finset.univ.image liftX := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
            exact hlift_ne x hx
          have hsub : ∑ y : Fin m → Fin (k + 1),
              (if y = z0 then 1 - p
               else if h : ∃ x : Fin m → Fin k, liftX x = y then p * P.pmf (Classical.choose h) else 0) =
              ∑ y ∈ insert z0 (Finset.univ.image liftX),
                (if y = z0 then 1 - p
                 else if h : ∃ x : Fin m → Fin k, liftX x = y then p * P.pmf (Classical.choose h) else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
            have hy1 : y ≠ z0 := fun h => hy (Finset.mem_insert.mpr (Or.inl h))
            have hy2 : ¬ ∃ x, liftX x = y := fun ⟨x, hx⟩ =>
              hy (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)))
            simp [hy1, hy2]
          rw [hsub, Finset.sum_insert hdisj]
          simp only [↓reduceIte]
          rw [Finset.sum_image (fun x₁ _ x₂ _ h => hlift_inj h)]
          have hterm : ∀ x : Fin m → Fin k,
              (if liftX x = z0 then 1 - p
               else if h : ∃ x' : Fin m → Fin k, liftX x' = liftX x then p * P.pmf (Classical.choose h) else 0) =
              p * P.pmf x := by
            intro x
            have hne := hlift_ne x
            have hex : ∃ x' : Fin m → Fin k, liftX x' = liftX x := ⟨x, rfl⟩
            rw [if_neg hne, dif_pos hex]
            rw [hlift_inj (Classical.choose_spec hex)]
          simp_rw [hterm, ← Finset.mul_sum, P.sum_one, mul_one]
          ring }
    refine ⟨k + 1, Q, fun A => ?_⟩
    by_cases hA : A = ∅
    · subst hA
      simp only [↓reduceIte]
      unfold subsetEntropyVec shannonEntropy
      have hsum := (Q.map (fun x (i : (∅ : Finset (Fin m))) => x i.1)).sum_one
      rw [Fintype.sum_unique] at hsum ⊢
      rw [hsum]; simp [negPLogP, log2]
    · simp only [hA, ↓reduceIte]
      rw [hP A]
      unfold subsetEntropyVec
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      obtain ⟨i₀, hi₀⟩ := hAne
      let zA : ({ i : Fin m // i ∈ A } → Fin (k + 1)) := fun _ => ⟨0, Nat.succ_pos k⟩
      let liftA : ({ i : Fin m // i ∈ A } → Fin k) → ({ i : Fin m // i ∈ A } → Fin (k + 1)) :=
        fun u i => (u i).succ
      have hliftA_inj : Function.Injective liftA := by
        intro u₁ u₂ hEq; funext i; exact Fin.succ_injective _ (congr_fun hEq i)
      have hliftA_ne : ∀ u, liftA u ≠ zA := by
        intro u hEq; exact Fin.succ_ne_zero _ (congr_fun hEq ⟨i₀, hi₀⟩)
      have hlift_inj : Function.Injective liftX := by
        intro x₁ x₂ hEq; funext i; exact Fin.succ_injective _ (congr_fun hEq i)
      have hlift_ne : ∀ x, liftX x ≠ z0 := by
        intro x hEq; exact Fin.succ_ne_zero _ (congr_fun hEq ⟨0, hm_pos⟩)
      -- Compute marginal pmf of Q on A
      have hpmf_zA : (Q.map (fun y (i : A) => y i.1)).pmf zA = 1 - p := by
        simp only [ProbDist.map]
        rw [Finset.sum_eq_single z0]
        · simp [Q, z0, zA]
        · intro y _ hy
          split_ifs with hproj
          · simp only [Q, hy, ↓reduceIte]
            split_ifs with hex
            · exfalso
              obtain ⟨x, hx⟩ := hex
              have h0 := congr_fun hproj ⟨i₀, hi₀⟩
              rw [← hx] at h0
              exact Fin.succ_ne_zero _ h0
            · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ z0) h
      have hpmf_liftA : ∀ u : { i : Fin m // i ∈ A } → Fin k,
          (Q.map (fun y (i : A) => y i.1)).pmf (liftA u) =
          p * (P.map (fun x (i : A) => x i.1)).pmf u := by
        intro u
        simp only [ProbDist.map]
        rw [Finset.mul_sum]
        have hsub : ∑ y : Fin m → Fin (k + 1), (if (fun i : A => y i.1) = liftA u then Q.pmf y else 0) =
            ∑ y ∈ Finset.univ.image liftX, (if (fun i : A => y i.1) = liftA u then Q.pmf y else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          split_ifs with hproj
          · simp only [Q]
            split_ifs with hz hex
            · exfalso; rw [hz] at hproj; exact hliftA_ne u hproj.symm
            · exfalso; obtain ⟨x, hx⟩ := hex; exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
            · rfl
          · rfl
        trans (∑ y ∈ Finset.univ.image liftX, (if (fun i : A => y i.1) = liftA u then Q.pmf y else 0))
        · exact (Finset.sum_congr rfl fun y _ => by by_cases h : (fun i : A => y i.1) = liftA u <;> simp [h]).trans hsub
        rw [Finset.sum_image (fun x₁ _ x₂ _ h => hlift_inj h)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : ((fun i : A => liftX x i.1) = liftA u) ↔ ((fun i : A => x i.1) = u) := by
          constructor
          · intro h; funext i; exact Fin.succ_injective _ (congr_fun h i)
          · intro h; funext i; simp [liftX, liftA, ← h]
        have hQx : Q.pmf (liftX x) = p * P.pmf x := by
          dsimp only [Q]
          have hex : ∃ x', liftX x' = liftX x := ⟨x, rfl⟩
          rw [if_neg (hlift_ne x), dif_pos hex, hlift_inj (Classical.choose_spec hex)]
        by_cases hxu : (fun i : A => x i.1) = u
        · simp [hiff.mpr hxu, hxu, hQx]
        · simp [mt hiff.mp hxu, hxu]
      have hpmf_other : ∀ v : { i : Fin m // i ∈ A } → Fin (k + 1),
          v ≠ zA → (∀ u, liftA u ≠ v) → (Q.map (fun y (i : A) => y i.1)).pmf v = 0 := by
        intro v hvz hvl
        simp only [ProbDist.map]
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hproj
        · dsimp only [Q]
          split_ifs with hz hex
          · exfalso; apply hvz; rw [← hproj, hz]
          · exfalso; obtain ⟨x, hx⟩ := hex; apply hvl (fun i => x i.1)
            rw [← hproj, ← hx]
          · rfl
        · rfl
      -- Compute shannonEntropy of marginal Q_A
      unfold shannonEntropy
      have hdisjA : zA ∉ Finset.univ.image liftA := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩; exact hliftA_ne u hu
      have hsumA : ∑ v : { i : Fin m // i ∈ A } → Fin (k + 1),
          negPLogP ((Q.map (fun y (i : A) => y i.1)).pmf v) =
          ∑ v ∈ insert zA (Finset.univ.image liftA),
            negPLogP ((Q.map (fun y (i : A) => y i.1)).pmf v) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
        have hv1 : v ≠ zA := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
        have hv2 : ∀ u, liftA u ≠ v := fun u hu =>
          hv (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)))
        rw [hpmf_other v hv1 hv2]; simp [negPLogP]
      rw [hsumA, Finset.sum_insert hdisjA, hpmf_zA,
        Finset.sum_image (fun u₁ _ u₂ _ h => hliftA_inj h)]
      simp_rw [hpmf_liftA]
      -- Expand negPLogP (p * q) = p * negPLogP q + q * negPLogP p
      have hneg_mul : ∀ q : ℝ, 0 ≤ q →
          negPLogP (p * q) = p * negPLogP q + q * negPLogP p := by
        intro q hq
        rcases hq.eq_or_lt with rfl | hq_pos
        · simp [negPLogP]
        · have hpq : 0 < p * q := mul_pos hp0 hq_pos
          simp only [negPLogP, not_le.mpr hpq, not_le.mpr hq_pos, not_le.mpr hp0, ↓reduceIte]
          rw [log2_mul_pos hp0 hq_pos]; ring
      have hrewrite : ∑ u : { i : Fin m // i ∈ A } → Fin k,
          negPLogP (p * (P.map (fun x (i : A) => x i.1)).pmf u) =
          p * (∑ u : { i : Fin m // i ∈ A } → Fin k,
            negPLogP ((P.map (fun x (i : A) => x i.1)).pmf u)) + negPLogP p := by
        have h1 : ∑ u : { i : Fin m // i ∈ A } → Fin k,
            negPLogP (p * (P.map (fun x (i : A) => x i.1)).pmf u) =
            ∑ u : { i : Fin m // i ∈ A } → Fin k,
              (p * negPLogP ((P.map (fun x (i : A) => x i.1)).pmf u) +
               (P.map (fun x (i : A) => x i.1)).pmf u * negPLogP p) :=
          Finset.sum_congr rfl fun u _ =>
            hneg_mul ((P.map (fun x (i : A) => x i.1)).pmf u) ((P.map _).nonneg u)
        rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          (P.map (fun x (i : A) => x i.1)).sum_one, one_mul]
      rw [hrewrite]
      unfold binaryEntropy
      ring

/-- `binaryEntropy p → 0` as `p → 0⁺`. -/
lemma binaryEntropy_tendsto_zero :
    Filter.Tendsto binaryEntropy (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun p : ℝ => -p * log2 p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul : Filter.Tendsto (fun p : ℝ => p * Real.log p) (nhds 0) (nhds 0) := by
      simpa using Real.continuous_mul_log.tendsto 0
    have hdiv : Filter.Tendsto (fun p : ℝ => -(p * Real.log p) / Real.log 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (hmul.mono_left nhdsWithin_le_nhds).neg.div_const (Real.log 2)
    refine hdiv.congr fun p => ?_
    unfold log2; ring
  have h2 : Filter.Tendsto (fun p : ℝ => -(1 - p) * log2 (1 - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt (fun p : ℝ => -(1 - p) * log2 (1 - p)) 0 := by
      unfold log2
      refine ContinuousAt.mul ?_ ?_
      · exact (continuousAt_const.sub continuousAt_id).neg
      · exact (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id) |>.div_const _
    have hval : -(1 - (0 : ℝ)) * log2 (1 - 0) = 0 := by simp [log2]
    have ht : Filter.Tendsto (fun p : ℝ => -(1 - p) * log2 (1 - p)) (nhds 0) (nhds 0) := by
      have hct := hcont.tendsto
      rwa [hval] at hct
    exact ht.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      binaryEntropy p = -p * log2 p + -(1 - p) * log2 (1 - p) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with p ⟨hp0, hp1⟩
    unfold binaryEntropy negPLogP
    simp [not_le.mpr hp0, not_le.mpr (sub_pos.mpr hp1)]
  rw [Filter.tendsto_congr' hev]
  simpa using h1.add h2

/-- `K_m = InAlmostEntropicCone m` is closed under nonnegative real scaling. -/
theorem almostEntropic_smul {m : ℕ} {h : Finset (Fin m) → ℝ}
    (hh : InAlmostEntropicCone m h) {c : ℝ} (hc : 0 ≤ c) :
    InAlmostEntropicCone m (fun A => c * h A) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · intro ε hε
    refine ⟨fun _ => 0, zero_isEntropic m, fun A => by simpa using hε⟩
  · intro ε hε
    obtain ⟨h₀, hh₀, hdist⟩ := hh (ε / (2 * c)) (by positivity)
    -- Choose N large enough that c / N < 1 and binaryEntropy (c / N) < ε / 2
    have hlim : Filter.Tendsto (fun N : ℕ => binaryEntropy (c / ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto (fun N : ℕ => c / ((N : ℝ) + 1)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun N => Set.mem_Ioi.mpr (by positivity)⟩
        have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using h1.const_mul c
      exact binaryEntropy_tendsto_zero.comp hdiv
    have hev1 : ∀ᶠ N : ℕ in Filter.atTop, binaryEntropy (c / ((N : ℝ) + 1)) < ε / 2 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ N : ℕ in Filter.atTop, c < (N : ℝ) + 1 :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually (Filter.eventually_gt_atTop c)
    obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
    set p : ℝ := c / ((N : ℝ) + 1)
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := (div_lt_one (by positivity)).mpr hN2
    have hscale := entropic_bern_scale' (entropic_nsmul hh₀ (N + 1)) hp0 hp1
    refine ⟨_, hscale, fun A => ?_⟩
    by_cases hA : A = ∅
    · subst hA
      have h0 : h ∅ = 0 := (almostEntropic_isPolymatroid hh).1
      simp [h0, hε]
    · simp only [hA, ↓reduceIte]
      have hpN : p * (((N + 1 : ℕ) : ℝ) * h₀ A) = c * h₀ A := by
        simp only [p]; push_cast; field_simp
      rw [hpN]
      have hA_dist := hdist A
      have h1 : |c * h A - c * h₀ A| < ε / 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos hc_pos]
        calc c * |h A - h₀ A| < c * (ε / (2 * c)) := mul_lt_mul_of_pos_left hA_dist hc_pos
          _ = ε / 2 := by field_simp
      have hbin_nn : 0 ≤ binaryEntropy p := by
        unfold binaryEntropy
        exact add_nonneg (negPLogP_nonneg hp1.le) (negPLogP_nonneg (by linarith))
      calc |c * h A - (c * h₀ A + binaryEntropy p)|
          = |(c * h A - c * h₀ A) - binaryEntropy p| := by ring_nf
        _ ≤ |c * h A - c * h₀ A| + |binaryEntropy p| := abs_sub _ _
        _ = |c * h A - c * h₀ A| + binaryEntropy p := by rw [abs_of_nonneg hbin_nn]
        _ < ε / 2 + ε / 2 := add_lt_add h1 hN1
        _ = ε := by ring

/-- `K_m = InAlmostEntropicCone m` is closed under addition. -/
theorem almostEntropic_add {m : ℕ} {h₁ h₂ : Finset (Fin m) → ℝ}
    (h1 : InAlmostEntropicCone m h₁) (h2 : InAlmostEntropicCone m h₂) :
    InAlmostEntropicCone m (fun A => h₁ A + h₂ A) := by
  intro ε hε
  obtain ⟨u₁, hu₁, hd₁⟩ := h1 (ε / 2) (by linarith)
  obtain ⟨u₂, hu₂, hd₂⟩ := h2 (ε / 2) (by linarith)
  refine ⟨fun A => u₁ A + u₂ A, entropic_add hu₁ hu₂, fun A => ?_⟩
  calc |(h₁ A + h₂ A) - (u₁ A + u₂ A)|
      = |(h₁ A - u₁ A) + (h₂ A - u₂ A)| := by ring_nf
    _ ≤ |h₁ A - u₁ A| + |h₂ A - u₂ A| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hd₁ A) (hd₂ A)
    _ = ε := by ring

/-- `K_m` is convex. -/
theorem almostEntropic_convex (m : ℕ) :
    Convex ℝ { h : Finset (Fin m) → ℝ | InAlmostEntropicCone m h } := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb _
  exact almostEntropic_add (almostEntropic_smul hh₁ ha) (almostEntropic_smul hh₂ hb)

/-- Every nonnegative linear combination of `r_S` (`S ≠ ∅`) lies in `K_m`. -/
theorem conic_comb_r_mem_Km {m : ℕ} (c : Finset (Fin m) → ℝ)
    (hc : ∀ S : Finset (Fin m), S.Nonempty → 0 ≤ c S) :
    InAlmostEntropicCone m (fun A => ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty, c S * r S A) := by
  have hzero : InAlmostEntropicCone m (fun _ => 0) :=
    fun ε hε => ⟨fun _ => 0, zero_isEntropic m, fun _ => by simpa using hε⟩
  suffices ∀ (T : Finset (Finset (Fin m))),
      (∀ S ∈ T, S.Nonempty) →
      InAlmostEntropicCone m (fun A => ∑ S ∈ T, c S * r S A) by
    exact this _ (fun S hS => (Finset.mem_filter.mp hS).2)
  intro T
  induction T using Finset.induction with
  | empty => intro _; simpa using hzero
  | insert S T hST ih =>
    intro hne
    have hS : S.Nonempty := hne S (Finset.mem_insert_self S T)
    have hT : ∀ S' ∈ T, S'.Nonempty := fun S' hS' => hne S' (Finset.mem_insert_of_mem hS')
    have h1 : InAlmostEntropicCone m (fun A => c S * r S A) :=
      almostEntropic_smul (fun ε hε => ⟨r S, r_isEntropic m S, fun A => by simpa using hε⟩) (hc S hS)
    have h2 := ih hT
    have hadd := almostEntropic_add h1 h2
    convert hadd using 1
    funext A; rw [Finset.sum_insert hST]

/-! ### 2. Sharp Radius-`2^{-m}` Interior Ball and Shadow Property (Lemma 1) -/

/-- Exact Möbius-coefficient cancellation of the `v(univ)` term for nonempty `S`
(when `v ∅ = 0`), giving `|lam w S| ≤ (2^m - 1) * ‖w‖_∞`. -/
theorem lam_abs_le_sharp {m : ℕ} (w : Finset (Fin m) → ℝ) (hw0 : w ∅ = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ A, |w A| ≤ ε) {S : Finset (Fin m)} (hS : S.Nonempty) :
    |lam w S| ≤ ((2 : ℝ) ^ m - 1) * ε := by
  have halt : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card = 0 := by
    have := Finset.prod_add (fun _ : Fin m => (1 : ℝ)) (fun _ => (-1 : ℝ)) S
    simp only [prod_const, one_pow, one_mul] at this
    rw [show (1 : ℝ) + -1 = 0 by norm_num, zero_pow (card_ne_zero.mpr hS)] at this
    rw [← this]
  have hlam : lam w S = ∑ B ∈ S.powerset.filter (fun B => B ≠ Finset.univ),
      (-1 : ℝ) ^ (S \ B).card * (-w (Finset.univ \ B)) := by
    unfold lam phi
    have hsplit : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * (w Finset.univ - w (Finset.univ \ B)) =
        (∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card) * w Finset.univ +
        ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * (-w (Finset.univ \ B)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => by ring
    rw [hsplit, halt, zero_mul, zero_add]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hnot => ?_
    have hBuniv : B = Finset.univ := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hB, hne⟩)
    rw [hBuniv, Finset.sdiff_self, hw0]; simp
  rw [hlam]
  have hcard : (S.powerset.filter (fun B => B ≠ Finset.univ)).card ≤ 2 ^ m - 1 := by
    have hsub : S.powerset.filter (fun B => B ≠ Finset.univ) ⊆
        (Finset.univ : Finset (Finset (Fin m))).erase Finset.univ := by
      intro B hB
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hB).2, Finset.mem_univ B⟩
    calc (S.powerset.filter (fun B => B ≠ Finset.univ)).card
        ≤ ((Finset.univ : Finset (Finset (Fin m))).erase Finset.univ).card := Finset.card_le_card hsub
      _ = Fintype.card (Finset (Fin m)) - 1 := Finset.card_erase_of_mem (Finset.mem_univ _)
      _ = 2 ^ m - 1 := by simp [Fintype.card_finset]
  calc |∑ B ∈ S.powerset.filter (fun B => B ≠ Finset.univ),
          (-1 : ℝ) ^ (S \ B).card * (-w (Finset.univ \ B))|
      ≤ ∑ B ∈ S.powerset.filter (fun B => B ≠ Finset.univ),
          |(-1 : ℝ) ^ (S \ B).card * (-w (Finset.univ \ B))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _B ∈ S.powerset.filter (fun B => B ≠ Finset.univ), ε := by
        refine Finset.sum_le_sum fun B _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg]
        exact hw _
    _ = ((S.powerset.filter (fun B => B ≠ Finset.univ)).card : ℝ) * ε := by simp
    _ ≤ ((2 : ℝ) ^ m - 1) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε
        have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
          rw [Nat.cast_sub h1]; push_cast; rfl
        rw [← hcast]
        exact_mod_cast hcard

/-- Explicit interior-ball radius `η_m = 2^{-m}` from Lemma 1. -/
noncomputable def etaM (m : ℕ) : ℝ := ((2 : ℝ) ^ m)⁻¹

lemma etaM_pos (m : ℕ) : 0 < etaM m := by
  unfold etaM; positivity

/-- **Lemma 1, Part 1 (`lem:interior-shadow`):**
Every `v` with `v ∅ = 0` in the closed sup-norm ball `B̄_∞(u₀, 2^{-m})` has strictly positive
Möbius coefficients `lam v S ≥ 2^{-m} > 0` for all `S ≠ ∅`, and therefore lies in
`cone{r_S : S ≠ ∅} ⊆ K_m`. -/
theorem lemma1_interior_ball {m : ℕ} (v : Finset (Fin m) → ℝ) (hv0 : v ∅ = 0)
    (hv : ∀ A, |v A - u₀ A| ≤ etaM m) :
    (∀ S : Finset (Fin m), S.Nonempty → etaM m ≤ lam v S) ∧ InAlmostEntropicCone m v := by
  have hu0_empty : u₀ (∅ : Finset (Fin m)) = 0 := by
    unfold u₀; simp
  have hlin : ∀ S, lam v S = lam u₀ S + lam (fun A => v A - u₀ A) S := by
    intro S
    unfold lam phi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => by ring
  have hpos : ∀ S : Finset (Fin m), S.Nonempty → etaM m ≤ lam v S := by
    intro S hS
    rw [hlin S, lam_u₀ hS]
    have hbound := lam_abs_le_sharp (fun A => v A - u₀ A) (by simp [hv0, hu0_empty])
      (etaM_pos m).le hv hS
    have hlo : -(((2 : ℝ) ^ m - 1) * etaM m) ≤ lam (fun A => v A - u₀ A) S :=
      (abs_le.mp hbound).1
    have hcalc : (1 : ℝ) - ((2 : ℝ) ^ m - 1) * etaM m = etaM m := by
      unfold etaM
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp; ring
    linarith
  refine ⟨hpos, ?_⟩
  have hrep : v = fun A => ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
      lam v S * r S A := by
    funext A
    rw [← rep v hv0 A]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_
    have hSe : S = ∅ := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hS, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    subst hSe
    unfold r; simp
  rw [hrep]
  exact conic_comb_r_mem_Km (lam v) (fun S hS => le_trans (etaM_pos m).le (hpos S hS))

/-- **Lemma 1, Part 2 (`lem:interior-shadow`, Shadow Property):**
For any `x` with `x ∅ = 0` and `s > 0`, if `y = (x + s u₀) / (1 + s) ∉ K_m`, then
the open sup-norm ball `B_∞(x, s · 2^{-m})` is disjoint from `K_m`. -/
theorem lemma1_shadow_property {m : ℕ} (x : Finset (Fin m) → ℝ) (hx0 : x ∅ = 0)
    {s : ℝ} (hs : 0 < s)
    (hy : ¬ InAlmostEntropicCone m (fun A => (x A + s * u₀ A) / (1 + s))) :
    ∀ z : Finset (Fin m) → ℝ, (∀ A, |z A - x A| < s * etaM m) → ¬ InAlmostEntropicCone m z := by
  intro z hz hzK
  apply hy
  have hz0 : z ∅ = 0 := (almostEntropic_isPolymatroid hzK).1
  have hu0_empty : u₀ (∅ : Finset (Fin m)) = 0 := by unfold u₀; simp
  let u' : Finset (Fin m) → ℝ := fun A => u₀ A - (z A - x A) / s
  have hu'0 : u' ∅ = 0 := by simp [u', hu0_empty, hz0, hx0]
  have hu'ball : ∀ A, |u' A - u₀ A| ≤ etaM m := by
    intro A
    have : u' A - u₀ A = -((z A - x A) / s) := by simp [u']
    rw [this, abs_neg, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith [hz A]
  have hu'K : InAlmostEntropicCone m u' := (lemma1_interior_ball u' hu'0 hu'ball).2
  have h1 : (0 : ℝ) ≤ (1 + s)⁻¹ := by positivity
  have h2 : (0 : ℝ) ≤ s / (1 + s) := by positivity
  have h3 : (1 + s)⁻¹ + s / (1 + s) = 1 := by field_simp
  have hcomb := almostEntropic_convex m hzK hu'K h1 h2 h3
  have heq : (fun A => (x A + s * u₀ A) / (1 + s)) =
      ((1 + s)⁻¹ • z + (s / (1 + s)) • u') := by
    funext A
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u']
    have hsne : s ≠ 0 := hs.ne'
    have h1s : 1 + s ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  exact hcomb

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
