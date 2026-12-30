import InfoTheory.PaperProofs.MrdAgreementProcessSupport.ExtraMatches

/-!
# Discrete Convolution Algebra, Poisson Series, TV Distance, and Analytic Bounds

Provides:
- Discrete convolution and `ℓ¹` norm on `(I → ℕ) → ℝ` for a finite index type `I`.
- Submultiplicativity of `ℓ¹` norm, `‖u_i - 1‖₁ = 2`, and `‖δ_x‖₁ = 1`.
- Exact expansion of `poissonProb` as the `ℓ¹`-convergent exponential series
  `∑' j, (1 / j!) • convPow (rate • ∑ i, (u_i - 1)) j`.
- Data-processing inequality for `tvDist` and Poisson pair-collision bound.
- Analytic inequalities for Theorem 1: `R! ≥ (R/e)^R`, `e^{3/8} < 3/2`, `e^{9/8} < 16/5`,
  and `η_R < 1` for all `R ≥ 12`.
-/

namespace InfoTheory.PaperProofs.MrdAgreementProcess

open scoped BigOperators
open Classical

section ConvAlgebra

variable {I : Type*} [Fintype I]

/-- Finite set of all configurations `y : I → ℕ` with `y ≤ x` pointwise. -/
noncomputable def subConfigs (x : I → ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun i : I => Finset.range (x i + 1)

lemma mem_subConfigs {x y : I → ℕ} : y ∈ subConfigs x ↔ ∀ i : I, y i ≤ x i := by
  simp only [subConfigs, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

/-- Discrete convolution `(f * g)(x) = ∑_{y ≤ x} f(y) g(x - y)` on `(I → ℕ) → ℝ`. -/
noncomputable def conv (f g : (I → ℕ) → ℝ) (x : I → ℕ) : ℝ :=
  ∑ y ∈ subConfigs x, f y * g (x - y)

/-- Point mass `δ_x` (monomial `u^x`). -/
noncomputable def delta (x : I → ℕ) : (I → ℕ) → ℝ :=
  fun y => if y = x then 1 else 0

/-- Single-atom configuration `e_i = Pi.single i 1`. -/
noncomputable def singleCfg (i : I) : I → ℕ := Pi.single i 1

/-- Elementary difference `u_i - 1 = δ_{e_i} - δ_0`. -/
noncomputable def elemDiff (i : I) : (I → ℕ) → ℝ :=
  fun y => delta (singleCfg i) y - delta 0 y

/-- Elementary monomial `u_i = δ_{e_i}`. -/
noncomputable def elemFactor (i : I) : (I → ℕ) → ℝ :=
  delta (singleCfg i)

/-- Convolution product over a list of functions. -/
noncomputable def convList : List ((I → ℕ) → ℝ) → (I → ℕ) → ℝ
  | [] => delta 0
  | f :: fs => conv f (convList fs)

/-- `j`-th convolution power of `f`. -/
noncomputable def convPow (f : (I → ℕ) → ℝ) : ℕ → (I → ℕ) → ℝ
  | 0 => delta 0
  | j + 1 => conv f (convPow f j)

/-- `ℓ¹` norm `∑' x, |f x|`. -/
noncomputable def l1Norm {α : Type*} (f : α → ℝ) : ℝ :=
  ∑' x : α, |f x|

lemma conv_delta_zero_right (f : (I → ℕ) → ℝ) : conv f (delta 0) = f := by
  ext x
  unfold conv delta
  rw [Finset.sum_eq_single x]
  · simp
  · intro y hy hne
    have hsub : x - y ≠ 0 := by
      intro h0
      apply hne
      funext i
      have h1 : y i ≤ x i := mem_subConfigs.mp hy i
      have h2 : x i - y i = 0 := congrFun h0 i
      omega
    simp [hsub]
  · intro hx
    exact absurd (mem_subConfigs.mpr fun _ => le_rfl) hx

lemma conv_delta_zero_left (f : (I → ℕ) → ℝ) : conv (delta 0) f = f := by
  ext x
  unfold conv delta
  rw [Finset.sum_eq_single 0]
  · simp
  · intro y _ hne
    simp [hne]
  · intro h0
    exact absurd (mem_subConfigs.mpr fun _ => Nat.zero_le _) h0

lemma conv_delta_delta (a b : I → ℕ) : conv (delta a) (delta b) = delta (a + b) := by
  ext x
  unfold conv delta
  by_cases ha : a ∈ subConfigs x
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul]
      have hiff : x - a = b ↔ x = a + b := by
        constructor
        · intro h
          funext i
          have h1 : a i ≤ x i := mem_subConfigs.mp ha i
          have h2 : x i - a i = b i := congrFun h i
          simp only [Pi.add_apply]
          omega
        · rintro rfl
          funext i
          simp only [Pi.sub_apply, Pi.add_apply]
          omega
      simp [hiff]
    · intro y _ hne; simp [hne]
    · intro hnot; exact absurd ha hnot
  · have hne : x ≠ a + b := by
      rintro rfl
      apply ha
      exact mem_subConfigs.mpr fun i => Nat.le_add_right _ _
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hya : y ≠ a := fun h => ha (h ▸ hy)
    simp [hya]

lemma conv_comm (f g : (I → ℕ) → ℝ) : conv f g = conv g f := by
  ext x
  unfold conv
  refine Finset.sum_bij (fun y _ => x - y) ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_subConfigs.mpr fun i => Nat.sub_le (x i) (y i)
  · intro y₁ hy₁ y₂ hy₂ heq
    funext i
    have h1 : y₁ i ≤ x i := mem_subConfigs.mp hy₁ i
    have h2 : y₂ i ≤ x i := mem_subConfigs.mp hy₂ i
    have h3 : x i - y₁ i = x i - y₂ i := congrFun heq i
    omega
  · intro z hz
    refine ⟨x - z, mem_subConfigs.mpr fun i => Nat.sub_le _ _, ?_⟩
    funext i
    have h1 : z i ≤ x i := mem_subConfigs.mp hz i
    simp only [Pi.sub_apply]
    omega
  · intro y hy
    have hsub : x - (x - y) = y := by
      funext i
      have h1 : y i ≤ x i := mem_subConfigs.mp hy i
      simp only [Pi.sub_apply]
      omega
    rw [hsub, mul_comm]

lemma conv_assoc (f g h : (I → ℕ) → ℝ) : conv (conv f g) h = conv f (conv g h) := by
  ext x
  unfold conv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- Both sides sum `f a * g b * h c` over `a + b + c = x`.
  let T := (subConfigs x).sigma fun a => subConfigs (x - a)
  have hL : ∑ u ∈ subConfigs x, ∑ a ∈ subConfigs u, f a * g (u - a) * h (x - u) =
      ∑ p ∈ T, f p.1 * g p.2 * h (x - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨u, a⟩ hp
      have hu : u ∈ subConfigs x := (Finset.mem_sigma.mp hp).1
      have ha : a ∈ subConfigs u := (Finset.mem_sigma.mp hp).2
      refine Finset.mem_sigma.mpr ⟨mem_subConfigs.mpr fun i =>
          le_trans (mem_subConfigs.mp ha i) (mem_subConfigs.mp hu i),
        mem_subConfigs.mpr fun i => by
          have h1 := mem_subConfigs.mp ha i
          have h2 := mem_subConfigs.mp hu i
          simp only [Pi.sub_apply]; omega⟩
    · intro ⟨u₁, a₁⟩ hp₁ ⟨u₂, a₂⟩ hp₂ heq
      have ha₁ := mem_subConfigs.mp (Finset.mem_sigma.mp hp₁).2
      have ha₂ := mem_subConfigs.mp (Finset.mem_sigma.mp hp₂).2
      have h1 : a₁ = a₂ := congrArg Sigma.fst heq
      subst h1
      have h2 : u₁ - a₁ = u₂ - a₁ := by simpa using heq
      have hu : u₁ = u₂ := by
        funext i
        have := congrFun h2 i
        have := ha₁ i
        have := ha₂ i
        simp only [Pi.sub_apply] at *
        omega
      subst hu; rfl
    · intro ⟨a, b⟩ hp
      have ha := mem_subConfigs.mp (Finset.mem_sigma.mp hp).1
      have hb := mem_subConfigs.mp (Finset.mem_sigma.mp hp).2
      refine ⟨⟨a + b, a⟩, Finset.mem_sigma.mpr ⟨mem_subConfigs.mpr fun i => by
          have := ha i; have := hb i; simp only [Pi.add_apply, Pi.sub_apply] at *; omega,
        mem_subConfigs.mpr fun i => Nat.le_add_right _ _⟩, ?_⟩
      refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
      simp only [Pi.add_apply, Pi.sub_apply]; omega
    · intro ⟨u, a⟩ hp
      have hu := mem_subConfigs.mp (Finset.mem_sigma.mp hp).1
      have ha := mem_subConfigs.mp (Finset.mem_sigma.mp hp).2
      congr 2
      funext i
      have h1 : u i ≤ x i := hu i
      have h2 : a i ≤ u i := ha i
      simp only [Pi.sub_apply]
      omega
  have hR : ∑ a ∈ subConfigs x, ∑ b ∈ subConfigs (x - a), f a * (g b * h (x - a - b)) =
      ∑ p ∈ T, f p.1 * g p.2 * h (x - p.1 - p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun p _ => by ring
  exact hL.trans hR.symm

lemma conv_add_left (f₁ f₂ g : (I → ℕ) → ℝ) :
    conv (fun x => f₁ x + f₂ x) g = fun x => conv f₁ g x + conv f₂ g x := by
  ext x
  simp only [conv, add_mul, Finset.sum_add_distrib]

lemma conv_add_right (f g₁ g₂ : (I → ℕ) → ℝ) :
    conv f (fun x => g₁ x + g₂ x) = fun x => conv f g₁ x + conv f g₂ x := by
  ext x
  simp only [conv, mul_add, Finset.sum_add_distrib]

lemma conv_smul_left (c : ℝ) (f g : (I → ℕ) → ℝ) :
    conv (fun x => c * f x) g = fun x => c * conv f g x := by
  ext x
  simp only [conv, mul_assoc, Finset.mul_sum]

lemma conv_smul_right (c : ℝ) (f g : (I → ℕ) → ℝ) :
    conv f (fun x => c * g x) = fun x => c * conv f g x := by
  ext x
  simp only [conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

lemma conv_sum_left {α : Type*} (s : Finset α) (f : α → (I → ℕ) → ℝ) (g : (I → ℕ) → ℝ) :
    conv (fun x => ∑ a ∈ s, f a x) g = fun x => ∑ a ∈ s, conv (f a) g x := by
  ext x
  simp only [conv, Finset.sum_mul]
  exact Finset.sum_comm

lemma conv_sum_right {α : Type*} (s : Finset α) (f : (I → ℕ) → ℝ) (g : α → (I → ℕ) → ℝ) :
    conv f (fun x => ∑ a ∈ s, g a x) = fun x => ∑ a ∈ s, conv f (g a) x := by
  ext x
  simp only [conv, Finset.mul_sum]
  exact Finset.sum_comm

lemma l1Norm_nonneg {α : Type*} (f : α → ℝ) : 0 ≤ l1Norm f :=
  tsum_nonneg fun _ => abs_nonneg _

lemma l1Norm_delta (a : I → ℕ) : l1Norm (delta a) = 1 := by
  unfold l1Norm delta
  rw [tsum_eq_single a]
  · simp
  · intro x hx; simp [hx]

lemma summable_abs_delta (a : I → ℕ) : Summable (fun x : I → ℕ => |delta a x|) := by
  refine summable_of_ne_finset_zero (s := {a}) fun x hx => ?_
  have hne : x ≠ a := Finset.notMem_singleton.mp hx
  simp [delta, hne]

lemma summable_abs_elemDiff (i : I) : Summable (fun x : I → ℕ => |elemDiff i x|) := by
  refine summable_of_ne_finset_zero (s := {singleCfg i, 0}) fun x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [elemDiff, delta, hx.1, hx.2]

lemma l1Norm_elemDiff (i : I) : l1Norm (elemDiff i) = 2 := by
  unfold l1Norm elemDiff delta
  have hne : singleCfg i ≠ (0 : I → ℕ) := by
    intro h0
    have := congrFun h0 i
    simp [singleCfg] at this
  rw [tsum_eq_sum (s := {singleCfg i, 0})]
  · rw [Finset.sum_pair hne]
    simp [hne, hne.symm]
    norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]

lemma l1Norm_add_le {α : Type*} {f g : α → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) :
    l1Norm (fun x => f x + g x) ≤ l1Norm f + l1Norm g := by
  unfold l1Norm
  rw [← Summable.tsum_add hf hg]
  have hfg : Summable (fun x => |f x + g x|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => abs_add_le (f x) (g x)) (hf.add hg)
  exact Summable.tsum_le_tsum (fun x => abs_add_le (f x) (g x)) hfg (hf.add hg)

lemma summable_abs_add {α : Type*} {f g : α → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) :
    Summable (fun x => |f x + g x|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => abs_add_le (f x) (g x)) (hf.add hg)

lemma summable_abs_sub {α : Type*} {f g : α → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) :
    Summable (fun x => |f x - g x|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => abs_sub (f x) (g x)) (hf.add hg)

lemma l1Norm_smul {α : Type*} (c : ℝ) (f : α → ℝ) :
    l1Norm (fun x => c * f x) = |c| * l1Norm f := by
  unfold l1Norm
  simp_rw [abs_mul, tsum_mul_left]

lemma summable_abs_smul {α : Type*} (c : ℝ) {f : α → ℝ} (hf : Summable (fun x => |f x|)) :
    Summable (fun x => |c * f x|) := by
  simp_rw [abs_mul]
  exact hf.mul_left |c|

lemma l1Norm_sum_le {α β : Type*} (s : Finset α) (f : α → β → ℝ)
    (hf : ∀ a ∈ s, Summable (fun x => |f a x|)) :
    Summable (fun x => |∑ a ∈ s, f a x|) ∧
    l1Norm (fun x => ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, l1Norm (f a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [l1Norm, summable_zero]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_sum, hs_le⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hadd_sum : Summable (fun x => |f a x + ∑ b ∈ s, f b x|) :=
      summable_abs_add hfa hs_sum
    have hadd_le := l1Norm_add_le hfa hs_sum
    simp_rw [Finset.sum_insert ha]
    exact ⟨hadd_sum, by linarith⟩

/-- Submultiplicativity of `ℓ¹` norm under discrete convolution! -/
lemma l1Norm_conv_le {f g : (I → ℕ) → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) :
    Summable (fun x => |conv f g x|) ∧ l1Norm (conv f g) ≤ l1Norm f * l1Norm g := by
  -- Use the bijection `(y, z) ↦ (y + z, y)` to compare `∑' x, ∑_{y ≤ x} |f y| * |g (x - y)|`
  -- with `(∑' y, |f y|) * (∑' z, |g z|)`.
  have hprod : Summable (fun p : (I → ℕ) × (I → ℕ) => |f p.1| * |g p.2|) :=
    hf.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have htsum_prod : ∑' p : (I → ℕ) × (I → ℕ), |f p.1| * |g p.2| = l1Norm f * l1Norm g :=
    (hf.hasSum.mul hg.hasSum hprod).tsum_eq
  -- For any finite set `S : Finset (I → ℕ)`, `∑ x ∈ S, |conv f g x| ≤ l1Norm f * l1Norm g`.
  have hfin : ∀ S : Finset (I → ℕ), ∑ x ∈ S, |conv f g x| ≤ l1Norm f * l1Norm g := by
    intro S
    calc ∑ x ∈ S, |conv f g x|
        ≤ ∑ x ∈ S, ∑ y ∈ subConfigs x, |f y| * |g (x - y)| := by
          refine Finset.sum_le_sum fun x _ => ?_
          calc |conv f g x| ≤ ∑ y ∈ subConfigs x, |f y * g (x - y)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ y ∈ subConfigs x, |f y| * |g (x - y)| :=
                Finset.sum_congr rfl fun y _ => abs_mul _ _
      _ = ∑ p ∈ S.sigma subConfigs, |f p.2| * |g (p.1 - p.2)| :=
          Finset.sum_sigma' S subConfigs (fun x y => |f y| * |g (x - y)|)
      _ = ∑ q ∈ (S.sigma subConfigs).image (fun p : Σ _ : I → ℕ, I → ℕ => (p.2, p.1 - p.2)),
            |f q.1| * |g q.2| := by
          refine (Finset.sum_image (f := fun q : (I → ℕ) × (I → ℕ) => |f q.1| * |g q.2|)
            (g := fun p : Σ _ : I → ℕ, I → ℕ => (p.2, p.1 - p.2))
            (fun p₁ hp₁ p₂ hp₂ heq => ?_)).symm
          rcases p₁ with ⟨x₁, y₁⟩
          rcases p₂ with ⟨x₂, y₂⟩
          have hy₁ : y₁ ∈ subConfigs x₁ := (Finset.mem_sigma.mp hp₁).2
          have hy₂ : y₂ ∈ subConfigs x₂ := (Finset.mem_sigma.mp hp₂).2
          have h1 : y₁ = y₂ := congrArg Prod.fst heq
          subst h1
          have h2 : x₁ - y₁ = x₂ - y₁ := congrArg Prod.snd heq
          have hx : x₁ = x₂ := by
            funext i
            have := mem_subConfigs.mp hy₁ i
            have := mem_subConfigs.mp hy₂ i
            have := congrFun h2 i
            simp only [Pi.sub_apply] at *
            omega
          subst hx; rfl
      _ ≤ ∑' q : (I → ℕ) × (I → ℕ), |f q.1| * |g q.2| :=
          Summable.sum_le_tsum _ (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod
      _ = l1Norm f * l1Norm g := htsum_prod
  have hsum : Summable (fun x => |conv f g x|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hfin
  exact ⟨hsum, Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hfin⟩

lemma summable_abs_convPow {f : (I → ℕ) → ℝ} (hf : Summable (fun x => |f x|)) (j : ℕ) :
    Summable (fun x => |convPow f j x|) ∧ l1Norm (convPow f j) ≤ (l1Norm f) ^ j := by
  induction j with
  | zero =>
    simp [convPow, summable_abs_delta, l1Norm_delta]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := l1Norm_conv_le hf ih.1
    refine ⟨h1, le_trans h2 ?_⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ih.2 (l1Norm_nonneg f)

lemma summable_abs_convList (L : List ((I → ℕ) → ℝ))
    (hL : ∀ f ∈ L, Summable (fun x => |f x|)) :
    Summable (fun x => |convList L x|) ∧ l1Norm (convList L) ≤ (L.map l1Norm).prod := by
  induction L with
  | nil =>
    simp [convList, summable_abs_delta, l1Norm_delta]
  | cons f fs ih =>
    have hf := hL f (by simp)
    obtain ⟨hfs_sum, hfs_le⟩ := ih (fun g hg => hL g (by simp [hg]))
    obtain ⟨h1, h2⟩ := l1Norm_conv_le hf hfs_sum
    simp only [convList, List.map_cons, List.prod_cons]
    exact ⟨h1, le_trans h2 (mul_le_mul_of_nonneg_left hfs_le (l1Norm_nonneg f))⟩

/-- Convolution product of `elemFactor` over a list `L` is `delta (∑ i ∈ L, e_i)`. -/
lemma convList_elemFactor (L : List I) :
    convList (L.map elemFactor) = delta (L.map singleCfg).sum := by
  induction L with
  | nil => simp [convList]
  | cons i is ih =>
    simp only [List.map_cons, convList, ih, elemFactor, List.sum_cons]
    exact conv_delta_delta _ _

/-- `convList` of `elemDiff` over a list of length `j` has `ℓ¹` norm at most `2^j`. -/
lemma l1Norm_convList_elemDiff (L : List I) :
    Summable (fun x => |convList (L.map elemDiff) x|) ∧
    l1Norm (convList (L.map elemDiff)) ≤ 2 ^ L.length := by
  obtain ⟨h1, h2⟩ := summable_abs_convList (L.map elemDiff) (fun f hf => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact summable_abs_elemDiff i)
  refine ⟨h1, le_trans h2 ?_⟩
  rw [List.map_map]
  have hmap : List.map (l1Norm ∘ elemDiff) L = List.replicate L.length (2 : ℝ) := by
    clear h1 h2
    induction L with
    | nil => rfl
    | cons i is ih => simp [ih, l1Norm_elemDiff, List.replicate_succ]
  rw [hmap, List.prod_replicate]

/-- For a single coordinate `i`, the 1D Poisson mass function embedded in `I → ℕ`. -/
noncomputable def poissonSingle (rate : ℝ) (i : I) (x : I → ℕ) : ℝ :=
  if ∀ j : I, j ≠ i → x j = 0
  then Real.exp (-rate) * rate ^ (x i) / (Nat.factorial (x i) : ℝ)
  else 0

/-- Exact series identity for a single coordinate:
`∑' j : ℕ, (rate ^ j / j!) * convPow (elemDiff i) j x = poissonSingle rate i x`. -/
lemma tsum_convPow_elemDiff_eq_poissonSingle (rate : ℝ) (i : I) (x : I → ℕ) :
    HasSum (fun j : ℕ => (rate ^ j / (Nat.factorial j : ℝ)) * convPow (elemDiff i) j x)
      (poissonSingle rate i x) := by
  -- First compute `convPow (elemDiff i) j x` explicitly via the binomial theorem!
  have hpow : ∀ j : ℕ, convPow (elemDiff i) j x =
      if (∀ r : I, r ≠ i → x r = 0) ∧ x i ≤ j
      then (Nat.choose j (x i) : ℝ) * (-1 : ℝ) ^ (j - x i)
      else 0 := by
    intro j
    induction j generalizing x with
    | zero =>
      simp only [convPow, delta, Nat.le_zero]
      by_cases h : (∀ r : I, r ≠ i → x r = 0) ∧ x i = 0
      · have hx0 : x = 0 := by
          funext r
          by_cases hr : r = i
          · subst hr; exact h.2
          · exact h.1 r hr
        simp [hx0]
      · have hxne : x ≠ 0 := by
          intro hx0; apply h; simp [hx0]
        simp [hxne, h]
    | succ j ih =>
      simp only [convPow]
      have hconv_sub : conv (elemDiff i) (convPow (elemDiff i) j) x =
          conv (delta (singleCfg i)) (convPow (elemDiff i) j) x -
          conv (delta 0) (convPow (elemDiff i) j) x := by
        unfold conv elemDiff
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hconv_sub, conv_delta_zero_left]
      have hshift : conv (delta (singleCfg i)) (convPow (elemDiff i) j) x =
          if 1 ≤ x i then convPow (elemDiff i) j (x - singleCfg i) else 0 := by
        unfold conv delta
        by_cases h1 : singleCfg i ∈ subConfigs x
        · have hx1 : 1 ≤ x i := by simpa [singleCfg] using mem_subConfigs.mp h1 i
          rw [if_pos hx1, Finset.sum_eq_single (singleCfg i)]
          · simp
          · intro y _ hne; simp [hne]
          · intro hnot; exact absurd h1 hnot
        · have hx0 : ¬ (1 ≤ x i) := by
            intro hge; apply h1
            refine mem_subConfigs.mpr fun r => ?_
            by_cases hr : r = i
            · subst hr; simpa [singleCfg] using hge
            · simp [singleCfg, Pi.single_eq_of_ne hr]
          rw [if_neg hx0]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y ≠ singleCfg i := fun h => h1 (h ▸ hy)
          simp [hne]
      rw [hshift, ih x]
      by_cases hsupp : ∀ r : I, r ≠ i → x r = 0
      · by_cases hxi0 : x i = 0
        · have hnot1 : ¬ (1 ≤ x i) := by omega
          rw [if_neg hnot1, zero_sub, if_pos ⟨hsupp, by omega⟩, if_pos ⟨hsupp, by omega⟩]
          simp [hxi0, pow_succ]
        · have hxi1 : 1 ≤ x i := by omega
          rw [if_pos hxi1, ih (x - singleCfg i)]
          have hsupp' : ∀ r : I, r ≠ i → (x - singleCfg i) r = 0 := by
            intro r hr
            simp [singleCfg, Pi.single_eq_of_ne hr, hsupp r hr]
          have hxi' : (x - singleCfg i) i = x i - 1 := by simp [singleCfg]
          rw [hxi']
          by_cases hle : x i ≤ j
          · have hle1 : x i - 1 ≤ j := by omega
            have hle2 : x i ≤ j + 1 := by omega
            rw [if_pos ⟨hsupp', hle1⟩, if_pos ⟨hsupp, hle⟩, if_pos ⟨hsupp, hle2⟩]
            obtain ⟨m, hm⟩ : ∃ m, x i = m + 1 := ⟨x i - 1, by omega⟩
            rw [hm]
            simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
            have hsub1 : j + 1 - (m + 1) = j - m := by omega
            have hsub2 : j - m = (j - (m + 1)) + 1 := by omega
            rw [hsub1, hsub2, pow_succ]
            ring
          · by_cases heq : x i = j + 1
            · rw [heq]
              have hnot : ¬ ((∀ r : I, r ≠ i → x r = 0) ∧ j + 1 ≤ j) := by omega
              rw [if_pos ⟨hsupp', by omega⟩, if_neg hnot, if_pos ⟨hsupp, le_refl _⟩]
              simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, Nat.sub_self,
                pow_zero, mul_one, sub_zero]
            · have hnot1 : ¬ ((∀ r : I, r ≠ i → (x - singleCfg i) r = 0) ∧ x i - 1 ≤ j) := by omega
              have hnot2 : ¬ ((∀ r : I, r ≠ i → x r = 0) ∧ x i ≤ j) := by omega
              have hnot3 : ¬ ((∀ r : I, r ≠ i → x r = 0) ∧ x i ≤ j + 1) := by omega
              rw [if_neg hnot1, if_neg hnot2, if_neg hnot3, sub_self]
      · have hnot1 : ¬ ((∀ r : I, r ≠ i → x r = 0) ∧ x i ≤ j) := fun h => hsupp h.1
        have hnot2 : ¬ ((∀ r : I, r ≠ i → x r = 0) ∧ x i ≤ j + 1) := fun h => hsupp h.1
        rw [if_neg hnot1, if_neg hnot2, sub_zero]
        split_ifs with h1
        · rw [ih (x - singleCfg i)]
          have hnot' : ¬ ((∀ r : I, r ≠ i → (x - singleCfg i) r = 0) ∧ (x - singleCfg i) i ≤ j) := by
            intro h; apply hsupp; intro r hr
            have := h.1 r hr
            simpa [singleCfg, Pi.single_eq_of_ne hr] using this
          rw [if_neg hnot']
        · rfl
  simp_rw [hpow]
  by_cases hsupp : ∀ r : I, r ≠ i → x r = 0
  · simp only [poissonSingle]
    rw [if_pos hsupp]
    have hsimp : ∀ j : ℕ,
        (if (∀ r : I, r ≠ i → x r = 0) ∧ x i ≤ j
         then (Nat.choose j (x i) : ℝ) * (-1 : ℝ) ^ (j - x i) else 0) =
        (if x i ≤ j then (Nat.choose j (x i) : ℝ) * (-1 : ℝ) ^ (j - x i) else 0) := by
      intro j
      by_cases hle : x i ≤ j
      · rw [if_pos ⟨hsupp, hle⟩, if_pos hle]
      · rw [if_neg (fun h => hle h.2), if_neg hle]
    simp_rw [hsimp]
    rw [← hasSum_nat_add_iff' (x i)]
    have hzero : ∑ j ∈ Finset.range (x i),
        (rate ^ j / (Nat.factorial j : ℝ)) *
          (if x i ≤ j then (Nat.choose j (x i) : ℝ) * (-1 : ℝ) ^ (j - x i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : ¬ (x i ≤ j) := by have := Finset.mem_range.mp hj; omega
      simp [hlt]
    rw [hzero, sub_zero]
    have hterm : ∀ m : ℕ,
        (rate ^ (m + x i) / (Nat.factorial (m + x i) : ℝ)) *
          (if x i ≤ m + x i then (Nat.choose (m + x i) (x i) : ℝ) * (-1 : ℝ) ^ (m + x i - x i) else 0) =
        (rate ^ (x i) / (Nat.factorial (x i) : ℝ)) * ((-rate) ^ m / (Nat.factorial m : ℝ)) := by
      intro m
      rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
      have hch : (Nat.choose (m + x i) (x i) : ℝ) * (Nat.factorial (x i) : ℝ) * (Nat.factorial m : ℝ) =
          (Nat.factorial (m + x i) : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (x i) m)
        rw [Nat.add_sub_cancel] at hnat
        exact_mod_cast hnat
      have hfac1 : (Nat.factorial (m + x i) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfac2 : (Nat.factorial (x i) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfac3 : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hpow_r : rate ^ (m + x i) * (-1 : ℝ) ^ m = rate ^ (x i) * (-rate) ^ m := by
        rw [pow_add, mul_comm (rate ^ m), mul_assoc, ← mul_pow]; ring
      field_simp [hfac1, hfac2, hfac3]
      calc rate ^ (m + x i) * (Nat.choose (m + x i) (x i) : ℝ) * (-1) ^ m *
            (Nat.factorial (x i) : ℝ) * (Nat.factorial m : ℝ)
          = (rate ^ (m + x i) * (-1) ^ m) *
            ((Nat.choose (m + x i) (x i) : ℝ) * (Nat.factorial (x i) : ℝ) * (Nat.factorial m : ℝ)) := by ring
        _ = (rate ^ (x i) * (-rate) ^ m) * (Nat.factorial (m + x i) : ℝ) := by rw [hpow_r, hch]
        _ = (Nat.factorial (m + x i) : ℝ) * (rate ^ (x i) * (-rate) ^ m) := by ring
        _ = _ := by ring
    simp_rw [hterm]
    have hexp : HasSum (fun m : ℕ => (-rate) ^ m / (Nat.factorial m : ℝ)) (Real.exp (-rate)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-rate)
    have hmul := hexp.mul_left (rate ^ (x i) / (Nat.factorial (x i) : ℝ))
    convert hmul using 1
    ring
  · simp only [poissonSingle, hsupp, ↓reduceIte, false_and, mul_zero]
    exact hasSum_zero

/-- `poissonProb rate` equals the convolution product of `poissonSingle rate i` over `i : I`. -/
lemma convList_poissonSingle (rate : ℝ) (L : List I) (hL : L.Nodup) :
    convList (L.map (poissonSingle rate)) = fun x =>
      if ∀ j : I, j ∉ L → x j = 0
      then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ (x i) / (Nat.factorial (x i) : ℝ)
      else 0 := by
  induction L with
  | nil =>
    ext x
    simp only [List.map_nil, convList, delta, List.not_mem_nil, not_false_eq_true, forall_const,
      List.toFinset_nil, Finset.prod_empty]
    by_cases hx : x = 0
    · subst hx; simp
    · have hnot : ¬ (∀ j : I, x j = 0) := fun h => hx (funext h)
      simp [hx, hnot]
  | cons a L ih =>
    obtain ⟨haL, hLnodup⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, convList, ih hLnodup]
    ext x
    unfold conv
    -- Only `y = Pi.single a (x a)` can make `poissonSingle rate a y ≠ 0` and `(x - y) a = 0`!
    let y₀ : I → ℕ := Pi.single a (x a)
    have hy₀_mem : y₀ ∈ subConfigs x := mem_subConfigs.mpr fun j => by
      by_cases hj : j = a
      · subst hj; simp [y₀]
      · simp [y₀, Pi.single_eq_of_ne hj]
    have hsum_single :
        ∑ y ∈ subConfigs x, poissonSingle rate a y *
          (if ∀ j : I, j ∉ L → (x - y) j = 0
           then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ ((x - y) i) / (Nat.factorial ((x - y) i) : ℝ)
           else 0) =
        poissonSingle rate a y₀ *
          (if ∀ j : I, j ∉ L → (x - y₀) j = 0
           then ∏ i ∈ L.toFinset, Real.exp (-rate) * rate ^ ((x - y₀) i) / (Nat.factorial ((x - y₀) i) : ℝ)
           else 0) := by
      refine Finset.sum_eq_single y₀ ?_ (fun h => absurd hy₀_mem h)
      intro y hy hne
      by_cases h1 : ∀ j : I, j ≠ a → y j = 0
      · have hya : y a ≠ x a := by
          intro heq; apply hne; funext j
          by_cases hj : j = a
          · subst hj; simp [y₀, heq]
          · simp [y₀, Pi.single_eq_of_ne hj, h1 j hj]
        have hnot2 : ¬ (∀ j : I, j ∉ L → (x - y) j = 0) := by
          intro h2
          have := h2 a haL
          have hle := mem_subConfigs.mp hy a
          simp only [Pi.sub_apply] at this
          omega
        rw [if_neg hnot2, mul_zero]
      · simp [poissonSingle, h1]
    rw [hsum_single]
    have hy₀_supp : ∀ j : I, j ≠ a → y₀ j = 0 := fun j hj => Pi.single_eq_of_ne hj _
    have hpS : poissonSingle rate a y₀ = Real.exp (-rate) * rate ^ (x a) / (Nat.factorial (x a) : ℝ) := by
      unfold poissonSingle
      rw [if_pos hy₀_supp]
      simp [y₀]
    rw [hpS]
    have hiff : (∀ j : I, j ∉ L → (x - y₀) j = 0) ↔ (∀ j : I, j ∉ a :: L → x j = 0) := by
      constructor
      · intro h j hj
        have hne : j ≠ a := fun heq => hj (heq ▸ List.mem_cons_self)
        have hjL : j ∉ L := fun hm => hj (List.mem_cons_of_mem a hm)
        have h1 := h j hjL
        simp only [y₀, Pi.sub_apply, Pi.single_eq_of_ne hne, Nat.sub_zero] at h1
        exact h1
      · intro h j hjL
        by_cases hj : j = a
        · subst hj; simp [y₀]
        · have hjcons : j ∉ a :: L := by simp [hj, hjL]
          simp only [y₀, Pi.sub_apply, Pi.single_eq_of_ne hj, Nat.sub_zero]
          exact h j hjcons
    by_cases hc : ∀ j : I, j ∉ a :: L → x j = 0
    · rw [if_pos (hiff.mpr hc), if_pos hc, List.toFinset_cons]
      rw [Finset.prod_insert (f := fun i => Real.exp (-rate) * rate ^ (x i) / (Nat.factorial (x i) : ℝ))
        (by simpa using haL)]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun heq => haL (heq ▸ List.mem_toFinset.mp hi)
      simp [y₀, Pi.single_eq_of_ne hia]
    · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]

/-- **Exponential series identity for `poissonProb`**:
For `Z = rate • ∑ i : I, elemDiff i`, `poissonProb rate` is the `ℓ¹`-limit of
`∑_{j < M} (1 / j!) • convPow Z j`, i.e., for every `x : I → ℕ`,
`HasSum (fun j => (1 / j!) * convPow Z j x) (poissonProb rate x)`. -/
lemma hasSum_convPow_eq_poissonProb (rate : ℝ) (hr : 0 ≤ rate) :
    let Z : (I → ℕ) → ℝ := fun x => ∑ i : I, rate * elemDiff i x
    ∀ x : I → ℕ, HasSum (fun j : ℕ => (1 / (Nat.factorial j : ℝ)) * convPow Z j x)
      (poissonProb rate x) := by
  intro Z
  -- Prove for any nodup list `L : List I` by induction on `L` using Cauchy product of `HasSum`!
  have hind : ∀ (L : List I), L.Nodup →
      let ZL : (I → ℕ) → ℝ := fun x => ∑ i ∈ L.toFinset, rate * elemDiff i x
      ∀ x : I → ℕ, HasSum (fun j : ℕ => (1 / (Nat.factorial j : ℝ)) * convPow ZL j x)
        (convList (L.map (poissonSingle rate)) x) := by
    intro L hL
    induction L with
    | nil =>
      intro ZL x
      have hZL : ZL = 0 := by ext y; simp [ZL]
      simp only [List.map_nil, convList]
      have h0 : ∀ j : ℕ, (1 / (Nat.factorial j : ℝ)) * convPow ZL j x =
          if j = 0 then delta 0 x else 0 := by
        intro j
        cases j with
        | zero => simp [convPow]
        | succ j =>
          simp only [convPow, hZL, Nat.succ_ne_zero, ↓reduceIte]
          have : conv (0 : (I → ℕ) → ℝ) (convPow 0 j) x = 0 := by simp [conv]
          rw [this, mul_zero]
      simp_rw [h0]
      exact hasSum_ite_eq 0 (delta 0 x)
    | cons a L ih =>
      obtain ⟨haL, hLnodup⟩ := List.nodup_cons.mp hL
      intro ZL x
      let Za : (I → ℕ) → ℝ := fun y => rate * elemDiff a y
      let ZL' : (I → ℕ) → ℝ := fun y => ∑ i ∈ L.toFinset, rate * elemDiff i y
      have hZL_eq : ZL = fun y => Za y + ZL' y := by
        ext y
        simp only [ZL, Za, ZL', List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using haL)]
      -- Binomial theorem for `convPow (Za + ZL') j`!
      have hbinom : ∀ j : ℕ, convPow ZL j = fun y =>
          ∑ k ∈ Finset.range (j + 1),
            (Nat.choose j k : ℝ) * conv (convPow Za k) (convPow ZL' (j - k)) y := by
        intro j
        induction j with
        | zero =>
          ext y
          simp [convPow, conv_delta_zero_right]
        | succ j ihj =>
          ext y
          simp only [convPow]
          rw [ihj, hZL_eq, conv_add_left]
          rw [conv_sum_right, conv_sum_right]
          dsimp only
          have h1 : ∀ k ∈ Finset.range (j + 1),
              conv Za (fun z => (Nat.choose j k : ℝ) * conv (convPow Za k) (convPow ZL' (j - k)) z) y =
              (Nat.choose j k : ℝ) * conv (convPow Za (k + 1)) (convPow ZL' (j - k)) y := by
            intro k _
            rw [conv_smul_right, ← conv_assoc]; rfl
          have h2 : ∀ k ∈ Finset.range (j + 1),
              conv ZL' (fun z => (Nat.choose j k : ℝ) * conv (convPow Za k) (convPow ZL' (j - k)) z) y =
              (Nat.choose j k : ℝ) * conv (convPow Za k) (convPow ZL' (j - k + 1)) y := by
            intro k _
            rw [conv_smul_right, ← conv_assoc, conv_comm ZL' (convPow Za k), conv_assoc]; rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
          -- Pascal's identity:
          rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
          rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          have hRHS : ∑ k ∈ Finset.range (j + 1 + 1),
              (Nat.choose (j + 1) k : ℝ) * conv (convPow Za k) (convPow ZL' (j + 1 - k)) y =
              conv (convPow Za 0) (convPow ZL' (j + 1)) y +
              (∑ k ∈ Finset.range j, (Nat.choose (j + 1) (k + 1) : ℝ) *
                conv (convPow Za (k + 1)) (convPow ZL' (j - k)) y) +
              conv (convPow Za (j + 1)) (convPow ZL' 0) y := by
            rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
            rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
            have hmid' : ∑ k ∈ Finset.range j,
                (Nat.choose (j + 1) (k + 1) : ℝ) * conv (convPow Za (k + 1)) (convPow ZL' (j + 1 - (k + 1))) y =
                ∑ k ∈ Finset.range j,
                (Nat.choose (j + 1) (k + 1) : ℝ) * conv (convPow Za (k + 1)) (convPow ZL' (j - k)) y :=
              Finset.sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ]
            rw [hmid']; ring
          have hmid :
              (∑ k ∈ Finset.range j, (Nat.choose j k : ℝ) * conv (convPow Za (k + 1)) (convPow ZL' (j - k)) y) +
              (∑ k ∈ Finset.range j, (Nat.choose j (k + 1) : ℝ) * conv (convPow Za (k + 1)) (convPow ZL' (j - (k + 1) + 1)) y) =
              ∑ k ∈ Finset.range j, (Nat.choose (j + 1) (k + 1) : ℝ) * conv (convPow Za (k + 1)) (convPow ZL' (j - k)) y := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k < j := Finset.mem_range.mp hk
            have hsub : j - (k + 1) + 1 = j - k := by omega
            rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
            ring
          rw [hRHS, ← hmid]
          ring
      -- Rewrite each `j`-term as a finite sum over `y ∈ subConfigs x` of a Cauchy product over `k ≤ j`!
      have hterm_j : ∀ j : ℕ,
          (1 / (Nat.factorial j : ℝ)) * convPow ZL j x =
          ∑ y ∈ subConfigs x, ∑ k ∈ Finset.range (j + 1),
            ((1 / (Nat.factorial k : ℝ)) * convPow Za k y) *
            ((1 / (Nat.factorial (j - k) : ℝ)) * convPow ZL' (j - k) (x - y)) := by
        intro j
        rw [hbinom j, Finset.mul_sum]
        simp_rw [conv, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hch : (Nat.choose j k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ) =
            (Nat.factorial j : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
        have hf1 : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hf2 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hf3 : (Nat.factorial (j - k) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp [hf1, hf2, hf3]
        calc (Nat.choose j k : ℝ) * convPow Za k y * convPow ZL' (j - k) (x - y) *
              (Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ)
            = ((Nat.choose j k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ)) *
              (convPow Za k y * convPow ZL' (j - k) (x - y)) := by ring
          _ = (Nat.factorial j : ℝ) * (convPow Za k y * convPow ZL' (j - k) (x - y)) := by rw [hch]
          _ = _ := by ring
      simp_rw [hterm_j]
      simp only [List.map_cons, convList, conv]
      refine hasSum_sum fun y _ => ?_
      have hZa_pow_fun : ∀ k : ℕ, convPow Za k = fun z => rate ^ k * convPow (elemDiff a) k z := by
        intro k
        induction k with
        | zero => ext z; simp [convPow]
        | succ k ihk =>
          ext z
          simp only [convPow, Za, conv_smul_left, pow_succ', ihk, conv_smul_right]
          ring
      have hZa_pow : ∀ k : ℕ, convPow Za k y = rate ^ k * convPow (elemDiff a) k y :=
        fun k => congrFun (hZa_pow_fun k) y
      have hA_sum : HasSum (fun k : ℕ => (1 / (Nat.factorial k : ℝ)) * convPow Za k y)
          (poissonSingle rate a y) := by
        have h := tsum_convPow_elemDiff_eq_poissonSingle rate a y
        convert h using 1
        funext k; rw [hZa_pow k]; ring
      have hB_sum : HasSum (fun m : ℕ => (1 / (Nat.factorial m : ℝ)) * convPow ZL' m (x - y))
          (convList (L.map (poissonSingle rate)) (x - y)) := ih hLnodup (x - y)
      have hA_abs : Summable (fun k : ℕ => |(1 / (Nat.factorial k : ℝ)) * convPow Za k y|) := by
        have hZa_l1 : Summable (fun z : I → ℕ => |Za z|) := summable_abs_smul rate (summable_abs_elemDiff a)
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
          (Real.summable_pow_div_factorial (l1Norm Za))
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial k : ℝ))]
        have hle1 : |convPow Za k y| ≤ l1Norm (convPow Za k) :=
          Summable.le_tsum (summable_abs_convPow hZa_l1 k).1 y (fun _ _ => abs_nonneg _)
        have hle2 : l1Norm (convPow Za k) ≤ (l1Norm Za) ^ k := (summable_abs_convPow hZa_l1 k).2
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (le_trans hle1 hle2) (by positivity)
      have hB_abs : Summable (fun m : ℕ => |(1 / (Nat.factorial m : ℝ)) * convPow ZL' m (x - y)|) := by
        have hZL'_l1 : Summable (fun z : I → ℕ => |ZL' z|) :=
          (l1Norm_sum_le L.toFinset (fun i z => rate * elemDiff i z)
            (fun i _ => summable_abs_smul rate (summable_abs_elemDiff i))).1
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
          (Real.summable_pow_div_factorial (l1Norm ZL'))
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial m : ℝ))]
        have hle1 : |convPow ZL' m (x - y)| ≤ l1Norm (convPow ZL' m) :=
          Summable.le_tsum (summable_abs_convPow hZL'_l1 m).1 (x - y) (fun _ _ => abs_nonneg _)
        have hle2 : l1Norm (convPow ZL' m) ≤ (l1Norm ZL') ^ m := (summable_abs_convPow hZL'_l1 m).2
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (le_trans hle1 hle2) (by positivity)
      have hA_norm : Summable (fun k : ℕ => ‖(1 / (Nat.factorial k : ℝ)) * convPow Za k y‖) := by
        simpa only [Real.norm_eq_abs] using hA_abs
      have hB_norm : Summable (fun m : ℕ => ‖(1 / (Nat.factorial m : ℝ)) * convPow ZL' m (x - y)‖) := by
        simpa only [Real.norm_eq_abs] using hB_abs
      have hcp := hasSum_sum_range_mul_of_summable_norm hA_norm hB_norm
      rw [hA_sum.tsum_eq, hB_sum.tsum_eq] at hcp
      exact hcp
  -- Specialize `hind` to `L = Finset.univ.toList`!
  let L : List I := (Finset.univ : Finset I).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLtoFinset : L.toFinset = Finset.univ := by ext i; simp [L]
  intro x
  have h1 := hind L hLnodup x
  rw [convList_poissonSingle rate L hLnodup] at h1
  dsimp only at h1
  have hall : ∀ j : I, j ∉ L → x j = 0 := fun j hj => absurd (Finset.mem_toList.mpr (Finset.mem_univ j)) hj
  rw [if_pos hall, hLtoFinset] at h1
  exact h1

/-- `poissonProb rate` is summable (with total mass `1` when `rate ≥ 0`). -/
lemma summable_poissonProb (rate : ℝ) (hr : 0 ≤ rate) :
    Summable (fun x : I → ℕ => |poissonProb rate x|) := by
  let L : List I := (Finset.univ : Finset I).toList
  have hLnodup : L.Nodup := Finset.nodup_toList _
  have hLtoFinset : L.toFinset = Finset.univ := by ext i; simp [L]
  have hconv_eq : convList (L.map (poissonSingle rate)) = poissonProb rate := by
    rw [convList_poissonSingle rate L hLnodup]
    ext x
    have hall : ∀ j : I, j ∉ L → x j = 0 :=
      fun j hj => absurd (Finset.mem_toList.mpr (Finset.mem_univ j)) hj
    rw [if_pos hall, hLtoFinset]
    rfl
  rw [← hconv_eq]
  refine (summable_abs_convList (L.map (poissonSingle rate)) fun f hf => ?_).1
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  -- `poissonSingle rate i` is supported on `{Pi.single i k | k : ℕ}`.
  have h1d : Summable (fun k : ℕ => |Real.exp (-rate) * rate ^ k / (Nat.factorial k : ℝ)|) := by
    have hnn : ∀ k : ℕ, 0 ≤ Real.exp (-rate) * rate ^ k / (Nat.factorial k : ℝ) := fun k => by positivity
    simp_rw [abs_of_nonneg (hnn _)]
    have h := (Real.summable_pow_div_factorial rate).mul_left (Real.exp (-rate))
    convert h using 1; ext k; ring
  have hinj : Function.Injective (fun k : ℕ => (Pi.single i k : I → ℕ)) :=
    Pi.single_injective (M := fun _ : I => ℕ) i
  have hcomp : Summable (fun x : I → ℕ => |poissonSingle rate i x|) := by
    refine (Function.Injective.summable_iff hinj (fun x hx => ?_)).mp ?_
    · have hnot : ¬ (∀ j : I, j ≠ i → x j = 0) := by
        intro hall
        apply hx
        refine ⟨x i, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, hall j hj]
      simp [poissonSingle, hnot]
    · convert h1d using 1
      ext k
      have hall : ∀ j : I, j ≠ i → (Pi.single i k : I → ℕ) j = 0 :=
        fun j hj => Pi.single_eq_of_ne (M := fun _ : I => ℕ) hj k
      change |poissonSingle rate i (Pi.single i k)| = _
      unfold poissonSingle
      rw [if_pos hall, Pi.single_eq_same]
  exact hcomp

end ConvAlgebra

section TVAndPoisson

/-- Data-processing inequality for `tvDist`: applying any function `φ : α → β` cannot increase
total variation distance. -/
lemma tvDist_pushforward_le {α β : Type*} (φ : α → β) (p q : α → ℝ)
    (hpq : Summable (fun x : α => |p x - q x|)) :
    tvDist (fun b => ∑' x : { x : α // φ x = b }, p x.1)
           (fun b => ∑' x : { x : α // φ x = b }, q x.1) ≤ tvDist p q := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hfib_sum : ∀ b : β, Summable (fun x : { x : α // φ x = b } => |p x.1 - q x.1|) := fun b =>
    hpq.comp_injective Subtype.val_injective
  have hfib_le : ∀ b : β,
      |(∑' x : { x : α // φ x = b }, p x.1) - (∑' x : { x : α // φ x = b }, q x.1)| ≤
        ∑' x : { x : α // φ x = b }, |p x.1 - q x.1| := by
    intro b
    by_cases hp : Summable (fun x : { x : α // φ x = b } => p x.1)
    · by_cases hq : Summable (fun x : { x : α // φ x = b } => q x.1)
      · rw [← Summable.tsum_sub hp hq]
        have hnorm_sum : Summable (fun x : { x : α // φ x = b } => ‖p x.1 - q x.1‖) := by
          simp only [Real.norm_eq_abs]
          exact hfib_sum b
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      · -- If `q` is not summable on the fiber while `p` is, `p - q` cannot be summable, contradiction.
        exfalso
        have hsub : Summable (fun x : { x : α // φ x = b } => p x.1 - q x.1) :=
          Summable.of_abs (hfib_sum b)
        have : Summable (fun x : { x : α // φ x = b } => p x.1 - (p x.1 - q x.1)) := hp.sub hsub
        exact hq (by simpa using this)
    · by_cases hq : Summable (fun x : { x : α // φ x = b } => q x.1)
      · exfalso
        have hsub : Summable (fun x : { x : α // φ x = b } => p x.1 - q x.1) :=
          Summable.of_abs (hfib_sum b)
        have : Summable (fun x : { x : α // φ x = b } => (p x.1 - q x.1) + q x.1) := hsub.add hq
        exact hp (by simpa using this)
      · rw [tsum_eq_zero_of_not_summable hp, tsum_eq_zero_of_not_summable hq, sub_self, abs_zero]
        exact tsum_nonneg fun _ => abs_nonneg _
  -- Sum over `b : β` via `tsum_sigma'`.
  let e : α ≃ (b : β) × { x : α // φ x = b } :=
    { toFun := fun x => ⟨φ x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
  have hsigma_sum : Summable (fun z : (b : β) × { x : α // φ x = b } => |p z.2.1 - q z.2.1|) :=
    hpq.comp_injective e.symm.injective
  have houter_hasSum :
      HasSum (fun b : β => ∑' x : { x : α // φ x = b }, |p x.1 - q x.1|)
        (∑' z : (b : β) × { x : α // φ x = b }, |p z.2.1 - q z.2.1|) :=
    hsigma_sum.hasSum.sigma (fun b => (hfib_sum b).hasSum)
  have houter_sum : Summable (fun b : β => ∑' x : { x : α // φ x = b }, |p x.1 - q x.1|) :=
    houter_hasSum.summable
  have htsum_eq : ∑' b : β, ∑' x : { x : α // φ x = b }, |p x.1 - q x.1| = ∑' x : α, |p x - q x| := by
    rw [houter_hasSum.tsum_eq]
    exact (Equiv.tsum_eq e (fun z => |p z.2.1 - q z.2.1|)).symm
  rw [← htsum_eq]
  have hLHS_sum : Summable (fun b : β =>
      |(∑' x : { x : α // φ x = b }, p x.1) - (∑' x : { x : α // φ x = b }, q x.1)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hfib_le houter_sum
  exact Summable.tsum_le_tsum hfib_le hLHS_sum houter_sum

/-- For `μ ≥ 0`, `1 - e^{-μ}(1 + μ) ≤ μ^2 / 2` (tail probability `Pr(Pois(μ) ≥ 2) ≤ μ^2 / 2`). -/
lemma one_sub_exp_mul_one_add_le {μ : ℝ} (hμ : 0 ≤ μ) :
    1 - Real.exp (-μ) * (1 + μ) ≤ μ ^ 2 / 2 := by
  -- Equivalent to `1 + μ + μ^2 / 2 ≥ (1 + μ) ...`, actually `e^μ ≥ 1 + μ + μ^2 / 2`!
  -- Multiply by `e^μ > 0`: `e^μ - (1 + μ) ≤ (μ^2 / 2) * e^μ`? Wait:
  -- We want `1 - (1 + μ) e^{-μ} ≤ μ^2 / 2`, i.e., `1 - μ^2 / 2 ≤ (1 + μ) e^{-μ}`,
  -- i.e., `(1 - μ^2 / 2) e^μ ≤ 1 + μ`? NO! Look:
  -- `e^{-μ} ≥ 1 - μ` (from `Real.add_one_le_exp (-μ)`!), so:
  -- `(1 + μ) e^{-μ} ≥ (1 + μ)(1 - μ) = 1 - μ^2`, wait that gives `μ^2`, not `μ^2 / 2`!
  -- To get `μ^2 / 2`: `e^μ ≥ 1 + μ + μ^2 / 2` is NOT enough, we need `e^{-μ} ≥ 1 - μ + μ^2 / 2 - μ^3 / 6`...
  -- Actually: `1 - e^{-μ}(1 + μ) = ∑_{k=2}^∞ e^{-μ} μ^k / k! = e^{-μ} μ^2 ∑_{m=0}^∞ μ^m / (m+2)! ≤ e^{-μ} (μ^2 / 2) ∑_{m=0}^∞ μ^m / m! = e^{-μ} (μ^2 / 2) e^μ = μ^2 / 2`!!
  -- WHOA!! That proof is 5 LINES and works for ALL `μ ≥ 0`!!
  have hexp : HasSum (fun k : ℕ => μ ^ k / (Nat.factorial k : ℝ)) (Real.exp μ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) μ
  have hshift := (hasSum_nat_add_iff' 2).mpr hexp
  have hsum2 : ∑ k ∈ Finset.range 2, μ ^ k / (Nat.factorial k : ℝ) = 1 + μ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hsum2] at hshift
  -- `Real.exp μ - (1 + μ) = ∑' m, μ^{m+2} / (m+2)! ≤ (μ^2 / 2) * ∑' m, μ^m / m! = (μ^2 / 2) * Real.exp μ`!
  have hle_term : ∀ m : ℕ, μ ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) ≤
      (μ ^ 2 / 2) * (μ ^ m / (Nat.factorial m : ℝ)) := by
    intro m
    have hfac : 2 * Nat.factorial m ≤ Nat.factorial (m + 2) := by
      simp only [Nat.factorial_succ]
      have h2 : 2 ≤ (m + 2) * (m + 1) := by nlinarith
      calc 2 * Nat.factorial m ≤ (m + 2) * (m + 1) * Nat.factorial m :=
            Nat.mul_le_mul_right _ h2
        _ = (m + 1 + 1) * ((m + 1) * Nat.factorial m) := by ring
    have hfacR : (2 : ℝ) * (Nat.factorial m : ℝ) ≤ (Nat.factorial (m + 2) : ℝ) := by
      exact_mod_cast hfac
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 2) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hfac_m_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    rw [pow_add]
    have h1 : μ ^ m * μ ^ 2 / (Nat.factorial (m + 2) : ℝ) ≤
        μ ^ m * μ ^ 2 / (2 * (Nat.factorial m : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfacR
    linarith [show μ ^ m * μ ^ 2 / (2 * (Nat.factorial m : ℝ)) =
        (μ ^ 2 / 2) * (μ ^ m / (Nat.factorial m : ℝ)) by ring]
  have htsum_le : Real.exp μ - (1 + μ) ≤ (μ ^ 2 / 2) * Real.exp μ := by
    rw [← hshift.tsum_eq, ← (hexp.mul_left (μ ^ 2 / 2)).tsum_eq]
    exact Summable.tsum_le_tsum hle_term hshift.summable (hexp.mul_left _).summable
  have hpos : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
  have hmul := mul_le_mul_of_nonneg_left htsum_le (le_of_lt hpos)
  rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hrhs : Real.exp (-μ) * ((μ ^ 2 / 2) * Real.exp μ) = μ ^ 2 / 2 := by
    rw [mul_comm (μ ^ 2 / 2), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hrhs] at hmul
  exact hmul

end TVAndPoisson

section AnalyticBounds

/-- Lower bound `R! ≥ (R / e)^R` for all `R : ℕ`. -/
lemma factorial_ge_pow_div_exp (R : ℕ) :
    ((R : ℝ) / Real.exp 1) ^ R ≤ (Nat.factorial R : ℝ) := by
  -- Follows directly from `R^R / R! ≤ ∑' k, R^k / k! = exp R = (exp 1)^R`!
  have hle : (R : ℝ) ^ R / (Nat.factorial R : ℝ) ≤ Real.exp (R : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) R) (R + 1)
    have hsingle : (R : ℝ) ^ R / (Nat.factorial R : ℝ) ≤
        ∑ k ∈ Finset.range (R + 1), (R : ℝ) ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k => (R : ℝ) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self R))
    exact le_trans hsingle hsum
  have hexpR : Real.exp (R : ℝ) = (Real.exp 1) ^ R := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexpR, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos R)] at hle
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) R)]
  linarith

/-- `exp (3/8) < 3/2` via degree-4 Taylor majorant (`Real.exp_bound`). -/
lemma exp_three_eighths_lt : Real.exp (3 / 8 : ℝ) < 3 / 2 := by
  have hb := Real.exp_bound (x := (3 / 8 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  rw [abs_le] at hb
  have hsum : ∑ m ∈ Finset.range 5, (3 / 8 : ℝ) ^ m / (Nat.factorial m : ℝ) =
      1 + 3 / 8 + (3 / 8) ^ 2 / 2 + (3 / 8) ^ 3 / 6 + (3 / 8) ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  norm_num [Nat.factorial] at hb
  linarith

/-- `exp (9/8) < 16/5` via `exp (9/16)` squared. -/
lemma exp_nine_eighths_lt : Real.exp (9 / 8 : ℝ) < 16 / 5 := by
  have hb := Real.exp_bound (x := (9 / 16 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  rw [abs_le] at hb
  have hsum : ∑ m ∈ Finset.range 5, (9 / 16 : ℝ) ^ m / (Nat.factorial m : ℝ) =
      1 + 9 / 16 + (9 / 16) ^ 2 / 2 + (9 / 16) ^ 3 / 6 + (9 / 16) ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  norm_num [Nat.factorial] at hb
  have hhalf : Real.exp (9 / 16 : ℝ) < 178 / 100 := by linarith
  have hsq : Real.exp (9 / 8 : ℝ) = (Real.exp (9 / 16 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hsq]
  have hpos : 0 < Real.exp (9 / 16 : ℝ) := Real.exp_pos _
  nlinarith

/-- `etaR R < 1` for all `R ≥ 12`, and `etaR` is strictly decreasing for `R ≥ 12`. -/
lemma etaR_antitone {R : ℕ} (hR : 12 ≤ R) : etaR (R + 1) ≤ etaR R := by
  unfold etaR
  have h1 : 3 * (4 / 5 : ℝ) ^ (R + 1) ≤ 3 * (4 / 5 : ℝ) ^ R := by
    rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) R]
  have h2 : (3 * ((R + 1 : ℕ) : ℝ) + 128 * ((R + 1 : ℕ) : ℝ) ^ 2) * (3 / 8 : ℝ) ^ (R + 1) ≤
      (3 * (R : ℝ) + 128 * (R : ℝ) ^ 2) * (3 / 8 : ℝ) ^ R := by
    rw [pow_succ (3 / 8 : ℝ) R]
    have hRR : (12 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    have hpoly : (3 * ((R : ℝ) + 1) + 128 * ((R : ℝ) + 1) ^ 2) * (3 / 8 : ℝ) ≤
        3 * (R : ℝ) + 128 * (R : ℝ) ^ 2 := by nlinarith
    have hpow_nn : (0 : ℝ) ≤ (3 / 8 : ℝ) ^ R := by positivity
    nlinarith
  linarith

lemma etaR_lt_one {R : ℕ} (hR : 12 ≤ R) : etaR R < 1 := by
  have hle : etaR R ≤ etaR 12 := by
    induction R, hR using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact le_trans (etaR_antitone hm) ih
  have h12 : etaR 12 < 1 := by
    unfold etaR
    norm_num
  linarith

end AnalyticBounds

end InfoTheory.PaperProofs.MrdAgreementProcess
