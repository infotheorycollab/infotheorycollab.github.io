import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Converse

/-! The superposition region in unnormalized form, its convexity and its support function. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Y' Y₁ Y₂ Y₃ Y₄ D U Q : Type} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Y₁]
  [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] [Fintype D] [Fintype U] [Fintype Q]

/-- Conditional mutual information of a law produced by a channel. -/
lemma cmi_out (A : DMC X Y) (v : U → Q → X → ℝ) (R : ProbDist (U × Y × Q))
    (h : ∀ u y q, R.pmf (u, y, q) = out A (v u q) y) :
    condMutualInfo R = ∑ q, (prof A (∑ u, v u q) - ∑ u, prof A (v u q)) := by
  classical
  have e1 (p : U × Q) : (R.map fun t => (t.1, t.2.2)).pmf p = ∑ x, v p.1 p.2 x := by
    obtain ⟨u, q⟩ := p
    rw [← out_total A]
    simp [ProbDist.map, Fintype.sum_prod_type, h, ite_and, Finset.sum_ite_eq]
  have e2 (p : Y × Q) : (R.map fun t => (t.2.1, t.2.2)).pmf p = ∑ u, out A (v u p.2) p.1 := by
    obtain ⟨y, q⟩ := p
    simp [ProbDist.map, Fintype.sum_prod_type, h, ite_and, Finset.sum_ite_eq]
  have e3 (q : Q) : (R.map fun t => t.2.2).pmf q = ∑ u, ∑ x, v u q x := by
    simp only [← out_total A]
    simp [ProbDist.map, Fintype.sum_prod_type, h, Finset.sum_ite_eq]
  unfold condMutualInfo shannonEntropy
  simp only [e1, e2, e3, Fintype.sum_prod_type, h]
  simp only [fun q => show prof A (∑ u, v u q) - ∑ u, prof A (v u q) =
    gap (prof A) (fun u => v u q) from rfl, gap_prof, mi, out_total, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u q => negPLogP (∑ x, v u q x)),
    Finset.sum_comm (f := fun y q => negPLogP (∑ u, out A (v u q) y))]
  have : ∑ u, ∑ y, ∑ q, negPLogP (out A (v u q) y) =
      ∑ q, ∑ u, ∑ y, negPLogP (out A (v u q) y) := by
    exact (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans Finset.sum_comm
  rw [this]

open Classical in
/-- Input vector on the event that the auxiliaries take given values. -/
def fiber {A : Type} [Fintype A] (P : A → ℝ) (u : A → U) (q : A → Q) (x : A → X)
    (u₀ : U) (q₀ : Q) (x₀ : X) : ℝ :=
  ∑ a, if u a = u₀ ∧ q a = q₀ ∧ x a = x₀ then P a else 0

lemma cmi_map {A : Type} [Fintype A] (P : A → ℝ) (u : A → U) (q : A → Q) (x : A → X)
    (W : DMC X Y) (W' : DMC X Y') (π : Y → Y')
    (hW : ∀ x y', (∑ y, open Classical in if π y = y' then W.trans x y else 0) = W'.trans x y')
    (J : ProbDist (A × Y)) (hJ : ∀ a y, J.pmf (a, y) = P a * W.trans (x a) y) :
    condMutualInfo (J.map fun z => (u z.1, π z.2, q z.1)) =
      ∑ q₀, (prof W' (∑ u₀, fiber P u q x u₀ q₀) - ∑ u₀, prof W' (fiber P u q x u₀ q₀)) := by
  classical
  apply cmi_out
  intro u₀ y₀ q₀
  have : out W' (fiber P u q x u₀ q₀) y₀ =
      ∑ a, if u a = u₀ ∧ q a = q₀ then P a * W'.trans (x a) y₀ else 0 := by
    unfold out fiber
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (x a)]
    · by_cases h : u a = u₀ ∧ q a = q₀ <;> simp [h, ← and_assoc]
    · intro b _ hb
      simp [hb.symm]
    · simp
  rw [this]
  simp only [ProbDist.map, Fintype.sum_prod_type, hJ, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : u a = u₀ <;> by_cases h2 : q a = q₀ <;> simp [h1, h2]
  rw [← hW, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

variable (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) (W₃ : DMC X Y₃) (W₄ : DMC X Y₄)

section rates
variable {Q K L M : Type} [Fintype Q] [Fintype K] [Fintype L] [Fintype M]

def rate4 (T : Q → K → L → M → X → ℝ) : ℝ :=
  ∑ q, (prof W₄ (∑ k, ∑ l, ∑ m, T q k l m) - ∑ k, prof W₄ (∑ l, ∑ m, T q k l m))
def rate3 (T : Q → K → L → M → X → ℝ) : ℝ :=
  ∑ q, ∑ k, (prof W₃ (∑ l, ∑ m, T q k l m) - ∑ l, prof W₃ (∑ m, T q k l m))
def rate2 (T : Q → K → L → M → X → ℝ) : ℝ :=
  ∑ q, ∑ k, ∑ l, (prof W₂ (∑ m, T q k l m) - ∑ m, prof W₂ (T q k l m))
def rate1 (T : Q → K → L → M → X → ℝ) : ℝ := ∑ q, ∑ k, ∑ l, ∑ m, prof W₁ (T q k l m)

variable {T : Q → K → L → M → X → ℝ} (hT : ∀ q k l m, 0 ≤ T q k l m)
include hT

lemma rate4_nonneg : 0 ≤ rate4 W₄ T := Finset.sum_nonneg fun q _ =>
  prof_sup W₄ K _ fun k => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hT q k l m
lemma rate3_nonneg : 0 ≤ rate3 W₃ T := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun k _ =>
  prof_sup W₃ L _ fun l => Finset.sum_nonneg fun m _ => hT q k l m
lemma rate2_nonneg : 0 ≤ rate2 W₂ T := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun k _ =>
  Finset.sum_nonneg fun l _ => prof_sup W₂ M _ fun m => hT q k l m
lemma rate1_nonneg : 0 ≤ rate1 W₁ T := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun k _ =>
  Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => prof_nonneg W₁ (hT q k l m)
end rates

/-- The superposition region before closure, with auxiliaries on arbitrary finite types. -/
def Reg : Set (ℝ × ℝ × ℝ × ℝ) := {r | (0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧ 0 ≤ r.2.2.2) ∧
  ∃ (Q K L M : Type) (_ : Fintype Q) (_ : Fintype K) (_ : Fintype L) (_ : Fintype M)
    (T : Q → K → L → M → X → ℝ), (∀ q k l m, 0 ≤ T q k l m) ∧
    ∑ q, ∑ k, ∑ l, ∑ m, ∑ x, T q k l m x = 1 ∧
    r.2.2.2 ≤ rate4 W₄ T ∧ r.2.2.1 ≤ rate3 W₃ T ∧ r.2.1 ≤ rate2 W₂ T ∧ r.1 ≤ rate1 W₁ T}

variable {W₁ W₂ W₃ W₄}

lemma reg_convex : Convex ℝ (Reg W₁ W₂ W₃ W₄) := by
  rintro r ⟨⟨r1, r2, r3, r4⟩, Q, K, L, M, _, _, _, _, T, hT, hs, h4, h3, h2, h1⟩
    r' ⟨⟨r1', r2', r3', r4'⟩, Q', K', L', M', _, _, _, _, T', hT', hs', h4', h3', h2', h1'⟩ a b ha hb hab
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Q ⊕ Q', K ⊕ K', L ⊕ L', M ⊕ M', inferInstance, inferInstance,
    inferInstance, inferInstance, fun
      | .inl q, .inl k, .inl l, .inl m => a • T q k l m
      | .inr q, .inr k, .inr l, .inr m => b • T' q k l m
      | _, _, _, _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 exact add_nonneg (mul_nonneg ha ‹_›) (mul_nonneg hb ‹_›)
  · rintro (q | q) (k | k) (l | l) (m | m) <;>
      first | exact smul_nonneg ha (hT _ _ _ _) | exact smul_nonneg hb (hT' _ _ _ _) | exact le_rfl
  · simp only [Fintype.sum_sum_type, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Finset.sum_const_zero, add_zero, zero_add, ← Finset.mul_sum, hs, hs', mul_one, hab]
  · have s (q) : 0 ≤ ∑ k, ∑ l, ∑ m, T q k l m := Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hT q k l m
    have s' (q) : 0 ≤ ∑ k, ∑ l, ∑ m, T' q k l m := Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hT' q k l m
    have t (q k) : 0 ≤ ∑ l, ∑ m, T q k l m :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hT q k l m
    have t' (q k) : 0 ≤ ∑ l, ∑ m, T' q k l m :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hT' q k l m
    refine (add_le_add (mul_le_mul_of_nonneg_left h4 ha) (mul_le_mul_of_nonneg_left h4' hb)).trans
      (le_of_eq ?_)
    simp only [rate4, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, zero_add,
      ← Finset.smul_sum, prof_hom W₄ _ _ ha (s _), prof_hom W₄ _ _ hb (s' _),
      prof_hom W₄ _ _ ha (t _ _), prof_hom W₄ _ _ hb (t' _ _), (prof_hom W₄).zero,
      ← Finset.mul_sum, ← mul_sub]
  · have t (q k) : 0 ≤ ∑ l, ∑ m, T q k l m :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hT q k l m
    have t' (q k) : 0 ≤ ∑ l, ∑ m, T' q k l m :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => hT' q k l m
    have u (q k l) : 0 ≤ ∑ m, T q k l m := Finset.sum_nonneg fun m _ => hT q k l m
    have u' (q k l) : 0 ≤ ∑ m, T' q k l m := Finset.sum_nonneg fun m _ => hT' q k l m
    refine (add_le_add (mul_le_mul_of_nonneg_left h3 ha) (mul_le_mul_of_nonneg_left h3' hb)).trans
      (le_of_eq ?_)
    simp only [rate3, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, zero_add, sub_zero,
      ← Finset.smul_sum, prof_hom W₃ _ _ ha (t _ _), prof_hom W₃ _ _ hb (t' _ _),
      prof_hom W₃ _ _ ha (u _ _ _), prof_hom W₃ _ _ hb (u' _ _ _), (prof_hom W₃).zero,
      ← Finset.mul_sum, ← mul_sub]
  · have u (q k l) : 0 ≤ ∑ m, T q k l m := Finset.sum_nonneg fun m _ => hT q k l m
    have u' (q k l) : 0 ≤ ∑ m, T' q k l m := Finset.sum_nonneg fun m _ => hT' q k l m
    refine (add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h2' hb)).trans
      (le_of_eq ?_)
    simp only [rate2, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, zero_add, sub_zero,
      ← Finset.smul_sum, prof_hom W₂ _ _ ha (u _ _ _), prof_hom W₂ _ _ hb (u' _ _ _),
      prof_hom W₂ _ _ ha (hT _ _ _ _), prof_hom W₂ _ _ hb (hT' _ _ _ _), (prof_hom W₂).zero,
      ← Finset.mul_sum, ← mul_sub]
  · refine (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h1' hb)).trans
      (le_of_eq ?_)
    simp only [rate1, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, zero_add,
      prof_hom W₁ _ _ ha (hT _ _ _ _), prof_hom W₁ _ _ hb (hT' _ _ _ _), (prof_hom W₁).zero,
      ← Finset.mul_sum]

/-- Bounds on the support function of the region are exactly single-letter tower bounds. -/
lemma bnd_of_reg {a₁ a₂ a₃ a₄ h : ℝ}
    (H : ∀ r ∈ Reg W₁ W₂ W₃ W₄, a₁ * r.1 + a₂ * r.2.1 + a₃ * r.2.2.1 + a₄ * r.2.2.2 ≤ h) :
    Bnd W₁ W₂ W₃ W₄ a₁ a₂ a₃ a₄ h := by
  intro K L M _ _ _ t ht
  have me : mass t = ∑ k, ∑ l, ∑ m, ∑ x, t k l m x := by
    unfold mass
    simp only [mass_sum]
  have nn (k l m) : 0 ≤ ∑ x, t k l m x := Finset.sum_nonneg fun x _ => ht k l m x
  have m0 : 0 ≤ mass t := me ▸ Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    Finset.sum_nonneg fun m _ => nn k l m
  rcases m0.eq_or_lt with e | e
  · have z (k l m) : t k l m = 0 := by
      funext x
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun m _ => nn k l m).mp (me.symm.trans e.symm) k (Finset.mem_univ k)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
        Finset.sum_nonneg fun m _ => nn k l m).mp h1 l (Finset.mem_univ l)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => nn k l m).mp h2 m (Finset.mem_univ m)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => ht k l m x).mp h3 x (Finset.mem_univ x)
    rw [← e]
    simp [tv, z, (prof_hom _).zero]
  · let c := (mass t)⁻¹
    have hc : 0 ≤ c := inv_nonneg.mpr m0
    let T : Unit → K → L → M → X → ℝ := fun _ k l m => c • t k l m
    have hT : ∀ q k l m, 0 ≤ T q k l m := fun _ k l m => smul_nonneg hc (ht k l m)
    have mem : (rate1 W₁ T, rate2 W₂ T, rate3 W₃ T, rate4 W₄ T) ∈ Reg W₁ W₂ W₃ W₄ := by
      refine ⟨⟨rate1_nonneg W₁ hT, rate2_nonneg W₂ hT, rate3_nonneg W₃ hT, rate4_nonneg W₄ hT⟩,
        Unit, K, L, M, inferInstance, inferInstance, inferInstance, inferInstance, T, hT, ?_,
        le_rfl, le_rfl, le_rfl, le_rfl⟩
      simp only [T, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← me, Finset.univ_unique,
        Finset.sum_singleton]
      exact inv_mul_cancel₀ e.ne'
    have A := mul_le_mul_of_nonneg_left (H _ mem) m0
    have s2 (k l) : 0 ≤ ∑ m, t k l m := Finset.sum_nonneg fun m _ => ht k l m
    have s3 (k) : 0 ≤ ∑ l, ∑ m, t k l m := Finset.sum_nonneg fun l _ => s2 k l
    have s4 : 0 ≤ ∑ k, ∑ l, ∑ m, t k l m := Finset.sum_nonneg fun k _ => s3 k
    simp only [rate1, rate2, rate3, rate4, T, Finset.univ_unique, Finset.sum_singleton,
      ← Finset.smul_sum, prof_hom _ _ _ hc s4, prof_hom _ _ _ hc (s3 _), prof_hom _ _ _ hc (s2 _ _),
      prof_hom _ _ _ hc (ht _ _ _), ← Finset.mul_sum, ← mul_sub] at A
    have cc : mass t * c = 1 := mul_inv_cancel₀ e.ne'
    rw [mul_comm h]
    refine le_trans (le_of_eq ?_) A
    unfold tv
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    linear_combination (-(a₁ * ∑ k, ∑ l, ∑ m, prof W₁ (t k l m)) -
      a₂ * (∑ k, ∑ l, prof W₂ (∑ m, t k l m) - ∑ k, ∑ l, ∑ m, prof W₂ (t k l m)) -
      a₃ * (∑ k, prof W₃ (∑ l, ∑ m, t k l m) - ∑ k, ∑ l, prof W₃ (∑ m, t k l m)) -
      a₄ * (prof W₄ (∑ k, ∑ l, ∑ m, t k l m) - ∑ k, prof W₄ (∑ l, ∑ m, t k l m))) * cc

/-- A nonnegative rate vector outside the closed region is separated by nonnegative weights. -/
lemma separate {r : ℝ × ℝ × ℝ × ℝ} (h0 : 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧ 0 ≤ r.2.2.2)
    (hr : r ∉ closure (Reg W₁ W₂ W₃ W₄)) : ∃ a₁ a₂ a₃ a₄ h : ℝ,
      0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧
      (∀ s ∈ Reg W₁ W₂ W₃ W₄, a₁ * s.1 + a₂ * s.2.1 + a₃ * s.2.2.1 + a₄ * s.2.2.2 ≤ h) ∧
      h < a₁ * r.1 + a₂ * r.2.1 + a₃ * r.2.2.1 + a₄ * r.2.2.2 := by
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_closed_point reg_convex.closure isClosed_closure hr
  let b₁ := f (1, 0, 0, 0)
  let b₂ := f (0, 1, 0, 0)
  let b₃ := f (0, 0, 1, 0)
  let b₄ := f (0, 0, 0, 1)
  have fe (s : ℝ × ℝ × ℝ × ℝ) : f s = b₁ * s.1 + b₂ * s.2.1 + b₃ * s.2.2.1 + b₄ * s.2.2.2 := by
    have : s = s.1 • ((1:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)) + s.2.1 • ((0:ℝ), (1:ℝ), (0:ℝ), (0:ℝ)) +
        s.2.2.1 • ((0:ℝ), (0:ℝ), (1:ℝ), (0:ℝ)) + s.2.2.2 • ((0:ℝ), (0:ℝ), (0:ℝ), (1:ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  refine ⟨max b₁ 0, max b₂ 0, max b₃ 0, max b₄ 0, u, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · rintro s ⟨⟨s1, s2, s3, s4⟩, Q, K, L, M, _, _, _, _, T, hT, hs, h4, h3, h2, h1⟩
    let cut (b x : ℝ) : ℝ := if 0 ≤ b then x else 0
    have c0 {b x : ℝ} (hx : 0 ≤ x) : 0 ≤ cut b x := by unfold cut; split_ifs <;> simp [hx]
    have c1 {b x : ℝ} (hx : 0 ≤ x) : cut b x ≤ x := by unfold cut; split_ifs <;> simp [hx]
    have c2 (b x : ℝ) : max b 0 * x = b * cut b x := by
      unfold cut; split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (not_le.mp h).le]; simp
    have mem : (cut b₁ s.1, cut b₂ s.2.1, cut b₃ s.2.2.1, cut b₄ s.2.2.2) ∈ Reg W₁ W₂ W₃ W₄ :=
      ⟨⟨c0 s1, c0 s2, c0 s3, c0 s4⟩, Q, K, L, M, _, _, _, _, T, hT, hs, (c1 s4).trans h4,
        (c1 s3).trans h3, (c1 s2).trans h2, (c1 s1).trans h1⟩
    have := hu _ (subset_closure mem)
    rw [fe] at this
    simp only [c2]
    exact this.le
  · rw [fe] at hf
    have m (b : ℝ) {x : ℝ} (hx : 0 ≤ x) : b * x ≤ max b 0 * x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hx
    linarith [m b₁ h0.1, m b₂ h0.2.1, m b₃ h0.2.2.1, m b₄ h0.2.2.2]

/-- The region of the problem statement is the closure of the unnormalized one. -/
theorem supCoding_eq (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) :
    supCoding4Region W = closure (Reg (bc4Marg1 W) (bc4Marg2 W) (bc4Marg3 W) (bc4Marg4 W)) := by
  classical
  -- the four conditional mutual informations of a law on `Q × K × L × M × X`
  have key (Q K L M : Type) [Fintype Q] [Fintype K] [Fintype L] [Fintype M]
      (P : ProbDist (Q × K × L × M × X))
      (J : ProbDist ((Q × K × L × M × X) × (Y₁ × Y₂ × Y₃ × Y₄)))
      (hJ : ∀ a y, J.pmf (a, y) = P.pmf a * W.trans a.2.2.2.2 y) :
      condMutualInfo (J.map (fun z => (z.1.2.1, z.2.2.2.2, z.1.1))) =
        rate4 (bc4Marg4 W) (fun q k l m x => P.pmf (q, k, l, m, x)) ∧
      condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2.2.1, (z.1.1, z.1.2.1)))) =
        rate3 (bc4Marg3 W) (fun q k l m x => P.pmf (q, k, l, m, x)) ∧
      condMutualInfo (J.map (fun z => (z.1.2.2.2.1, z.2.2.1, (z.1.1, z.1.2.1, z.1.2.2.1)))) =
        rate2 (bc4Marg2 W) (fun q k l m x => P.pmf (q, k, l, m, x)) ∧
      condMutualInfo (J.map
        (fun z => (z.1.2.2.2.2, z.2.1, (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1)))) =
        rate1 (bc4Marg1 W) (fun q k l m x => P.pmf (q, k, l, m, x)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cmi_map P.pmf (fun a => a.2.1) (fun a => a.1) (fun a => a.2.2.2.2) W (bc4Marg4 W)
        (fun y => y.2.2.2) ?_ J hJ]
      · have e (k : K) (q : Q) : fiber P.pmf (fun a => a.2.1) (fun a => a.1)
            (fun a => a.2.2.2.2) k q = ∑ l, ∑ m, fun x => P.pmf (q, k, l, m, x) := by
          funext x
          simp [fiber, Fintype.sum_prod_type, ite_and, Finset.sum_apply]
        simp only [e, rate4]
      · intro x y
        simp [bc4Marg4, Fintype.sum_prod_type]
    · rw [cmi_map P.pmf (fun a => a.2.2.1) (fun a => (a.1, a.2.1)) (fun a => a.2.2.2.2) W
        (bc4Marg3 W) (fun y => y.2.2.1) ?_ J hJ]
      · have e (l : L) (q : Q × K) : fiber P.pmf (fun a => a.2.2.1) (fun a => (a.1, a.2.1))
            (fun a => a.2.2.2.2) l q = ∑ m, fun x => P.pmf (q.1, q.2, l, m, x) := by
          funext x
          obtain ⟨q, k⟩ := q
          simp [fiber, Fintype.sum_prod_type, ite_and, Finset.sum_apply]
        simp only [e, rate3, Fintype.sum_prod_type]
      · intro x y
        simp only [bc4Marg3, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    · rw [cmi_map P.pmf (fun a => a.2.2.2.1) (fun a => (a.1, a.2.1, a.2.2.1))
        (fun a => a.2.2.2.2) W (bc4Marg2 W) (fun y => y.2.1) ?_ J hJ]
      · have e (m : M) (q : Q × K × L) : fiber P.pmf (fun a => a.2.2.2.1)
            (fun a => (a.1, a.2.1, a.2.2.1)) (fun a => a.2.2.2.2) m q =
              fun x => P.pmf (q.1, q.2.1, q.2.2, m, x) := by
          funext x
          obtain ⟨q, k, l⟩ := q
          simp [fiber, Fintype.sum_prod_type, ite_and]
        simp only [e, rate2, Fintype.sum_prod_type]
      · intro x y
        simp only [bc4Marg2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    · rw [cmi_map P.pmf (fun a => a.2.2.2.2) (fun a => (a.1, a.2.1, a.2.2.1, a.2.2.2.1))
        (fun a => a.2.2.2.2) W (bc4Marg1 W) (fun y => y.1) ?_ J hJ]
      · have e (x : X) (q : Q × K × L × M) : fiber P.pmf (fun a => a.2.2.2.2)
            (fun a => (a.1, a.2.1, a.2.2.1, a.2.2.2.1)) (fun a => a.2.2.2.2) x q =
              Pi.single x (P.pmf (q.1, q.2.1, q.2.2.1, q.2.2.2, x)) := by
          funext x'
          obtain ⟨q, k, l, m⟩ := q
          by_cases h : x' = x
          · subst h; simp [fiber, Fintype.sum_prod_type, ite_and]
          · simp only [fiber, Pi.single_apply, h, if_false]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [if_neg]
            rintro ⟨h1, _, h2⟩
            exact h (h2.symm.trans h1)
        have e' (q : Q × K × L × M) :
            ∑ x, Pi.single (M := fun _ => ℝ) x (P.pmf (q.1, q.2.1, q.2.2.1, q.2.2.2, x)) =
              fun x => P.pmf (q.1, q.2.1, q.2.2.1, q.2.2.2, x) := by
          funext z; simp [Finset.sum_apply, Pi.single_apply]
        simp only [e, prof_point _ _ (P.nonneg _), Finset.sum_const_zero, sub_zero, e', rate1,
          Fintype.sum_prod_type]
      · intro x y
        simp only [bc4Marg1, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [hb]
        · simp
  unfold supCoding4Region
  congr 1
  ext r
  constructor
  · rintro ⟨r1, r2, r3, r4, kQ, k₄, k₃, k₂, P, h4, h3, h2, h1⟩
    obtain ⟨e4, e3, e2, e1⟩ := key _ _ _ _ P
      { pmf := fun z => P.pmf z.1 * W.trans z.1.2.2.2.2 z.2
        nonneg := fun z => mul_nonneg (P.nonneg z.1) (W.nonneg z.1.2.2.2.2 z.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one] } fun _ _ => rfl
    refine ⟨⟨r1, r2, r3, r4⟩, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      fun q k l m x => P.pmf (q, k, l, m, x), fun q k l m x => P.nonneg _, ?_,
      h4.trans_eq e4, h3.trans_eq e3, h2.trans_eq e2, h1.trans_eq e1⟩
    simpa only [Fintype.sum_prod_type] using P.sum_one
  · rintro ⟨⟨r1, r2, r3, r4⟩, Q, K, L, M, _, _, _, _, T, hT, hs, h4, h3, h2, h1⟩
    let eQ := (Fintype.equivFin Q).symm
    let eK := (Fintype.equivFin K).symm
    let eL := (Fintype.equivFin L).symm
    let eM := (Fintype.equivFin M).symm
    let P : ProbDist (Fin (Fintype.card Q) × Fin (Fintype.card K) × Fin (Fintype.card L) ×
        Fin (Fintype.card M) × X) :=
      { pmf := fun a => T (eQ a.1) (eK a.2.1) (eL a.2.2.1) (eM a.2.2.2.1) a.2.2.2.2
        nonneg := fun a => hT _ _ _ _ _
        sum_one := by
          simp only [Fintype.sum_prod_type]
          rw [eQ.sum_comp fun q => ∑ k, ∑ l, ∑ m, ∑ x, T q (eK k) (eL l) (eM m) x]
          simp only [fun q => eK.sum_comp fun k => ∑ l, ∑ m, ∑ x, T q k l m x,
            fun q k => eL.sum_comp fun l => ∑ m, ∑ x, T q k l m x,
            fun q k l => eM.sum_comp fun m => ∑ x, T q k l m x]
          exact hs }
    obtain ⟨e4, e3, e2, e1⟩ := key _ _ _ _ P
      { pmf := fun z => P.pmf z.1 * W.trans z.1.2.2.2.2 z.2
        nonneg := fun z => mul_nonneg (P.nonneg z.1) (W.nonneg z.1.2.2.2.2 z.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one] } fun _ _ => rfl
    have sm (q k l) : ∑ m, T q k l (eM m) = ∑ m, T q k l m := eM.sum_comp _
    have sl (q k) : ∑ l, ∑ m, T q k (eL l) m = ∑ l, ∑ m, T q k l m :=
      eL.sum_comp fun l => ∑ m, T q k l m
    have sk (q) : ∑ k, ∑ l, ∑ m, T q (eK k) l m = ∑ k, ∑ l, ∑ m, T q k l m :=
      eK.sum_comp fun k => ∑ l, ∑ m, T q k l m
    refine ⟨r1, r2, r3, r4, _, _, _, _, P, h4.trans_eq (Eq.trans ?_ e4.symm),
      h3.trans_eq (Eq.trans ?_ e3.symm), h2.trans_eq (Eq.trans ?_ e2.symm),
      h1.trans_eq (Eq.trans ?_ e1.symm)⟩
    · change _ = ∑ q, (prof _ (∑ k, ∑ l, ∑ m, T (eQ q) (eK k) (eL l) (eM m)) -
        ∑ k, prof _ (∑ l, ∑ m, T (eQ q) (eK k) (eL l) (eM m)))
      simp only [sm, sl, sk]
      rw [eQ.sum_comp fun q => prof _ (∑ k, ∑ l, ∑ m, T q k l m) -
        ∑ k, prof _ (∑ l, ∑ m, T q (eK k) l m)]
      simp only [fun q => eK.sum_comp fun k => prof (bc4Marg4 W) (∑ l, ∑ m, T q k l m)]
      rfl
    · change _ = ∑ q, ∑ k, (prof _ (∑ l, ∑ m, T (eQ q) (eK k) (eL l) (eM m)) -
        ∑ l, prof _ (∑ m, T (eQ q) (eK k) (eL l) (eM m)))
      simp only [sm, sl]
      rw [eQ.sum_comp fun q => ∑ k, (prof _ (∑ l, ∑ m, T q (eK k) l m) -
        ∑ l, prof _ (∑ m, T q (eK k) (eL l) m))]
      simp only [fun q => eK.sum_comp fun k => prof (bc4Marg3 W) (∑ l, ∑ m, T q k l m) -
        ∑ l, prof (bc4Marg3 W) (∑ m, T q k l m),
        fun q k => eL.sum_comp fun l => prof (bc4Marg3 W) (∑ m, T q k l m)]
      rfl
    · change _ = ∑ q, ∑ k, ∑ l, (prof _ (∑ m, T (eQ q) (eK k) (eL l) (eM m)) -
        ∑ m, prof _ (T (eQ q) (eK k) (eL l) (eM m)))
      simp only [sm, fun q k l => eM.sum_comp fun m => prof (bc4Marg2 W) (T q k l m)]
      rw [eQ.sum_comp fun q => ∑ k, ∑ l, (prof _ (∑ m, T q (eK k) (eL l) m) -
        ∑ m, prof _ (T q (eK k) (eL l) m))]
      simp only [fun q => eK.sum_comp fun k => ∑ l, (prof (bc4Marg2 W) (∑ m, T q k l m) -
        ∑ m, prof (bc4Marg2 W) (T q k l m)),
        fun q k => eL.sum_comp fun l => prof (bc4Marg2 W) (∑ m, T q k l m) -
          ∑ m, prof (bc4Marg2 W) (T q k l m)]
      rfl
    · change _ = ∑ q, ∑ k, ∑ l, ∑ m, prof _ (T (eQ q) (eK k) (eL l) (eM m))
      simp only [fun q k l => eM.sum_comp fun m => prof (bc4Marg1 W) (T q k l m)]
      rw [eQ.sum_comp fun q => ∑ k, ∑ l, ∑ m, prof _ (T q (eK k) (eL l) m)]
      simp only [fun q => eK.sum_comp fun k => ∑ l, ∑ m, prof (bc4Marg1 W) (T q k l m),
        fun q k => eL.sum_comp fun l => ∑ m, prof (bc4Marg1 W) (T q k l m)]
      rfl

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
