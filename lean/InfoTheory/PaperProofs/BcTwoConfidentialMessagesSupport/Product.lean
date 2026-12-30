import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Region
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! The product identity for the inner rates, and additivity of the inner region when one factor
has its relaxed rates dominated by its own inner rates. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge
open scoped Pointwise

variable {X X' Y Z Y' Z' V V₁ V₂ : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
  [Fintype Y'] [Fintype Z'] [Fintype V] [Fintype V₁] [Fintype V₂]

lemma D_add {G H K : (X → ℝ) → ℝ} (h : ∀ v, G v = H v + K v) (m : V₁ → V₂ → X → ℝ) :
    D0 G m = D0 H m + D0 K m ∧ D1 G m = D1 H m + D1 K m ∧ D2 G m = D2 H m + D2 K m ∧
    D3 G m = D3 H m + D3 K m := by
  simp [D0, D1, D2, D3, h, Finset.sum_add_distrib]

/-- **Product identity.** The inner rates of a product channel are relaxed rates of the first
factor on the slices `Z' = z'` plus inner rates of the second factor on the slices `Y = y`. -/
theorem rate_product (A : DMC X Y) (B : DMC X Z) (A' : DMC X' Y') (B' : DMC X' Z')
    (m : V₁ → V₂ → X × X' → ℝ) :
    rate1 (prodCh A A') (prodCh B B') m =
      ∑ z', relax1 A B (fun a b => slR B' z' (m a b)) +
      ∑ y, rate1 A' B' (fun a b => slL A y (m a b)) ∧
    rate2 (prodCh A A') (prodCh B B') m =
      ∑ z', relax2 A B (fun a b => slR B' z' (m a b)) +
      ∑ y, rate2 A' B' (fun a b => slL A y (m a b)) := by
  obtain ⟨s0, s1, s2, s3⟩ := D_add (H := fun v => ∑ z', gam A B (slR B' z' v))
    (K := fun v => ∑ y, gam A' B' (slL A y v)) (gam_prod A B A' B') m
  obtain ⟨a0, a1, a2, a3⟩ := D_tele (G := gam A B) (H := fun v => ∑ z', gam A B (slR B' z' v))
    (fun z' => slR B' z') (fun _ => rfl) m
  obtain ⟨b0, b1, b2, b3⟩ := D_tele (G := gam A' B') (H := fun v => ∑ y, gam A' B' (slL A y v))
    (fun y => slL A y) (fun _ => rfl) m
  obtain ⟨p0, p1, p2, p3⟩ := D_tele (G := fun v => ent (out A' v))
    (H := fun v => ent (out (prodCh A A') v)) (fun y => slL A y) (ent_prod_L A A') m
  simp only [rate1, rate2, relax1, relax2, pen, s0, s2, s3, a0, a2, a3, b0, b2, b3, p0, p1, p2, p3,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  constructor <;> ring

/-! ### Superadditivity -/

/-- Tensor product of vectors. -/
def ten (v : X → ℝ) (w : X' → ℝ) : X × X' → ℝ := fun p => v p.1 * w p.2

lemma ten_nonneg {v : X → ℝ} {w : X' → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ ten v w :=
  fun p => mul_nonneg (hv _) (hw _)

lemma mass_ten (v : X → ℝ) (w : X' → ℝ) : mass (ten v w) = mass v * mass w := by
  simp [mass, ten, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma sum_ten {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → X → ℝ) (w : κ → X' → ℝ) :
    ∑ p : ι × κ, ten (v p.1) (w p.2) = ten (∑ i, v i) (∑ j, w j) := by
  funext p
  simp [ten, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma ent_ten (A : DMC X Y) (A' : DMC X' Y') {v : X → ℝ} {w : X' → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ent (out (prodCh A A') (ten v w)) = mass w * ent (out A v) + mass v * ent (out A' w) := by
  have h : ∀ y, slL A y (ten v w) = out A v y • w := by
    intro y; funext x'
    simp only [slL, LinearMap.coe_mk, AddHom.coe_mk, ten, out, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ent_prod_L]
  simp only [h, out_smul, ent_smul (out_nonneg A hv _) (out_nonneg A' hw), mass_out,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  change mass (out A v) * _ + mass w * ent (out A v) = _
  rw [mass_out]; ring

lemma gam_ten (A : DMC X Y) (B : DMC X Z) (A' : DMC X' Y') (B' : DMC X' Z') {v : X → ℝ}
    {w : X' → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    gam (prodCh A A') (prodCh B B') (ten v w) = mass w * gam A B v + mass v * gam A' B' w := by
  unfold gam; rw [ent_ten A A' hv hw, ent_ten B B' hv hw]; ring

lemma D_ten {G : (X → ℝ) → ℝ} {G' : (X' → ℝ) → ℝ} {H : (X × X' → ℝ) → ℝ}
    (h : ∀ v w, 0 ≤ v → 0 ≤ w → H (ten v w) = mass w * G v + mass v * G' w)
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {m : V₁ → V₂ → X → ℝ} {m' : W₁ → W₂ → X' → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) (hm' : ∀ a b, 0 ≤ m' a b) :
    let M : V₁ × W₁ → V₂ × W₂ → X × X' → ℝ := fun a b => ten (m a.1 b.1) (m' a.2 b.2)
    D0 H M = tmass m' * D0 G m + tmass m * D0 G' m' ∧
    D1 H M = tmass m' * D1 G m + tmass m * D1 G' m' ∧
    D2 H M = tmass m' * D2 G m + tmass m * D2 G' m' ∧
    D3 H M = tmass m' * D3 G m + tmass m * D3 G' m' := by
  intro M
  have h1 : ∀ a, 0 ≤ ∑ b, m a b := fun a => sum_nonneg_fun _ (hm a)
  have h2 : ∀ b, 0 ≤ ∑ a, m a b := fun b => sum_nonneg_fun _ fun a => hm a b
  have h1' : ∀ a, 0 ≤ ∑ b, m' a b := fun a => sum_nonneg_fun _ (hm' a)
  have h2' : ∀ b, 0 ≤ ∑ a, m' a b := fun b => sum_nonneg_fun _ fun a => hm' a b
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → X → ℝ) (w : κ → X' → ℝ),
      (∀ i, 0 ≤ v i) → (∀ j, 0 ≤ w j) → ∑ p : ι × κ, H (ten (v p.1) (w p.2)) =
        (∑ j, mass (w j)) * ∑ i, G (v i) + (∑ i, mass (v i)) * ∑ j, G' (w j) := by
    intro ι κ _ _ v w hv hw
    simp only [fun p : ι × κ => h _ _ (hv p.1) (hw p.2), Fintype.sum_prod_type,
      Finset.sum_add_distrib]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have e1 : ∀ a : V₁ × W₁, ∑ b, M a b = ten (∑ b, m a.1 b) (∑ b, m' a.2 b) := fun a =>
    sum_ten (fun b => m a.1 b) (fun b => m' a.2 b)
  have e2 : ∀ b : V₂ × W₂, ∑ a, M a b = ten (∑ a, m a b.1) (∑ a, m' a b.2) := fun b =>
    sum_ten (fun a => m a b.1) (fun a => m' a b.2)
  have t2 : tmass m = ∑ b, mass (∑ a, m a b) := by
    unfold tmass; simp only [mass_sum]; exact Finset.sum_comm
  have t2' : tmass m' = ∑ b, mass (∑ a, m' a b) := by
    unfold tmass; simp only [mass_sum]; exact Finset.sum_comm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold D0
    simp only [e1]
    rw [sum_ten (fun a => ∑ b, m a b) (fun a => ∑ b, m' a b),
      h _ _ (sum_nonneg_fun _ h1) (sum_nonneg_fun _ h1'), ← tmass_eq, ← tmass_eq]
  · unfold D1
    simp only [e1]
    rw [key _ _ h1 h1']; simp only [mass_sum]; rfl
  · unfold D2
    simp only [e2]
    rw [key _ _ h2 h2', t2, t2']
  · unfold D3
    rw [← Fintype.sum_prod_type' (f := fun a b => H (M a b)),
      ← Fintype.sum_prod_type' (f := fun a b => G (m a b)),
      ← Fintype.sum_prod_type' (f := fun a b => G' (m' a b))]
    have := key (fun p : V₁ × V₂ => m p.1 p.2) (fun p : W₁ × W₂ => m' p.1 p.2)
      (fun _ => hm _ _) (fun _ => hm' _ _)
    rw [Fintype.sum_prod_type (f := fun p : V₁ × V₂ => mass (m p.1 p.2)),
      Fintype.sum_prod_type (f := fun p : W₁ × W₂ => mass (m' p.1 p.2))] at this
    unfold tmass
    rw [← this, ← (Equiv.prodProdProdComm V₁ W₁ V₂ W₂).sum_comp]
    rfl

lemma rate_ten (A : DMC X Y) (B : DMC X Z) (A' : DMC X' Y') (B' : DMC X' Z')
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {m : V₁ → V₂ → X → ℝ} {m' : W₁ → W₂ → X' → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) (hm' : ∀ a b, 0 ≤ m' a b) :
    let M : V₁ × W₁ → V₂ × W₂ → X × X' → ℝ := fun a b => ten (m a.1 b.1) (m' a.2 b.2)
    rate1 (prodCh A A') (prodCh B B') M = tmass m' * rate1 A B m + tmass m * rate1 A' B' m' ∧
    rate2 (prodCh A A') (prodCh B B') M = tmass m' * rate2 A B m + tmass m * rate2 A' B' m' ∧
    tmass M = tmass m * tmass m' := by
  intro M
  obtain ⟨g0, g1, g2, g3⟩ := D_ten (G := gam A B) (G' := gam A' B')
    (H := gam (prodCh A A') (prodCh B B')) (fun v w hv hw => gam_ten A B A' B' hv hw) hm hm'
  obtain ⟨p0, p1, p2, p3⟩ := D_ten (G := fun v => ent (out A v))
    (G' := fun v => ent (out A' v)) (H := fun v => ent (out (prodCh A A') v)) (fun v w hv hw => ent_ten A A' hv hw) hm hm'
  refine ⟨?_, ?_, ?_⟩
  · simp only [rate1, relax1, pen, M, g2, g3, p0, p1, p2, p3]; ring
  · simp only [rate2, relax2, pen, M, g0, g2, p0, p1, p2, p3]; ring
  · rw [tmass_eq, tmass_eq, tmass_eq, ← mass_ten]
    congr 1
    have e1 : ∀ a : V₁ × W₁, ∑ b, M a b = ten (∑ b, m a.1 b) (∑ b, m' a.2 b) := fun a =>
      sum_ten (fun b => m a.1 b) (fun b => m' a.2 b)
    simp only [e1]
    exact sum_ten (fun a => ∑ b, m a b) (fun a => ∑ b, m' a b)

/-- Independent coding on the two factors: the inner region is superadditive for every pair. -/
theorem InnerH.add_subset (A : DMC X Y) (B : DMC X Z) (A' : DMC X' Y') (B' : DMC X' Z') :
    InnerH A B + InnerH A' B' ⊆ InnerH (prodCh A A') (prodCh B B') := by
  rintro _ ⟨R, hR, P, hP, rfl⟩
  obtain ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4⟩ := hR
  obtain ⟨p1, p2, U', V₁', V₂', _, _, _, m', hm', h', p3, p4⟩ := hP
  refine ⟨add_nonneg h1 p1, add_nonneg h2 p2, U × U', V₁ × V₁', V₂ × V₂', inferInstance,
    inferInstance, inferInstance, fun u a b => ten (m u.1 a.1 b.1) (m' u.2 a.2 b.2),
    fun u a b => ten_nonneg (hm _ _ _) (hm' _ _ _), ?_, ?_, ?_⟩
  · simp only [fun u : U × U' => (rate_ten A B A' B' (hm u.1) (hm' u.2)).2.2,
      Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum, h, h', one_mul]
  · simp only [fun u : U × U' => (rate_ten A B A' B' (hm u.1) (hm' u.2)).1,
      Fintype.sum_prod_type, Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, h, one_mul, Finset.sum_comm, ← Finset.sum_mul_sum, h', one_mul]
    exact add_le_add h3 p3
  · simp only [fun u : U × U' => (rate_ten A B A' B' (hm u.1) (hm' u.2)).2.1,
      Fintype.sum_prod_type, Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, h, one_mul, Finset.sum_comm, ← Finset.sum_mul_sum, h', one_mul]
    exact add_le_add h4 p4

/-! ### Subadditivity for dominated channels -/

/-- Every relaxed rate vector of `(A, B)` is dominated by an inner rate vector of `(A, B)`. -/
def Dominated (A : DMC X Y) (B : DMC X Z) : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂], ∃ (W₁ W₂ : Type) (_ : Fintype W₁) (_ : Fintype W₂),
    ∀ m : V₁ → V₂ → X → ℝ, (∀ a b, 0 ≤ m a b) → ∃ m' : W₁ → W₂ → X → ℝ, (∀ a b, 0 ≤ m' a b) ∧
      tmass m' = tmass m ∧ relax1 A B m ≤ rate1 A B m' ∧ relax2 A B m ≤ rate2 A B m'

lemma split_le {r p q : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : r ≤ p + q) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ p ∧ b ≤ q ∧ a + b = r :=
  ⟨min r p, r - min r p, le_min hr hp, sub_nonneg.mpr (min_le_left _ _), min_le_right _ _, by
    rcases le_total r p with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith, by ring⟩

lemma tmass_slR (B' : DMC X' Z') (m : V₁ → V₂ → X × X' → ℝ) :
    ∑ z', tmass (fun a b => slR B' z' (m a b)) = tmass m := by
  unfold tmass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => slR_mass B' (m a b)

lemma tmass_slL (A : DMC X Y) (m : V₁ → V₂ → X × X' → ℝ) :
    ∑ y, tmass (fun a b => slL A y (m a b)) = tmass m := by
  unfold tmass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => slL_mass A (m a b)

/-- **Single-letter additivity with an arbitrary partner.** -/
theorem InnerH.prod_eq {A : DMC X Y} {B : DMC X Z} (hD : Dominated A B) (A' : DMC X' Y')
    (B' : DMC X' Z') : InnerH (prodCh A A') (prodCh B B') = InnerH A B + InnerH A' B' := by
  refine Set.Subset.antisymm ?_ (InnerH.add_subset A B A' B')
  rintro R ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4⟩
  obtain ⟨W₁, W₂, _, _, hW⟩ := hD V₁ V₂
  have s1 : ∀ p : U × Z', ∃ m' : W₁ → W₂ → X → ℝ, (∀ a b, 0 ≤ m' a b) ∧
      tmass m' = tmass (fun a b => slR B' p.2 (m p.1 a b)) ∧
      max 0 (relax1 A B (fun a b => slR B' p.2 (m p.1 a b))) ≤ rate1 A B m' ∧
      max 0 (relax2 A B (fun a b => slR B' p.2 (m p.1 a b))) ≤ rate2 A B m' := by
    intro p
    obtain ⟨n, hn, hn1, hn2, hn3⟩ := hW (fun a b => slR B' p.2 (m p.1 a b))
      fun a b => slR_nonneg B' p.2 (hm p.1 a b)
    obtain ⟨n', hn', k1, k2, k3⟩ := exists_clip A B hn
    exact ⟨n', hn', k1.trans hn1, (max_le_max le_rfl hn2).trans k2, (max_le_max le_rfl hn3).trans k3⟩
  have s2 : ∀ p : U × Y, ∃ m' : V₁ → V₂ → X' → ℝ, (∀ a b, 0 ≤ m' a b) ∧
      tmass m' = tmass (fun a b => slL A p.2 (m p.1 a b)) ∧
      max 0 (rate1 A' B' (fun a b => slL A p.2 (m p.1 a b))) ≤ rate1 A' B' m' ∧
      max 0 (rate2 A' B' (fun a b => slL A p.2 (m p.1 a b))) ≤ rate2 A' B' m' := fun p =>
    exists_clip A' B' fun a b => slL_nonneg A p.2 (hm p.1 a b)
  choose n hn n1 n2 n3 using s1
  choose l hl l1 l2 l3 using s2
  have b1 : R.1 ≤ ∑ p, rate1 A B (n p) + ∑ p, rate1 A' B' (l p) := by
    refine h3.trans ?_
    simp only [(rate_product A B A' B' _).1, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact add_le_add
      (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => (le_max_right _ _).trans (n2 (u, z)))
      (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => (le_max_right _ _).trans (l2 (u, z)))
  have b2 : R.2 ≤ ∑ p, rate2 A B (n p) + ∑ p, rate2 A' B' (l p) := by
    refine h4.trans ?_
    simp only [(rate_product A B A' B' _).2, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact add_le_add
      (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => (le_max_right _ _).trans (n3 (u, z)))
      (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => (le_max_right _ _).trans (l3 (u, z)))
  obtain ⟨a, b, ha, hb, ha', hb', hab⟩ := split_le h1
    (Finset.sum_nonneg fun p _ => (le_max_left _ _).trans (n2 p))
    (Finset.sum_nonneg fun p _ => (le_max_left _ _).trans (l2 p)) b1
  obtain ⟨c, d, hc, hd, hc', hd', hcd⟩ := split_le h2
    (Finset.sum_nonneg fun p _ => (le_max_left _ _).trans (n3 p))
    (Finset.sum_nonneg fun p _ => (le_max_left _ _).trans (l3 p)) b2
  refine Set.mem_add.mpr ⟨(a, c), ⟨ha, hc, U × Z', W₁, W₂, inferInstance, inferInstance,
    inferInstance, n, hn, ?_, ha', hc'⟩, (b, d), ⟨hb, hd, U × Y, V₁, V₂, inferInstance,
    inferInstance, inferInstance, l, hl, ?_, hb', hd'⟩, Prod.ext hab hcd⟩
  · simp only [n1, Fintype.sum_prod_type, tmass_slR, h]
  · simp only [l1, Fintype.sum_prod_type, tmass_slL, h]

/-! ### Relabelling and block channels -/

lemma D_equiv {X₂ : Type} [Fintype X₂] {G : (X → ℝ) → ℝ} {H : (X₂ → ℝ) → ℝ} (e : X ≃ X₂)
    (h : ∀ v, H v = G (v ∘ e)) (m : V₁ → V₂ → X₂ → ℝ) :
    D0 H m = D0 G (fun a b => m a b ∘ e) ∧ D1 H m = D1 G (fun a b => m a b ∘ e) ∧
    D2 H m = D2 G (fun a b => m a b ∘ e) ∧ D3 H m = D3 G (fun a b => m a b ∘ e) := by
  have := D_tele (I := Unit) (G := G) (H := H) (fun _ => LinearMap.funLeft ℝ ℝ e)
    (fun v => by simp [h, LinearMap.funLeft_apply, LinearMap.funLeft]) m
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  exact this

lemma ent_equiv {X₂ Y₂ : Type} [Fintype X₂] [Fintype Y₂] {A : DMC X Y} {A₂ : DMC X₂ Y₂}
    (ex : X ≃ X₂) (ey : Y ≃ Y₂) (hA : ∀ x y, A₂.trans (ex x) (ey y) = A.trans x y) (v : X₂ → ℝ) :
    ent (out A₂ v) = ent (out A (v ∘ ex)) := by
  unfold ent
  rw [← ey.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold out
  rw [← ex.sum_comp]
  simp [hA]

theorem InnerH.equiv {X₂ Y₂ Z₂ : Type} [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    {A : DMC X Y} {B : DMC X Z} {A₂ : DMC X₂ Y₂} {B₂ : DMC X₂ Z₂}
    (ex : X ≃ X₂) (ey : Y ≃ Y₂) (ez : Z ≃ Z₂)
    (hA : ∀ x y, A₂.trans (ex x) (ey y) = A.trans x y)
    (hB : ∀ x z, B₂.trans (ex x) (ez z) = B.trans x z) : InnerH A₂ B₂ = InnerH A B := by
  have one : ∀ {X X₂ Y Z Y₂ Z₂ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype X₂]
      [Fintype Y₂] [Fintype Z₂] {A : DMC X Y} {B : DMC X Z} {A₂ : DMC X₂ Y₂} {B₂ : DMC X₂ Z₂}
      (ex : X ≃ X₂) (ey : Y ≃ Y₂) (ez : Z ≃ Z₂)
      (_ : ∀ x y, A₂.trans (ex x) (ey y) = A.trans x y)
      (_ : ∀ x z, B₂.trans (ex x) (ez z) = B.trans x z), InnerH A₂ B₂ ⊆ InnerH A B := by
    intro X X₂ Y Z Y₂ Z₂ _ _ _ _ _ _ A B A₂ B₂ ex ey ez hA hB R
      ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4⟩
    refine ⟨h1, h2, U, V₁, V₂, inferInstance, inferInstance, inferInstance,
      fun u a b => m u a b ∘ ex, fun u a b x => hm u a b _, ?_, ?_, ?_⟩
    · simpa only [tmass, mass_equiv] using h
    all_goals
      have g := fun u => D_equiv ex (gam_equiv ex ey ez hA hB) (m u)
      have p := fun u => D_equiv (G := fun v => ent (out A v)) (H := fun v => ent (out A₂ v)) ex
        (ent_equiv ex ey hA) (m u)
    · simpa only [rate1, relax1, pen, (g _).2.2.1, (g _).2.2.2, (p _).1, (p _).2.1, (p _).2.2.1,
        (p _).2.2.2] using h3
    · simpa only [rate2, relax2, pen, (g _).1, (g _).2.2.1, (p _).1, (p _).2.1, (p _).2.2.1,
        (p _).2.2.2] using h4
  refine Set.Subset.antisymm (one ex ey ez hA hB) (one ex.symm ey.symm ez.symm ?_ ?_)
  · intro x y; rw [← hA]; simp
  · intro x y; rw [← hB]; simp

/-- Block form: `n` uses of a dominated factor next to an arbitrary partner. -/
theorem InnerH.power_prod {A : DMC X Y} {B : DMC X Z} (hD : Dominated A B) [Nonempty X] (n : ℕ)
    (A' : DMC X' Y') (B' : DMC X' Z') :
    InnerH (prodCh (A.power n) A') (prodCh (B.power n) B') =
      (n : ℝ) • InnerH A B + InnerH A' B' := by
  induction n with
  | zero =>
    have hz : (InnerH A B).Nonempty := by
      obtain ⟨x⟩ := ‹Nonempty X›
      refine ⟨0, le_rfl, le_rfl, Unit, Unit, Unit, inferInstance, inferInstance, inferInstance,
        fun _ _ _ x' => by classical exact if x' = x then 1 else 0, fun _ _ _ x' => ?_, ?_, ?_, ?_⟩
      · dsimp; split_ifs <;> simp
      · simp [tmass, mass]
        exact Finset.card_eq_one.mpr ⟨x, by ext; simp⟩
      · simp [rate1, relax1, pen, D0, D1, D2, D3]
      · simp [rate2, relax2, pen, D0, D1, D2, D3]
    rw [Nat.cast_zero, Set.zero_smul_set hz, zero_add]
    exact InnerH.equiv (A := A') (B := B') (Equiv.uniqueProd X' (Fin 0 → X)).symm
      (Equiv.uniqueProd Y' (Fin 0 → Y)).symm (Equiv.uniqueProd Z' (Fin 0 → Z)).symm
      (by intro x y; simp [prodCh, DMC.power]) (by intro x y; simp [prodCh, DMC.power])
  | succ n ih =>
    rw [← InnerH.equiv (A := prodCh A (prodCh (A.power n) A'))
      (B := prodCh B (prodCh (B.power n) B'))
      ((Equiv.prodAssoc X (Fin n → X) X').symm.trans
        ((Fin.consEquiv (fun _ => X)).prodCongr (Equiv.refl X')))
      ((Equiv.prodAssoc Y (Fin n → Y) Y').symm.trans
        ((Fin.consEquiv (fun _ => Y)).prodCongr (Equiv.refl Y')))
      ((Equiv.prodAssoc Z (Fin n → Z) Z').symm.trans
        ((Fin.consEquiv (fun _ => Z)).prodCongr (Equiv.refl Z'))) ?_ ?_ |>.symm,
      InnerH.prod_eq hD, ih, ← add_assoc]
    · congr 1
      have := (InnerH.convex A B).add_smul (p := 1) (q := (n : ℝ)) zero_le_one n.cast_nonneg
      rw [one_smul] at this
      rw [← this]; push_cast; rw [add_comm]
    · intro x y; simp [prodCh, DMC.power, Fin.prod_univ_succ, Fin.consEquiv, mul_assoc]
    · intro x y; simp [prodCh, DMC.power, Fin.prod_univ_succ, Fin.consEquiv, mul_assoc]

/-- The block channel of a product is the product of the block channels. -/
theorem InnerH.power_prodCh (A : DMC X Y) (B : DMC X Z) (A' : DMC X' Y') (B' : DMC X' Z') (n : ℕ) :
    InnerH ((prodCh A A').power n) ((prodCh B B').power n) =
      InnerH (prodCh (A.power n) (A'.power n)) (prodCh (B.power n) (B'.power n)) :=
  (InnerH.equiv (Equiv.arrowProdEquivProdArrow _ _ _) (Equiv.arrowProdEquivProdArrow _ _ _)
    (Equiv.arrowProdEquivProdArrow _ _ _)
    (by intro x y; simp [prodCh, DMC.power, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib])
    (by intro x y; simp [prodCh, DMC.power, Equiv.arrowProdEquivProdArrow,
      Finset.prod_mul_distrib])).symm

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
