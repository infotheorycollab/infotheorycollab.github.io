import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.UnitSpan
import Mathlib.FieldTheory.Finite.GaloisField
import Lean.Util.CollectAxioms

/-!
# Theorem 2 (Abelian-by-abelian complement criterion and affine sharpness) and
# Theorem 3 (Abelian-by-cyclic odd-order groups)

Formalizes:
- `thm_affine_a` (**Theorem 2(a)**): odd-order abelian-by-abelian complement criterion
  `R(G₁, G₂, G₃, G₄) ≤ (|f(C)| / |B₁ + B₂|) * (|π(G₁₂)| / |π(G₁) ∩ π(G₂)|) ≤ 1`.
- `thm_affine_b` (**Theorem 2(b)**): affine semidirect product `S ⋊ PQ` has exact Ingleton ratio
  `R = |PQ| / |U_P + U_Q|` (hence `R ≤ 1` in odd order by Theorem 1).
- `thm_affine_c` (**Theorem 2(c)**): strict sharpness of odd order via
  `G(a, b) = 𝔽_{2^{ab}}^+ ⋊ C_{(2^a-1)(2^b-1)}` for all coprime `a, b ≥ 2`, with both `G₃, G₄`
  cyclic, exact ratio `(2^a - 1)(2^b - 1) / 2^{a+b-1} > 1`, limit to `2`, and `G(2, 3)` of order
  `1344` with ratio `21 / 16`.
- `thm_ab_by_cyc_b` (**Theorem 3(b)**): minimal-violator dichotomy for odd-order abelian-by-cyclic
  groups (non-complement `G₃`/`G₄` or mixed prime `p ∣ |C|`).
- `thm_ab_by_cyc_a` (**Theorem 3(a)**): every odd-order abelian-by-cyclic group whose cyclic
  quotient has at most two distinct prime divisors satisfies the Ingleton inequality.
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open scoped BigOperators

/-! ### Helper: `gcd(2^a - 1, 2^b - 1) = 2^(gcd a b) - 1` -/

lemma nat_gcd_two_pow_sub_one : ∀ a b : ℕ, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => simp
  | H1 a b ha ih =>
    rw [Nat.gcd_rec a b, ← ih]
    -- Show `Nat.gcd (2^a - 1) (2^b - 1) = Nat.gcd (2^(b % a) - 1) (2^a - 1)`.
    have hdiv : (2 ^ a - 1) ∣ (2 ^ b - 2 ^ (b % a)) := by
      have hba : b = b % a + a * (b / a) := (Nat.mod_add_div b a).symm
      have h1 : 2 ^ b - 2 ^ (b % a) = 2 ^ (b % a) * (2 ^ (a * (b / a)) - 1) := by
        rw [Nat.mul_sub, mul_one, ← pow_add, ← hba]
      rw [h1]
      refine dvd_mul_of_dvd_right ?_ _
      rw [pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one (2 ^ a) (b / a)
    have hle : 2 ^ (b % a) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.mod_le b a)
    have hpos1 : 1 ≤ 2 ^ (b % a) := Nat.one_le_two_pow
    have hpos2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hsub : (2 ^ b - 1) = (2 ^ b - 2 ^ (b % a)) + (2 ^ (b % a) - 1) := by omega
    rw [hsub]
    rcases hdiv with ⟨k, hk⟩
    rw [hk, add_comm, mul_comm (2 ^ a - 1) k]
    calc Nat.gcd (2 ^ a - 1) (2 ^ (b % a) - 1 + k * (2 ^ a - 1))
        = Nat.gcd (2 ^ a - 1) (2 ^ (b % a) - 1) := Nat.gcd_add_mul_right_right _ _ _
      _ = Nat.gcd (2 ^ (b % a) - 1) (2 ^ a - 1) := Nat.gcd_comm _ _

/-! ### Theorem 2(a): Abelian-by-abelian complement criterion -/

/-- **Theorem 2(a) (Abelian-by-abelian complement criterion).**
    Let `G` have odd order, `A ⊴ G` be abelian, `C = G ⧸ A` be abelian, and `π : G →* G ⧸ A` be
    the quotient map. Suppose `G₃, G₄ ≤ G` are complements of `A`, and write `Tᵢⱼ = π(Gᵢⱼ)` and
    `Bᵢ = Gᵢ ⊓ A`. If `(T₁₃ ⊓ T₁₄) ⊔ (T₂₃ ⊓ T₂₄) = ⊤`, then `R(G₁, G₂, G₃, G₄) ≤ 1`; more precisely,
    `R(G₁, G₂, G₃, G₄) ≤ (|f(C)| / |B₁ ⊔ B₂|) * (|π(G₁₂)| / |π(G₁) ⊓ π(G₂)|) ≤ 1`,
    where `f(c) = s₄(c) * s₃(c)⁻¹ ∈ A` is the cocycle of the complement sections `s₃, s₄`. -/
theorem thm_affine_a {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (A : Subgroup G) [A.Normal] (hA_ab : IsAbelianSubgroup A)
    (hC_ab : ∀ x y : G ⧸ A, x * y = y * x)
    (G₁ G₂ G₃ G₄ : Subgroup G)
    (h3_inf : G₃ ⊓ A = ⊥) (h3_sup : G₃ ⊔ A = ⊤)
    (h4_inf : G₄ ⊓ A = ⊥) (h4_sup : G₄ ⊔ A = ⊤)
    (hcover : ((G₁ ⊓ G₃).map (QuotientGroup.mk' A) ⊓ (G₁ ⊓ G₄).map (QuotientGroup.mk' A)) ⊔
              ((G₂ ⊓ G₃).map (QuotientGroup.mk' A) ⊓ (G₂ ⊓ G₄).map (QuotientGroup.mk' A)) = ⊤) :
    let π := QuotientGroup.mk' A
    let B₁ := G₁ ⊓ A
    let B₂ := G₂ ⊓ A
    ∃ (s₃ s₄ : G ⧸ A →* G) (f : G ⧸ A → A),
      (∀ c, s₃ c ∈ G₃) ∧ (∀ c, π (s₃ c) = c) ∧
      (∀ c, s₄ c ∈ G₄) ∧ (∀ c, π (s₄ c) = c) ∧
      (∀ c, (f c).1 = s₄ c * (s₃ c)⁻¹) ∧
      (∀ c d, (f (c * d)).1 = (f c).1 * (s₃ c * (f d).1 * (s₃ c)⁻¹)) ∧
      ingletonRatio G₁ G₂ G₃ G₄ ≤
        ((Nat.card ↥(Set.range f) : ℚ) / (Nat.card ↥(B₁ ⊔ B₂) : ℚ)) *
        ((Nat.card ↥((G₁ ⊓ G₂).map π) : ℚ) / (Nat.card ↥(G₁.map π ⊓ G₂.map π) : ℚ)) ∧
      ((Nat.card ↥(Set.range f) : ℚ) / (Nat.card ↥(B₁ ⊔ B₂) : ℚ)) *
        ((Nat.card ↥((G₁ ⊓ G₂).map π) : ℚ) / (Nat.card ↥(G₁.map π ⊓ G₂.map π) : ℚ)) ≤ 1 := by
  classical
  let π := QuotientGroup.mk' A
  let B₁ := G₁ ⊓ A
  let B₂ := G₂ ⊓ A
  let T₁₃ := (G₁ ⊓ G₃).map π
  let T₁₄ := (G₁ ⊓ G₄).map π
  let T₂₃ := (G₂ ⊓ G₃).map π
  let T₂₄ := (G₂ ⊓ G₄).map π
  -- Equip `C := G ⧸ A` with a `CommGroup` instance.
  letI : CommGroup (G ⧸ A) := { (inferInstance : Group (G ⧸ A)) with mul_comm := hC_ab }
  -- Equip `A` with a `CommGroup` instance (and `Additive A` with `AddCommGroup`).
  letI : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun a b => Subtype.ext (hA_ab a.1 a.2 b.1 b.2) }
  -- Construct complement sections `s₃ : G ⧸ A →* G` (into `G₃`) and `s₄ : G ⧸ A →* G` (into `G₄`).
  have hmk_sec : ∀ (H : Subgroup G), H ⊓ A = ⊥ → H ⊔ A = ⊤ →
      ∃ s : G ⧸ A →* G, (∀ c, s c ∈ H) ∧ (∀ c, π (s c) = c) ∧
        (∀ h ∈ H, s (π h) = h) := by
    intro H hinf hsup
    let φ : H →* G ⧸ A := π.comp H.subtype
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro h hh
      have hA : h.1 ∈ A := (QuotientGroup.eq_one_iff h.1).mp hh
      have hbot : h.1 ∈ (⊥ : Subgroup G) := hinf ▸ ⟨h.2, hA⟩
      exact Subtype.ext hbot
    have hφ_surj : Function.Surjective φ := by
      intro c
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A c
      have hg : g ∈ A ⊔ H := (sup_comm H A ▸ hsup) ▸ Subgroup.mem_top g
      obtain ⟨a, ha, h, hh, rfl⟩ := (mem_sup_iff_mul_of_normal_left (N := A) (B := H) g).mp hg
      refine ⟨⟨h, hh⟩, ?_⟩
      change π h = π (a * h)
      have ha1 : π a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
      rw [map_mul, ha1, one_mul]
    let e : H ≃* G ⧸ A := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    refine ⟨H.subtype.comp e.symm.toMonoidHom, fun c => (e.symm c).2,
      fun c => e.apply_symm_apply c, fun h hh => ?_⟩
    have : e.symm (π h) = ⟨h, hh⟩ := e.symm_apply_apply ⟨h, hh⟩
    exact congrArg Subtype.val this
  obtain ⟨s₃, hs₃_mem, hs₃_sec, hs₃_left⟩ := hmk_sec G₃ h3_inf h3_sup
  obtain ⟨s₄, hs₄_mem, hs₄_sec, hs₄_left⟩ := hmk_sec G₄ h4_inf h4_sup
  -- Define `f : G ⧸ A → A` by `f c = ⟨s₄ c * (s₃ c)⁻¹, ...⟩`.
  have hf_mem : ∀ c : G ⧸ A, s₄ c * (s₃ c)⁻¹ ∈ A := by
    intro c
    rw [← QuotientGroup.eq_one_iff]
    change π (s₄ c * (s₃ c)⁻¹) = 1
    rw [map_mul, map_inv, hs₄_sec, hs₃_sec, mul_inv_cancel]
  let f : G ⧸ A → A := fun c => ⟨s₄ c * (s₃ c)⁻¹, hf_mem c⟩
  have hf_mul (c d : G ⧸ A) : (f (c * d)).1 = (f c).1 * (s₃ c * (f d).1 * (s₃ c)⁻¹) := by
    change s₄ (c * d) * (s₃ (c * d))⁻¹ =
      (s₄ c * (s₃ c)⁻¹) * (s₃ c * (s₄ d * (s₃ d)⁻¹) * (s₃ c)⁻¹)
    rw [map_mul, map_mul, mul_inv_rev]
    group
  refine ⟨s₃, s₄, f, hs₃_mem, hs₃_sec, hs₄_mem, hs₄_sec, fun _ => rfl, hf_mul, ?_⟩
  -- Define `DistribMulAction (G ⧸ A) (Additive A)` via conjugation by `s₃`!
  -- Conjugation `c • a = s₃ c * a * (s₃ c)⁻¹` is a `DistribMulAction` on `Additive A`.
  have hconj_mem : ∀ (c : G ⧸ A) (a : A), s₃ c * a.1 * (s₃ c)⁻¹ ∈ A := fun c a =>
    (inferInstance : A.Normal).conj_mem a.1 a.2 (s₃ c)
  letI : DistribMulAction (G ⧸ A) (Additive A) :=
    { smul := fun c a => Additive.ofMul (⟨s₃ c * (Additive.toMul a).1 * (s₃ c)⁻¹, hconj_mem c _⟩ : A)
      one_smul := fun a => by
        change Additive.ofMul (⟨s₃ 1 * (Additive.toMul a).1 * (s₃ 1)⁻¹, _⟩ : A) = a
        simp [map_one]
      mul_smul := fun c d a => by
        change Additive.ofMul (⟨s₃ (c * d) * (Additive.toMul a).1 * (s₃ (c * d))⁻¹, _⟩ : A) =
          Additive.ofMul (⟨s₃ c * (s₃ d * (Additive.toMul a).1 * (s₃ d)⁻¹) * (s₃ c)⁻¹, _⟩ : A)
        congr 1; apply Subtype.ext
        change s₃ (c * d) * (Additive.toMul a).1 * (s₃ (c * d))⁻¹ =
          s₃ c * (s₃ d * (Additive.toMul a).1 * (s₃ d)⁻¹) * (s₃ c)⁻¹
        rw [map_mul, mul_inv_rev]; group
      smul_zero := fun c => by
        change Additive.ofMul (⟨s₃ c * 1 * (s₃ c)⁻¹, _⟩ : A) = Additive.ofMul (1 : A)
        congr 1; apply Subtype.ext
        change s₃ c * 1 * (s₃ c)⁻¹ = 1; group
      smul_add := fun c a b => by
        change Additive.ofMul (⟨s₃ c * ((Additive.toMul a).1 * (Additive.toMul b).1) * (s₃ c)⁻¹, _⟩ : A) =
          Additive.ofMul ((⟨s₃ c * (Additive.toMul a).1 * (s₃ c)⁻¹, _⟩ : A) *
            (⟨s₃ c * (Additive.toMul b).1 * (s₃ c)⁻¹, _⟩ : A))
        congr 1; apply Subtype.ext; change _ = (s₃ c * _ * (s₃ c)⁻¹) * (s₃ c * _ * (s₃ c)⁻¹); group }
  -- `f_add := Additive.ofMul ∘ f` is a 1-cocycle!
  let f_add : G ⧸ A → Additive A := fun c => Additive.ofMul (f c)
  have hf_cocycle : ∀ c d : G ⧸ A, f_add (c * d) = f_add c + c • f_add d := by
    intro c d
    change Additive.ofMul (f (c * d)) =
      Additive.ofMul (f c * ⟨s₃ c * (f d).1 * (s₃ c)⁻¹, hconj_mem c (f d)⟩)
    congr 1
    exact Subtype.ext (hf_mul c d)
  -- Odd orders of `C = G ⧸ A` and `A`!
  have hC_odd : Odd (Nat.card (G ⧸ A)) :=
    Odd.of_dvd_nat hodd (Subgroup.card_quotient_dvd_card A)
  have hA_odd : Odd (Nat.card (Additive A)) := by
    have : Nat.card (Additive A) = Nat.card ↥A := Nat.card_congr Additive.toMul
    rw [this]
    exact Odd.of_dvd_nat hodd (Subgroup.card_subgroup_dvd_card A)
  -- Apply Corollary 1 (`cor_cocycle`) to `P = T₁₃ ⊓ T₁₄`, `Q = T₂₃ ⊓ T₂₄`!
  let P : Subgroup (G ⧸ A) := T₁₃ ⊓ T₁₄
  let Q : Subgroup (G ⧸ A) := T₂₃ ⊓ T₂₄
  have hcor := cor_cocycle hC_odd hA_odd f_add hf_cocycle P Q
  -- `P ⊔ Q = ⊤`, so `f_add '' (P ⊔ Q) = Set.range f_add` has size `|Set.range f|`!
  have hrange_eq : Nat.card ↥(Set.range f) = Nat.card ↥(f_add '' ((P ⊔ Q : Subgroup (G ⧸ A)) : Set (G ⧸ A))) := by
    rw [hcover, Subgroup.coe_top, Set.image_univ]
    exact Nat.card_congr
      ⟨fun x => ⟨Additive.ofMul x.1, by rcases x.2 with ⟨c, hc⟩; exact ⟨c, congrArg Additive.ofMul hc⟩⟩,
       fun x => ⟨Additive.toMul x.1, by rcases x.2 with ⟨c, hc⟩; exact ⟨c, congrArg Additive.toMul hc⟩⟩,
       fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  -- For `c ∈ P`, `s₃ c ∈ G₁` and `s₄ c ∈ G₁`, so `f c ∈ B₁` (and similarly `f(Q) ⊆ B₂`)!
  have hfP_le : ∀ c ∈ P, (f c).1 ∈ B₁ := by
    intro c ⟨hc3, hc4⟩
    rcases hc3 with ⟨g₃, ⟨hg₃1, hg₃3⟩, hπ3⟩
    rcases hc4 with ⟨g₄, ⟨hg₄1, hg₄4⟩, hπ4⟩
    have hs3 : s₃ c = g₃ := by rw [← hπ3]; exact hs₃_left g₃ hg₃3
    have hs4 : s₄ c = g₄ := by rw [← hπ4]; exact hs₄_left g₄ hg₄4
    exact ⟨by change s₄ c * (s₃ c)⁻¹ ∈ G₁; rw [hs3, hs4]; exact G₁.mul_mem hg₄1 (G₁.inv_mem hg₃1),
      hf_mem c⟩
  have hfQ_le : ∀ c ∈ Q, (f c).1 ∈ B₂ := by
    intro c ⟨hc3, hc4⟩
    rcases hc3 with ⟨g₃, ⟨hg₃2, hg₃3⟩, hπ3⟩
    rcases hc4 with ⟨g₄, ⟨hg₄2, hg₄4⟩, hπ4⟩
    have hs3 : s₃ c = g₃ := by rw [← hπ3]; exact hs₃_left g₃ hg₃3
    have hs4 : s₄ c = g₄ := by rw [← hπ4]; exact hs₄_left g₄ hg₄4
    exact ⟨by change s₄ c * (s₃ c)⁻¹ ∈ G₂; rw [hs3, hs4]; exact G₂.mul_mem hg₄2 (G₂.inv_mem hg₃2),
      hf_mem c⟩
  -- Hence `|⟨f_add(P)⟩ + ⟨f_add(Q)⟩| ≤ |B₁ ⊔ B₂|`!
  have hB_bound : Nat.card ↥(AddSubgroup.closure (f_add '' (P : Set (G ⧸ A))) ⊔
      AddSubgroup.closure (f_add '' (Q : Set (G ⧸ A)))) ≤ Nat.card ↥(B₁ ⊔ B₂) := by
    let B₁₂_add : AddSubgroup (Additive A) :=
      { carrier := {a : Additive A | (Additive.toMul a).1 ∈ B₁ ⊔ B₂}
        add_mem' := fun ha hb => (B₁ ⊔ B₂).mul_mem ha hb
        zero_mem' := (B₁ ⊔ B₂).one_mem
        neg_mem' := fun ha => (B₁ ⊔ B₂).inv_mem ha }
    have hle_B : AddSubgroup.closure (f_add '' (P : Set (G ⧸ A))) ⊔
        AddSubgroup.closure (f_add '' (Q : Set (G ⧸ A))) ≤ B₁₂_add := by
      refine sup_le ?_ ?_
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨c, hc, rfl⟩
        exact Subgroup.mem_sup_left (hfP_le c hc)
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨c, hc, rfl⟩
        exact Subgroup.mem_sup_right (hfQ_le c hc)
    have hcard_B : Nat.card ↥B₁₂_add = Nat.card ↥(B₁ ⊔ B₂) := by
      have hB12_le_A : B₁ ⊔ B₂ ≤ A := sup_le inf_le_right inf_le_right
      exact Nat.card_congr
        ⟨fun a => ⟨(Additive.toMul a.1).1, a.2⟩,
         fun x => ⟨Additive.ofMul ⟨x.1, hB12_le_A x.2⟩, x.2⟩,
         fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [← hcard_B]
    exact Nat.card_le_card_of_injective
      (fun x : ↥(AddSubgroup.closure (f_add '' (P : Set (G ⧸ A))) ⊔ AddSubgroup.closure (f_add '' (Q : Set (G ⧸ A)))) =>
        (⟨x.1, hle_B x.2⟩ : ↥B₁₂_add))
      (fun _ _ h => Subtype.ext (by injection h))
  have hfC_le_B : Nat.card ↥(Set.range f) ≤ Nat.card ↥(B₁ ⊔ B₂) :=
    hrange_eq ▸ hcor.trans hB_bound
  -- Second goal: `(|f(C)| / |B₁ ⊔ B₂|) * (|π(G₁₂)| / |π(G₁) ⊓ π(G₂)|) ≤ 1`!
  have hπ12_le : Nat.card ↥((G₁ ⊓ G₂).map π) ≤ Nat.card ↥(G₁.map π ⊓ G₂.map π) :=
    Subgroup.card_le_of_le (Subgroup.map_inf_le G₁ G₂ π)
  have hsecond : ((Nat.card ↥(Set.range f) : ℚ) / (Nat.card ↥(B₁ ⊔ B₂) : ℚ)) *
      ((Nat.card ↥((G₁ ⊓ G₂).map π) : ℚ) / (Nat.card ↥(G₁.map π ⊓ G₂.map π) : ℚ)) ≤ 1 := by
    have h1 : (Nat.card ↥(Set.range f) : ℚ) / (Nat.card ↥(B₁ ⊔ B₂) : ℚ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr Nat.card_pos)).mpr (Nat.cast_le.mpr hfC_le_B)
    have h2 : (Nat.card ↥((G₁ ⊓ G₂).map π) : ℚ) / (Nat.card ↥(G₁.map π ⊓ G₂.map π) : ℚ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr Nat.card_pos)).mpr (Nat.cast_le.mpr hπ12_le)
    have h1_nn : 0 ≤ (Nat.card ↥(Set.range f) : ℚ) / (Nat.card ↥(B₁ ⊔ B₂) : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2_nn : 0 ≤ (Nat.card ↥((G₁ ⊓ G₂).map π) : ℚ) / (Nat.card ↥(G₁.map π ⊓ G₂.map π) : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn (by norm_num)
      _ = 1 := one_mul 1
  -- First goal: prove the exact bound on `ingletonRatio G₁ G₂ G₃ G₄`!
  -- First compute cardinalities:
  -- (a) For any `H ≤ G₃` (or `G₄`), `π` is injective on `H`, so `|H| = |H.map π|`.
  have hcard_map_of_le3 : ∀ H : Subgroup G, H ≤ G₃ → Nat.card ↥H = Nat.card ↥(H.map π) := by
    intro H hH
    have hinj : Function.Injective (π.comp H.subtype) := by
      intro x y hxy
      have hπ_eq : π x.1 = π y.1 := hxy
      have h1 : x.1 * y.1⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change π (x.1 * y.1⁻¹) = 1; rw [map_mul, map_inv, hπ_eq, mul_inv_cancel])
      have h2 : x.1 * y.1⁻¹ ∈ G₃ := G₃.mul_mem (hH x.2) (G₃.inv_mem (hH y.2))
      have hbot : x.1 * y.1⁻¹ = 1 := Subgroup.mem_bot.mp (h3_inf ▸ ⟨h2, h1⟩)
      exact Subtype.ext (eq_of_mul_inv_eq_one hbot)
    exact Nat.card_congr (Equiv.ofBijective (fun x : H => ⟨π x.1, x.1, x.2, rfl⟩)
      ⟨fun _ _ h => hinj (Subtype.ext_iff.mp h), fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩⟩)
  have hcard_map_of_le4 : ∀ H : Subgroup G, H ≤ G₄ → Nat.card ↥H = Nat.card ↥(H.map π) := by
    intro H hH
    have hinj : Function.Injective (π.comp H.subtype) := by
      intro x y hxy
      have hπ_eq : π x.1 = π y.1 := hxy
      have h1 : x.1 * y.1⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change π (x.1 * y.1⁻¹) = 1; rw [map_mul, map_inv, hπ_eq, mul_inv_cancel])
      have h2 : x.1 * y.1⁻¹ ∈ G₄ := G₄.mul_mem (hH x.2) (G₄.inv_mem (hH y.2))
      have hbot : x.1 * y.1⁻¹ = 1 := Subgroup.mem_bot.mp (h4_inf ▸ ⟨h2, h1⟩)
      exact Subtype.ext (eq_of_mul_inv_eq_one hbot)
    exact Nat.card_congr (Equiv.ofBijective (fun x : H => ⟨π x.1, x.1, x.2, rfl⟩)
      ⟨fun _ _ h => hinj (Subtype.ext_iff.mp h), fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩⟩)
  have hcard_13 : Nat.card ↥(G₁ ⊓ G₃) = Nat.card ↥T₁₃ := hcard_map_of_le3 _ inf_le_right
  have hcard_23 : Nat.card ↥(G₂ ⊓ G₃) = Nat.card ↥T₂₃ := hcard_map_of_le3 _ inf_le_right
  have hcard_14 : Nat.card ↥(G₁ ⊓ G₄) = Nat.card ↥T₁₄ := hcard_map_of_le4 _ inf_le_right
  have hcard_24 : Nat.card ↥(G₂ ⊓ G₄) = Nat.card ↥T₂₄ := hcard_map_of_le4 _ inf_le_right
  have hmap_123 : (G₁ ⊓ G₂ ⊓ G₃).map π = T₁₃ ⊓ T₂₃ := by
    apply le_antisymm
    · exact le_inf (Subgroup.map_mono (inf_le_inf_right G₃ inf_le_left))
        (Subgroup.map_mono (inf_le_inf_right G₃ inf_le_right))
    · rintro c ⟨⟨g₁, ⟨hg₁1, hg₁3⟩, hπ1⟩, ⟨g₂, ⟨hg₂2, hg₂3⟩, hπ2⟩⟩
      have heq : g₁ = g₂ := by
        rw [← hs₃_left g₁ hg₁3, ← hs₃_left g₂ hg₂3, hπ1, hπ2]
      subst heq
      exact ⟨g₁, ⟨⟨hg₁1, hg₂2⟩, hg₁3⟩, hπ1⟩
  have hmap_124 : (G₁ ⊓ G₂ ⊓ G₄).map π = T₁₄ ⊓ T₂₄ := by
    apply le_antisymm
    · exact le_inf (Subgroup.map_mono (inf_le_inf_right G₄ inf_le_left))
        (Subgroup.map_mono (inf_le_inf_right G₄ inf_le_right))
    · rintro c ⟨⟨g₁, ⟨hg₁1, hg₁4⟩, hπ1⟩, ⟨g₂, ⟨hg₂2, hg₂4⟩, hπ2⟩⟩
      have heq : g₁ = g₂ := by
        rw [← hs₄_left g₁ hg₁4, ← hs₄_left g₂ hg₂4, hπ1, hπ2]
      subst heq
      exact ⟨g₁, ⟨⟨hg₁1, hg₂2⟩, hg₁4⟩, hπ1⟩
  have hcard_123 : Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) = Nat.card ↥(T₁₃ ⊓ T₂₃) := by
    rw [← hmap_123]; exact hcard_map_of_le3 _ inf_le_right
  have hcard_124 : Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) = Nat.card ↥(T₁₄ ⊓ T₂₄) := by
    rw [← hmap_124]; exact hcard_map_of_le4 _ inf_le_right
  -- (b) `|G₃₄| * |Set.range f| = |C|`!
  -- Because `G₃₄.map π = {c : C | f c = 1}` is the stabilizer of `0` under the affine action
  -- `c * x = f_add c + c • x` on `Additive A`, whose orbit of `0` is `Set.range f_add`!
  have hcard_34_mul : Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(Set.range f) = Nat.card (G ⧸ A) := by
    let S34 : Subgroup (G ⧸ A) := (G₃ ⊓ G₄).map π
    have h34_eq : Nat.card ↥(G₃ ⊓ G₄) = Nat.card ↥S34 := hcard_map_of_le3 _ inf_le_left
    have hS34_iff : ∀ c : G ⧸ A, c ∈ S34 ↔ f c = 1 := by
      intro c
      constructor
      · rintro ⟨g, ⟨hg3, hg4⟩, rfl⟩
        apply Subtype.ext
        change s₄ (π g) * (s₃ (π g))⁻¹ = 1
        rw [hs₄_left g hg4, hs₃_left g hg3, mul_inv_cancel]
      · intro hfc
        have hs_eq : s₄ c = s₃ c := eq_of_mul_inv_eq_one (Subtype.ext_iff.mp hfc)
        exact ⟨s₃ c, ⟨hs₃_mem c, hs_eq ▸ hs₄_mem c⟩, hs₃_sec c⟩
    -- Fibers of `f : G ⧸ A → Set.range f` are left cosets of `S34`!
    -- Wait: `f (c * k) = f c` iff `f_add c + c • f_add k = f_add c` iff `c • f_add k = 0` iff `f_add k = 0` iff `k ∈ S34`!
    have hfib_iff : ∀ c₁ c₂ : G ⧸ A, f c₁ = f c₂ ↔ c₁⁻¹ * c₂ ∈ S34 := by
      intro c₁ c₂
      rw [hS34_iff]
      have h1 : f_add c₂ = f_add c₁ + c₁ • f_add (c₁⁻¹ * c₂) := by
        rw [← hf_cocycle, mul_inv_cancel_left]
      constructor
      · intro h
        have hfa : f_add c₁ = f_add c₂ := congrArg Additive.ofMul h
        have hzero : c₁ • f_add (c₁⁻¹ * c₂) = 0 := by
          have h2 : f_add c₁ + 0 = f_add c₁ + c₁ • f_add (c₁⁻¹ * c₂) :=
            calc f_add c₁ + 0 = f_add c₁ := add_zero _
              _ = f_add c₂ := hfa
              _ = f_add c₁ + c₁ • f_add (c₁⁻¹ * c₂) := h1
          exact (add_left_cancel h2).symm
        have hzero' : f_add (c₁⁻¹ * c₂) = 0 := by
          have := congrArg (c₁⁻¹ • ·) hzero
          rw [inv_smul_smul, smul_zero] at this; exact this
        exact hzero'
      · intro h
        have hfa : f_add (c₁⁻¹ * c₂) = 0 := h
        rw [hfa, smul_zero, add_zero] at h1
        exact congrArg Additive.toMul h1.symm
    -- Hence `(G ⧸ A) ⧸ S34 ≃ Set.range f`!
    have hquot : Nat.card ((G ⧸ A) ⧸ S34) = Nat.card ↥(Set.range f) := by
      let φ : ((G ⧸ A) ⧸ S34) → Set.range f :=
        Quotient.lift (fun c => ⟨f c, c, rfl⟩) (fun c₁ c₂ hrel => by
          apply Subtype.ext
          exact (hfib_iff c₁ c₂).mpr (QuotientGroup.leftRel_apply.mp hrel))
      refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
      · intro q₁ q₂ hq
        obtain ⟨c₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨c₂, rfl⟩ := Quotient.exists_rep q₂
        exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hfib_iff c₁ c₂).mp (Subtype.ext_iff.mp hq)))
      · rintro ⟨_, c, rfl⟩; exact ⟨QuotientGroup.mk c, rfl⟩
    rw [h34_eq, ← hquot, mul_comm]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup S34 |>.symm
  -- (c) `|Gᵢ| = |Bᵢ| * |Gᵢ.map π|` and `|G₁₂| = |B₁ ⊓ B₂| * |(G₁ ⊓ G₂).map π|`!
  have hcard_ext : ∀ H : Subgroup G, Nat.card ↥H = Nat.card ↥(H ⊓ A) * Nat.card ↥(H.map π) := by
    intro H
    let φ : H →* G ⧸ A := π.comp H.subtype
    have hker : Nat.card ↥φ.ker = Nat.card ↥(H ⊓ A) := by
      refine Nat.card_congr
        ⟨fun x => ⟨x.1.1, x.1.2, (QuotientGroup.eq_one_iff x.1.1).mp x.2⟩,
         fun x => ⟨⟨x.1, x.2.1⟩, (QuotientGroup.eq_one_iff x.1).mpr x.2.2⟩,
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have hrange : Nat.card ↥φ.range = Nat.card ↥(H.map π) := by
      refine Nat.card_congr
        ⟨fun x => ⟨x.1, by rcases x.2 with ⟨⟨h, hh⟩, hx⟩; exact ⟨h, hh, hx⟩⟩,
         fun x => ⟨x.1, by rcases x.2 with ⟨h, hh, hx⟩; exact ⟨⟨h, hh⟩, hx⟩⟩,
         fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [← hker, ← hrange]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card (↥H ⧸ φ.ker) = Nat.card ↥φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [h2, mul_comm] at h1
    exact h1
  have hG1_card := hcard_ext G₁
  have hG2_card := hcard_ext G₂
  have hG12_card : Nat.card ↥(G₁ ⊓ G₂) = Nat.card ↥(B₁ ⊓ B₂) * Nat.card ↥((G₁ ⊓ G₂).map π) := by
    have heq : G₁ ⊓ G₂ ⊓ A = B₁ ⊓ B₂ := by
      dsimp only [B₁, B₂]; ext x; simp [and_assoc, and_comm, and_left_comm]
    rw [← heq]; exact hcard_ext (G₁ ⊓ G₂)
  -- (d) Product formulas in the abelian groups `A` and `G ⧸ A`:
  have hB_prod : Nat.card ↥B₁ * Nat.card ↥B₂ = Nat.card ↥(B₁ ⊔ B₂) * Nat.card ↥(B₁ ⊓ B₂) := by
    have h := (card_sup_mul_card_inf_of_comm (B₁.subgroupOf A) (B₂.subgroupOf A)).symm
    have hcard_of : ∀ X : Subgroup G, X ≤ A → Nat.card ↥(X.subgroupOf A) = Nat.card ↥X := fun X hX =>
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hX x.2⟩, x.2⟩,
        fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have hsup_eq : (B₁.subgroupOf A ⊔ B₂.subgroupOf A) = (B₁ ⊔ B₂).subgroupOf A := by
      apply le_antisymm
      · exact sup_le (Subgroup.subgroupOf_mono A le_sup_left) (Subgroup.subgroupOf_mono A le_sup_right)
      · intro a ha
        have hmap_eq : (B₁.subgroupOf A ⊔ B₂.subgroupOf A).map A.subtype = B₁ ⊔ B₂ := by
          rw [Subgroup.map_sup]
          have hm1 : (B₁.subgroupOf A).map A.subtype = B₁ := Subgroup.map_subgroupOf_eq_of_le inf_le_right
          have hm2 : (B₂.subgroupOf A).map A.subtype = B₂ := Subgroup.map_subgroupOf_eq_of_le inf_le_right
          rw [hm1, hm2]
        have ha' : a.1 ∈ (B₁.subgroupOf A ⊔ B₂.subgroupOf A).map A.subtype := hmap_eq ▸ ha
        rcases ha' with ⟨b, hb, hba⟩
        have : b = a := Subtype.ext hba
        exact this ▸ hb
    have hinf_eq : (B₁.subgroupOf A ⊓ B₂.subgroupOf A) = (B₁ ⊓ B₂).subgroupOf A := rfl
    rw [hsup_eq, hinf_eq, hcard_of B₁ inf_le_right, hcard_of B₂ inf_le_right,
      hcard_of (B₁ ⊔ B₂) (sup_le inf_le_right inf_le_right),
      hcard_of (B₁ ⊓ B₂) (inf_le_left.trans inf_le_right)] at h
    exact h
  have hπ12_sup : G₁.map π ⊔ G₂.map π = ⊤ := by
    rw [eq_top_iff, ← hcover]
    refine sup_le ?_ ?_
    · exact (inf_le_left.trans (Subgroup.map_mono inf_le_left)).trans le_sup_left
    · exact (inf_le_left.trans (Subgroup.map_mono inf_le_left)).trans le_sup_right
  have hπ_prod : Nat.card ↥(G₁.map π) * Nat.card ↥(G₂.map π) =
      Nat.card (G ⧸ A) * Nat.card ↥(G₁.map π ⊓ G₂.map π) := by
    have h := (card_sup_mul_card_inf_of_comm (G₁.map π) (G₂.map π)).symm
    rw [hπ12_sup, Nat.card_congr (Subgroup.topEquiv (G := G ⧸ A)).toEquiv] at h
    exact h
  have hT3_prod : Nat.card ↥T₁₃ * Nat.card ↥T₂₃ ≤ Nat.card (G ⧸ A) * Nat.card ↥(T₁₃ ⊓ T₂₃) := by
    have h := (card_sup_mul_card_inf_of_comm T₁₃ T₂₃).symm
    rw [h]
    exact Nat.mul_le_mul_right _ (Subgroup.card_le_card_group (T₁₃ ⊔ T₂₃))
  have hT4_prod : Nat.card ↥T₁₄ * Nat.card ↥T₂₄ ≤ Nat.card (G ⧸ A) * Nat.card ↥(T₁₄ ⊓ T₂₄) := by
    have h := (card_sup_mul_card_inf_of_comm T₁₄ T₂₄).symm
    rw [h]
    exact Nat.mul_le_mul_right _ (Subgroup.card_le_card_group (T₁₄ ⊔ T₂₄))
  -- Now substitute all identities into `ingletonRatio`!
  refine ⟨?_, hsecond⟩
  unfold ingletonRatio
  rw [hcard_13, hcard_23, hcard_14, hcard_24, hcard_123, hcard_124, hG1_card, hG2_card, hG12_card]
  -- Clear positive denominators!
  have hpos_B12 : (0 : ℚ) < Nat.card ↥(B₁ ⊔ B₂) := Nat.cast_pos.mpr Nat.card_pos
  have hpos_πinf : (0 : ℚ) < Nat.card ↥(G₁.map π ⊓ G₂.map π) := Nat.cast_pos.mpr Nat.card_pos
  have hpos_den : (0 : ℚ) < (Nat.card ↥B₁ * Nat.card ↥(G₁.map π) *
      (Nat.card ↥B₂ * Nat.card ↥(G₂.map π)) * Nat.card ↥(G₃ ⊓ G₄) *
      Nat.card ↥(T₁₃ ⊓ T₂₃) * Nat.card ↥(T₁₄ ⊓ T₂₄) : ℕ) := by
    exact Nat.cast_pos.mpr
      (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos)
        (mul_pos Nat.card_pos Nat.card_pos)) Nat.card_pos) Nat.card_pos) Nat.card_pos)
  -- Cross-multiply in ℚ (actually in ℕ, then cast!):
  rw [div_mul_div_comm, div_le_div_iff₀ (by push_cast at hpos_den ⊢; exact hpos_den)
    (mul_pos hpos_B12 hpos_πinf)]
  -- Cast back to ℕ!
  norm_cast
  -- In ℕ, we want:
  -- `(B₁∩B₂) * π(G₁₂) * T₁₃ * T₁₄ * T₂₃ * T₂₄ * (B₁⊔B₂) * (π(G₁)∩π(G₂))`
  -- `≤ f(C) * π(G₁₂) * B₁ * π(G₁) * B₂ * π(G₂) * G₃₄ * (T₁₃∩T₂₃) * (T₁₄∩T₂₄)`!
  -- Using `B₁*B₂ = (B₁⊔B₂)*(B₁∩B₂)`, `π(G₁)*π(G₂) = C*(π(G₁)∩π(G₂))`, and `f(C)*G₃₄ = C`,
  -- the RHS equals `(B₁∩B₂) * π(G₁₂) * (B₁⊔B₂) * (π(G₁)∩π(G₂)) * C * C * (T₁₃∩T₂₃) * (T₁₄∩T₂₄)`!
  have hT_mul : (Nat.card ↥T₁₃ * Nat.card ↥T₂₃) * (Nat.card ↥T₁₄ * Nat.card ↥T₂₄) ≤
      (Nat.card (G ⧸ A) * Nat.card ↥(T₁₃ ⊓ T₂₃)) * (Nat.card (G ⧸ A) * Nat.card ↥(T₁₄ ⊓ T₂₄)) :=
    Nat.mul_le_mul hT3_prod hT4_prod
  calc Nat.card ↥(B₁ ⊓ B₂) * Nat.card ↥((G₁ ⊓ G₂).map π) *
        Nat.card ↥T₁₃ * Nat.card ↥T₁₄ * Nat.card ↥T₂₃ * Nat.card ↥T₂₄ *
        (Nat.card ↥(B₁ ⊔ B₂) * Nat.card ↥(G₁.map π ⊓ G₂.map π))
      = (Nat.card ↥(B₁ ⊓ B₂) * Nat.card ↥(B₁ ⊔ B₂)) *
        Nat.card ↥((G₁ ⊓ G₂).map π) * Nat.card ↥(G₁.map π ⊓ G₂.map π) *
        ((Nat.card ↥T₁₃ * Nat.card ↥T₂₃) * (Nat.card ↥T₁₄ * Nat.card ↥T₂₄)) := by ring
    _ ≤ (Nat.card ↥(B₁ ⊓ B₂) * Nat.card ↥(B₁ ⊔ B₂)) *
        Nat.card ↥((G₁ ⊓ G₂).map π) * Nat.card ↥(G₁.map π ⊓ G₂.map π) *
        ((Nat.card (G ⧸ A) * Nat.card ↥(T₁₃ ⊓ T₂₃)) * (Nat.card (G ⧸ A) * Nat.card ↥(T₁₄ ⊓ T₂₄))) :=
        Nat.mul_le_mul_left _ hT_mul
    _ = (Nat.card ↥(B₁ ⊔ B₂) * Nat.card ↥(B₁ ⊓ B₂)) *
        (Nat.card (G ⧸ A) * Nat.card ↥(G₁.map π ⊓ G₂.map π)) *
        Nat.card (G ⧸ A) * Nat.card ↥((G₁ ⊓ G₂).map π) *
        Nat.card ↥(T₁₃ ⊓ T₂₃) * Nat.card ↥(T₁₄ ⊓ T₂₄) := by ring
    _ = (Nat.card ↥B₁ * Nat.card ↥B₂) *
        (Nat.card ↥(G₁.map π) * Nat.card ↥(G₂.map π)) *
        (Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(Set.range f)) *
        Nat.card ↥((G₁ ⊓ G₂).map π) * Nat.card ↥(T₁₃ ⊓ T₂₃) * Nat.card ↥(T₁₄ ⊓ T₂₄) := by
        rw [hB_prod, hπ_prod, hcard_34_mul]
    _ = Nat.card ↥(Set.range f) * Nat.card ↥((G₁ ⊓ G₂).map π) *
        (Nat.card ↥B₁ * Nat.card ↥(G₁.map π) * (Nat.card ↥B₂ * Nat.card ↥(G₂.map π)) *
          Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(T₁₃ ⊓ T₂₃) * Nat.card ↥(T₁₄ ⊓ T₂₄)) := by ring

/-! ### Theorem 2(b) and 2(c): Affine semidirect product `S ⋊ PQ` and sharpness family `G(a, b)` -/

/-- The affine semidirect product `S ⋊ H` for a commutative ring `S` and subgroup `H ≤ Sˣ`,
    with elements `(c, t)` acting on `S` by `x ↦ c * x + t`, i.e.,
    `(c₁, t₁) * (c₂, t₂) = (c₁ * c₂, c₁ * t₂ + t₁)`. -/
@[ext]
structure AffineSemidirect (S : Type*) [CommRing S] (H : Subgroup Sˣ) where
  c : H
  t : S

instance instGroupAffineSemidirect {S : Type*} [CommRing S] (H : Subgroup Sˣ) :
    Group (AffineSemidirect S H) where
  mul x y := ⟨x.c * y.c, (x.c.1 : S) * y.t + x.t⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.c⁻¹, -((x.c⁻¹.1 : S) * x.t)⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · change ((x.c * y.c).1 : S) * z.t + ((x.c.1 : S) * y.t + x.t) =
        (x.c.1 : S) * ((y.c.1 : S) * z.t + y.t) + x.t
      push_cast; ring
  one_mul x := by
    ext
    · exact one_mul _
    · change (1 : S) * x.t + 0 = x.t; ring
  mul_one x := by
    ext
    · exact mul_one _
    · change (x.c.1 : S) * 0 + x.t = x.t; ring
  inv_mul_cancel x := by
    apply AffineSemidirect.ext
    · exact inv_mul_cancel x.c
    · change (x.c⁻¹.1 : S) * x.t + -((x.c⁻¹.1 : S) * x.t) = 0; ring

instance instFiniteAffineSemidirect {S : Type*} [CommRing S] [Finite S] (H : Subgroup Sˣ) :
    Finite (AffineSemidirect S H) :=
  Finite.of_equiv (H × S)
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.c, x.t), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

lemma card_affineSemidirect {S : Type*} [CommRing S] [Finite S] (H : Subgroup Sˣ) :
    Nat.card (AffineSemidirect S H) = Nat.card ↥H * Nat.card S := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun x => (x.c, x.t), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- The four canonical subgroups `G₁, G₂, G₃, G₄` in `AffineSemidirect S (P ⊔ Q)`. -/
def affineG1 {S : Type*} [CommRing S] (P Q : Subgroup Sˣ) :
    Subgroup (AffineSemidirect S (P ⊔ Q)) where
  carrier := {x | x.c.1 ∈ P ∧ x.t ∈ unitSpan P}
  one_mem' := ⟨P.one_mem, (unitSpan P).zero_mem⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨P.mul_mem hx.1 hy.1, (unitSpan P).add_mem
      ((unitSpanIdeal P).smul_mem ⟨(x.c.1 : S), Subring.subset_closure ⟨x.c.1, hx.1, rfl⟩⟩
        (show (⟨y.t, unitSpan_le_unitSubring P y.t hy.2⟩ : unitSubring P) ∈ unitSpanIdeal P from hy.2)) hx.2⟩
  inv_mem' := fun {x} hx =>
    ⟨P.inv_mem hx.1, (unitSpan P).neg_mem
      ((unitSpanIdeal P).smul_mem ⟨((x.c⁻¹).1 : S), Subring.subset_closure ⟨x.c.1⁻¹, P.inv_mem hx.1, rfl⟩⟩
        (show (⟨x.t, unitSpan_le_unitSubring P x.t hx.2⟩ : unitSubring P) ∈ unitSpanIdeal P from hx.2))⟩

def affineG2 {S : Type*} [CommRing S] (P Q : Subgroup Sˣ) :
    Subgroup (AffineSemidirect S (P ⊔ Q)) where
  carrier := {x | x.c.1 ∈ Q ∧ x.t ∈ unitSpan Q}
  one_mem' := ⟨Q.one_mem, (unitSpan Q).zero_mem⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨Q.mul_mem hx.1 hy.1, (unitSpan Q).add_mem
      ((unitSpanIdeal Q).smul_mem ⟨(x.c.1 : S), Subring.subset_closure ⟨x.c.1, hx.1, rfl⟩⟩
        (show (⟨y.t, unitSpan_le_unitSubring Q y.t hy.2⟩ : unitSubring Q) ∈ unitSpanIdeal Q from hy.2)) hx.2⟩
  inv_mem' := fun {x} hx =>
    ⟨Q.inv_mem hx.1, (unitSpan Q).neg_mem
      ((unitSpanIdeal Q).smul_mem ⟨((x.c⁻¹).1 : S), Subring.subset_closure ⟨x.c.1⁻¹, Q.inv_mem hx.1, rfl⟩⟩
        (show (⟨x.t, unitSpan_le_unitSubring Q x.t hx.2⟩ : unitSubring Q) ∈ unitSpanIdeal Q from hx.2))⟩

def affineG3 {S : Type*} [CommRing S] (P Q : Subgroup Sˣ) :
    Subgroup (AffineSemidirect S (P ⊔ Q)) where
  carrier := {x | x.t = 0}
  one_mem' := rfl
  mul_mem' := fun {x y} hx hy => by change (x.c.1 : S) * y.t + x.t = 0; rw [hx, hy]; ring
  inv_mem' := fun {x} hx => by change -((x.c⁻¹.1 : S) * x.t) = 0; rw [hx]; ring

def affineG4 {S : Type*} [CommRing S] (P Q : Subgroup Sˣ) :
    Subgroup (AffineSemidirect S (P ⊔ Q)) where
  carrier := {x | x.t = 1 - (x.c.1 : S)}
  one_mem' := by change (0 : S) = 1 - 1; ring
  mul_mem' := fun {x y} hx hy => by
    change (x.c.1 : S) * y.t + x.t = 1 - ((x.c * y.c).1 : S)
    rw [hx, hy]; push_cast; ring
  inv_mem' := fun {x} hx => by
    change -((x.c⁻¹.1 : S) * x.t) = 1 - ((x.c⁻¹).1 : S)
    rw [hx, mul_sub, mul_one]
    have hmul : ((x.c⁻¹).1 : S) * (x.c.1 : S) = 1 := by
      have : x.c.1⁻¹ * x.c.1 = 1 := inv_mul_cancel _
      exact congrArg Units.val this
    rw [hmul]; ring

/-- The projection from an affine transformation to its unit multiplier. -/
def affineMultiplier {S : Type*} [CommRing S] (H : Subgroup Sˣ) :
    AffineSemidirect S H →* H where
  toFun x := x.c
  map_one' := rfl
  map_mul' _ _ := rfl

/-- For the canonical affine quadruple, the translation kernel is abelian, the
quotient is abelian, the two complements are genuine, and the projected
intersections cover the quotient. These facts are independent of parity. -/
theorem affine_complement_hypotheses {S : Type*} [CommRing S] (P Q : Subgroup Sˣ) :
    let A := (affineMultiplier (P ⊔ Q)).ker
    let π := QuotientGroup.mk' A
    let G₁ := affineG1 P Q
    let G₂ := affineG2 P Q
    let G₃ := affineG3 P Q
    let G₄ := affineG4 P Q
    IsAbelianSubgroup A ∧
      (∀ x y : AffineSemidirect S (P ⊔ Q) ⧸ A, x * y = y * x) ∧
      G₃ ⊓ A = ⊥ ∧ G₃ ⊔ A = ⊤ ∧ G₄ ⊓ A = ⊥ ∧ G₄ ⊔ A = ⊤ ∧
      (((G₁ ⊓ G₃).map π ⊓ (G₁ ⊓ G₄).map π) ⊔
        ((G₂ ⊓ G₃).map π ⊓ (G₂ ⊓ G₄).map π)) = ⊤ := by
  let H := P ⊔ Q
  let G := AffineSemidirect S H
  let μ := affineMultiplier H
  let A := μ.ker
  let π := QuotientGroup.mk' A
  let G₃ := affineG3 P Q
  let G₄ := affineG4 P Q
  let s : H →* G :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by
        apply AffineSemidirect.ext
        · rfl
        · change 0 = (x.1 : S) * 0 + 0
          simp }
  have hμ : Function.Surjective μ := fun c => ⟨s c, rfl⟩
  have hAb : IsAbelianSubgroup A := by
    intro x hx y hy
    have hx₁ : x.c = 1 := hx
    have hy₁ : y.c = 1 := hy
    apply AffineSemidirect.ext
    · exact mul_comm _ _
    · change (x.c.1 : S) * y.t + x.t = (y.c.1 : S) * x.t + y.t
      rw [hx₁, hy₁]
      simpa only [Subgroup.coe_one, Units.val_one, one_mul] using add_comm y.t x.t
  have hQAb : ∀ x y : G ⧸ A, x * y = y * x := by
    let e := QuotientGroup.quotientKerEquivOfSurjective μ hμ
    intro x y
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hComplement (K : Subgroup G)
      (hTriv : ∀ g ∈ K, g.c = 1 → g = 1)
      (hLift : ∀ c : H, ∃ k ∈ K, k.c = c) :
      K ⊓ A = ⊥ ∧ K ⊔ A = ⊤ := by
    refine ⟨eq_bot_iff.mpr (fun g hg => hTriv g hg.1 hg.2), top_unique ?_⟩
    intro g _
    obtain ⟨k, hk, hkc⟩ := hLift g.c
    have hDiff : g * k⁻¹ ∈ A := by
      change g.c * k.c⁻¹ = 1
      rw [hkc, mul_inv_cancel]
    simpa only [inv_mul_cancel_right] using
      (K ⊔ A).mul_mem (Subgroup.mem_sup_right hDiff) (Subgroup.mem_sup_left hk)
  obtain ⟨hInf3, hSup3⟩ := hComplement G₃
    (fun g hg hc => AffineSemidirect.ext hc (show g.t = 0 from hg))
    (fun c => ⟨s c, rfl, rfl⟩)
  obtain ⟨hInf4, hSup4⟩ := hComplement G₄ (by
    intro g hg hc
    apply AffineSemidirect.ext hc
    change g.t = 0
    have h : g.t = 1 - (g.c.1 : S) := hg
    simp [hc] at h
    exact h) (fun c => ⟨⟨c, 1 - (c.1 : S)⟩, rfl, rfl⟩)
  let lift := π.comp s
  have hπ (g : G) : π g = lift g.c := by
    have hDiff : g * (s g.c)⁻¹ ∈ A := by
      change g.c * g.c⁻¹ = 1
      exact mul_inv_cancel _
    have hOne : π (g * (s g.c)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff (g * (s g.c)⁻¹)).mpr hDiff
    apply mul_inv_eq_one.mp
    simpa only [lift, MonoidHom.comp_apply, map_mul, map_inv] using hOne
  have hSurj : Function.Surjective lift := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
    exact ⟨g.c, (hπ g).symm⟩
  have hImages (R : Subgroup Sˣ) (J : Subgroup G)
      (hJ : ∀ g : G, g ∈ J ↔ g.c.1 ∈ R ∧ g.t ∈ unitSpan R) :
      (R.comap H.subtype).map lift ≤ (J ⊓ G₃).map π ⊓ (J ⊓ G₄).map π := by
    rintro _ ⟨c, hc, rfl⟩
    have hc' : c.1 ∈ R := hc
    have hMem : (1 : S) - (c.1 : S) ∈ unitSpan R := by
      rw [← neg_sub]
      exact (unitSpan R).neg_mem (AddSubgroup.subset_closure ⟨c.1, hc', rfl⟩)
    exact ⟨⟨s c, ⟨(hJ _).mpr ⟨hc', (unitSpan R).zero_mem⟩, rfl⟩, rfl⟩,
      ⟨⟨c, 1 - (c.1 : S)⟩, ⟨(hJ _).mpr ⟨hc', hMem⟩, rfl⟩, hπ _⟩⟩
  have hCover : P.comap H.subtype ⊔ Q.comap H.subtype = ⊤ := by
    have hP : P ≤ H.subtype.range := by rw [Subgroup.range_subtype]; exact le_sup_left
    have hQ : Q ≤ H.subtype.range := by rw [Subgroup.range_subtype]; exact le_sup_right
    rw [Subgroup.comap_sup_eq_of_le_range H.subtype hP hQ]
    exact top_unique (fun c _ => c.property)
  refine ⟨hAb, hQAb, hInf3, hSup3, hInf4, hSup4, top_unique ?_⟩
  have hLe := sup_le_sup
    (hImages P (affineG1 P Q) (fun _ => Iff.rfl))
    (hImages Q (affineG2 P Q) (fun _ => Iff.rfl))
  rwa [← Subgroup.map_sup, hCover, Subgroup.map_top_of_surjective _ hSurj] at hLe

/-- A nonidentity multiplier over a field fixes only the zero translation,
the fixed-point-free condition for the affine Frobenius action in Theorem 2(c). -/
theorem affine_multiplier_fixed_point_free {F : Type*} [Field F] (H : Subgroup Fˣ)
    (c : H) (hc : c ≠ 1) (x : F) (hx : (c.1 : F) * x = x) : x = 0 := by
  have hc' : (c.1 : F) - 1 ≠ 0 := by
    intro h
    exact hc (Subtype.ext (Units.ext (sub_eq_zero.mp h)))
  have hZero : ((c.1 : F) - 1) * x = 0 := by rw [sub_mul, hx, one_mul, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left hc'

/-- **Theorem 2(b) (Exact affine Ingleton ratio).**
    In `G = S ⋊ (P ⊔ Q)`, the quadruple `(affineG1 P Q, affineG2 P Q, affineG3 P Q, affineG4 P Q)`
    has exact Ingleton ratio `|P ⊔ Q| / |U_P + U_Q|`, which is `≤ 1` whenever `|S|, |P|, |Q|` are odd. -/
theorem thm_affine_b {S : Type*} [CommRing S] [Finite S] [DecidableEq S]
    (P Q : Subgroup Sˣ) :
    ingletonRatio (affineG1 P Q) (affineG2 P Q) (affineG3 P Q) (affineG4 P Q) =
      (Nat.card ↥(P ⊔ Q) : ℚ) / (Nat.card ↥(unitSpan P ⊔ unitSpan Q) : ℚ) ∧
    (Odd (Nat.card S) → Odd (Nat.card ↥P) → Odd (Nat.card ↥Q) →
      ingletonRatio (affineG1 P Q) (affineG2 P Q) (affineG3 P Q) (affineG4 P Q) ≤ 1) := by
  classical
  let G₁ := affineG1 P Q
  let G₂ := affineG2 P Q
  let G₃ := affineG3 P Q
  let G₄ := affineG4 P Q
  have h1 : Nat.card ↥G₁ = Nat.card ↥P * Nat.card ↥(unitSpan P) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      ⟨fun x => (⟨x.1.c.1, (show x.1.c.1 ∈ P ∧ x.1.t ∈ unitSpan P from x.2).1⟩,
        ⟨x.1.t, (show x.1.c.1 ∈ P ∧ x.1.t ∈ unitSpan P from x.2).2⟩),
       fun p => ⟨⟨⟨p.1.1, Subgroup.mem_sup_left p.1.2⟩, p.2.1⟩, p.1.2, p.2.2⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  have h2 : Nat.card ↥G₂ = Nat.card ↥Q * Nat.card ↥(unitSpan Q) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      ⟨fun x => (⟨x.1.c.1, (show x.1.c.1 ∈ Q ∧ x.1.t ∈ unitSpan Q from x.2).1⟩,
        ⟨x.1.t, (show x.1.c.1 ∈ Q ∧ x.1.t ∈ unitSpan Q from x.2).2⟩),
       fun p => ⟨⟨⟨p.1.1, Subgroup.mem_sup_right p.1.2⟩, p.2.1⟩, p.1.2, p.2.2⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  have h12 : Nat.card ↥(G₁ ⊓ G₂) = Nat.card ↥(P ⊓ Q) * Nat.card ↥(unitSpan P ⊓ unitSpan Q) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      ⟨fun x =>
        let h1' : x.1.c.1 ∈ P ∧ x.1.t ∈ unitSpan P := x.2.1
        let h2' : x.1.c.1 ∈ Q ∧ x.1.t ∈ unitSpan Q := x.2.2
        (⟨x.1.c.1, h1'.1, h2'.1⟩, ⟨x.1.t, h1'.2, h2'.2⟩),
       fun p => ⟨⟨⟨p.1.1, Subgroup.mem_sup_left p.1.2.1⟩, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩, ⟨p.1.2.2, p.2.2.2⟩⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  have h13 : Nat.card ↥(G₁ ⊓ G₃) = Nat.card ↥P :=
    Nat.card_congr
      ⟨fun x => ⟨x.1.c.1, (show x.1.c.1 ∈ P ∧ x.1.t ∈ unitSpan P from x.2.1).1⟩,
       fun p => ⟨⟨⟨p.1, Subgroup.mem_sup_left p.2⟩, 0⟩, ⟨p.2, (unitSpan P).zero_mem⟩, rfl⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, h3⟩⟩ => by apply Subtype.ext; ext; rfl; exact h3.symm,
       fun ⟨_, _⟩ => rfl⟩
  have h14 : Nat.card ↥(G₁ ⊓ G₄) = Nat.card ↥P :=
    Nat.card_congr
      ⟨fun x => ⟨x.1.c.1, (show x.1.c.1 ∈ P ∧ x.1.t ∈ unitSpan P from x.2.1).1⟩,
       fun p => ⟨⟨⟨p.1, Subgroup.mem_sup_left p.2⟩, 1 - (p.1 : S)⟩,
         ⟨p.2, by
           have : (1 : S) - (p.1 : S) = -((p.1 : S) - 1) := by ring
           rw [this]; exact (unitSpan P).neg_mem (AddSubgroup.subset_closure ⟨p.1, p.2, rfl⟩)⟩, rfl⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, h4⟩⟩ => by apply Subtype.ext; ext; rfl; exact h4.symm,
       fun ⟨_, _⟩ => rfl⟩
  have h23 : Nat.card ↥(G₂ ⊓ G₃) = Nat.card ↥Q :=
    Nat.card_congr
      ⟨fun x => ⟨x.1.c.1, (show x.1.c.1 ∈ Q ∧ x.1.t ∈ unitSpan Q from x.2.1).1⟩,
       fun q => ⟨⟨⟨q.1, Subgroup.mem_sup_right q.2⟩, 0⟩, ⟨q.2, (unitSpan Q).zero_mem⟩, rfl⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, h3⟩⟩ => by apply Subtype.ext; ext; rfl; exact h3.symm,
       fun ⟨_, _⟩ => rfl⟩
  have h24 : Nat.card ↥(G₂ ⊓ G₄) = Nat.card ↥Q :=
    Nat.card_congr
      ⟨fun x => ⟨x.1.c.1, (show x.1.c.1 ∈ Q ∧ x.1.t ∈ unitSpan Q from x.2.1).1⟩,
       fun q => ⟨⟨⟨q.1, Subgroup.mem_sup_right q.2⟩, 1 - (q.1 : S)⟩,
         ⟨q.2, by
           have : (1 : S) - (q.1 : S) = -((q.1 : S) - 1) := by ring
           rw [this]; exact (unitSpan Q).neg_mem (AddSubgroup.subset_closure ⟨q.1, q.2, rfl⟩)⟩, rfl⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, h4⟩⟩ => by apply Subtype.ext; ext; rfl; exact h4.symm,
       fun ⟨_, _⟩ => rfl⟩
  have h34 : Nat.card ↥(G₃ ⊓ G₄) = 1 := by
    have hbot : G₃ ⊓ G₄ = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨⟨c, hc⟩, t⟩ ⟨h3, h4⟩
      have ht0 : t = 0 := h3
      have h1c : (0 : S) = 1 - (c : S) := ht0 ▸ h4
      have hc1 : (c : S) = 1 := by linear_combination h1c
      apply AffineSemidirect.ext
      · exact Subtype.ext (Units.ext hc1)
      · exact ht0
    rw [hbot, Subgroup.card_bot]
  have h123 : Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) = Nat.card ↥(P ⊓ Q) :=
    Nat.card_congr
      ⟨fun x =>
        let h1' : x.1.c.1 ∈ P ∧ x.1.t ∈ unitSpan P := x.2.1.1
        let h2' : x.1.c.1 ∈ Q ∧ x.1.t ∈ unitSpan Q := x.2.1.2
        ⟨x.1.c.1, h1'.1, h2'.1⟩,
       fun p => ⟨⟨⟨p.1, Subgroup.mem_sup_left p.2.1⟩, 0⟩,
         ⟨⟨p.2.1, (unitSpan P).zero_mem⟩, ⟨p.2.2, (unitSpan Q).zero_mem⟩⟩, rfl⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, h3⟩⟩ => by apply Subtype.ext; ext; rfl; exact h3.symm,
       fun ⟨_, _⟩ => rfl⟩
  have h124 : Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) = Nat.card ↥(P ⊓ Q) :=
    Nat.card_congr
      ⟨fun x =>
        let h1' : x.1.c.1 ∈ P ∧ x.1.t ∈ unitSpan P := x.2.1.1
        let h2' : x.1.c.1 ∈ Q ∧ x.1.t ∈ unitSpan Q := x.2.1.2
        ⟨x.1.c.1, h1'.1, h2'.1⟩,
       fun p => ⟨⟨⟨p.1, Subgroup.mem_sup_left p.2.1⟩, 1 - (p.1 : S)⟩,
         ⟨⟨p.2.1, by
             have : (1 : S) - (p.1 : S) = -((p.1 : S) - 1) := by ring
             rw [this]; exact (unitSpan P).neg_mem (AddSubgroup.subset_closure ⟨p.1, p.2.1, rfl⟩)⟩,
          ⟨p.2.2, by
             have : (1 : S) - (p.1 : S) = -((p.1 : S) - 1) := by ring
             rw [this]; exact (unitSpan Q).neg_mem (AddSubgroup.subset_closure ⟨p.1, p.2.2, rfl⟩)⟩⟩, rfl⟩,
       fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, h4⟩⟩ => by apply Subtype.ext; ext; rfl; exact h4.symm,
       fun ⟨_, _⟩ => rfl⟩
  -- Product identities: `|P ⊔ Q| * |P ⊓ Q| = |P| * |Q|` and `|U_P ⊔ U_Q| * |U_P ⊓ U_Q| = |U_P| * |U_Q|`.
  have hPQ : Nat.card ↥(P ⊔ Q) * Nat.card ↥(P ⊓ Q) = Nat.card ↥P * Nat.card ↥Q :=
    card_sup_mul_card_inf_of_comm P Q
  have hU : Nat.card ↥(unitSpan P ⊔ unitSpan Q) * Nat.card ↥(unitSpan P ⊓ unitSpan Q) =
      Nat.card ↥(unitSpan P) * Nat.card ↥(unitSpan Q) :=
    card_sup_mul_card_inf_addCommGroup (unitSpan P) (unitSpan Q)
  have hratio : ingletonRatio G₁ G₂ G₃ G₄ =
      (Nat.card ↥(P ⊔ Q) : ℚ) / (Nat.card ↥(unitSpan P ⊔ unitSpan Q) : ℚ) := by
    unfold ingletonRatio
    rw [h1, h2, h12, h13, h14, h23, h24, h34, h123, h124]
    have hPQ_q : (Nat.card ↥(P ⊔ Q) : ℚ) * (Nat.card ↥(P ⊓ Q) : ℚ) =
        (Nat.card ↥P : ℚ) * (Nat.card ↥Q : ℚ) := by exact_mod_cast hPQ
    have hU_q : (Nat.card ↥(unitSpan P ⊔ unitSpan Q) : ℚ) * (Nat.card ↥(unitSpan P ⊓ unitSpan Q) : ℚ) =
        (Nat.card ↥(unitSpan P) : ℚ) * (Nat.card ↥(unitSpan Q) : ℚ) := by exact_mod_cast hU
    have hp1 : (Nat.card ↥P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hp2 : (Nat.card ↥Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hp3 : (Nat.card ↥(P ⊓ Q) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hp4 : (Nat.card ↥(unitSpan P) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hp5 : (Nat.card ↥(unitSpan Q) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hp6 : (Nat.card ↥(unitSpan P ⊔ unitSpan Q) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    push_cast
    rw [div_eq_div_iff (by positivity) hp6]
    calc (Nat.card ↥(P ⊓ Q) : ℚ) * (Nat.card ↥(unitSpan P ⊓ unitSpan Q) : ℚ) *
          (Nat.card ↥P : ℚ) * (Nat.card ↥P : ℚ) * (Nat.card ↥Q : ℚ) * (Nat.card ↥Q : ℚ) *
          (Nat.card ↥(unitSpan P ⊔ unitSpan Q) : ℚ)
        = (Nat.card ↥(P ⊓ Q) : ℚ) * (Nat.card ↥P : ℚ) * (Nat.card ↥Q : ℚ) *
          ((Nat.card ↥P : ℚ) * (Nat.card ↥Q : ℚ)) *
          ((Nat.card ↥(unitSpan P ⊔ unitSpan Q) : ℚ) * (Nat.card ↥(unitSpan P ⊓ unitSpan Q) : ℚ)) := by ring
      _ = (Nat.card ↥(P ⊓ Q) : ℚ) * (Nat.card ↥P : ℚ) * (Nat.card ↥Q : ℚ) *
          ((Nat.card ↥(P ⊔ Q) : ℚ) * (Nat.card ↥(P ⊓ Q) : ℚ)) *
          ((Nat.card ↥(unitSpan P) : ℚ) * (Nat.card ↥(unitSpan Q) : ℚ)) := by rw [← hPQ_q, hU_q]
      _ = (Nat.card ↥(P ⊔ Q) : ℚ) *
          ((Nat.card ↥P : ℚ) * (Nat.card ↥(unitSpan P) : ℚ) *
           ((Nat.card ↥Q : ℚ) * (Nat.card ↥(unitSpan Q) : ℚ)) * 1 *
           (Nat.card ↥(P ⊓ Q) : ℚ) * (Nat.card ↥(P ⊓ Q) : ℚ)) := by ring
  refine ⟨hratio, fun hS hP hQ => ?_⟩
  rw [hratio]
  have hthm := thm_unit_span hS P Q hP hQ
  exact (div_le_one (Nat.cast_pos.mpr Nat.card_pos)).mpr (hthm.1.trans hthm.2)

/-- **Theorem 2(c) (Strict sharpness of odd order).**
    For every pair of coprime integers `a, b ≥ 2`, the even-kernel metabelian Frobenius group
    `G(a, b) = 𝔽_{2^{ab}}^+ ⋊ C_{(2^a-1)(2^b-1)}` violates the Ingleton inequality via the affine
    quadruple of Theorem 2(b) with `P = 𝔽_{2^a}ˣ` and `Q = 𝔽_{2^b}ˣ`, achieving exact Ingleton
    ratio `(2^a - 1)(2^b - 1) / 2^{a+b-1} > 1`, with **both `G₃` and `G₄` cyclic** of order
    `(2^a - 1)(2^b - 1)`. In particular, `G(2, 3)` has order `1344` and ratio `21 / 16`. -/
theorem thm_affine_c (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    let S := GaloisField 2 (a * b)
    let P : Subgroup Sˣ :=
      { carrier := {u : Sˣ | u ^ (2 ^ a - 1) = 1}
        one_mem' := one_pow _
        mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = 1; rw [mul_pow, hx, hy, mul_one]
        inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = 1; rw [inv_pow, hx, inv_one] }
    let Q : Subgroup Sˣ :=
      { carrier := {u : Sˣ | u ^ (2 ^ b - 1) = 1}
        one_mem' := one_pow _
        mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = 1; rw [mul_pow, hx, hy, mul_one]
        inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = 1; rw [inv_pow, hx, inv_one] }
    let G := AffineSemidirect S (P ⊔ Q)
    let G₁ := affineG1 P Q
    let G₂ := affineG2 P Q
    let G₃ := affineG3 P Q
    let G₄ := affineG4 P Q
    Nat.card G = 2 ^ (a * b) * ((2 ^ a - 1) * (2 ^ b - 1)) ∧
    IsCyclic G₃ ∧ IsCyclic G₄ ∧
    Nat.card ↥G₃ = (2 ^ a - 1) * (2 ^ b - 1) ∧
    Nat.card ↥G₄ = (2 ^ a - 1) * (2 ^ b - 1) ∧
    ingletonRatio G₁ G₂ G₃ G₄ = (((2 ^ a - 1) * (2 ^ b - 1) : ℕ) : ℚ) / ((2 ^ (a + b - 1) : ℕ) : ℚ) ∧
    1 < ingletonRatio G₁ G₂ G₃ G₄ ∧ IsCyclic ↥(P ⊔ Q) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := GaloisField 2 (a * b)
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have hcard_S : Nat.card S = 2 ^ (a * b) := by
    change Nat.card (GaloisField 2 (a * b)) = 2 ^ (a * b)
    exact GaloisField.card 2 (a * b) hab_pos.ne'
  have hcard_S_units : Nat.card Sˣ = 2 ^ (a * b) - 1 := by
    letI : Fintype S := Fintype.ofFinite S
    have e : Sˣ ≃ {x : S // x ≠ 0} :=
      ⟨fun u => ⟨u.1, u.ne_zero⟩, fun x => Units.mk0 x.1 x.2, fun u => Units.ext rfl, fun ⟨_, _⟩ => rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq (0 : S), ← Nat.card_eq_fintype_card, hcard_S]
  let P : Subgroup Sˣ :=
    { carrier := {u : Sˣ | u ^ (2 ^ a - 1) = 1}
      one_mem' := one_pow _
      mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = 1; rw [mul_pow, hx, hy, mul_one]
      inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = 1; rw [inv_pow, hx, inv_one] }
  let Q : Subgroup Sˣ :=
    { carrier := {u : Sˣ | u ^ (2 ^ b - 1) = 1}
      one_mem' := one_pow _
      mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = 1; rw [mul_pow, hx, hy, mul_one]
      inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = 1; rw [inv_pow, hx, inv_one] }
  -- Divisibility: `2^a - 1 ∣ 2^(a*b) - 1` and `2^b - 1 ∣ 2^(a*b) - 1`.
  have hdvd_a : 2 ^ a - 1 ∣ Nat.card Sˣ := by
    rw [hcard_S_units, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ a) b
  have hdvd_b : 2 ^ b - 1 ∣ Nat.card Sˣ := by
    rw [hcard_S_units, mul_comm a b, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (2 ^ b) a
  -- Cardinalities of `P` and `Q` via `card_pow_eq_one_of_isCyclic`!
  letI : Fintype Sˣ := Fintype.ofFinite _
  have hcard_P : Nat.card ↥P = 2 ^ a - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun u : Sˣ => u ∈ P)) =
        Finset.univ.filter (fun u : Sˣ => u ^ (2 ^ a - 1) = 1) := by ext u; simp [P]
    rw [hfilt]
    exact card_pow_eq_one_of_isCyclic hdvd_a
  have hcard_Q : Nat.card ↥Q = 2 ^ b - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun u : Sˣ => u ∈ Q)) =
        Finset.univ.filter (fun u : Sˣ => u ^ (2 ^ b - 1) = 1) := by ext u; simp [Q]
    rw [hfilt]
    exact card_pow_eq_one_of_isCyclic hdvd_b
  -- `P` and `Q` have coprime orders!
  have hcop_PQ : Nat.Coprime (2 ^ a - 1) (2 ^ b - 1) := by
    unfold Nat.Coprime
    rw [nat_gcd_two_pow_sub_one, hcop.gcd_eq_one]; norm_num
  have hPQ_inf : P ⊓ Q = ⊥ := by
    rw [eq_bot_iff]; intro u ⟨huP, huQ⟩
    have h1 : orderOf u ∣ 2 ^ a - 1 := orderOf_dvd_of_pow_eq_one huP
    have h2 : orderOf u ∣ 2 ^ b - 1 := orderOf_dvd_of_pow_eq_one huQ
    have h3 : orderOf u ∣ 1 := hcop_PQ ▸ Nat.dvd_gcd h1 h2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
  have hcard_PQ : Nat.card ↥(P ⊔ Q) = (2 ^ a - 1) * (2 ^ b - 1) := by
    have h := card_sup_mul_card_inf_of_comm P Q
    rw [hPQ_inf, Subgroup.card_bot, mul_one, hcard_P, hcard_Q] at h
    exact h
  -- Identify `unitSpan P = {x : S | x ^ (2 ^ a) = x}` (size `2 ^ a`) and similarly for `Q`!
  have hspan_eq : ∀ (k : ℕ) (hk : 2 ≤ k) (R : Subgroup Sˣ),
      (∀ u : Sˣ, u ∈ R ↔ u ^ (2 ^ k - 1) = 1) →
      Nat.card ↥R = 2 ^ k - 1 →
      ∀ x : S, x ∈ unitSpan R ↔ x ^ (2 ^ k) = x := by
    intro k hk R hR hcard_R
    -- The set `F := {x : S | x ^ (2 ^ k) = x}` is a subfield of `S` (since `char S = 2`)!
    have hchar2 : CharP S 2 := inferInstance
    have hadd_pow_all : ∀ m : ℕ, ∀ x y : S, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
      intro m
      induction m with
      | zero => intro x y; simp
      | succ m ih =>
        intro x y
        rw [pow_succ, pow_mul, ih, add_pow_char (R := S), ← pow_mul, ← pow_mul]
    have hadd_pow := hadd_pow_all k
    have hneg_pow : ∀ x : S, (-x) ^ (2 ^ k) = -(x ^ (2 ^ k)) := by
      intro x
      have h2zero : (2 : S) = 0 := by simpa using CharP.cast_eq_zero S 2
      have h2x : x + x = 0 := by rw [← two_mul, h2zero, zero_mul]
      have hneg : -x = x := (eq_neg_of_add_eq_zero_left h2x).symm
      rw [hneg]
      have h2p : x ^ (2 ^ k) + x ^ (2 ^ k) = 0 := by rw [← two_mul, h2zero, zero_mul]
      exact eq_neg_of_add_eq_zero_left h2p
    let F : Subfield S :=
      { carrier := {x : S | x ^ (2 ^ k) = x}
        mul_mem' := fun {x y} hx hy => by change (x * y) ^ (2 ^ k) = x * y; rw [mul_pow, hx, hy]
        one_mem' := one_pow _
        add_mem' := fun {x y} hx hy => by change (x + y) ^ (2 ^ k) = x + y; rw [hadd_pow, hx, hy]
        zero_mem' := zero_pow (Nat.pow_pos (by omega)).ne'
        neg_mem' := fun {x} hx => by change (-x) ^ (2 ^ k) = -x; rw [hneg_pow, hx]
        inv_mem' := fun {x} hx => by change x⁻¹ ^ (2 ^ k) = x⁻¹; rw [inv_pow, hx] }
    -- Every `x ∈ F` is either `0` or in `R`:
    have hF_iff : ∀ x : S, x ∈ F ↔ x = 0 ∨ ∃ u : Sˣ, (u : S) = x ∧ u ∈ R := by
      intro x
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          let u := Units.mk0 x hx0
          refine ⟨u, rfl, (hR u).mpr ?_⟩
          apply Units.ext
          have h1 : x * x ^ (2 ^ k - 1) = x * 1 := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow), mul_one]; exact hx
          exact mul_left_cancel₀ hx0 h1
      · rintro (rfl | ⟨u, rfl, hu⟩)
        · exact F.zero_mem
        · change (u : S) ^ (2 ^ k) = (u : S)
          have h1 : (u : S) ^ (2 ^ k - 1) = 1 := congrArg Units.val ((hR u).mp hu)
          rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := k)), pow_add, pow_one, h1, one_mul]
    -- Show `unitSpan R ≤ F.toAddSubgroup`:
    have hle_F : ∀ x ∈ unitSpan R, x ∈ F := by
      intro x hx
      refine AddSubgroup.closure_induction
        (p := fun x _ => x ∈ F)
        (fun y hy => by
          rcases hy with ⟨u, hu, rfl⟩
          exact F.sub_mem ((hF_iff (u : S)).mpr (Or.inr ⟨u, rfl, hu⟩)) F.one_mem)
        F.zero_mem
        (fun _ _ _ _ ha hb => F.add_mem ha hb)
        (fun _ _ ha => F.neg_mem ha)
        hx
    -- Show `F ≤ unitSpan R`: pick any `u₀ ∈ R` with `u₀ ≠ 1` (exists since `|R| = 2^k - 1 ≥ 3 > 1`)!
    have hex_u0 : ∃ u₀ : Sˣ, u₀ ∈ R ∧ u₀ ≠ 1 := by
      have hgt1 : 1 < Nat.card ↥R := by
        rw [hcard_R]
        have : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
      haveI : Nontrivial ↥R := Finite.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hne⟩ := exists_pair_ne ↥R
      by_cases h1 : u₁ = 1
      · exact ⟨u₂, hu₂, fun h2 => hne (Subtype.ext (h1.trans h2.symm))⟩
      · exact ⟨u₁, hu₁, h1⟩
    obtain ⟨u₀, hu₀, hu₀_ne⟩ := hex_u0
    have hnz : (u₀ : S) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hu₀_ne (Units.ext h))
    have hmem_nz : (u₀ : S) - 1 ∈ unitSpan R := AddSubgroup.subset_closure ⟨u₀, hu₀, rfl⟩
    -- For every `x ∈ F`, `x * ((u₀ : S) - 1)⁻¹ ∈ F`, so if `x ≠ 0`, `x = ((x * (u₀ - 1)⁻¹) : R) * (u₀ - 1) ∈ unitSpan R`!
    intro x
    refine ⟨fun hx => hle_F x hx, fun hx => ?_⟩
    by_cases hx0 : x = 0
    · rw [hx0]; exact (unitSpan R).zero_mem
    · have hyF : x * ((u₀ : S) - 1)⁻¹ ∈ F :=
        F.mul_mem hx (F.inv_mem (hle_F _ hmem_nz))
      have hynz : x * ((u₀ : S) - 1)⁻¹ ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hnz)
      rcases (hF_iff _).mp hyF with h0 | ⟨v, hv_eq, hvR⟩
      · exact (hynz h0).elim
      · have hx_eq : x = (v : S) * ((u₀ : S) - 1) := by
          rw [hv_eq, mul_assoc, inv_mul_cancel₀ hnz, mul_one]
        rw [hx_eq]
        exact (unitSpanIdeal R).smul_mem ⟨(v : S), Subring.subset_closure ⟨v, hvR, rfl⟩⟩
          (show (⟨(u₀ : S) - 1, unitSpan_le_unitSubring R _ hmem_nz⟩ : unitSubring R) ∈ unitSpanIdeal R from hmem_nz)
  have hUP_iff := hspan_eq a ha P (fun _ => Iff.rfl) hcard_P
  have hUQ_iff := hspan_eq b hb Q (fun _ => Iff.rfl) hcard_Q
  -- Cardinalities of `unitSpan P`, `unitSpan Q`, and `unitSpan P ⊓ unitSpan Q`:
  have hcard_UP : Nat.card ↥(unitSpan P) = 2 ^ a := by
    have hbij : Nat.card ↥(unitSpan P) = 1 + Nat.card ↥P := by
      have hopt : Nat.card (Option ↥P) = 1 + Nat.card ↥P := by
        letI : Fintype ↥P := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, add_comm]
      rw [← hopt]
      refine Nat.card_congr
        ⟨fun x => if h : x.1 = 0 then none else some ⟨Units.mk0 x.1 h, by
            have h1 : x.1 ^ (2 ^ a) = x.1 := (hUP_iff x.1).mp x.2
            change (Units.mk0 x.1 h) ^ (2 ^ a - 1) = 1
            apply Units.ext
            have h2 : x.1 * x.1 ^ (2 ^ a - 1) = x.1 * 1 := by
              rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, mul_one]; exact h1
            exact mul_left_cancel₀ h h2⟩,
         fun o => match o with
          | none => ⟨0, (unitSpan P).zero_mem⟩
          | some u => ⟨(u.1 : S), (hUP_iff _).mpr (by
              have h1 : (u.1 : S) ^ (2 ^ a - 1) = 1 := congrArg Units.val u.2
              rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := a)), pow_add, pow_one, h1, one_mul])⟩,
         fun ⟨x, hx⟩ => by by_cases h : x = 0 <;> simp [h],
         fun o => by cases o with | none => simp | some u => simp [Units.ne_zero u.1]⟩
    rw [hbij, hcard_P]; have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
  have hcard_UQ : Nat.card ↥(unitSpan Q) = 2 ^ b := by
    have hbij : Nat.card ↥(unitSpan Q) = 1 + Nat.card ↥Q := by
      have hopt : Nat.card (Option ↥Q) = 1 + Nat.card ↥Q := by
        letI : Fintype ↥Q := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, add_comm]
      rw [← hopt]
      refine Nat.card_congr
        ⟨fun x => if h : x.1 = 0 then none else some ⟨Units.mk0 x.1 h, by
            have h1 : x.1 ^ (2 ^ b) = x.1 := (hUQ_iff x.1).mp x.2
            change (Units.mk0 x.1 h) ^ (2 ^ b - 1) = 1
            apply Units.ext
            have h2 : x.1 * x.1 ^ (2 ^ b - 1) = x.1 * 1 := by
              rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, mul_one]; exact h1
            exact mul_left_cancel₀ h h2⟩,
         fun o => match o with
          | none => ⟨0, (unitSpan Q).zero_mem⟩
          | some u => ⟨(u.1 : S), (hUQ_iff _).mpr (by
              have h1 : (u.1 : S) ^ (2 ^ b - 1) = 1 := congrArg Units.val u.2
              rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := b)), pow_add, pow_one, h1, one_mul])⟩,
         fun ⟨x, hx⟩ => by by_cases h : x = 0 <;> simp [h],
         fun o => by cases o with | none => simp | some u => simp [Units.ne_zero u.1]⟩
    rw [hbij, hcard_Q]; have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega
  have hcard_Uinf : Nat.card ↥(unitSpan P ⊓ unitSpan Q) = 2 := by
    -- `unitSpan P ⊓ unitSpan Q = {0, 1}`!
    have hiff : ∀ x : S, x ∈ unitSpan P ⊓ unitSpan Q ↔ x = 0 ∨ x = 1 := by
      intro x
      constructor
      · rintro ⟨hxP, hxQ⟩
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          let u := Units.mk0 x hx0
          have huP : u ∈ P := by
            change u ^ (2 ^ a - 1) = 1; apply Units.ext
            have h1 : x * x ^ (2 ^ a - 1) = x * 1 := by
              rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, mul_one]; exact (hUP_iff x).mp hxP
            exact mul_left_cancel₀ hx0 h1
          have huQ : u ∈ Q := by
            change u ^ (2 ^ b - 1) = 1; apply Units.ext
            have h1 : x * x ^ (2 ^ b - 1) = x * 1 := by
              rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, mul_one]; exact (hUQ_iff x).mp hxQ
            exact mul_left_cancel₀ hx0 h1
          have hu1 : u ∈ (⊥ : Subgroup Sˣ) := hPQ_inf ▸ ⟨huP, huQ⟩
          exact congrArg Units.val hu1
      · rintro (rfl | rfl)
        · exact ⟨(unitSpan P).zero_mem, (unitSpan Q).zero_mem⟩
        · exact ⟨(hUP_iff 1).mpr (one_pow _), (hUQ_iff 1).mpr (one_pow _)⟩
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    exact (Nat.card_congr
      ⟨fun x => if x.1 = 0 then false else true,
       fun b => if b then ⟨1, (hiff 1).mpr (Or.inr rfl)⟩ else ⟨0, (hiff 0).mpr (Or.inl rfl)⟩,
       fun ⟨x, hx⟩ => by
         rcases (hiff x).mp hx with rfl | rfl
         · simp
         · simp [one_ne_zero],
       fun b => by cases b <;> simp [one_ne_zero]⟩).trans hbool
  have hcard_Usup : Nat.card ↥(unitSpan P ⊔ unitSpan Q) = 2 ^ (a + b - 1) := by
    have h := card_sup_mul_card_inf_addCommGroup (unitSpan P) (unitSpan Q)
    rw [hcard_UP, hcard_UQ, hcard_Uinf] at h
    have hpow : 2 ^ (a + b - 1) * 2 = 2 ^ a * 2 ^ b := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_add]
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) (h.trans hpow.symm)
  -- Cyclic `G₃` and `G₄`, both isomorphic to `P ⊔ Q ≤ Sˣ` (which is cyclic as a subgroup of `Sˣ`)!
  have e3 : affineG3 P Q ≃* ↥(P ⊔ Q) :=
    { toFun := fun x => x.1.c
      invFun := fun c => ⟨⟨c, 0⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h3⟩ => by apply Subtype.ext; ext; rfl; exact h3.symm
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have e4 : affineG4 P Q ≃* ↥(P ⊔ Q) :=
    { toFun := fun x => x.1.c
      invFun := fun c => ⟨⟨c, 1 - (c.1 : S)⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h4⟩ => by apply Subtype.ext; ext; rfl; exact h4.symm
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hcyc_PQ : IsCyclic ↥(P ⊔ Q) := inferInstance
  have hcyc3 : IsCyclic ↥(affineG3 P Q) := isCyclic_of_surjective e3.symm e3.symm.surjective
  have hcyc4 : IsCyclic ↥(affineG4 P Q) := isCyclic_of_surjective e4.symm e4.symm.surjective
  -- Exact ratio from Theorem 2(b) and strict inequality `> 1`!
  have hratio := (thm_affine_b P Q).1
  rw [hcard_PQ, hcard_Usup] at hratio
  have hgt1 : (1 : ℚ) < (((2 ^ a - 1) * (2 ^ b - 1) : ℕ) : ℚ) / ((2 ^ (a + b - 1) : ℕ) : ℚ) := by
    rw [one_lt_div (Nat.cast_pos.mpr (Nat.pow_pos (by omega)))]
    norm_cast
    have ha4 : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    have hb4 : 4 ≤ 2 ^ b := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    have hpow2 : 2 * 2 ^ (a + b - 1) = 2 ^ a * 2 ^ b := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega), pow_add]
    zify [Nat.one_le_two_pow (n := a), Nat.one_le_two_pow (n := b)]
    nlinarith
  refine ⟨?_, hcyc3, hcyc4, ?_, ?_, hratio, hratio ▸ hgt1, hcyc_PQ⟩
  · rw [card_affineSemidirect, hcard_PQ, hcard_S, mul_comm]
  · rw [Nat.card_congr e3.toEquiv, hcard_PQ]
  · rw [Nat.card_congr e4.toEquiv, hcard_PQ]

/-- Concrete specialization of Theorem 2(c) at `(a, b) = (2, 3)`: `|G(2, 3)| = 1344` and
    `R = 21 / 16`. -/
theorem thm_affine_c_23 :
    let S := GaloisField 2 (2 * 3)
    let P : Subgroup Sˣ :=
      { carrier := {u : Sˣ | u ^ (2 ^ 2 - 1) = 1}
        one_mem' := one_pow _
        mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = 1; rw [mul_pow, hx, hy, mul_one]
        inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = 1; rw [inv_pow, hx, inv_one] }
    let Q : Subgroup Sˣ :=
      { carrier := {u : Sˣ | u ^ (2 ^ 3 - 1) = 1}
        one_mem' := one_pow _
        mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = 1; rw [mul_pow, hx, hy, mul_one]
        inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = 1; rw [inv_pow, hx, inv_one] }
    Nat.card (AffineSemidirect S (P ⊔ Q)) = 1344 ∧
    ingletonRatio (affineG1 P Q) (affineG2 P Q) (affineG3 P Q) (affineG4 P Q) = 21 / 16 ∧
    ¬ Odd (Nat.card (AffineSemidirect S (P ⊔ Q))) := by
  have h := thm_affine_c 2 3 (by norm_num) (by norm_num) (by decide)
  refine ⟨by norm_num at h; exact h.1, ?_, ?_⟩
  · rw [h.2.2.2.2.2.1]; norm_num
  · rw [h.1]; decide

/-! ### Theorem 3: Abelian-by-cyclic odd-order groups -/

/-- The class `𝒦` of finite odd-order groups having an abelian normal subgroup with cyclic
    quotient. -/
def IsOddAbByCyc (G : Type*) [Group G] [Finite G] : Prop :=
  Odd (Nat.card G) ∧ ∃ (A : Subgroup G) (_ : A.Normal), IsAbelianSubgroup A ∧ IsCyclic (G ⧸ A)

/-- Helper: in a finite cyclic group `C`, the unique Sylow `p`-subgroup `C_p` is contained in `X ⊔ Y`
    iff `C_p ≤ X` or `C_p ≤ Y`. -/
lemma sylow_le_sup_iff_of_isCyclic {C : Type*} [CommGroup C] [Finite C] {p : ℕ}
    (hp : p.Prime) (hcyc : IsCyclic C) (Cp : Sylow p C) (X Y : Subgroup C) :
    (Cp : Subgroup C) ≤ X ⊔ Y ↔ (Cp : Subgroup C) ≤ X ∨ (Cp : Subgroup C) ≤ Y := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsCyclic C := hcyc
  constructor
  · intro hle
    -- `|X ⊔ Y| * |X ⊓ Y| = |X| * |Y|`, and in a cyclic group `|X ⊓ Y| = gcd(|X|, |Y|)`,
    -- so `|X ⊔ Y| = lcm(|X|, |Y|)`, hence `v_p(|X ⊔ Y|) = max(v_p(|X|), v_p(|Y|))`!
    have hprod := (card_sup_mul_card_inf_of_comm X Y).symm
    have hinf := card_inf_eq_gcd_of_isCyclic X Y
    have hdvd_sup : Nat.card ↥(Cp : Subgroup C) ∣ Nat.card ↥(X ⊔ Y) :=
      Subgroup.card_dvd_of_le hle
    have hcard_Cp : Nat.card ↥(Cp : Subgroup C) = p ^ ((Nat.card C).factorization p) :=
      Cp.card_eq_multiplicity
    have hvp_sup : (Nat.card C).factorization p ≤ (Nat.card ↥(X ⊔ Y)).factorization p := by
      have hne : Nat.card ↥(X ⊔ Y) ≠ 0 := Nat.card_pos.ne'
      rw [hcard_Cp] at hdvd_sup
      exact (hp.pow_dvd_iff_le_factorization hne).mp hdvd_sup
    -- Now `|X ⊔ Y| * gcd(|X|, |Y|) = |X| * |Y|`, so `v_p(|X ⊔ Y|) + min(v_p|X|, v_p|Y|) = v_p|X| + v_p|Y|`.
    have hvp_eq : (Nat.card ↥(X ⊔ Y)).factorization p +
        min ((Nat.card ↥X).factorization p) ((Nat.card ↥Y).factorization p) =
        (Nat.card ↥X).factorization p + (Nat.card ↥Y).factorization p := by
      have h1 := congrArg (fun n => n.factorization p) hprod
      have hgcd_pos : 0 < (Nat.card ↥X).gcd (Nat.card ↥Y) :=
        Nat.gcd_pos_of_pos_left _ Nat.card_pos
      rw [hinf, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
        Nat.factorization_mul Nat.card_pos.ne' hgcd_pos.ne',
        Nat.factorization_gcd Nat.card_pos.ne' Nat.card_pos.ne'] at h1
      simpa [Finsupp.add_apply, Finsupp.inf_apply] using h1.symm
    -- Hence `v_p(|X|) ≥ v_p(|C|)` or `v_p(|Y|) ≥ v_p(|C|)`!
    have hdisj : (Nat.card C).factorization p ≤ (Nat.card ↥X).factorization p ∨
        (Nat.card C).factorization p ≤ (Nat.card ↥Y).factorization p := by omega
    -- In a cyclic group, `|Cp| ∣ |Z|` implies `Cp ≤ Z`!
    have hle_of_dvd : ∀ Z : Subgroup C, (Nat.card C).factorization p ≤ (Nat.card ↥Z).factorization p →
        (Cp : Subgroup C) ≤ Z := by
      intro Z hZ
      have hdvd : Nat.card ↥(Cp : Subgroup C) ∣ Nat.card ↥Z := by
        rw [hcard_Cp]
        exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hZ
      intro x hx
      rw [mem_iff_pow_card_eq_one_of_isCyclic Z]
      have hx1 : x ^ Nat.card ↥(Cp : Subgroup C) = 1 := by
        letI : Fintype ↥(Cp : Subgroup C) := Fintype.ofFinite _
        have hcoe : (⟨x, hx⟩ : (Cp : Subgroup C)) ^ Nat.card ↥(Cp : Subgroup C) = 1 := by
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        exact congrArg Subtype.val hcoe
      rcases hdvd with ⟨k, hk⟩
      rw [hk, pow_mul, hx1, one_pow]
    rcases hdisj with hX | hY
    · exact Or.inl (hle_of_dvd X hX)
    · exact Or.inr (hle_of_dvd Y hY)
  · rintro (h | h)
    · exact h.trans le_sup_left
    · exact h.trans le_sup_right

/-- **Theorem 3(b) (Minimal-violator dichotomy for odd-order abelian-by-cyclic groups).**
    Let `G` be a minimal violator of odd order with abelian `A ⊴ G`, cyclic `C = G ⧸ A`,
    projection `π : G →* C`, and an offender `(G₁, G₂, G₃, G₄)` minimizing `∑ |Gᵢ|`.
    Then `π(G₁) ≠ ⊤`, `π(G₂) ≠ ⊤`, and either:
    (i) `G₃` or `G₄` is not a complement of `A` (equivalently `π(G₃) ≠ ⊤` or `π(G₄) ≠ ⊤`), or
    (ii) there is a mixed prime `p ∣ |C|` such that, up to `1 ↔ 2`, the Sylow `p`-subgroup `C_p`
         of `C` is contained in `T₁₃`, `T₂₄`, and `π(G₁₂)`, and in none of `T₁₄`, `T₂₃`,
         `π(G₃₄)`, `π(G₁₂₃)`, or `π(G₁₂₄)`. -/
theorem thm_ab_by_cyc_b {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (hmin : IsMinimalViolator G)
    (A : Subgroup G) [A.Normal] (hA_ab : IsAbelianSubgroup A)
    (hC_cyc : IsCyclic (G ⧸ A))
    {G₁ G₂ G₃ G₄ : Subgroup G} (hmin_off : IsMinCardSumOffender G₁ G₂ G₃ G₄) :
    let π := QuotientGroup.mk' A
    G₁.map π ≠ ⊤ ∧ G₂.map π ≠ ⊤ ∧
    ((G₃.map π ≠ ⊤ ∨ G₄.map π ≠ ⊤) ∨
     ∃ (p : ℕ) (hp : p.Prime) (Cp : Sylow p (G ⧸ A)),
       p ∣ Nat.card (G ⧸ A) ∧
       let Cp' : Subgroup (G ⧸ A) := Cp
       ((Cp' ≤ (G₁ ⊓ G₃).map π ∧ Cp' ≤ (G₂ ⊓ G₄).map π ∧ Cp' ≤ (G₁ ⊓ G₂).map π ∧
         ¬ Cp' ≤ (G₁ ⊓ G₄).map π ∧ ¬ Cp' ≤ (G₂ ⊓ G₃).map π ∧
         ¬ Cp' ≤ (G₃ ⊓ G₄).map π ∧ ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₃).map π ∧ ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₄).map π) ∨
        (Cp' ≤ (G₂ ⊓ G₃).map π ∧ Cp' ≤ (G₁ ⊓ G₄).map π ∧ Cp' ≤ (G₁ ⊓ G₂).map π ∧
         ¬ Cp' ≤ (G₂ ⊓ G₄).map π ∧ ¬ Cp' ≤ (G₁ ⊓ G₃).map π ∧
         ¬ Cp' ≤ (G₃ ⊓ G₄).map π ∧ ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₃).map π ∧ ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₄).map π))) := by
  classical
  let π := QuotientGroup.mk' A
  have hC_comm : ∀ x y : G ⧸ A, x * y = y * x := IsCyclic.commGroup.mul_comm
  letI : CommGroup (G ⧸ A) := { (inferInstance : Group (G ⧸ A)) with mul_comm := hC_comm }
  -- Key helper: if `H.map π = ⊤` for any `H` in `{G₁, G₂, G₃, G₄}`, then `H ⊓ A = ⊥` (so `H` is a cyclic complement)!
  have hcomp_of_top : ∀ H : Subgroup G, (H = G₁ ∨ H = G₂ ∨ H = G₃ ∨ H = G₄) →
      H.map π = ⊤ → H ⊓ A = ⊥ ∧ H ⊔ A = ⊤ ∧ IsCyclic H := by
    intro H hH htop
    have hsup : H ⊔ A = ⊤ := by
      rw [eq_top_iff]; intro g _
      have : π g ∈ H.map π := htop ▸ Subgroup.mem_top _
      rcases this with ⟨h, hh, hπ⟩
      have ha : h⁻¹ * g ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change π (h⁻¹ * g) = 1; rw [map_mul, map_inv, hπ, inv_mul_cancel])
      have hg : g = h * (h⁻¹ * g) := by group
      rw [hg]; exact (H ⊔ A).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right ha)
    -- `H ⊓ A` is normalized by both `H` and `A` (since `A` is abelian), hence normal in `H ⊔ A = ⊤`!
    have hHA_norm : (H ⊓ A).Normal := by
      constructor; intro x hx g
      have hg : g ∈ A ⊔ H := (sup_comm H A ▸ hsup) ▸ Subgroup.mem_top g
      obtain ⟨a, ha, h, hh, rfl⟩ := (mem_sup_iff_mul_of_normal_left (N := A) (B := H) g).mp hg
      have hcomm : a * x * a⁻¹ = x := by
        have := hA_ab a ha x hx.2; rw [this]; group
      have hconj : (a * h) * x * (a * h)⁻¹ = a * (h * x * h⁻¹) * a⁻¹ := by group
      have h1 : h * x * h⁻¹ ∈ H ⊓ A :=
        ⟨H.mul_mem (H.mul_mem hh hx.1) (H.inv_mem hh),
          (inferInstance : A.Normal).conj_mem x hx.2 h⟩
      have h2 : a * (h * x * h⁻¹) * a⁻¹ = h * x * h⁻¹ := by
        have := hA_ab a ha (h * x * h⁻¹) h1.2; rw [this]; group
      rw [hconj, h2]
      exact h1
    have hHA_bot : H ⊓ A = ⊥ := by
      haveI := hHA_norm
      refine lem_quotient_core_free hmin hmin_off.1 ?_
      rcases hH with rfl | rfl | rfl | rfl
      · exact Or.inl inf_le_left
      · exact Or.inr (Or.inl inf_le_left)
      · exact Or.inr (Or.inr (Or.inl inf_le_left))
      · exact Or.inr (Or.inr (Or.inr inf_le_left))
    -- Since `H ⊓ A = ⊥`, `π|_H : H →* G ⧸ A` is injective, so `H` is cyclic!
    have hH_cyc : IsCyclic H := by
      have hinj : Function.Injective (π.comp H.subtype) := by
        intro x y hxy
        have hπ_eq : π x.1 = π y.1 := hxy
        have h1 : x.1 * y.1⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
          change π (x.1 * y.1⁻¹) = 1; rw [map_mul, map_inv, hπ_eq, mul_inv_cancel])
        have h2 : x.1 * y.1⁻¹ ∈ H := H.mul_mem x.2 (H.inv_mem y.2)
        have hbot : x.1 * y.1⁻¹ = 1 := Subgroup.mem_bot.mp (hHA_bot ▸ ⟨h2, h1⟩)
        exact Subtype.ext (eq_of_mul_inv_eq_one hbot)
      exact isCyclic_of_injective _ hinj
    exact ⟨hHA_bot, hsup, hH_cyc⟩
  -- Hence `G₁.map π ≠ ⊤` and `G₂.map π ≠ ⊤` by Lemma 1(4)!
  have h1_ne : G₁.map π ≠ ⊤ := fun htop => by
    have ⟨_, _, hcyc⟩ := hcomp_of_top G₁ (Or.inl rfl) htop
    exact hmin_off.1 (lem_basic_4 G₁ G₂ G₃ G₄ (Or.inl hcyc))
  have h2_ne : G₂.map π ≠ ⊤ := fun htop => by
    have ⟨_, _, hcyc⟩ := hcomp_of_top G₂ (Or.inr (Or.inl rfl)) htop
    exact hmin_off.1 (lem_basic_4 G₁ G₂ G₃ G₄ (Or.inr hcyc))
  refine ⟨h1_ne, h2_ne, ?_⟩
  by_cases h34 : G₃.map π ≠ ⊤ ∨ G₄.map π ≠ ⊤
  · exact Or.inl h34
  right
  push Not at h34
  rcases h34 with ⟨h3_top, h4_top⟩
  obtain ⟨h3_inf, h3_sup, _⟩ := hcomp_of_top G₃ (Or.inr (Or.inr (Or.inl rfl))) h3_top
  obtain ⟨h4_inf, h4_sup, _⟩ := hcomp_of_top G₄ (Or.inr (Or.inr (Or.inr rfl))) h4_top
  -- By Lemma 3(2), `G₃ = G₁₃ ⊔ G₂₃` and `G₄ = G₁₄ ⊔ G₂₄`, so `T₁₃ ⊔ T₂₃ = ⊤` and `T₁₄ ⊔ T₂₄ = ⊤`!
  have hlm2 := lem_minimal_2 hmin_off
  let T₁₃ := (G₁ ⊓ G₃).map π
  let T₁₄ := (G₁ ⊓ G₄).map π
  let T₂₃ := (G₂ ⊓ G₃).map π
  let T₂₄ := (G₂ ⊓ G₄).map π
  have hT3 : T₁₃ ⊔ T₂₃ = ⊤ := by
    rw [← Subgroup.map_sup, ← hlm2.1, h3_top]
  have hT4 : T₁₄ ⊔ T₂₄ = ⊤ := by
    rw [← Subgroup.map_sup, ← hlm2.2.1, h4_top]
  -- By Theorem 2(a), `P ⊔ Q ≠ ⊤` where `P = T₁₃ ⊓ T₁₄`, `Q = T₂₃ ⊓ T₂₄`!
  have hPQ_ne : (T₁₃ ⊓ T₁₄) ⊔ (T₂₃ ⊓ T₂₄) ≠ ⊤ := by
    intro hcov
    obtain ⟨_, _, f, _, _, _, _, _, _, hle1, hle2⟩ :=
      thm_affine_a hodd A hA_ab hC_comm G₁ G₂ G₃ G₄ h3_inf h3_sup h4_inf h4_sup hcov
    exact hmin_off.1 ((ingletonRatio_le_one_iff _ _ _ _).mp (hle1.trans hle2))
  -- Since `C` is finite cyclic and `P ⊔ Q ≠ ⊤`, there is a prime `p ∣ |C|` with `C_p ≰ P ⊔ Q`!
  have hex_p : ∃ (p : ℕ) (hp : p.Prime) (Cp : Sylow p (G ⧸ A)),
      p ∣ Nat.card (G ⧸ A) ∧ ¬ (Cp : Subgroup (G ⧸ A)) ≤ (T₁₃ ⊓ T₁₄) ⊔ (T₂₃ ⊓ T₂₄) := by
    let PQ := (T₁₃ ⊓ T₁₄) ⊔ (T₂₃ ⊓ T₂₄)
    have hidx_gt1 : 1 < PQ.index := by
      have h1 : PQ.index ≠ 1 := fun h => hPQ_ne (Subgroup.index_eq_one.mp h)
      have hpos : 0 < PQ.index := Subgroup.index_pos (H := PQ)
      omega
    obtain ⟨p, hp, hdvd_idx⟩ := Nat.exists_prime_and_dvd (by omega : PQ.index ≠ 1)
    haveI : Fact p.Prime := ⟨hp⟩
    have hdvd_C : p ∣ Nat.card (G ⧸ A) := hdvd_idx.trans (Subgroup.index_dvd_card PQ)
    let Cp : Sylow p (G ⧸ A) := default
    refine ⟨p, hp, Cp, hdvd_C, fun hle => ?_⟩
    -- If `Cp ≤ PQ`, then `v_p(|PQ|) = v_p(|C|)`, contradicting `p ∣ PQ.index`!
    have hdvd_PQ : p ^ (Nat.card (G ⧸ A)).factorization p ∣ Nat.card ↥PQ := by
      rw [← Cp.card_eq_multiplicity]; exact Subgroup.card_dvd_of_le hle
    have hmul : PQ.index * Nat.card ↥PQ = Nat.card (G ⧸ A) := Subgroup.index_mul_card PQ
    have hvp_PQ : (Nat.card (G ⧸ A)).factorization p ≤ (Nat.card ↥PQ).factorization p :=
      (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd_PQ
    have hvp_idx : 1 ≤ PQ.index.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Subgroup.index_pos (H := PQ)).ne').mp (by rw [pow_one]; exact hdvd_idx)
    have hvp_sum : PQ.index.factorization p + (Nat.card ↥PQ).factorization p =
        (Nat.card (G ⧸ A)).factorization p := by
      have := congrArg (fun n => n.factorization p) hmul
      rw [Nat.factorization_mul (Subgroup.index_pos (H := PQ)).ne' Nat.card_pos.ne'] at this
      simpa [Finsupp.add_apply] using this
    omega
  obtain ⟨p, hp, Cp, hdvd_C, hCp_not⟩ := hex_p
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, Cp, hdvd_C, ?_⟩
  let Cp' : Subgroup (G ⧸ A) := Cp
  have hnot_P : ¬ Cp' ≤ T₁₃ ⊓ T₁₄ := fun h => hCp_not (h.trans le_sup_left)
  have hnot_Q : ¬ Cp' ≤ T₂₃ ⊓ T₂₄ := fun h => hCp_not (h.trans le_sup_right)
  have hdisj3 : Cp' ≤ T₁₃ ∨ Cp' ≤ T₂₃ :=
    (sylow_le_sup_iff_of_isCyclic hp hC_cyc Cp T₁₃ T₂₃).mp (hT3 ▸ le_top)
  have hdisj4 : Cp' ≤ T₁₄ ∨ Cp' ≤ T₂₄ :=
    (sylow_le_sup_iff_of_isCyclic hp hC_cyc Cp T₁₄ T₂₄).mp (hT4 ▸ le_top)
  -- Since `Cp' ≰ T₁₃ ⊓ T₁₄` and `Cp' ≰ T₂₃ ⊓ T₂₄`, either `(Cp' ≤ T₁₃, T₂₄ ∧ ≰ T₁₄, T₂₃)`
  -- or `(Cp' ≤ T₂₃, T₁₄ ∧ ≰ T₂₄, T₁₃)`!
  -- Index-`p` subgroup `C^{(p)} ≤ C` and `M = π⁻¹(C^{(p)}) < G`:
  -- Let `C_p_sub` be the unique subgroup of index `p` in `C`: namely `{c : C | c ^ (|C|/p) = 1}`!
  have hCp_sub : ∃ M : Subgroup G, M < ⊤ ∧
      ∀ X : Subgroup G,
        (Cp' ≤ X.map π → Nat.card ↥(X ⊓ M) * p = Nat.card ↥X) ∧
        (¬ Cp' ≤ X.map π → Nat.card ↥(X ⊓ M) = Nat.card ↥X) := by
    let m := Nat.card (G ⧸ A) / p
    have hm_mul : m * p = Nat.card (G ⧸ A) := Nat.div_mul_cancel hdvd_C
    have hm_pos : 0 < m := by
      have hpos : 0 < Nat.card (G ⧸ A) := Nat.card_pos
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
      rw [hm0, zero_mul] at hm_mul
      exact (Nat.card_pos (α := G ⧸ A)).ne' hm_mul.symm
    let Cp_idx : Subgroup (G ⧸ A) :=
      { carrier := {c : G ⧸ A | c ^ m = 1}
        one_mem' := one_pow m
        mul_mem' := fun {a b} ha hb => by change (a * b) ^ m = 1; rw [mul_pow, ha, hb, mul_one]
        inv_mem' := fun {a} ha => by change a⁻¹ ^ m = 1; rw [inv_pow, ha, inv_one] }
    have hcard_Cp_idx : Nat.card ↥Cp_idx = m := by
      letI : Fintype (G ⧸ A) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter (fun c : G ⧸ A => c ∈ Cp_idx)) =
          Finset.univ.filter (fun c : G ⧸ A => c ^ m = 1) := by ext c; simp [Cp_idx]
      rw [hfilt]
      exact card_pow_eq_one_of_isCyclic ⟨p, hm_mul.symm⟩
    have hidx_p : Cp_idx.index = p := by
      have h := Subgroup.index_mul_card Cp_idx
      rw [hcard_Cp_idx, ← hm_mul, mul_comm m p] at h
      exact Nat.eq_of_mul_eq_mul_right hm_pos h
    let M : Subgroup G := Cp_idx.comap π
    have hM_lt : M < ⊤ := by
      rw [lt_top_iff_ne_top]; intro htop
      have : Cp_idx = ⊤ := by
        rw [eq_top_iff]; intro c _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A c
        have hgM : g ∈ M := htop ▸ Subgroup.mem_top g
        exact hgM
      have h1 : Cp_idx.index = 1 := Subgroup.index_eq_one.mpr this
      have := hp.one_lt; omega
    refine ⟨M, hM_lt, fun X => ?_⟩
    have hiff_le : X.map π ≤ Cp_idx ↔ ¬ Cp' ≤ X.map π := by
      have hvp_m : m.factorization p + 1 = (Nat.card (G ⧸ A)).factorization p := by
        have := congrArg (fun n => n.factorization p) hm_mul
        rw [Nat.factorization_mul hm_pos.ne' hp.ne_zero] at this
        simpa [Finsupp.add_apply, hp.factorization_self] using this
      have hcard_Cp : Nat.card ↥Cp' = p ^ ((Nat.card (G ⧸ A)).factorization p) :=
        Cp.card_eq_multiplicity
      constructor
      · intro hle hCp
        have h1 : Nat.card ↥Cp' ∣ Nat.card ↥Cp_idx := Subgroup.card_dvd_of_le (hCp.trans hle)
        rw [hcard_Cp, hcard_Cp_idx] at h1
        have h2 := (hp.pow_dvd_iff_le_factorization hm_pos.ne').mp h1
        omega
      · intro hnot
        have hvp_lt : (Nat.card ↥(X.map π)).factorization p < (Nat.card (G ⧸ A)).factorization p := by
          by_contra hge; push Not at hge
          apply hnot
          have hdvd : Nat.card ↥Cp' ∣ Nat.card ↥(X.map π) := by
            rw [hcard_Cp]
            exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hge
          intro c hc
          haveI : IsCyclic (G ⧸ A) := hC_cyc
          rw [mem_iff_pow_card_eq_one_of_isCyclic (X.map π)]
          have hc1 : c ^ Nat.card ↥Cp' = 1 := by
            letI : Fintype ↥Cp' := Fintype.ofFinite _
            have hcoe : (⟨c, hc⟩ : Cp') ^ Nat.card ↥Cp' = 1 := by
              rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
            exact congrArg Subtype.val hcoe
          rcases hdvd with ⟨k, hk⟩
          rw [hk, pow_mul, hc1, one_pow]
        have hdvd_m : Nat.card ↥(X.map π) ∣ m := by
          have hdvd_C' : Nat.card ↥(X.map π) ∣ m * p := by
            rw [hm_mul]; exact Subgroup.card_subgroup_dvd_card _
          rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' hm_pos.ne']
          intro q
          by_cases hqp : q = p
          · subst hqp; omega
          · have hle_mp := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (mul_pos hm_pos hp.pos).ne').mpr hdvd_C' q
            rw [Nat.factorization_mul hm_pos.ne' hp.ne_zero, Finsupp.add_apply,
              hp.factorization, Finsupp.single_eq_of_ne hqp, add_zero] at hle_mp
            exact hle_mp
        intro c hc
        change c ^ m = 1
        have hc1 : c ^ Nat.card ↥(X.map π) = 1 := by
          letI : Fintype ↥(X.map π) := Fintype.ofFinite _
          have hcoe : (⟨c, hc⟩ : X.map π) ^ Nat.card ↥(X.map π) = 1 := by
            rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          exact congrArg Subtype.val hcoe
        rcases hdvd_m with ⟨k, hk⟩
        rw [hk, pow_mul, hc1, one_pow]
    -- Show `|X| = |X ⊓ M| * [X.map π : X.map π ⊓ Cp_idx]` via the quotient map `X →* (G ⧸ A) ⧸ Cp_idx`!
    let ψ : X →* (G ⧸ A) ⧸ Cp_idx := (QuotientGroup.mk' Cp_idx).comp (π.comp X.subtype)
    have hker : Nat.card ↥ψ.ker = Nat.card ↥(X ⊓ M) := by
      refine Nat.card_congr
        ⟨fun x => ⟨x.1.1, x.1.2, (QuotientGroup.eq_one_iff (π x.1.1)).mp x.2⟩,
         fun x => ⟨⟨x.1, x.2.1⟩, (QuotientGroup.eq_one_iff (π x.1)).mpr x.2.2⟩,
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have hX_mul : Nat.card ↥(X ⊓ M) * Nat.card ↥ψ.range = Nat.card ↥X := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
      have h2 : Nat.card (↥X ⧸ ψ.ker) = Nat.card ↥ψ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
      rw [h2, hker, mul_comm] at h1
      exact h1.symm
    have hrange_dvd : Nat.card ↥ψ.range ∣ p := by
      have h1 := Subgroup.card_subgroup_dvd_card ψ.range
      have h2 : Nat.card ((G ⧸ A) ⧸ Cp_idx) = p := hidx_p
      rwa [h2] at h1
    constructor
    · intro hCp
      have hnot_le : ¬ X.map π ≤ Cp_idx := fun h => hiff_le.mp h hCp
      have hrange_ne1 : Nat.card ↥ψ.range ≠ 1 := by
        intro h1
        apply hnot_le
        rintro _ ⟨x, hx, rfl⟩
        have htriv : ψ ⟨x, hx⟩ = 1 := by
          haveI : Subsingleton ↥ψ.range := Finite.card_le_one_iff_subsingleton.mp (by omega)
          exact congrArg Subtype.val (Subsingleton.elim (⟨ψ ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩ : ψ.range) 1)
        exact (QuotientGroup.eq_one_iff (π x)).mp htriv
      have hrange_eq_p : Nat.card ↥ψ.range = p :=
        (hp.eq_one_or_self_of_dvd _ hrange_dvd).resolve_left hrange_ne1
      rw [← hrange_eq_p]; exact hX_mul
    · intro hnotCp
      have hle : X.map π ≤ Cp_idx := hiff_le.mpr hnotCp
      have hrange_eq1 : Nat.card ↥ψ.range = 1 := by
        have hbot : ψ.range = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨⟨x, hx⟩, rfl⟩
          exact (QuotientGroup.eq_one_iff (π x)).mpr (hle ⟨x, hx, rfl⟩)
        rw [hbot, Subgroup.card_bot]
      rw [hrange_eq1, mul_one] at hX_mul
      exact hX_mul
  obtain ⟨M, hM_lt, hM_card⟩ := hCp_sub
  -- In the proper subgroup `M`, the restricted quadruple `(Gᵢ ⊓ M)` satisfies `R(Gᵢ ⊓ M) ≤ 1 < R(Gᵢ)`!
  have hM_sat : ingletonRatio (G₁ ⊓ M) (G₂ ⊓ M) (G₃ ⊓ M) (G₄ ⊓ M) ≤ 1 := by
    have hcard_of : ∀ X : Subgroup G, Nat.card ↥(X.subgroupOf M) = Nat.card ↥(X ⊓ M) := fun X =>
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩,
        fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have heq_inf : ∀ X Y : Subgroup G, X.subgroupOf M ⊓ Y.subgroupOf M = (X ⊓ Y).subgroupOf M :=
      fun _ _ => rfl
    have heq_ratio : ingletonRatio (G₁.subgroupOf M) (G₂.subgroupOf M) (G₃.subgroupOf M) (G₄.subgroupOf M) =
        ingletonRatio (G₁ ⊓ M) (G₂ ⊓ M) (G₃ ⊓ M) (G₄ ⊓ M) := by
      unfold ingletonRatio
      simp only [heq_inf, hcard_of]
      have hinf_M : ∀ X Y : Subgroup G, (X ⊓ M) ⊓ (Y ⊓ M) = (X ⊓ Y) ⊓ M := by
        intro X Y; ext x; simp [and_assoc, and_comm, and_left_comm]
      have hinf3_M : ∀ X Y Z : Subgroup G, (X ⊓ M) ⊓ (Y ⊓ M) ⊓ (Z ⊓ M) = (X ⊓ Y ⊓ Z) ⊓ M := by
        intro X Y Z; ext x; simp [and_assoc, and_comm, and_left_comm]
      simp only [hinf_M, hinf3_M]
    rw [← heq_ratio]
    by_contra hnot
    exact hmin.1.2 M hM_lt ⟨G₁.subgroupOf M, G₂.subgroupOf M, G₃.subgroupOf M, G₄.subgroupOf M,
      fun hsat => hnot ((ingletonRatio_le_one_iff _ _ _ _).mpr hsat)⟩
  -- Define indicator `x(X) ∈ {0, 1}` = `1` if `Cp' ≤ X.map π`, `0` otherwise.
  let ind : Subgroup G → ℕ := fun X => if Cp' ≤ X.map π then 1 else 0
  have hind_mul : ∀ X : Subgroup G, Nat.card ↥(X ⊓ M) * p ^ ind X = Nat.card ↥X := by
    intro X; dsimp only [ind]
    split_ifs with h
    · rw [pow_one]; exact (hM_card X).1 h
    · rw [pow_zero, mul_one]; exact (hM_card X).2 h
  -- From `R(Gᵢ ⊓ M) ≤ 1 < R(Gᵢ)`, we get `n > d` where:
  -- `n = ind(12) + ind(13) + ind(14) + ind(23) + ind(24)`
  -- `d = ind(1) + ind(2) + ind(34) + ind(123) + ind(124)`!
  have hnd : ind G₁ + ind G₂ + ind (G₃ ⊓ G₄) + ind (G₁ ⊓ G₂ ⊓ G₃) + ind (G₁ ⊓ G₂ ⊓ G₄) <
      ind (G₁ ⊓ G₂) + ind (G₁ ⊓ G₃) + ind (G₁ ⊓ G₄) + ind (G₂ ⊓ G₃) + ind (G₂ ⊓ G₄) := by
    have hlt : ingletonRatio (G₁ ⊓ M) (G₂ ⊓ M) (G₃ ⊓ M) (G₄ ⊓ M) < ingletonRatio G₁ G₂ G₃ G₄ :=
      lt_of_le_of_lt hM_sat (lt_of_not_ge (fun hle => hmin_off.1 ((ingletonRatio_le_one_iff _ _ _ _).mp hle)))
    unfold ingletonRatio at hlt
    have hinf_M : ∀ X Y : Subgroup G, (X ⊓ M) ⊓ (Y ⊓ M) = (X ⊓ Y) ⊓ M := by
      intro X Y; ext x; simp [and_assoc, and_comm, and_left_comm]
    have hinf3_M : ∀ X Y Z : Subgroup G, (X ⊓ M) ⊓ (Y ⊓ M) ⊓ (Z ⊓ M) = (X ⊓ Y ⊓ Z) ⊓ M := by
      intro X Y Z; ext x; simp [and_assoc, and_comm, and_left_comm]
    simp only [hinf_M, hinf3_M] at hlt
    have hden1_pos : (0 : ℚ) < (Nat.card ↥(G₁ ⊓ M) * Nat.card ↥(G₂ ⊓ M) * Nat.card ↥(G₃ ⊓ G₄ ⊓ M) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ M) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄ ⊓ M) : ℕ) :=
      Nat.cast_pos.mpr (mul_pos (mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos) Nat.card_pos)
    have hden2_pos : (0 : ℚ) < (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) : ℕ) :=
      Nat.cast_pos.mpr (mul_pos (mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos) Nat.card_pos)
    rw [div_lt_div_iff₀ (by push_cast at hden1_pos ⊢; exact hden1_pos)
      (by push_cast at hden2_pos ⊢; exact hden2_pos)] at hlt
    norm_cast at hlt
    -- Substitute `|X| = |X ⊓ M| * p^(ind X)` on both sides and cancel the positive common product!
    rw [← hind_mul G₁, ← hind_mul G₂, ← hind_mul (G₃ ⊓ G₄), ← hind_mul (G₁ ⊓ G₂ ⊓ G₃),
      ← hind_mul (G₁ ⊓ G₂ ⊓ G₄), ← hind_mul (G₁ ⊓ G₂), ← hind_mul (G₁ ⊓ G₃),
      ← hind_mul (G₁ ⊓ G₄), ← hind_mul (G₂ ⊓ G₃), ← hind_mul (G₂ ⊓ G₄)] at hlt
    have hpow_lt : p ^ (ind G₁ + ind G₂ + ind (G₃ ⊓ G₄) + ind (G₁ ⊓ G₂ ⊓ G₃) + ind (G₁ ⊓ G₂ ⊓ G₄)) <
        p ^ (ind (G₁ ⊓ G₂) + ind (G₁ ⊓ G₃) + ind (G₁ ⊓ G₄) + ind (G₂ ⊓ G₃) + ind (G₂ ⊓ G₄)) := by
      let C_common := Nat.card ↥(G₁ ⊓ G₂ ⊓ M) * Nat.card ↥(G₁ ⊓ G₃ ⊓ M) * Nat.card ↥(G₁ ⊓ G₄ ⊓ M) *
        Nat.card ↥(G₂ ⊓ G₃ ⊓ M) * Nat.card ↥(G₂ ⊓ G₄ ⊓ M) *
        (Nat.card ↥(G₁ ⊓ M) * Nat.card ↥(G₂ ⊓ M) * Nat.card ↥(G₃ ⊓ G₄ ⊓ M) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ M) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄ ⊓ M))
      have hC_pos : 0 < C_common :=
        mul_pos (mul_pos (mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos) Nat.card_pos)
          (mul_pos (mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos) Nat.card_pos)
      have hl : Nat.card ↥(G₁ ⊓ G₂ ⊓ M) * Nat.card ↥(G₁ ⊓ G₃ ⊓ M) * Nat.card ↥(G₁ ⊓ G₄ ⊓ M) *
          Nat.card ↥(G₂ ⊓ G₃ ⊓ M) * Nat.card ↥(G₂ ⊓ G₄ ⊓ M) *
          (Nat.card ↥(G₁ ⊓ M) * p ^ ind G₁ * (Nat.card ↥(G₂ ⊓ M) * p ^ ind G₂) *
          (Nat.card ↥(G₃ ⊓ G₄ ⊓ M) * p ^ ind (G₃ ⊓ G₄)) *
          (Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ M) * p ^ ind (G₁ ⊓ G₂ ⊓ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄ ⊓ M) * p ^ ind (G₁ ⊓ G₂ ⊓ G₄))) =
          C_common * p ^ (ind G₁ + ind G₂ + ind (G₃ ⊓ G₄) + ind (G₁ ⊓ G₂ ⊓ G₃) + ind (G₁ ⊓ G₂ ⊓ G₄)) := by
        simp only [pow_add, C_common]; ring
      have hr : Nat.card ↥(G₁ ⊓ G₂ ⊓ M) * p ^ ind (G₁ ⊓ G₂) *
          (Nat.card ↥(G₁ ⊓ G₃ ⊓ M) * p ^ ind (G₁ ⊓ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₄ ⊓ M) * p ^ ind (G₁ ⊓ G₄)) *
          (Nat.card ↥(G₂ ⊓ G₃ ⊓ M) * p ^ ind (G₂ ⊓ G₃)) *
          (Nat.card ↥(G₂ ⊓ G₄ ⊓ M) * p ^ ind (G₂ ⊓ G₄)) *
          (Nat.card ↥(G₁ ⊓ M) * Nat.card ↥(G₂ ⊓ M) * Nat.card ↥(G₃ ⊓ G₄ ⊓ M) *
          Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ M) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄ ⊓ M)) =
          C_common * p ^ (ind (G₁ ⊓ G₂) + ind (G₁ ⊓ G₃) + ind (G₁ ⊓ G₄) + ind (G₂ ⊓ G₃) + ind (G₂ ⊓ G₄)) := by
        simp only [pow_add, C_common]; ring
      rw [hl, hr] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
  -- Now split on the two cases of `hdisj3` and `hdisj4`!
  rcases hdisj3 with h13 | h23 <;> rcases hdisj4 with h14 | h24
  · exact (hnot_P (le_inf h13 h14)).elim
  · -- Case 1: `Cp' ≤ T₁₃`, `Cp' ≤ T₂₄`, `Cp' ≰ T₁₄`, `Cp' ≰ T₂₃`!
    left
    have hnot14 : ¬ Cp' ≤ T₁₄ := fun h => hnot_P (le_inf h13 h)
    have hnot23 : ¬ Cp' ≤ T₂₃ := fun h => hnot_Q (le_inf h h24)
    have h1 : Cp' ≤ G₁.map π := h13.trans (Subgroup.map_mono inf_le_left)
    have h2 : Cp' ≤ G₂.map π := h24.trans (Subgroup.map_mono inf_le_left)
    have hi1 : ind G₁ = 1 := if_pos h1
    have hi2 : ind G₂ = 1 := if_pos h2
    have hi13 : ind (G₁ ⊓ G₃) = 1 := if_pos h13
    have hi24 : ind (G₂ ⊓ G₄) = 1 := if_pos h24
    have hi14 : ind (G₁ ⊓ G₄) = 0 := if_neg hnot14
    have hi23 : ind (G₂ ⊓ G₃) = 0 := if_neg hnot23
    have hle1 : ∀ X, ind X ≤ 1 := fun X => by dsimp only [ind]; split_ifs <;> omega
    have h12_eq : ind (G₁ ⊓ G₂) = 1 := by
      have := hle1 (G₁ ⊓ G₂); omega
    have h34_eq : ind (G₃ ⊓ G₄) = 0 := by omega
    have h123_eq : ind (G₁ ⊓ G₂ ⊓ G₃) = 0 := by omega
    have h124_eq : ind (G₁ ⊓ G₂ ⊓ G₄) = 0 := by omega
    have h12 : Cp' ≤ (G₁ ⊓ G₂).map π := by
      by_contra hc; simp [ind, hc] at h12_eq
    have hnot34 : ¬ Cp' ≤ (G₃ ⊓ G₄).map π := fun hc => by simp [ind, hc] at h34_eq
    have hnot123 : ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₃).map π := fun hc => by simp [ind, hc] at h123_eq
    have hnot124 : ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₄).map π := fun hc => by simp [ind, hc] at h124_eq
    exact ⟨h13, h24, h12, hnot14, hnot23, hnot34, hnot123, hnot124⟩
  · -- Case 2: `Cp' ≤ T₂₃`, `Cp' ≤ T₁₄`, `Cp' ≰ T₂₄`, `Cp' ≰ T₁₃`!
    right
    have hnot24 : ¬ Cp' ≤ T₂₄ := fun h => hnot_Q (le_inf h23 h)
    have hnot13 : ¬ Cp' ≤ T₁₃ := fun h => hnot_P (le_inf h h14)
    have h1 : Cp' ≤ G₁.map π := h14.trans (Subgroup.map_mono inf_le_left)
    have h2 : Cp' ≤ G₂.map π := h23.trans (Subgroup.map_mono inf_le_left)
    have hi1 : ind G₁ = 1 := if_pos h1
    have hi2 : ind G₂ = 1 := if_pos h2
    have hi23 : ind (G₂ ⊓ G₃) = 1 := if_pos h23
    have hi14 : ind (G₁ ⊓ G₄) = 1 := if_pos h14
    have hi24 : ind (G₂ ⊓ G₄) = 0 := if_neg hnot24
    have hi13 : ind (G₁ ⊓ G₃) = 0 := if_neg hnot13
    have hle1 : ∀ X, ind X ≤ 1 := fun X => by dsimp only [ind]; split_ifs <;> omega
    have h12_eq : ind (G₁ ⊓ G₂) = 1 := by
      have := hle1 (G₁ ⊓ G₂); omega
    have h34_eq : ind (G₃ ⊓ G₄) = 0 := by omega
    have h123_eq : ind (G₁ ⊓ G₂ ⊓ G₃) = 0 := by omega
    have h124_eq : ind (G₁ ⊓ G₂ ⊓ G₄) = 0 := by omega
    have h12 : Cp' ≤ (G₁ ⊓ G₂).map π := by
      by_contra hc; simp [ind, hc] at h12_eq
    have hnot34 : ¬ Cp' ≤ (G₃ ⊓ G₄).map π := fun hc => by simp [ind, hc] at h34_eq
    have hnot123 : ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₃).map π := fun hc => by simp [ind, hc] at h123_eq
    have hnot124 : ¬ Cp' ≤ (G₁ ⊓ G₂ ⊓ G₄).map π := fun hc => by simp [ind, hc] at h124_eq
    exact ⟨h23, h14, h12, hnot24, hnot13, hnot34, hnot123, hnot124⟩
  · exact (hnot_Q (le_inf h23 h24)).elim

/-- **Theorem 3(a) (Abelian-by-cyclic odd-order groups with at most two primes in `G/A`).**
    Every finite odd-order group `G` having an abelian normal subgroup `A ⊴ G` with cyclic
    quotient `G ⧸ A` whose order has at most two distinct prime divisors satisfies the Ingleton
    inequality. -/
theorem thm_ab_by_cyc_a.{u} {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (A : Subgroup G) [A.Normal] (hA_ab : IsAbelianSubgroup A)
    (hC_cyc : IsCyclic (G ⧸ A))
    (h2primes : (Nat.card (G ⧸ A)).primeFactors.card ≤ 2) :
    GroupSatisfiesIngleton G := by
  classical
  -- Strong induction on `n = Nat.card G` across all groups `G` in this subgroup- and quotient-closed class!
  suffices hstrong : ∀ (n : ℕ) (H : Type u) [Group H] [Finite H],
      Nat.card H = n → Odd (Nat.card H) →
      ∀ (B : Subgroup H) [B.Normal], IsAbelianSubgroup B → IsCyclic (H ⧸ B) →
      (Nat.card (H ⧸ B)).primeFactors.card ≤ 2 → GroupSatisfiesIngleton H by
    exact hstrong (Nat.card G) G rfl hodd A hA_ab hC_cyc h2primes
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard_H hodd_H B _ hB_ab hQ_cyc h2p
    by_contra hviol
    -- Show `H` is a minimal violator using the induction hypothesis!
    have hmin : IsMinimalViolator H := by
      refine ⟨⟨not_forall.mp (by intro h; exact hviol h) |> fun _ => ?_, ?_⟩, ?_⟩
      · -- `IsIngletonViolator H`
        unfold GroupSatisfiesIngleton at hviol
        push Not at hviol
        rcases hviol with ⟨G₁, G₂, G₃, G₄, h⟩
        exact ⟨G₁, G₂, G₃, G₄, h⟩
      · -- Every proper subgroup `K < ⊤` satisfies Ingleton
        intro K hK_lt
        have hK_card : Nat.card ↥K < n := by
          have hidx_gt1 : 1 < K.index := by
            have h1 : K.index ≠ 1 := fun h => hK_lt.ne (Subgroup.index_eq_one.mp h)
            have hpos : 0 < K.index := Subgroup.index_pos (H := K)
            omega
          have hmul := Subgroup.index_mul_card K
          rw [hcard_H] at hmul
          nlinarith [Nat.card_pos (α := K)]
        have hK_odd : Odd (Nat.card ↥K) := Odd.of_dvd_nat hodd_H (Subgroup.card_subgroup_dvd_card K)
        let BK : Subgroup K := B.subgroupOf K
        haveI : BK.Normal := Subgroup.normal_subgroupOf
        have hBK_ab : IsAbelianSubgroup BK := fun x hx y hy =>
          Subtype.ext (hB_ab x.1 hx y.1 hy)
        -- `K ⧸ BK ↪ H ⧸ B`, so `K ⧸ BK` is cyclic and `|K ⧸ BK| ∣ |H ⧸ B|`!
        let φ : K ⧸ BK →* H ⧸ B :=
          QuotientGroup.lift BK ((QuotientGroup.mk' B).comp K.subtype)
            (fun x hx => (QuotientGroup.eq_one_iff x.1).mpr hx)
        have hφ_inj : Function.Injective φ := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
          intro q hq
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective BK q
          have hxB : x.1 ∈ B := (QuotientGroup.eq_one_iff x.1).mp hq
          exact (QuotientGroup.eq_one_iff x).mpr hxB
        have hQ_K_cyc : IsCyclic (K ⧸ BK) := isCyclic_of_injective φ hφ_inj
        have hdvd_Q : Nat.card (K ⧸ BK) ∣ Nat.card (H ⧸ B) := by
          have h1 : Nat.card (K ⧸ BK) = Nat.card ↥φ.range :=
            Nat.card_congr (Equiv.ofBijective (fun q => ⟨φ q, q, rfl⟩)
              ⟨fun _ _ h => hφ_inj (Subtype.ext_iff.mp h), fun ⟨_, q, h⟩ => ⟨q, Subtype.ext h⟩⟩)
          rw [h1]; exact Subgroup.card_subgroup_dvd_card φ.range
        have h2p_K : (Nat.card (K ⧸ BK)).primeFactors.card ≤ 2 :=
          (Finset.card_le_card (Nat.primeFactors_mono hdvd_Q Nat.card_pos.ne')).trans h2p
        intro ⟨G₁, G₂, G₃, G₄, h⟩
        exact h (ih (Nat.card ↥K) hK_card K rfl hK_odd BK hBK_ab hQ_K_cyc h2p_K G₁ G₂ G₃ G₄)
      · -- Every proper quotient `H ⧸ N` (`N ≠ ⊥`) satisfies Ingleton
        intro N _ hN_ne
        have hN_card : 1 < Nat.card ↥N := by
          by_contra hle; push Not at hle
          haveI : Subsingleton ↥N := Finite.card_le_one_iff_subsingleton.mp hle
          apply hN_ne; rw [eq_bot_iff]; intro x hx
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1)
        have hQN_lt : Nat.card (H ⧸ N) < n := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          have hq_pos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
          rw [hcard_H] at hmul; nlinarith
        have hQN_odd : Odd (Nat.card (H ⧸ N)) :=
          Odd.of_dvd_nat hodd_H (Subgroup.card_quotient_dvd_card N)
        let BN : Subgroup (H ⧸ N) := B.map (QuotientGroup.mk' N)
        haveI : BN.Normal := ⟨by
          rintro _ ⟨b, hb, rfl⟩ q
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
          exact ⟨g * b * g⁻¹, (inferInstance : B.Normal).conj_mem b hb g, by simp [map_mul, map_inv]⟩⟩
        have hBN_ab : IsAbelianSubgroup BN := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [← map_mul, ← map_mul, hB_ab x hx y hy]
        -- `(H ⧸ N) ⧸ BN` is a quotient of `H ⧸ B`!
        let ψ : H ⧸ B →* (H ⧸ N) ⧸ BN :=
          QuotientGroup.lift B ((QuotientGroup.mk' BN).comp (QuotientGroup.mk' N))
            (fun x hx => (QuotientGroup.eq_one_iff _).mpr ⟨x, hx, rfl⟩)
        have hψ_surj : Function.Surjective ψ := by
          intro q
          obtain ⟨q1, rfl⟩ := QuotientGroup.mk'_surjective BN q
          obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N q1
          exact ⟨QuotientGroup.mk' B h, rfl⟩
        have hQ_N_cyc : IsCyclic ((H ⧸ N) ⧸ BN) := isCyclic_of_surjective ψ hψ_surj
        have hdvd_QN : Nat.card ((H ⧸ N) ⧸ BN) ∣ Nat.card (H ⧸ B) := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
          have h2 : Nat.card ((H ⧸ B) ⧸ ψ.ker) = Nat.card ((H ⧸ N) ⧸ BN) :=
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
          rw [h2] at h1; exact ⟨Nat.card ↥ψ.ker, h1⟩
        have h2p_N : (Nat.card ((H ⧸ N) ⧸ BN)).primeFactors.card ≤ 2 :=
          (Finset.card_le_card (Nat.primeFactors_mono hdvd_QN Nat.card_pos.ne')).trans h2p
        intro ⟨G₁, G₂, G₃, G₄, h⟩
        exact h (ih (Nat.card (H ⧸ N)) hQN_lt (H ⧸ N) rfl hQN_odd BN hBN_ab hQ_N_cyc h2p_N G₁ G₂ G₃ G₄)
    -- Now apply Theorem 3(b) to a minimum-card-sum offender in `H`!
    obtain ⟨G₁, G₂, G₃, G₄, hmin_off⟩ := exists_minCardSumOffender hmin.1.1
    obtain ⟨h1_ne, h2_ne, hcases⟩ := thm_ab_by_cyc_b hodd_H hmin B hB_ab hQ_cyc hmin_off
    let π := QuotientGroup.mk' B
    have hQ_comm : ∀ x y : H ⧸ B, x * y = y * x := IsCyclic.commGroup.mul_comm
    letI : CommGroup (H ⧸ B) := { (inferInstance : Group (H ⧸ B)) with mul_comm := hQ_comm }
    -- By Lemma 3(1), `G₁.map π ⊔ G₂.map π = ⊤`, and both are proper, so there exist distinct
    -- primes `p₁, p₂ ∣ |H ⧸ B|` with `C_{p₁} ≰ G₂.map π` (hence `C_{p₁} ≤ G₁.map π`) and
    -- `C_{p₂} ≰ G₁.map π` (hence `C_{p₂} ≤ G₂.map π`)!
    have hex_not_le : ∀ K : Subgroup (H ⧸ B), K ≠ ⊤ →
        ∃ (p : ℕ) (hp : p.Prime) (Cp : Sylow p (H ⧸ B)),
          p ∈ (Nat.card (H ⧸ B)).primeFactors ∧ ¬ (Cp : Subgroup (H ⧸ B)) ≤ K := by
      intro K hK
      have hidx_gt1 : 1 < K.index := by
        have h1 : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
        have hpos : 0 < K.index := Subgroup.index_pos (H := K)
        omega
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : K.index ≠ 1)
      haveI : Fact p.Prime := ⟨hp⟩
      let Cp : Sylow p (H ⧸ B) := default
      refine ⟨p, hp, Cp, Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans (Subgroup.index_dvd_card K), Nat.card_pos.ne'⟩, fun hle => ?_⟩
      have hdvd_K : p ^ (Nat.card (H ⧸ B)).factorization p ∣ Nat.card ↥K := by
        rw [← Cp.card_eq_multiplicity]; exact Subgroup.card_dvd_of_le hle
      have hmul := Subgroup.index_mul_card K
      have hvp_K := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd_K
      have hvp_idx : 1 ≤ K.index.factorization p :=
        (hp.pow_dvd_iff_le_factorization (Subgroup.index_pos (H := K)).ne').mp (by rw [pow_one]; exact hdvd)
      have hvp_sum : K.index.factorization p + (Nat.card ↥K).factorization p =
          (Nat.card (H ⧸ B)).factorization p := by
        have := congrArg (fun m => m.factorization p) hmul
        rw [Nat.factorization_mul (Subgroup.index_pos (H := K)).ne' Nat.card_pos.ne'] at this
        simpa [Finsupp.add_apply] using this
      omega
    obtain ⟨p₂, hp₂, Cp₂, hp₂_mem, hCp₂_not1⟩ := hex_not_le (G₁.map π) h1_ne
    obtain ⟨p₁, hp₁, Cp₁, hp₁_mem, hCp₁_not2⟩ := hex_not_le (G₂.map π) h2_ne
    have hsup12 : G₁.map π ⊔ G₂.map π = ⊤ := by
      rw [← Subgroup.map_sup, (lem_minimal_1 hmin.1 hmin_off.1).2.1, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective B)]
    have hCp₁_le1 : (Cp₁ : Subgroup (H ⧸ B)) ≤ G₁.map π :=
      ((sylow_le_sup_iff_of_isCyclic hp₁ hQ_cyc Cp₁ (G₁.map π) (G₂.map π)).mp (hsup12 ▸ le_top)).resolve_right hCp₁_not2
    have hCp₂_le2 : (Cp₂ : Subgroup (H ⧸ B)) ≤ G₂.map π :=
      ((sylow_le_sup_iff_of_isCyclic hp₂ hQ_cyc Cp₂ (G₁.map π) (G₂.map π)).mp (hsup12 ▸ le_top)).resolve_left hCp₂_not1
    have hp_ne : p₁ ≠ p₂ := fun heq => by
      subst heq
      haveI : Fact p₁.Prime := ⟨hp₁⟩
      -- Unique Sylow `p₁`-subgroup in abelian group `H ⧸ B`!
      have hEq : (Cp₁ : Subgroup (H ⧸ B)) = (Cp₂ : Subgroup (H ⧸ B)) := by
        have h1 := Cp₁.card_eq_multiplicity
        have h2 := Cp₂.card_eq_multiplicity
        ext x
        haveI : IsCyclic (H ⧸ B) := hQ_cyc
        rw [mem_iff_pow_card_eq_one_of_isCyclic (Cp₁ : Subgroup (H ⧸ B)),
          mem_iff_pow_card_eq_one_of_isCyclic (Cp₂ : Subgroup (H ⧸ B)), h1, h2]
      exact hCp₂_not1 (hEq ▸ hCp₁_le1)
    -- Since `(Nat.card (H ⧸ B)).primeFactors.card ≤ 2`, `{p₁, p₂}` are ALL the prime factors of `|H ⧸ B|`!
    have hpf_eq : (Nat.card (H ⧸ B)).primeFactors = {p₁, p₂} := by
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ (Nat.card (H ⧸ B)).primeFactors := by
        intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp₁_mem
        · rw [Finset.mem_singleton.mp hq]; exact hp₂_mem
      have hcard2 : ({p₁, p₂} : Finset ℕ).card = 2 := Finset.card_pair hp_ne
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    -- Pair generation (`Gᵢ ⊔ Gⱼ = ⊤`) forces `G₃.map π` and `G₄.map π` to contain both `Cp₁` and `Cp₂`, hence `= ⊤`!
    have hpair := (lem_minimal_1 hmin.1 hmin_off.1).2
    have htop_of_p1_p2 : ∀ K : Subgroup (H ⧸ B),
        (Cp₁ : Subgroup (H ⧸ B)) ≤ K → (Cp₂ : Subgroup (H ⧸ B)) ≤ K → K = ⊤ := by
      intro K h1 h2
      by_contra hne
      obtain ⟨q, hq, Cq, hq_mem, hCq_not⟩ := hex_not_le K hne
      rw [hpf_eq] at hq_mem
      have hEq : ∀ (r : ℕ) (hr : r.Prime) (Cr : Sylow r (H ⧸ B)), q = r →
          (Cq : Subgroup (H ⧸ B)) = (Cr : Subgroup (H ⧸ B)) := by
        intro r hr Cr hqr; subst hqr
        haveI : Fact q.Prime := ⟨hq⟩
        haveI : IsCyclic (H ⧸ B) := hQ_cyc
        ext x
        rw [mem_iff_pow_card_eq_one_of_isCyclic (Cq : Subgroup (H ⧸ B)),
          mem_iff_pow_card_eq_one_of_isCyclic (Cr : Subgroup (H ⧸ B)),
          Cq.card_eq_multiplicity, Cr.card_eq_multiplicity]
      rcases Finset.mem_insert.mp hq_mem with hq1 | hq2
      · exact hCq_not (hEq p₁ hp₁ Cp₁ hq1 ▸ h1)
      · exact hCq_not (hEq p₂ hp₂ Cp₂ (Finset.mem_singleton.mp hq2) ▸ h2)
    have h3_top : G₃.map π = ⊤ := by
      have h13 : G₁.map π ⊔ G₃.map π = ⊤ := by
        rw [← Subgroup.map_sup, hpair.2.1, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective B)]
      have h23 : G₂.map π ⊔ G₃.map π = ⊤ := by
        rw [← Subgroup.map_sup, hpair.2.2.2.1, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective B)]
      exact htop_of_p1_p2 (G₃.map π)
        (((sylow_le_sup_iff_of_isCyclic hp₁ hQ_cyc Cp₁ (G₂.map π) (G₃.map π)).mp (h23 ▸ le_top)).resolve_left hCp₁_not2)
        (((sylow_le_sup_iff_of_isCyclic hp₂ hQ_cyc Cp₂ (G₁.map π) (G₃.map π)).mp (h13 ▸ le_top)).resolve_left hCp₂_not1)
    have h4_top : G₄.map π = ⊤ := by
      have h14 : G₁.map π ⊔ G₄.map π = ⊤ := by
        rw [← Subgroup.map_sup, hpair.2.2.1, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective B)]
      have h24 : G₂.map π ⊔ G₄.map π = ⊤ := by
        rw [← Subgroup.map_sup, hpair.2.2.2.2.1, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective B)]
      exact htop_of_p1_p2 (G₄.map π)
        (((sylow_le_sup_iff_of_isCyclic hp₁ hQ_cyc Cp₁ (G₂.map π) (G₄.map π)).mp (h24 ▸ le_top)).resolve_left hCp₁_not2)
        (((sylow_le_sup_iff_of_isCyclic hp₂ hQ_cyc Cp₂ (G₁.map π) (G₄.map π)).mp (h14 ▸ le_top)).resolve_left hCp₂_not1)
    -- Now rule out both branches of `hcases`!
    rcases hcases with (h3_ne | h4_ne) | ⟨q, hq, Cq, hq_dvd, hmix⟩
    · exact h3_ne h3_top
    · exact h4_ne h4_top
    · -- Any mixed prime `q` has `Cq ≤ (G₁ ⊓ G₂).map π ≤ G₁.map π` AND `≤ G₂.map π`,
      -- contradicting `q ∈ {p₁, p₂}` (since `Cp₁ ≰ G₂.map π` and `Cp₂ ≰ G₁.map π`)!
      have hq_mem : q ∈ (Nat.card (H ⧸ B)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hq_dvd, Nat.card_pos.ne'⟩
      rw [hpf_eq] at hq_mem
      have hCq_12 : (Cq : Subgroup (H ⧸ B)) ≤ (G₁ ⊓ G₂).map π := by
        rcases hmix with h | h
        · exact h.2.2.1
        · exact h.2.2.1
      have hCq_1 : (Cq : Subgroup (H ⧸ B)) ≤ G₁.map π := hCq_12.trans (Subgroup.map_mono inf_le_left)
      have hCq_2 : (Cq : Subgroup (H ⧸ B)) ≤ G₂.map π := hCq_12.trans (Subgroup.map_mono inf_le_right)
      have hEq : ∀ (r : ℕ) (hr : r.Prime) (Cr : Sylow r (H ⧸ B)), q = r →
          (Cq : Subgroup (H ⧸ B)) = (Cr : Subgroup (H ⧸ B)) := by
        intro r hr Cr hqr; subst hqr
        haveI : Fact q.Prime := ⟨hq⟩
        haveI : IsCyclic (H ⧸ B) := hQ_cyc
        ext x
        rw [mem_iff_pow_card_eq_one_of_isCyclic (Cq : Subgroup (H ⧸ B)),
          mem_iff_pow_card_eq_one_of_isCyclic (Cr : Subgroup (H ⧸ B)),
          Cq.card_eq_multiplicity, Cr.card_eq_multiplicity]
      rcases Finset.mem_insert.mp hq_mem with hq1 | hq2
      · exact hCp₁_not2 (hEq p₁ hp₁ Cp₁ hq1 ▸ hCq_2)
      · exact hCp₂_not1 (hEq p₂ hp₂ Cp₂ (Finset.mem_singleton.mp hq2) ▸ hCq_1)

end InfoTheory.PaperProofs.IngletonOddOrderGroups

open Lean InfoTheory.PaperProofs.IngletonOddOrderGroups in
run_cmd do
  for decl in [``thm_affine_a, ``thm_affine_b, ``thm_affine_c, ``thm_affine_c_23,
      ``affine_complement_hypotheses, ``affine_multiplier_fixed_point_free,
      ``thm_ab_by_cyc_a, ``thm_ab_by_cyc_b] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
