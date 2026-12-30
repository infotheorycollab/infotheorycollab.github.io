import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.TwoEngel
import Lean.Util.CollectAxioms

/-!
# Section V (Main): Theorem 8 — Obstructions for Odd-Order 2-Engel and Exponent-3 Groups

Formalizes:
- `secondCenter`: the second center `Z₂(G) = {g : G | ∀ x, ⁅g, x⁆ ∈ Z(G)}` and its
  monotonicity under subgroups and quotients.
- `thm_2engel_a` (**Theorem 8(a)**): rigid parameters `(r, b, t, e)`, exponent `3`,
  `[G : Z₂] = 3^{3r}`, `Z = γ₃ ≅ C₃^t`, `Z₂ = G'`, `|G| = 3^{3r+3b+t}`, `r - e = 2b + 1`,
  `e + t ≤ r`, `r ≤ b * t`, totally symmetric zero-radical spanning trilinear map
  `B : (𝔽₃^r)³ → 𝔽₃^t` of contraction rank `b`, and
  `Nonempty (StandardGradedArtinianGorenstein4 (ZMod 3) (r + t) (2 * b))`.
- `thm_2engel_b`, `thm_2engel_b_exp3` (**Theorem 8(b)**): every finite odd-order `2`-Engel
  (or exponent-`3`) group `H` with `|γ₃(H)| ≤ 9` satisfies the group Ingleton inequality.
- `thm_2engel_c`, `thm_2engel_c_exp3` (**Theorem 8(c)**): every finite odd-order `2`-Engel
  (or exponent-`3`) violator `H` has a minimal `2`-Engel `3`-group violator section `G`
  with `r + t ≥ 20`, `b ≥ 8`, `r ≥ 17`, `[H : Z₂(H)] ≥ 3^{51}`, and `|H| ≥ 3^{78}`
  (given `PaajanenInput` and `GreenMacaulayInput`).
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped commutatorElement BigOperators

/-! ### Second center `Z₂(G)` and monotonicity under sections -/

/-- The second center `Z₂(G) = {g : G | ∀ x : G, ⁅g, x⁆ ∈ Subgroup.center G}`. -/
def secondCenter (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | ∀ x : G, ⁅g, x⁆ ∈ Subgroup.center G}
  one_mem' := fun x => by simp
  mul_mem' := fun {a b} ha hb x => by
    have hbx : a * ⁅b, x⁆ = ⁅b, x⁆ * a := Subgroup.mem_center_iff.mp (hb x) a
    have hmul : ⁅a * b, x⁆ = ⁅b, x⁆ * ⁅a, x⁆ := by
      calc ⁅a * b, x⁆ = a * ⁅b, x⁆ * a⁻¹ * ⁅a, x⁆ := by simp only [commutatorElement_def]; group
        _ = (⁅b, x⁆ * a) * a⁻¹ * ⁅a, x⁆ := by rw [hbx]
        _ = ⁅b, x⁆ * ⁅a, x⁆ := by group
    rw [hmul]
    exact (Subgroup.center G).mul_mem (hb x) (ha x)
  inv_mem' := fun {a} ha x => by
    have hc := Subgroup.mem_center_iff.mp (ha x) a
    have hinv : ⁅a⁻¹, x⁆ = ⁅a, x⁆⁻¹ := by
      have ha_eq : a = ⁅a, x⁆ * a * ⁅a, x⁆⁻¹ := by
        calc a = (a * ⁅a, x⁆) * ⁅a, x⁆⁻¹ := by group
          _ = (⁅a, x⁆ * a) * ⁅a, x⁆⁻¹ := by rw [hc]
      calc ⁅a⁻¹, x⁆ = a⁻¹ * ⁅a, x⁆⁻¹ * a := by simp only [commutatorElement_def]; group
        _ = a⁻¹ * ⁅a, x⁆⁻¹ * (⁅a, x⁆ * a * ⁅a, x⁆⁻¹) := congrArg (fun t => a⁻¹ * ⁅a, x⁆⁻¹ * t) ha_eq
        _ = ⁅a, x⁆⁻¹ := by group
    rw [hinv]
    exact (Subgroup.center G).inv_mem (ha x)

instance secondCenter_normal (G : Type*) [Group G] : (secondCenter G).Normal where
  conj_mem := fun a ha g x => by
    have hconj : ⁅g * a * g⁻¹, x⁆ = g * ⁅a, g⁻¹ * x * g⁆ * g⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [hconj]
    have hc : g * ⁅a, g⁻¹ * x * g⁆ = ⁅a, g⁻¹ * x * g⁆ * g :=
      Subgroup.mem_center_iff.mp (ha (g⁻¹ * x * g)) g
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact ha (g⁻¹ * x * g)

lemma center_le_secondCenter (G : Type*) [Group G] : Subgroup.center G ≤ secondCenter G := by
  intro z hz x
  have h1 : ⁅z, x⁆ = 1 := by
    have hc : x * z = z * x := Subgroup.mem_center_iff.mp hz x
    simp only [commutatorElement_def]
    calc z * x * z⁻¹ * x⁻¹ = (x * z) * z⁻¹ * x⁻¹ := by rw [hc]
      _ = 1 := by group
  rw [h1]; exact (Subgroup.center G).one_mem

lemma secondCenter_index_le_of_subgroup {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    (secondCenter K).index ≤ (secondCenter G).index := by
  -- `(secondCenter G).subgroupOf K ≤ secondCenter K`!
  have hle : (secondCenter G).subgroupOf K ≤ secondCenter K := by
    intro k hk x
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hc : y.1 * ⁅k.1, x.1⁆ = ⁅k.1, x.1⁆ * y.1 := Subgroup.mem_center_iff.mp (hk x.1) y.1
    exact hc
  -- Hence `[K : secondCenter K] ≤ [K : (secondCenter G).subgroupOf K] ≤ [G : secondCenter G]`!
  have h1 : (secondCenter K).index ≤ ((secondCenter G).subgroupOf K).index := by
    have hdvd : (secondCenter K).index ∣ ((secondCenter G).subgroupOf K).index :=
      Subgroup.index_dvd_of_le hle
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdvd
  have h2 : ((secondCenter G).subgroupOf K).index ≤ (secondCenter G).index := by
    let φ : ↥K ⧸ (secondCenter G).subgroupOf K →* G ⧸ secondCenter G :=
      QuotientGroup.lift _ ((QuotientGroup.mk' (secondCenter G)).comp K.subtype)
        (fun x hx => (QuotientGroup.eq_one_iff _).mpr hx)
    have hinj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
      have hx : x.1 ∈ secondCenter G := (QuotientGroup.eq_one_iff _).mp hq
      exact (QuotientGroup.eq_one_iff _).mpr hx
    exact Nat.card_le_card_of_injective φ hinj
  exact h1.trans h2

lemma secondCenter_index_le_of_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    (secondCenter (G ⧸ N)).index ≤ (secondCenter G).index := by
  let π := QuotientGroup.mk' N
  have hle : secondCenter G ≤ (secondCenter (G ⧸ N)).comap π := by
    intro g hg q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    rw [Subgroup.mem_center_iff]
    intro r
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N r
    have hc : y * ⁅g, x⁆ = ⁅g, x⁆ * y := Subgroup.mem_center_iff.mp (hg x) y
    have hmap : π (y * ⁅g, x⁆) = π (⁅g, x⁆ * y) := congrArg π hc
    simpa only [map_mul, map_commutatorElement] using hmap
  let φ : G ⧸ secondCenter G →* (G ⧸ N) ⧸ secondCenter (G ⧸ N) :=
    QuotientGroup.lift (secondCenter G) ((QuotientGroup.mk' (secondCenter (G ⧸ N))).comp π)
      (fun g hg => (QuotientGroup.eq_one_iff _).mpr (hle hg))
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N r
    exact ⟨QuotientGroup.mk' (secondCenter G) g, rfl⟩
  exact Nat.card_le_card_of_surjective φ hsurj

lemma gamma3_card_le_of_subgroup {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    Nat.card ↥((⊤ : Subgroup K).lowerCentralSeries 2) ≤
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) := by
  have hmap : ((⊤ : Subgroup K).lowerCentralSeries 2).map K.subtype ≤
      (⊤ : Subgroup G).lowerCentralSeries 2 := by
    have h1 : ((⊤ : Subgroup K).lowerCentralSeries 1).map K.subtype ≤
        (⊤ : Subgroup G).lowerCentralSeries 1 := by
      rw [Subgroup.top_lowerCentralSeries_one, Subgroup.top_lowerCentralSeries_one]
      change Subgroup.map K.subtype ⁅(⊤ : Subgroup K), ⊤⁆ ≤ ⁅(⊤ : Subgroup G), ⊤⁆
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono h1 le_top
  have hcard : Nat.card ↥((⊤ : Subgroup K).lowerCentralSeries 2) =
      Nat.card ↥(((⊤ : Subgroup K).lowerCentralSeries 2).map K.subtype) :=
    Nat.card_congr (Equiv.ofBijective
      (fun x : ↥((⊤ : Subgroup K).lowerCentralSeries 2) =>
        (⟨x.1.1, x.1, x.2, rfl⟩ : ↥(((⊤ : Subgroup K).lowerCentralSeries 2).map K.subtype)))
      ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(((⊤ : Subgroup K).lowerCentralSeries 2).map K.subtype) => z.1) h)),
       fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩⟩)
  rw [hcard]
  exact Subgroup.card_le_of_le hmap

lemma gamma3_card_le_of_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Nat.card ↥((⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 2) ≤
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) := by
  let π := QuotientGroup.mk' N
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hmap1 : ((⊤ : Subgroup G).lowerCentralSeries 1).map π =
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one, Subgroup.top_lowerCentralSeries_one]
    change Subgroup.map π ⁅(⊤ : Subgroup G), ⊤⁆ = ⁅(⊤ : Subgroup (G ⧸ N)), ⊤⁆
    rw [Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurj]
  have hmap2 : ((⊤ : Subgroup G).lowerCentralSeries 2).map π =
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 2 := by
    rw [show (⊤ : Subgroup G).lowerCentralSeries 2 = ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆ from rfl,
      show (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 2 = ⁅(⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 1, ⊤⁆ from rfl,
      Subgroup.map_commutator, hmap1, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurj]
  rw [← hmap2]
  exact Nat.card_le_card_of_surjective
    (fun x : ↥((⊤ : Subgroup G).lowerCentralSeries 2) =>
      (⟨π x.1, x.1, x.2, rfl⟩ : ↥(((⊤ : Subgroup G).lowerCentralSeries 2).map π)))
    (fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩)

/-! ### Exponent-3 subgroup property in 2-Engel groups -/

/-- In a `2`-Engel group, elements of order dividing `3` form a subgroup. -/
private lemma twoEngel_mul_cube_eq_one {G : Type*} [Group G] (h2E : IsTwoEngel G)
    {x y : G} (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) : (x * y) ^ 3 = 1 := by
  have hcx : ⁅y, x⁆ * x = x * ⁅y, x⁆ := by
    have h := h2E y x
    change ⁅y, x⁆ * x * ⁅y, x⁆⁻¹ * x⁻¹ = 1 at h
    calc ⁅y, x⁆ * x = (⁅y, x⁆ * x * ⁅y, x⁆⁻¹ * x⁻¹) * x * ⁅y, x⁆ := by group
      _ = 1 * x * ⁅y, x⁆ := by rw [h]
      _ = x * ⁅y, x⁆ := by group
  have hcy : ⁅y, x⁆ * y = y * ⁅y, x⁆ := by
    have h := h2E x y
    have hinv : ⁅x, y⁆ = ⁅y, x⁆⁻¹ := (commutatorElement_inv y x).symm
    change ⁅x, y⁆ * y * ⁅x, y⁆⁻¹ * y⁻¹ = 1 at h
    rw [hinv] at h
    have h1 : ⁅y, x⁆⁻¹ * y = y * ⁅y, x⁆⁻¹ := by
      calc ⁅y, x⁆⁻¹ * y = (⁅y, x⁆⁻¹ * y * (⁅y, x⁆⁻¹)⁻¹ * y⁻¹) * y * ⁅y, x⁆⁻¹ := by group
        _ = 1 * y * ⁅y, x⁆⁻¹ := by rw [h]
        _ = y * ⁅y, x⁆⁻¹ := by group
    calc ⁅y, x⁆ * y = ⁅y, x⁆ * (y * ⁅y, x⁆⁻¹) * ⁅y, x⁆ := by group
      _ = ⁅y, x⁆ * (⁅y, x⁆⁻¹ * y) * ⁅y, x⁆ := by rw [← h1]
      _ = y * ⁅y, x⁆ := by group
  have hyx : y * x = x * y * ⁅y, x⁆ := by
    calc y * x = (y * x * y⁻¹ * x⁻¹) * (x * y) := by group
      _ = ⁅y, x⁆ * x * y := by simp only [commutatorElement_def]; group
      _ = x * (⁅y, x⁆ * y) := by rw [hcx]; group
      _ = x * y * ⁅y, x⁆ := by rw [hcy]; group
  have hcomm3 : ⁅y, x⁆ ^ 3 = 1 := by
    have hconj : ∀ n : ℕ, y ^ n * x * (y ^ n)⁻¹ = x * ⁅y, x⁆ ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have h1 : y * x * y⁻¹ = x * ⁅y, x⁆ := by
          calc y * x * y⁻¹ = x * y * ⁅y, x⁆ * y⁻¹ := by rw [hyx]
            _ = x * (y * ⁅y, x⁆) * y⁻¹ := by group
            _ = x * (⁅y, x⁆ * y) * y⁻¹ := by rw [← hcy]
            _ = x * ⁅y, x⁆ := by group
        calc y ^ (n + 1) * x * (y ^ (n + 1))⁻¹
            = (y * y ^ n) * x * (y * y ^ n)⁻¹ := by rw [pow_succ']
          _ = y * (y ^ n * x * (y ^ n)⁻¹) * y⁻¹ := by group
          _ = y * (x * ⁅y, x⁆ ^ n) * y⁻¹ := by rw [ih]
          _ = (y * x * y⁻¹) * (y * ⁅y, x⁆ ^ n * y⁻¹) := by group
          _ = (x * ⁅y, x⁆) * ⁅y, x⁆ ^ n := by
              rw [h1]
              have hcy_n : y * ⁅y, x⁆ ^ n = ⁅y, x⁆ ^ n * y := Commute.pow_right hcy.symm n
              rw [hcy_n]; group
          _ = x * ⁅y, x⁆ ^ (n + 1) := by rw [pow_succ', mul_assoc]
    have h3 := hconj 3
    rw [hy, one_mul, inv_one, mul_one] at h3
    exact mul_left_cancel (h3.symm.trans (mul_one x).symm)
  have hpow3 : ∀ z : G, z ^ 3 = z * z * z := fun z => by simp [pow_succ, mul_assoc]
  calc (x * y) ^ 3 = x * y * x * y * x * y := by rw [hpow3]; group
    _ = x * (y * x) * y * x * y := by group
    _ = x * (x * y * ⁅y, x⁆) * y * x * y := by rw [hyx]
    _ = x * x * y * (⁅y, x⁆ * y) * x * y := by group
    _ = x * x * y * (y * ⁅y, x⁆) * x * y := by rw [hcy]
    _ = x * x * y * y * (⁅y, x⁆ * x) * y := by group
    _ = x * x * y * y * (x * ⁅y, x⁆) * y := by rw [hcx]
    _ = x * x * y * (y * x) * (⁅y, x⁆ * y) := by group
    _ = x * x * y * (x * y * ⁅y, x⁆) * (y * ⁅y, x⁆) := by rw [hyx, hcy]
    _ = x * x * (y * x) * y * (⁅y, x⁆ * y) * ⁅y, x⁆ := by group
    _ = x * x * (x * y * ⁅y, x⁆) * y * (y * ⁅y, x⁆) * ⁅y, x⁆ := by rw [hyx, hcy]
    _ = (x * x * x) * y * (⁅y, x⁆ * y) * y * ⁅y, x⁆ * ⁅y, x⁆ := by group
    _ = (x * x * x) * y * (y * ⁅y, x⁆) * y * ⁅y, x⁆ * ⁅y, x⁆ := by rw [hcy]
    _ = (x * x * x) * y * y * (⁅y, x⁆ * y) * ⁅y, x⁆ * ⁅y, x⁆ := by group
    _ = (x * x * x) * y * y * (y * ⁅y, x⁆) * ⁅y, x⁆ * ⁅y, x⁆ := by rw [hcy]
    _ = x ^ 3 * y ^ 3 * ⁅y, x⁆ ^ 3 := by rw [hpow3 x, hpow3 y, hpow3 ⁅y, x⁆]; group
    _ = 1 := by rw [hx, hy, hcomm3, mul_one, mul_one]

private lemma twoEngel_exp3_of_gen {G : Type*} [Group G] (h2E : IsTwoEngel G)
    (S : Set G) (hgen : Subgroup.closure S = ⊤) (hS : ∀ s ∈ S, s ^ 3 = 1) :
    ∀ g : G, g ^ 3 = 1 := by
  let E : Subgroup G :=
    { carrier := {g : G | g ^ 3 = 1}
      one_mem' := one_pow 3
      mul_mem' := fun ha hb => twoEngel_mul_cube_eq_one h2E ha hb
      inv_mem' := fun ha => by show _⁻¹ ^ 3 = 1; rw [inv_pow, ha, inv_one] }
  have hle : (⊤ : Subgroup G) ≤ E := by
    rw [← hgen, Subgroup.closure_le]
    exact hS
  intro g; exact hle (Subgroup.mem_top g)

/-! ### `ZMod 3`-vector space helper for elementary abelian 3-groups -/

private def zmod3Module {A : Type*} [AddCommGroup A] (h3 : ∀ a : A, 3 • a = 0) :
    Module (ZMod 3) A where
  smul := fun c a => c.val • a
  one_smul := fun a => by change (1 : ZMod 3).val • a = a; rw [ZMod.val_one, one_smul]
  mul_smul := fun c₁ c₂ a => by
    change (c₁ * c₂).val • a = c₁.val • (c₂.val • a)
    rw [ZMod.val_mul]
    have hq := Nat.div_add_mod (c₁.val * c₂.val) 3
    calc ((c₁.val * c₂.val) % 3) • a
        = (3 * ((c₁.val * c₂.val) / 3) + (c₁.val * c₂.val) % 3) • a := by
          rw [add_smul, mul_comm 3, mul_smul, h3 a, smul_zero, zero_add]
      _ = (c₁.val * c₂.val) • a := by rw [hq]
      _ = c₁.val • (c₂.val • a) := mul_smul _ _ _
  smul_zero := fun c => nsmul_zero c.val
  smul_add := fun c a b => nsmul_add a b c.val
  add_smul := fun c₁ c₂ a => by
    change (c₁ + c₂).val • a = c₁.val • a + c₂.val • a
    rw [ZMod.val_add]
    have hq := Nat.div_add_mod (c₁.val + c₂.val) 3
    calc ((c₁.val + c₂.val) % 3) • a
        = (3 * ((c₁.val + c₂.val) / 3) + (c₁.val + c₂.val) % 3) • a := by
          rw [add_smul, mul_comm 3, mul_smul, h3 a, smul_zero, zero_add]
      _ = (c₁.val + c₂.val) • a := by rw [hq]
      _ = c₁.val • a + c₂.val • a := add_smul _ _ _
  zero_smul := fun a => by change (0 : ZMod 3).val • a = 0; simp

private lemma card_eq_three_pow_finrank {A : Type*} [AddCommGroup A] [Finite A]
    [Module (ZMod 3) A] :
    Nat.card A = 3 ^ Module.finrank (ZMod 3) A := by
  letI : Fintype A := Fintype.ofFinite A
  have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := A)
  rw [ZMod.card, ← Nat.card_eq_fintype_card] at h
  exact h

/-! ### Pure `ZMod 3`-linear algebra: four subspaces + alternating trilinear map -/

set_option maxHeartbeats 1200000 in
/-- Given finite-dimensional `F`-vector spaces `V, W`, an alternating trilinear map
    `T : V →ₗ[F] V →ₗ[F] V →ₗ[F] W` with zero radical and spanning image, and four subspaces
    `U₁, U₂, U₃, U₄ ≤ V` such that `T` vanishes on each `Uᵢ³`, every active pair satisfies
    `Uᵢ ⊔ Uⱼ = ⊤`, and every triple with an active pair `{i, j}` satisfies `(Uᵢ ⊓ Uⱼ) ⊔ Uₖ = ⊤`:
    there exists `r > 0` with `finrank V = 3 * r`, `finrank Uᵢ = 2 * r`,
    `finrank (Uᵢ ⊓ Uⱼ) = r`, `Uᵢ ⊓ Uⱼ ⊓ Uₖ = ⊥`, a linear isomorphism `V ≃ₗ L × L × L`
    (`L := V ⧸ U₄`), and a totally symmetric zero-radical spanning trilinear map `B : L³ → W`
    whose contraction rank `b` satisfies `0 < b` and `r ≤ b * finrank W`. -/
private lemma four_subspace_trilinear_coords
    {F V W : Type} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
    (hW_nt : Nontrivial W)
    (T : V →ₗ[F] V →ₗ[F] V →ₗ[F] W)
    (hT_alt12 : ∀ x z : V, T x x z = 0)
    (hT_alt23 : ∀ x y : V, T x y y = 0)
    (hT_rad : ∀ x : V, (∀ y z : V, T x y z = 0) → x = 0)
    (hT_span : ∀ w : W, w ∈ Submodule.span F {z | ∃ x y u : V, T x y u = z})
    (U₁ U₂ U₃ U₄ : Submodule F V)
    (hT1 : ∀ x ∈ U₁, ∀ y ∈ U₁, ∀ z ∈ U₁, T x y z = 0)
    (hT2 : ∀ x ∈ U₂, ∀ y ∈ U₂, ∀ z ∈ U₂, T x y z = 0)
    (hT3 : ∀ x ∈ U₃, ∀ y ∈ U₃, ∀ z ∈ U₃, T x y z = 0)
    (hT4 : ∀ x ∈ U₄, ∀ y ∈ U₄, ∀ z ∈ U₄, T x y z = 0)
    (hsup12 : U₁ ⊔ U₂ = ⊤) (hsup13 : U₁ ⊔ U₃ = ⊤) (hsup14 : U₁ ⊔ U₄ = ⊤)
    (hsup23 : U₂ ⊔ U₃ = ⊤) (hsup24 : U₂ ⊔ U₄ = ⊤)
    (htri123 : (U₁ ⊓ U₂) ⊔ U₃ = ⊤) (htri124 : (U₁ ⊓ U₂) ⊔ U₄ = ⊤)
    (htri134 : (U₁ ⊓ U₃) ⊔ U₄ = ⊤) (htri234 : (U₂ ⊓ U₃) ⊔ U₄ = ⊤) :
    let L := V ⧸ U₄
    let r := Module.finrank F L
    0 < r ∧
    Module.finrank F V = 3 * r ∧
    Module.finrank F ↥U₁ = 2 * r ∧ Module.finrank F ↥U₂ = 2 * r ∧
    Module.finrank F ↥U₃ = 2 * r ∧ Module.finrank F ↥U₄ = 2 * r ∧
    Module.finrank F ↥(U₁ ⊓ U₂) = r ∧ Module.finrank F ↥(U₁ ⊓ U₃) = r ∧
    Module.finrank F ↥(U₁ ⊓ U₄) = r ∧ Module.finrank F ↥(U₂ ⊓ U₃) = r ∧
    Module.finrank F ↥(U₂ ⊓ U₄) = r ∧ Module.finrank F ↥(U₃ ⊓ U₄) = r ∧
    (U₁ ⊓ U₂) ⊓ U₃ = ⊥ ∧ (U₁ ⊓ U₂) ⊓ U₄ = ⊥ ∧ (U₁ ⊓ U₃) ⊓ U₄ = ⊥ ∧ (U₂ ⊓ U₃) ⊓ U₄ = ⊥ ∧
    ∃ (B : L →ₗ[F] L →ₗ[F] L →ₗ[F] W) (eV : V ≃ₗ[F] L × L × L),
      (∀ v : V, (eV v).2.2 = 0 ↔ v ∈ U₁) ∧
      (∀ v : V, (eV v).2.1 = 0 ↔ v ∈ U₂) ∧
      (∀ v : V, (eV v).1 = 0 ↔ v ∈ U₃) ∧
      (∀ v : V, (eV v).1 + (eV v).2.1 + (eV v).2.2 = 0 ↔ v ∈ U₄) ∧
      (∀ x y z : V,
        let a := eV x; let b := eV y; let c := eV z
        T x y z =
          B a.1 b.2.1 c.2.2 - B a.1 b.2.2 c.2.1 -
          B a.2.1 b.1 c.2.2 + B a.2.1 b.2.2 c.1 +
          B a.2.2 b.1 c.2.1 - B a.2.2 b.2.1 c.1) ∧
      (∀ x y z, B x y z = B y x z) ∧
      (∀ x y z, B x y z = B x z y) ∧
      (∀ x : L, (∀ y z : L, B x y z = 0) → x = 0) ∧
      (∀ w : W, w ∈ Submodule.span F {z | ∃ x y u : L, B x y u = z}) ∧
      let b := Module.finrank F (Submodule.span F {f : L →ₗ[F] W | ∃ x y : L, B x y = f})
      0 < b ∧ r ≤ b * Module.finrank F W := by
  classical
  -- Step 1: Alternation signs of `T`!
  have hT_swap12 : ∀ x y z, T y x z = -T x y z := fun x y z => by
    have h0 := hT_alt12 (x + y) z
    simp only [map_add, LinearMap.add_apply, hT_alt12 x z, hT_alt12 y z, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hT_swap23 : ∀ x y z, T x z y = -T x y z := fun x y z => by
    have h0 := hT_alt23 x (y + z)
    simp only [map_add, LinearMap.add_apply, hT_alt23 x y, hT_alt23 x z, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hT_swap13 : ∀ x y z, T z y x = -T x y z := fun x y z => by
    rw [hT_swap12 y z x, hT_swap23 y x z, hT_swap12 x y z, neg_neg]
  -- Step 2: Triple intersection lemma: if `A, B, C ≤ V` with `T|_{A³}=T|_{B³}=T|_{C³}=0`,
  -- `A ⊔ B = ⊤`, and `(A ⊓ B) ⊔ C = ⊤`, then `A ⊓ B ⊓ C = ⊥` and
  -- `finrank A + finrank B + finrank C = 2 * finrank V`!
  have htriple_bot : ∀ (A B C : Submodule F V),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, T x y z = 0) →
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, T x y z = 0) →
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, T x y z = 0) →
      A ⊔ B = ⊤ → (A ⊓ B) ⊔ C = ⊤ →
      (A ⊓ B) ⊓ C = ⊥ ∧
      Module.finrank F ↥A + Module.finrank F ↥B + Module.finrank F ↥C = 2 * Module.finrank F V := by
    intro A B C hTA hTB hTC hAB hABC
    set D := (A ⊓ B) ⊓ C
    -- First show `V = (A ⊓ B) + (A ⊓ C) + (B ⊓ C)`!
    -- Indeed, for any `v : V`, write `v = u + c` (`u ∈ A ⊓ B`, `c ∈ C`).
    -- Write `c = a + b` (`a ∈ A`, `b ∈ B`)? No, `c` might not decompose inside `C` unless we use
    -- `(A ⊓ C) + (B ⊓ C)`! Wait: since `(A ⊓ B) ⊔ C = ⊤`, we have:
    -- `A ⊔ C = ⊤` (since `A ⊓ B ≤ A`) and `B ⊔ C = ⊤`!
    -- For any `a ∈ A`, write `a = u + c` (`u ∈ A ⊓ B`, `c ∈ C`); then `c = a - u ∈ A ⊓ C`!
    -- Thus `A = (A ⊓ B) ⊔ (A ⊓ C)`! Symmetrically `B = (A ⊓ B) ⊔ (B ⊓ C)`!
    -- Hence `⊤ = A ⊔ B = (A ⊓ B) ⊔ (A ⊓ C) ⊔ (B ⊓ C)`!!
    have hV_span : ((A ⊓ B) ⊔ (A ⊓ C)) ⊔ (B ⊓ C) = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv_AB : v ∈ A ⊔ B := hAB ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hv_AB with ⟨a, ha, b, hb, rfl⟩
      have ha_ABC : a ∈ (A ⊓ B) ⊔ C := hABC ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp ha_ABC with ⟨u₁, hu₁, c₁, hc₁, rfl⟩
      have hc₁_A : c₁ ∈ A := by
        have : c₁ = (u₁ + c₁) - u₁ := by abel
        rw [this]; exact A.sub_mem ha hu₁.1
      have hb_ABC : b ∈ (A ⊓ B) ⊔ C := hABC ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hb_ABC with ⟨u₂, hu₂, c₂, hc₂, rfl⟩
      have hc₂_B : c₂ ∈ B := by
        have : c₂ = (u₂ + c₂) - u₂ := by abel
        rw [this]; exact B.sub_mem hb hu₂.2
      have h1 : u₁ + c₁ ∈ (A ⊓ B) ⊔ (A ⊓ C) :=
        Submodule.add_mem _ (Submodule.mem_sup_left hu₁) (Submodule.mem_sup_right ⟨hc₁_A, hc₁⟩)
      have h2 : u₂ + c₂ ∈ ((A ⊓ B) ⊔ (A ⊓ C)) ⊔ (B ⊓ C) :=
        Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hu₂))
          (Submodule.mem_sup_right ⟨hc₂_B, hc₂⟩)
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1) h2
    -- Now for any `d ∈ D = A ⊓ B ⊓ C`, `T d y z = 0` for all `y, z ∈ (A ⊓ B) ∪ (A ⊓ C) ∪ (B ⊓ C)`
    -- because any two of `A ⊓ B, A ⊓ C, B ⊓ C` share one of `A, B, C` (which also contains `d`)!
    have hD_bot : D = ⊥ := by
      rw [eq_bot_iff]; intro d hd
      apply hT_rad d
      -- Show `∀ y z, T d y z = 0` using `hV_span`!
      have hpair : ∀ y ∈ (A ⊓ B : Set V) ∪ (A ⊓ C : Set V) ∪ (B ⊓ C : Set V),
          ∀ z ∈ (A ⊓ B : Set V) ∪ (A ⊓ C : Set V) ∪ (B ⊓ C : Set V), T d y z = 0 := by
        intro y hy z hz
        rcases hy with (hyAB | hyAC) | hyBC <;> rcases hz with (hzAB | hzAC) | hzBC
        · exact hTA d hd.1.1 y hyAB.1 z hzAB.1
        · exact hTA d hd.1.1 y hyAB.1 z hzAC.1
        · exact hTB d hd.1.2 y hyAB.2 z hzBC.1
        · exact hTA d hd.1.1 y hyAC.1 z hzAB.1
        · exact hTA d hd.1.1 y hyAC.1 z hzAC.1
        · exact hTC d hd.2 y hyAC.2 z hzBC.2
        · exact hTB d hd.1.2 y hyBC.1 z hzAB.2
        · exact hTC d hd.2 y hyBC.2 z hzAC.2
        · exact hTB d hd.1.2 y hyBC.1 z hzBC.1
      have hleft : ∀ y ∈ (A ⊓ B : Set V) ∪ (A ⊓ C : Set V) ∪ (B ⊓ C : Set V), ∀ z : V, T d y z = 0 := by
        intro y hy z
        have hz : z ∈ ((A ⊓ B) ⊔ (A ⊓ C)) ⊔ (B ⊓ C) := hV_span ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hz with ⟨w, hw, z₃, hz₃, rfl⟩
        rcases Submodule.mem_sup.mp hw with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
        simp only [map_add, hpair y hy z₁ (Or.inl (Or.inl hz₁)),
          hpair y hy z₂ (Or.inl (Or.inr hz₂)), hpair y hy z₃ (Or.inr hz₃), add_zero]
      intro y z
      have hy : y ∈ ((A ⊓ B) ⊔ (A ⊓ C)) ⊔ (B ⊓ C) := hV_span ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hy with ⟨w, hw, y₃, hy₃, rfl⟩
      rcases Submodule.mem_sup.mp hw with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      simp only [map_add, LinearMap.add_apply, hleft y₁ (Or.inl (Or.inl hy₁)) z,
        hleft y₂ (Or.inl (Or.inr hy₂)) z, hleft y₃ (Or.inr hy₃) z, add_zero]
    -- Compute `finrank A + finrank B + finrank C = 2 * finrank V`:
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hAB, finrank_top] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) C
    rw [hABC, finrank_top] at h2
    have hD0 : Module.finrank F ↥((A ⊓ B) ⊓ C) = 0 := by rw [show (A ⊓ B) ⊓ C = ⊥ from hD_bot]; exact finrank_bot F V
    rw [hD0, add_zero] at h2
    exact ⟨hD_bot, by linarith⟩
  -- Apply `htriple_bot` to all 4 triples!
  obtain ⟨hD123, hdim123⟩ := htriple_bot U₁ U₂ U₃ hT1 hT2 hT3 hsup12 htri123
  obtain ⟨hD124, hdim124⟩ := htriple_bot U₁ U₂ U₄ hT1 hT2 hT4 hsup12 htri124
  obtain ⟨hD134, hdim134⟩ := htriple_bot U₁ U₃ U₄ hT1 hT3 hT4 hsup13 htri134
  obtain ⟨hD234, hdim234⟩ := htriple_bot U₂ U₃ U₄ hT2 hT3 hT4 hsup23 htri234
  -- Solve the 4 linear equations for `finrank Uᵢ` and `finrank V`!
  set L := V ⧸ U₄
  set r := Module.finrank F L
  have hr_eq : r + Module.finrank F ↥U₄ = Module.finrank F V := by
    have h := Submodule.finrank_quotient_add_finrank U₄; exact h
  have hdimV : Module.finrank F V = 3 * r := by omega
  have hdimU1 : Module.finrank F ↥U₁ = 2 * r := by omega
  have hdimU2 : Module.finrank F ↥U₂ = 2 * r := by omega
  have hdimU3 : Module.finrank F ↥U₃ = 2 * r := by omega
  have hdimU4 : Module.finrank F ↥U₄ = 2 * r := by omega
  -- `r > 0` since `W` is nontrivial and `T` has spanning image (so `V` is nontrivial)!
  have hr_pos : 0 < r := by
    by_contra h0; push Not at h0
    have hV0 : Module.finrank F V = 0 := by omega
    have hVsub : Subsingleton V := Module.finrank_zero_iff.mp hV0
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hw_span := hT_span w
    have hset0 : {z : W | ∃ x y u : V, T x y u = z} ⊆ {0} := by
      rintro z ⟨x, y, u, rfl⟩
      rw [Set.mem_singleton_iff, Subsingleton.elim x 0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    have hw0 : w ∈ Submodule.span F ({0} : Set W) := Submodule.span_mono hset0 hw_span
    rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hw0
    exact hw hw0
  -- Pairwise intersections all have dimension `r`!
  have hdim12 : Module.finrank F ↥(U₁ ⊓ U₂) = r := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂; rw [hsup12, finrank_top] at this; omega
  have hdim13 : Module.finrank F ↥(U₁ ⊓ U₃) = r := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₃; rw [hsup13, finrank_top] at this; omega
  have hdim14 : Module.finrank F ↥(U₁ ⊓ U₄) = r := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₄; rw [hsup14, finrank_top] at this; omega
  have hdim23 : Module.finrank F ↥(U₂ ⊓ U₃) = r := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U₂ U₃; rw [hsup23, finrank_top] at this; omega
  have hdim24 : Module.finrank F ↥(U₂ ⊓ U₄) = r := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U₂ U₄; rw [hsup24, finrank_top] at this; omega
  have hdim34 : Module.finrank F ↥(U₃ ⊓ U₄) = r := by
    -- `(U₁ ⊓ U₃) ⊔ U₄ = ⊤ ⇒ U₃ ⊔ U₄ = ⊤`!
    have hsup34 : U₃ ⊔ U₄ = ⊤ := eq_top_iff.mpr (htri134 ▸ sup_le_sup_right inf_le_right U₄)
    have := Submodule.finrank_sup_add_finrank_inf_eq U₃ U₄; rw [hsup34, finrank_top] at this; omega
  -- Step 3: Direct sum `V = (U₁ ⊓ U₂) ⊕ (U₁ ⊓ U₃) ⊕ (U₂ ⊓ U₃)` and identification with `L × L × L`!
  -- Set `X₁ := U₁ ⊓ U₂`, `X₂ := U₁ ⊓ U₃`, `X₃ := U₂ ⊓ U₃`, so `U₁ = {z = 0}`, `U₂ = {y = 0}`, `U₃ = {x = 0}`!
  let X₁ := U₁ ⊓ U₂
  let X₂ := U₁ ⊓ U₃
  let X₃ := U₂ ⊓ U₃
  have hmk_bij : ∀ (X : Submodule F V), X ⊓ U₄ = ⊥ → Module.finrank F ↥X = r →
      Function.Bijective (U₄.mkQ.comp X.subtype) := by
    intro X hinf hdimX
    have hinj : Function.Injective (U₄.mkQ.comp X.subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hx4 : x.1 ∈ U₄ := (Submodule.Quotient.mk_eq_zero U₄).mp hx
      have hbot : x.1 ∈ (⊥ : Submodule F V) := hinf ▸ ⟨x.2, hx4⟩
      exact Subtype.ext hbot
    exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimX |>.mp hinj⟩
  let e1 : ↥X₁ ≃ₗ[F] L := LinearEquiv.ofBijective (U₄.mkQ.comp X₁.subtype) (hmk_bij X₁ hD124 hdim12)
  let e2 : ↥X₂ ≃ₗ[F] L := LinearEquiv.ofBijective (U₄.mkQ.comp X₂.subtype) (hmk_bij X₂ hD134 hdim13)
  let e3 : ↥X₃ ≃ₗ[F] L := LinearEquiv.ofBijective (U₄.mkQ.comp X₃.subtype) (hmk_bij X₃ hD234 hdim23)
  let ι1 : L →ₗ[F] V := X₁.subtype.comp e1.symm.toLinearMap
  let ι2 : L →ₗ[F] V := X₂.subtype.comp e2.symm.toLinearMap
  let ι3 : L →ₗ[F] V := X₃.subtype.comp e3.symm.toLinearMap
  have hι1_mem : ∀ x : L, ι1 x ∈ U₁ ⊓ U₂ := fun x => (e1.symm x).2
  have hι2_mem : ∀ y : L, ι2 y ∈ U₁ ⊓ U₃ := fun y => (e2.symm y).2
  have hι3_mem : ∀ z : L, ι3 z ∈ U₂ ⊓ U₃ := fun z => (e3.symm z).2
  have hι1_mkQ : ∀ x : L, U₄.mkQ (ι1 x) = x := fun x => e1.apply_symm_apply x
  have hι2_mkQ : ∀ y : L, U₄.mkQ (ι2 y) = y := fun y => e2.apply_symm_apply y
  have hι3_mkQ : ∀ z : L, U₄.mkQ (ι3 z) = z := fun z => e3.apply_symm_apply z
  let Φ : (L × L × L) →ₗ[F] V :=
    { toFun := fun p => ι1 p.1 + ι2 p.2.1 + ι3 p.2.2
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, y, z⟩ hxyz
    change ι1 x + ι2 y + ι3 z = 0 at hxyz
    have hz_U1 : ι3 z ∈ U₁ := by
      have heq : ι3 z = -(ι1 x + ι2 y) := eq_neg_of_add_eq_zero_right hxyz
      rw [heq]; exact U₁.neg_mem (U₁.add_mem (hι1_mem x).1 (hι2_mem y).1)
    have hz0_V : ι3 z = 0 := by
      have : ι3 z ∈ (U₁ ⊓ U₂) ⊓ U₃ := ⟨⟨hz_U1, (hι3_mem z).1⟩, (hι3_mem z).2⟩
      rwa [hD123, Submodule.mem_bot] at this
    have hz0 : z = 0 := by rw [← hι3_mkQ z, hz0_V, map_zero]
    have hy_U2 : ι2 y ∈ U₂ := by
      rw [hz0, map_zero, add_zero] at hxyz
      have heq : ι2 y = -ι1 x := eq_neg_of_add_eq_zero_right hxyz
      rw [heq]; exact U₂.neg_mem (hι1_mem x).2
    have hy0_V : ι2 y = 0 := by
      have : ι2 y ∈ (U₁ ⊓ U₂) ⊓ U₃ := ⟨⟨(hι2_mem y).1, hy_U2⟩, (hι2_mem y).2⟩
      rwa [hD123, Submodule.mem_bot] at this
    have hy0 : y = 0 := by rw [← hι2_mkQ y, hy0_V, map_zero]
    rw [hy0, hz0, map_zero, map_zero, add_zero, add_zero] at hxyz
    have hx0 : x = 0 := by rw [← hι1_mkQ x, hxyz, map_zero]
    exact Prod.ext hx0 (Prod.ext hy0 hz0)
  have hdim_prod : Module.finrank F (L × L × L) = Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_prod, hdimV]; ring
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_prod |>.mp hΦ_inj⟩
  let eV : V ≃ₗ[F] L × L × L := (LinearEquiv.ofBijective Φ hΦ_bij).symm
  have heV_apply : ∀ v : V, ι1 (eV v).1 + ι2 (eV v).2.1 + ι3 (eV v).2.2 = v := fun v =>
    (LinearEquiv.ofBijective Φ hΦ_bij).apply_symm_apply v
  -- Coordinate characterizations of `U₁, U₂, U₃, U₄`!
  have hU1_iff : ∀ v : V, (eV v).2.2 = 0 ↔ v ∈ U₁ := fun v => by
    constructor
    · intro h0
      rw [← heV_apply v, h0, map_zero, add_zero]
      exact U₁.add_mem (hι1_mem _).1 (hι2_mem _).1
    · intro hv1
      have hz1 : ι3 (eV v).2.2 ∈ U₁ := by
        have heq : ι3 (eV v).2.2 = v - (ι1 (eV v).1 + ι2 (eV v).2.1) := by
          have hv := heV_apply v
          change ι1 (eV v).1 + ι2 (eV v).2.1 + ι3 (eV v).2.2 = v at hv
          calc ι3 (eV v).2.2 = (ι1 (eV v).1 + ι2 (eV v).2.1 + ι3 (eV v).2.2) - (ι1 (eV v).1 + ι2 (eV v).2.1) := by abel
            _ = v - (ι1 (eV v).1 + ι2 (eV v).2.1) := by rw [hv]
        rw [heq]; exact U₁.sub_mem hv1 (U₁.add_mem (hι1_mem _).1 (hι2_mem _).1)
      have hz0 : ι3 (eV v).2.2 = 0 := by
        have hmem : ι3 (eV v).2.2 ∈ (U₁ ⊓ U₂) ⊓ U₃ := ⟨⟨hz1, (hι3_mem _).1⟩, (hι3_mem _).2⟩
        rw [hD123] at hmem; exact hmem
      rw [← hι3_mkQ (eV v).2.2, hz0, map_zero]
  have hU2_iff : ∀ v : V, (eV v).2.1 = 0 ↔ v ∈ U₂ := fun v => by
    constructor
    · intro h0
      rw [← heV_apply v, h0, map_zero, add_zero]
      exact U₂.add_mem (hι1_mem _).2 (hι3_mem _).1
    · intro hv2
      have hy2 : ι2 (eV v).2.1 ∈ U₂ := by
        have heq : ι2 (eV v).2.1 = v - (ι1 (eV v).1 + ι3 (eV v).2.2) := by
          have hv := heV_apply v
          change ι1 (eV v).1 + ι2 (eV v).2.1 + ι3 (eV v).2.2 = v at hv
          calc ι2 (eV v).2.1 = (ι1 (eV v).1 + ι2 (eV v).2.1 + ι3 (eV v).2.2) - (ι1 (eV v).1 + ι3 (eV v).2.2) := by abel
            _ = v - (ι1 (eV v).1 + ι3 (eV v).2.2) := by rw [hv]
        rw [heq]; exact U₂.sub_mem hv2 (U₂.add_mem (hι1_mem _).2 (hι3_mem _).1)
      have hy0 : ι2 (eV v).2.1 = 0 := by
        have hmem : ι2 (eV v).2.1 ∈ (U₁ ⊓ U₂) ⊓ U₃ := ⟨⟨(hι2_mem _).1, hy2⟩, (hι2_mem _).2⟩
        rw [hD123] at hmem; exact hmem
      rw [← hι2_mkQ (eV v).2.1, hy0, map_zero]
  have hU3_iff : ∀ v : V, (eV v).1 = 0 ↔ v ∈ U₃ := fun v => by
    constructor
    · intro h0
      rw [← heV_apply v, h0, map_zero, zero_add]
      exact U₃.add_mem (hι2_mem _).2 (hι3_mem _).2
    · intro hv3
      have hx3 : ι1 (eV v).1 ∈ U₃ := by
        have heq : ι1 (eV v).1 = v - (ι2 (eV v).2.1 + ι3 (eV v).2.2) := by
          have hv := heV_apply v
          change ι1 (eV v).1 + ι2 (eV v).2.1 + ι3 (eV v).2.2 = v at hv
          calc ι1 (eV v).1 = (ι1 (eV v).1 + ι2 (eV v).2.1 + ι3 (eV v).2.2) - (ι2 (eV v).2.1 + ι3 (eV v).2.2) := by abel
            _ = v - (ι2 (eV v).2.1 + ι3 (eV v).2.2) := by rw [hv]
        rw [heq]; exact U₃.sub_mem hv3 (U₃.add_mem (hι2_mem _).2 (hι3_mem _).2)
      have hx0 : ι1 (eV v).1 = 0 := by
        have hmem : ι1 (eV v).1 ∈ (U₁ ⊓ U₂) ⊓ U₃ := ⟨⟨(hι1_mem _).1, (hι1_mem _).2⟩, hx3⟩
        rw [hD123] at hmem; exact hmem
      rw [← hι1_mkQ (eV v).1, hx0, map_zero]
  have hU4_iff : ∀ v : V, (eV v).1 + (eV v).2.1 + (eV v).2.2 = 0 ↔ v ∈ U₄ := fun v => by
    have hmk : U₄.mkQ v = (eV v).1 + (eV v).2.1 + (eV v).2.2 := by
      conv_lhs => rw [← heV_apply v]
      rw [map_add, map_add, hι1_mkQ, hι2_mkQ, hι3_mkQ]
    rw [← hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  -- Step 4: Define `B(x, y, z) := T (ι1 x) (ι2 y) (ι3 z)` and expand `T` in coordinates!
  let B : L →ₗ[F] L →ₗ[F] L →ₗ[F] W :=
    { toFun := fun x =>
        { toFun := fun y => (T (ι1 x) (ι2 y)).comp ι3
          map_add' := fun y₁ y₂ => by ext z; simp
          map_smul' := fun c y => by ext z; simp }
      map_add' := fun x₁ x₂ => by ext y z; simp
      map_smul' := fun c x => by ext y z; simp }
  -- Any triple of axis vectors with a repeated axis vanishes (since two axes lie in a common `Uᵢ`)!
  have hT_coord_raw : ∀ x y z : V,
      let a := eV x; let b := eV y; let c := eV z
      T x y z =
        B a.1 b.2.1 c.2.2 - B a.1 c.2.1 b.2.2 -
        B b.1 a.2.1 c.2.2 + B c.1 a.2.1 b.2.2 +
        B b.1 c.2.1 a.2.2 - B c.1 b.2.1 a.2.2 := by
    intro x y z
    dsimp only
    set a := eV x; set b := eV y; set c := eV z
    conv_lhs => rw [← heV_apply x, ← heV_apply y, ← heV_apply z]
    -- Helper vanishing facts on axis triples:
    have h11 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι1 u₂) (ι1 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι1_mem u₁).1 _ (hι1_mem u₂).1 _ (hι1_mem u₃).1
    have h112 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι1 u₂) (ι2 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι1_mem u₁).1 _ (hι1_mem u₂).1 _ (hι2_mem u₃).1
    have h113 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι1 u₂) (ι3 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT2 _ (hι1_mem u₁).2 _ (hι1_mem u₂).2 _ (hι3_mem u₃).1
    have h121 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι2 u₂) (ι1 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι1_mem u₁).1 _ (hι2_mem u₂).1 _ (hι1_mem u₃).1
    have h122 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι2 u₂) (ι2 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι1_mem u₁).1 _ (hι2_mem u₂).1 _ (hι2_mem u₃).1
    have h131 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι3 u₂) (ι1 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT2 _ (hι1_mem u₁).2 _ (hι3_mem u₂).1 _ (hι1_mem u₃).2
    have h133 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι3 u₂) (ι3 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT2 _ (hι1_mem u₁).2 _ (hι3_mem u₂).1 _ (hι3_mem u₃).1
    have h211 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι1 u₂) (ι1 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι2_mem u₁).1 _ (hι1_mem u₂).1 _ (hι1_mem u₃).1
    have h212 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι1 u₂) (ι2 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι2_mem u₁).1 _ (hι1_mem u₂).1 _ (hι2_mem u₃).1
    have h221 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι2 u₂) (ι1 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι2_mem u₁).1 _ (hι2_mem u₂).1 _ (hι1_mem u₃).1
    have h222 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι2 u₂) (ι2 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT1 _ (hι2_mem u₁).1 _ (hι2_mem u₂).1 _ (hι2_mem u₃).1
    have h223 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι2 u₂) (ι3 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT3 _ (hι2_mem u₁).2 _ (hι2_mem u₂).2 _ (hι3_mem u₃).2
    have h232 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι3 u₂) (ι2 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT3 _ (hι2_mem u₁).2 _ (hι3_mem u₂).2 _ (hι2_mem u₃).2
    have h233 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι3 u₂) (ι3 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT3 _ (hι2_mem u₁).2 _ (hι3_mem u₂).2 _ (hι3_mem u₃).2
    have h311 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι1 u₂) (ι1 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT2 _ (hι3_mem u₁).1 _ (hι1_mem u₂).2 _ (hι1_mem u₃).2
    have h313 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι1 u₂) (ι3 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT2 _ (hι3_mem u₁).1 _ (hι1_mem u₂).2 _ (hι3_mem u₃).1
    have h322 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι2 u₂) (ι2 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT3 _ (hι3_mem u₁).2 _ (hι2_mem u₂).2 _ (hι2_mem u₃).2
    have h323 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι2 u₂) (ι3 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT3 _ (hι3_mem u₁).2 _ (hι2_mem u₂).2 _ (hι3_mem u₃).2
    have h331 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι3 u₂) (ι1 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT2 _ (hι3_mem u₁).1 _ (hι3_mem u₂).1 _ (hι1_mem u₃).2
    have h332 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι3 u₂) (ι2 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT3 _ (hι3_mem u₁).2 _ (hι3_mem u₂).2 _ (hι2_mem u₃).2
    have h333 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι3 u₂) (ι3 u₃) = 0 := fun u₁ u₂ u₃ =>
      hT2 _ (hι3_mem u₁).1 _ (hι3_mem u₂).1 _ (hι3_mem u₃).1
    -- Permuted distinct-axis triples:
    have h123 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι2 u₂) (ι3 u₃) = B u₁ u₂ u₃ := fun _ _ _ => rfl
    have h132 : ∀ u₁ u₂ u₃ : L, T (ι1 u₁) (ι3 u₂) (ι2 u₃) = -B u₁ u₃ u₂ := fun u₁ u₂ u₃ =>
      hT_swap23 (ι1 u₁) (ι2 u₃) (ι3 u₂)
    have h213 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι1 u₂) (ι3 u₃) = -B u₂ u₁ u₃ := fun u₁ u₂ u₃ =>
      hT_swap12 (ι1 u₂) (ι2 u₁) (ι3 u₃)
    have h231 : ∀ u₁ u₂ u₃ : L, T (ι2 u₁) (ι3 u₂) (ι1 u₃) = B u₃ u₁ u₂ := fun u₁ u₂ u₃ => by
      rw [hT_swap12 (ι3 u₂) (ι2 u₁) (ι1 u₃), hT_swap13 (ι1 u₃) (ι2 u₁) (ι3 u₂), neg_neg]; rfl
    have h312 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι1 u₂) (ι2 u₃) = B u₂ u₃ u₁ := fun u₁ u₂ u₃ => by
      rw [hT_swap23 (ι3 u₁) (ι2 u₃) (ι1 u₂), hT_swap13 (ι1 u₂) (ι2 u₃) (ι3 u₁), neg_neg]; rfl
    have h321 : ∀ u₁ u₂ u₃ : L, T (ι3 u₁) (ι2 u₂) (ι1 u₃) = -B u₃ u₂ u₁ := fun u₁ u₂ u₃ =>
      hT_swap13 (ι1 u₃) (ι2 u₂) (ι3 u₁)
    simp only [map_add, LinearMap.add_apply, h11, h112, h113, h121, h122, h131, h133,
      h211, h212, h221, h222, h223, h232, h233, h311, h313, h322, h323, h331, h332, h333,
      h123, h132, h213, h231, h312, h321, add_zero, zero_add]
    abel
  -- Step 5: Total symmetry of `B` from `T|_{U₄³} = 0`!
  have hB_sym13 : ∀ x y z : L, B x y z = B z y x := by
    intro x y z
    let v₁ := eV.symm (x, 0, -x)
    let v₂ := eV.symm (z, 0, -z)
    let v₃ := eV.symm (0, y, -y)
    have hv1 : v₁ ∈ U₄ := (hU4_iff v₁).mp (by simp [v₁])
    have hv2 : v₂ ∈ U₄ := (hU4_iff v₂).mp (by simp [v₂])
    have hv3 : v₃ ∈ U₄ := (hU4_iff v₃).mp (by simp [v₃])
    have h0 : T v₁ v₂ v₃ = 0 := hT4 v₁ hv1 v₂ hv2 v₃ hv3
    rw [hT_coord_raw v₁ v₂ v₃] at h0
    simp only [v₁, v₂, v₃, LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
      map_neg, LinearMap.neg_apply, sub_zero, zero_sub, add_zero, zero_add, neg_neg] at h0
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  have hB_sym23 : ∀ x y z : L, B x y z = B x z y := by
    intro x y z
    let v₁ := eV.symm (0, y, -y)
    let v₂ := eV.symm (0, z, -z)
    let v₃ := eV.symm (x, 0, -x)
    have hv1 : v₁ ∈ U₄ := (hU4_iff v₁).mp (by simp [v₁])
    have hv2 : v₂ ∈ U₄ := (hU4_iff v₂).mp (by simp [v₂])
    have hv3 : v₃ ∈ U₄ := (hU4_iff v₃).mp (by simp [v₃])
    have h0 : T v₁ v₂ v₃ = 0 := hT4 v₁ hv1 v₂ hv2 v₃ hv3
    rw [hT_coord_raw v₁ v₂ v₃] at h0
    simp only [v₁, v₂, v₃, LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
      map_neg, LinearMap.neg_apply, sub_zero, zero_sub, add_zero, zero_add, neg_neg] at h0
    exact sub_eq_zero.mp (by
      have h1 : -(B x y z - B x z y) = 0 := by rw [← h0]; abel
      exact neg_eq_zero.mp h1)
  have hB_sym12 : ∀ x y z : L, B x y z = B y x z := fun x y z => by
    rw [hB_sym13 x y z, hB_sym23 z y x, hB_sym13 z x y]
  have hT_coord : ∀ x y z : V,
      let a := eV x; let b := eV y; let c := eV z
      T x y z =
        B a.1 b.2.1 c.2.2 - B a.1 b.2.2 c.2.1 -
        B a.2.1 b.1 c.2.2 + B a.2.1 b.2.2 c.1 +
        B a.2.2 b.1 c.2.1 - B a.2.2 b.2.1 c.1 := fun x y z => by
    dsimp only
    rw [hT_coord_raw x y z]
    set a := eV x; set b := eV y; set c := eV z
    rw [hB_sym23 a.1 c.2.1 b.2.2, hB_sym12 b.1 a.2.1 c.2.2,
      hB_sym13 c.1 a.2.1 b.2.2, hB_sym12 b.2.2 a.2.1 c.1,
      hB_sym13 b.1 c.2.1 a.2.2, hB_sym23 a.2.2 c.2.1 b.1,
      hB_sym13 c.1 b.2.1 a.2.2]
  -- Step 6: Zero radical and spanning image of `B`!
  have hB_rad : ∀ x : L, (∀ y z : L, B x y z = 0) → x = 0 := by
    intro x hx
    have hrad : ∀ u v : V, T (ι1 x) u v = 0 := by
      intro u v
      rw [hT_coord (ι1 x) u v]
      have he : eV (ι1 x) = (x, 0, 0) := by
        apply eV.symm.injective; rw [LinearEquiv.symm_apply_apply]
        change ι1 x = ι1 x + ι2 0 + ι3 0; simp
      rw [he]
      simp [hx]
    have hι0 : ι1 x = 0 := hT_rad (ι1 x) hrad
    rw [← hι1_mkQ x, hι0, map_zero]
  have hB_span : ∀ w : W, w ∈ Submodule.span F {z | ∃ x y u : L, B x y u = z} := by
    intro w
    have hw := hT_span w
    refine Submodule.span_induction
      (p := fun w _ => w ∈ Submodule.span F {z | ∃ x y u : L, B x y u = z})
      (fun z hz => ?_)
      (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 => Submodule.smul_mem _ c h1)
      hw
    rcases hz with ⟨x, y, u, rfl⟩
    rw [hT_coord x y u]
    have hm : ∀ a b c : L, B a b c ∈ Submodule.span F {z | ∃ x y u : L, B x y u = z} :=
      fun a b c => Submodule.subset_span ⟨a, b, c, rfl⟩
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (hm _ _ _) (hm _ _ _)) (hm _ _ _)) (hm _ _ _)) (hm _ _ _)) (hm _ _ _)
  -- Step 7: Contraction rank `b > 0` and `r ≤ b * finrank W`!
  let A2 : Submodule F (L →ₗ[F] W) := Submodule.span F {f : L →ₗ[F] W | ∃ x y : L, B x y = f}
  set b := Module.finrank F ↥A2
  have hb_pos : 0 < b := by
    by_contra h0; push Not at h0
    have hb0 : Module.finrank F ↥A2 = 0 := by omega
    have hsub : Subsingleton ↥A2 := Module.finrank_zero_iff.mp hb0
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hset0 : {z : W | ∃ x y u : L, B x y u = z} ⊆ {0} := by
      rintro z ⟨x, y, u, rfl⟩
      have hf0 : (⟨B x y, Submodule.subset_span ⟨x, y, rfl⟩⟩ : ↥A2) = 0 := Subsingleton.elim _ _
      exact congrArg (fun f : ↥A2 => f.1 u) hf0
    have hw0 := Submodule.span_mono hset0 (hB_span w)
    rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hw0
    exact hw hw0
  have hr_le_bt : r ≤ b * Module.finrank F W := by
    set t := Module.finrank F W
    let basW := Module.finBasis F W
    -- For each `j : Fin t`, let `proj j : ↥A2 →ₗ[F] Module.Dual F L` send `f ↦ (basW.coord j).comp f.1`!
    let proj : Fin t → (↥A2 →ₗ[F] Module.Dual F L) := fun j =>
      { toFun := fun f => (basW.coord j).comp f.1
        map_add' := fun f₁ f₂ => by ext z; simp
        map_smul' := fun c f => by ext z; simp }
    let S : Fin t → Submodule F (Module.Dual F L) := fun j => LinearMap.range (proj j)
    have hS_le : ∀ j : Fin t, Module.finrank F ↥(S j) ≤ b := fun j =>
      LinearMap.finrank_range_le (proj j)
    -- Injective linear map `Ψ : L →ₗ[F] ((j : Fin t) → Module.Dual F ↥(S j))` sending `x ↦ (j ↦ (g ↦ g.1 x))`!
    let Ψ : L →ₗ[F] ((j : Fin t) → Module.Dual F ↥(S j)) :=
      { toFun := fun x j =>
          { toFun := fun g => g.1 x
            map_add' := fun g₁ g₂ => rfl
            map_smul' := fun c g => rfl }
        map_add' := fun x₁ x₂ => by ext j g; exact map_add g.1 x₁ x₂
        map_smul' := fun c x => by ext j g; exact map_smul g.1 c x }
    have hΨ_inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      apply hB_rad x
      intro y z
      apply basW.repr.injective
      ext j
      rw [map_zero, Finsupp.zero_apply]
      have hmem : (basW.coord j).comp (B y z) ∈ S j :=
        ⟨⟨B y z, Submodule.subset_span ⟨y, z, rfl⟩⟩, rfl⟩
      have h0 : (Ψ x j) ⟨(basW.coord j).comp (B y z), hmem⟩ = 0 := by
        have hx' := congrFun hx j
        rw [Pi.zero_apply] at hx'
        exact congrArg (fun f : Module.Dual F ↥(S j) => f ⟨(basW.coord j).comp (B y z), hmem⟩) hx'
      change basW.coord j (B y z x) = 0 at h0
      rw [Module.Basis.coord_apply] at h0
      rw [hB_sym12 x y z, hB_sym23 y x z]
      exact h0
    have hfin := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    have hdim_pi : Module.finrank F ((j : Fin t) → Module.Dual F ↥(S j)) =
        ∑ j : Fin t, Module.finrank F (Module.Dual F ↥(S j)) := Module.finrank_pi_fintype F
    rw [hdim_pi] at hfin
    calc r ≤ ∑ j : Fin t, Module.finrank F (Module.Dual F ↥(S j)) := hfin
      _ = ∑ j : Fin t, Module.finrank F ↥(S j) :=
          Finset.sum_congr rfl (fun j _ => Subspace.dual_finrank_eq (K := F) (V := ↥(S j)))
      _ ≤ ∑ _j : Fin t, b := Finset.sum_le_sum (fun j _ => hS_le j)
      _ = t * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = b * t := mul_comm t b
  exact ⟨hr_pos, hdimV, hdimU1, hdimU2, hdimU3, hdimU4, hdim12, hdim13, hdim14, hdim23, hdim24, hdim34,
    hD123, hD124, hD134, hD234, B, eV, hU1_iff, hU2_iff, hU3_iff, hU4_iff, hT_coord,
    hB_sym12, hB_sym23, hB_rad, hB_span, hb_pos, hr_le_bt⟩

/-! ### Theorem 8(a): Exact structural parametrization and Gorenstein algebra -/

set_option maxHeartbeats 2400000 in
/-- **Theorem 8(a) (Structural parametrization of minimal `2`-Engel `3`-group violators).**
    Let `G` be a minimal violator among finite `2`-Engel `3`-groups with a cardinality-sum
    minimal offender `(G₁, G₂, G₃, G₄)`. Then `G` has exponent `3`, and there exist integers
    `r, b, t > 0` and `e ≥ 0` satisfying all equations and inequalities of Theorem 8(a),
    a totally symmetric zero-radical spanning trilinear map `B : (𝔽₃^r)³ → 𝔽₃^t` of
    contraction rank `b`, and a standard graded Artinian Gorenstein `𝔽₃`-algebra with
    Hilbert function `(1, r + t, 2b, r + t, 1)`. -/
theorem thm_2engel_a {G : Type} [Group G] [Finite G]
    (h3 : IsPGroup 3 G) (h2E : IsTwoEngel G)
    (hmin : IsMinimalViolator G)
    {G₁ G₂ G₃ G₄ : Subgroup G} (hoff : IsMinCardSumOffender G₁ G₂ G₃ G₄)
    (hP : PaajanenInput) :
    (∀ g : G, g ^ 3 = 1) ∧
    ∃ r b t e : ℕ, 0 < r ∧ 0 < b ∧ 0 < t ∧
      (secondCenter G).index = 3 ^ (3 * r) ∧
      Subgroup.center G = (⊤ : Subgroup G).lowerCentralSeries 2 ∧
      Nat.card ↥(Subgroup.center G) = 3 ^ t ∧
      Nonempty (↥(Subgroup.center G) ≃* Multiplicative (Fin t → ZMod 3)) ∧
      secondCenter G = commutator G ∧
      Nat.card G = 3 ^ (3 * r + 3 * b + t) ∧
      Nat.card ↥((G₃ ⊓ G₄).map (QuotientGroup.mk' (secondCenter G))) = 3 ^ e ∧
      r = e + 2 * b + 1 ∧
      e + t ≤ r ∧
      r ≤ b * t ∧
      (∃ B : (Fin r → ZMod 3) →ₗ[ZMod 3] (Fin r → ZMod 3) →ₗ[ZMod 3]
             (Fin r → ZMod 3) →ₗ[ZMod 3] (Fin t → ZMod 3),
        (∀ x y z, B x y z = B y x z) ∧
        (∀ x y z, B x y z = B x z y) ∧
        (∀ x, (∀ y z, B x y z = 0) → x = 0) ∧
        (∀ w, w ∈ Submodule.span (ZMod 3) {z | ∃ x y u, B x y u = z}) ∧
        Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
          {f : (Fin r → ZMod 3) →ₗ[ZMod 3] (Fin t → ZMod 3) | ∃ x y, B x y = f}) = b) ∧
      Nonempty (StandardGradedArtinianGorenstein4 (ZMod 3) (r + t) (2 * b)) := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd : Odd (Nat.card G) := by
    obtain ⟨k, hk⟩ := h3.exists_card_eq
    rw [hk]; exact (by decide : Odd 3).pow
  obtain ⟨hγ4, hγ3_exp⟩ := hopkins_levi_odd hodd h2E
  haveI hnilp : Group.IsNilpotent G := h3.isNilpotent
  -- `W := γ₃(G) ≠ ⊥` (otherwise `class(G) ≤ 2 < 3`, contradicting `PaajanenInput`!).
  let W : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries 2
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hcl : Group.nilpotencyClass G ≤ 2 :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
    have hsat := hP.ingleton_of_class_lt_prime (p := 3) h3 (by omega)
    exact hoff.1 (hsat G₁ G₂ G₃ G₄)
  have hW_le_Z : W ≤ Subgroup.center G := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer] at hγ4
    intro w hw; rw [Subgroup.mem_center_iff]; intro d
    exact hγ4 hw d (Subgroup.mem_top d)
  let Z := Subgroup.center G
  let Z₂ := secondCenter G
  -- `G' ≤ Z₂` (since `γ₃ = [G', G] ≤ Z`) and `g^3 ∈ Z₂` (since `⁅g^3, y⁆ = ⁅g, y⁆^3` mod `Z`,
  -- in fact `⁅⁅g^3, y⁆, z⁆ = ⁅⁅g, y⁆, z⁆^3 = 1`!).
  have hG'_le_Z2 : commutator G ≤ Z₂ := by
    intro a ha x
    apply hW_le_Z
    change ⁅a, x⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨a, by rw [Subgroup.top_lowerCentralSeries_one]; exact ha, x, Subgroup.mem_top x, rfl⟩
  -- Triple commutator `⁅⁅x, y⁆, z⁆` is multiplicative in each slot!
  have hT_mul3 : ∀ x y z₁ z₂ : G, ⁅⁅x, y⁆, z₁ * z₂⁆ = ⁅⁅x, y⁆, z₁⁆ * ⁅⁅x, y⁆, z₂⁆ := by
    intro x y z₁ z₂
    have hmem : ∀ z : G, ⁅⁅x, y⁆, z⁆ ∈ Z := fun z => hG'_le_Z2 (Subgroup.subset_closure ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, rfl⟩) z
    have hc1 : z₁ * ⁅⁅x, y⁆, z₂⁆ = ⁅⁅x, y⁆, z₂⁆ * z₁ := Subgroup.mem_center_iff.mp (hmem z₂) z₁
    calc ⁅⁅x, y⁆, z₁ * z₂⁆ = ⁅⁅x, y⁆, z₁⁆ * (z₁ * ⁅⁅x, y⁆, z₂⁆ * z₁⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = ⁅⁅x, y⁆, z₁⁆ * ⁅⁅x, y⁆, z₂⁆ := by rw [hc1]; group
  have hT_swap12 : ∀ x y z : G, ⁅⁅y, x⁆, z⁆ = ⁅⁅x, y⁆, z⁆⁻¹ := fun x y z => by
    rw [← commutatorElement_inv x y, twoEngel_inv_left h2E]
  have hT_swap23 : ∀ x y z : G, ⁅⁅x, z⁆, y⁆ = ⁅⁅x, y⁆, z⁆⁻¹ := fun x y z =>
    twoEngel_triple_swap23 h2E x z y
  have hT_cyc : ∀ x y z : G, ⁅⁅y, z⁆, x⁆ = ⁅⁅x, y⁆, z⁆ := fun x y z => by
    rw [hT_swap23 y x z, hT_swap12 x y z, inv_inv]
  have hT_mul2 : ∀ x y₁ y₂ z : G, ⁅⁅x, y₁ * y₂⁆, z⁆ = ⁅⁅x, y₁⁆, z⁆ * ⁅⁅x, y₂⁆, z⁆ := fun x y₁ y₂ z => by
    have hmem : ⁅⁅x, y₁⁆, z⁆ ∈ Z := hG'_le_Z2 (Subgroup.subset_closure ⟨x, Subgroup.mem_top _, y₁, Subgroup.mem_top _, rfl⟩) z
    calc ⁅⁅x, y₁ * y₂⁆, z⁆ = ⁅⁅x, z⁆, y₁ * y₂⁆⁻¹ := by rw [hT_swap23 x (y₁ * y₂) z, inv_inv]
      _ = (⁅⁅x, z⁆, y₁⁆ * ⁅⁅x, z⁆, y₂⁆)⁻¹ := by rw [hT_mul3]
      _ = ⁅⁅x, z⁆, y₂⁆⁻¹ * ⁅⁅x, z⁆, y₁⁆⁻¹ := mul_inv_rev _ _
      _ = ⁅⁅x, y₂⁆, z⁆ * ⁅⁅x, y₁⁆, z⁆ := by rw [hT_swap23 x y₁ z, hT_swap23 x y₂ z, inv_inv, inv_inv]
      _ = ⁅⁅x, y₁⁆, z⁆ * ⁅⁅x, y₂⁆, z⁆ := Subgroup.mem_center_iff.mp hmem _
  have hT_mul1 : ∀ x₁ x₂ y z : G, ⁅⁅x₁ * x₂, y⁆, z⁆ = ⁅⁅x₁, y⁆, z⁆ * ⁅⁅x₂, y⁆, z⁆ := fun x₁ x₂ y z => by
    rw [← hT_cyc (x₁ * x₂) y z, hT_mul3 y z x₁ x₂, hT_cyc x₁ y z, hT_cyc x₂ y z]
  have hT_mem_W : ∀ x y z : G, ⁅⁅x, y⁆, z⁆ ∈ W := fun x y z => by
    change ⁅⁅x, y⁆, z⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨⁅x, y⁆, by
      rw [Subgroup.top_lowerCentralSeries_one]
      change ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup G), ⊤⁆
      rw [Subgroup.commutator_def]
      exact Subgroup.subset_closure ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, rfl⟩, z, Subgroup.mem_top _, rfl⟩
  -- `g ^ 3 ∈ Z₂` for all `g : G`!
  have hcube_Z2 : ∀ g : G, g ^ 3 ∈ Z₂ := by
    intro g y
    rw [Subgroup.mem_center_iff]; intro z
    have h0 : ⁅⁅g ^ 3, y⁆, z⁆ = 1 := by
      have h3' : g ^ 3 = g * g * g := by simp [pow_succ, mul_assoc]
      rw [h3', hT_mul1, hT_mul1]
      have : ⁅⁅g, y⁆, z⁆ * ⁅⁅g, y⁆, z⁆ * ⁅⁅g, y⁆, z⁆ = ⁅⁅g, y⁆, z⁆ ^ 3 := by simp [pow_succ, mul_assoc]
      rw [this]
      exact hγ3_exp _ (hT_mem_W g y z)
    change ⁅g ^ 3, y⁆ * z * ⁅g ^ 3, y⁆⁻¹ * z⁻¹ = 1 at h0
    calc z * ⁅g ^ 3, y⁆ = (⁅g ^ 3, y⁆ * z * ⁅g ^ 3, y⁆⁻¹ * z⁻¹)⁻¹ * ⁅g ^ 3, y⁆ * z := by group
      _ = 1⁻¹ * ⁅g ^ 3, y⁆ * z := by rw [h0]
      _ = ⁅g ^ 3, y⁆ * z := by group
  -- Hence `G ⧸ Z₂` is abelian of exponent dividing `3`!
  let π := QuotientGroup.mk' Z₂
  have hQ_comm : ∀ a b : G ⧸ Z₂, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z₂ a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Z₂ b
    have hxy : ⁅x, y⁆ ∈ Z₂ := hG'_le_Z2 (Subgroup.subset_closure ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, rfl⟩)
    have h1 : π ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hxy
    rw [map_commutatorElement, commutatorElement_def] at h1
    calc π x * π y = (π x * π y * (π x)⁻¹ * (π y)⁻¹) * π y * π x := by group
      _ = 1 * π y * π x := by rw [h1]
      _ = π y * π x := by group
  letI : CommGroup (G ⧸ Z₂) := { (inferInstance : Group (G ⧸ Z₂)) with mul_comm := hQ_comm }
  letI : CommGroup ↥W :=
    { (inferInstance : Group ↥W) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hW_le_Z b.2) a.1) }
  let V := Additive (G ⧸ Z₂)
  let Wa := Additive ↥W
  have hV3 : ∀ v : V, 3 • v = 0 := by
    intro v
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective Z₂ (Additive.toMul v)
    change Additive.ofMul ((Additive.toMul v) ^ 3) = Additive.ofMul 1
    congr 1; rw [← hg, ← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (hcube_Z2 g)
  have hW3 : ∀ w : Wa, 3 • w = 0 := by
    intro w
    change Additive.ofMul ((Additive.toMul w) ^ 3) = Additive.ofMul 1
    congr 1; apply Subtype.ext; exact hγ3_exp _ (Additive.toMul w).2
  letI : Module (ZMod 3) V := zmod3Module hV3
  letI : Module (ZMod 3) Wa := zmod3Module hW3
  haveI : Module.Finite (ZMod 3) V := Module.Finite.of_finite
  haveI : Module.Finite (ZMod 3) Wa := Module.Finite.of_finite
  haveI hWa_nt : Nontrivial Wa := by
    obtain ⟨w, hwW, hw1⟩ : ∃ w ∈ W, w ≠ 1 := by
      by_contra hall; push Not at hall; exact hW_ne (eq_bot_iff.mpr fun x hx => hall x hx)
    exact ⟨⟨Additive.ofMul ⟨w, hwW⟩, 0, fun h => hw1 (congrArg (fun x : Wa => (Additive.toMul x).1) h)⟩⟩
  -- Descend `T : V →ₗ V →ₗ V →ₗ Wa` from `(x, y, z) ↦ ⁅⁅x, y⁆, z⁆`!
  have hT_wd1 : ∀ x₁ x₂ y z : G, π x₁ = π x₂ → ⁅⁅x₁, y⁆, z⁆ = ⁅⁅x₂, y⁆, z⁆ := by
    intro x₁ x₂ y z h
    have hdiff_π : π (x₁ * x₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have hdiff : x₁ * x₂⁻¹ ∈ Z₂ := (QuotientGroup.eq_one_iff _).mp hdiff_π
    have h0 : ⁅⁅x₁ * x₂⁻¹, y⁆, z⁆ = 1 := by
      have hz := Subgroup.mem_center_iff.mp (hdiff y) z
      calc ⁅⁅x₁ * x₂⁻¹, y⁆, z⁆ = ⁅x₁ * x₂⁻¹, y⁆ * z * ⁅x₁ * x₂⁻¹, y⁆⁻¹ * z⁻¹ := rfl
        _ = (z * ⁅x₁ * x₂⁻¹, y⁆) * ⁅x₁ * x₂⁻¹, y⁆⁻¹ * z⁻¹ := by rw [← hz]
        _ = 1 := by group
    have hmul := hT_mul1 (x₁ * x₂⁻¹) x₂ y z
    rw [inv_mul_cancel_right, h0, one_mul] at hmul
    exact hmul
  have hT_wd : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : G, π x₁ = π x₂ → π y₁ = π y₂ → π z₁ = π z₂ →
      ⁅⁅x₁, y₁⁆, z₁⁆ = ⁅⁅x₂, y₂⁆, z₂⁆ := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz
    calc ⁅⁅x₁, y₁⁆, z₁⁆ = ⁅⁅x₂, y₁⁆, z₁⁆ := hT_wd1 x₁ x₂ y₁ z₁ hx
      _ = ⁅⁅y₁, z₁⁆, x₂⁆ := (hT_cyc x₂ y₁ z₁).symm
      _ = ⁅⁅y₂, z₁⁆, x₂⁆ := hT_wd1 y₁ y₂ z₁ x₂ hy
      _ = ⁅⁅z₁, x₂⁆, y₂⁆ := (hT_cyc y₂ z₁ x₂).symm
      _ = ⁅⁅z₂, x₂⁆, y₂⁆ := hT_wd1 z₁ z₂ x₂ y₂ hz
      _ = ⁅⁅x₂, y₂⁆, z₂⁆ := (hT_cyc z₂ x₂ y₂).symm
  let rep : V → G := fun v => Classical.choose (QuotientGroup.mk'_surjective Z₂ (Additive.toMul v))
  have hrep : ∀ v : V, π (rep v) = Additive.toMul v := fun v =>
    Classical.choose_spec (QuotientGroup.mk'_surjective Z₂ (Additive.toMul v))
  have hT_of_rep : ∀ x y z : G,
      (⟨⁅⁅rep (Additive.ofMul (π x)), rep (Additive.ofMul (π y))⁆, rep (Additive.ofMul (π z))⁆,
        hT_mem_W _ _ _⟩ : ↥W) = ⟨⁅⁅x, y⁆, z⁆, hT_mem_W x y z⟩ := fun x y z =>
    Subtype.ext (hT_wd _ x _ y _ z (hrep _) (hrep _) (hrep _))
  -- Build `T : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V →ₗ[ZMod 3] Wa`!
  have hT_add3 : ∀ u v w₁ w₂ : V,
      (⟨⁅⁅rep u, rep v⁆, rep (w₁ + w₂)⁆, hT_mem_W _ _ _⟩ : ↥W) =
      ⟨⁅⁅rep u, rep v⁆, rep w₁⁆, hT_mem_W _ _ _⟩ * ⟨⁅⁅rep u, rep v⁆, rep w₂⁆, hT_mem_W _ _ _⟩ := by
    intro u v w₁ w₂
    apply Subtype.ext
    change ⁅⁅rep u, rep v⁆, rep (w₁ + w₂)⁆ = ⁅⁅rep u, rep v⁆, rep w₁⁆ * ⁅⁅rep u, rep v⁆, rep w₂⁆
    have hπ : π (rep (w₁ + w₂)) = π (rep w₁ * rep w₂) := by rw [map_mul, hrep, hrep, hrep]; rfl
    rw [hT_wd _ _ _ _ _ _ rfl rfl hπ, hT_mul3]
  have hT_add2 : ∀ u v₁ v₂ w : V,
      (⟨⁅⁅rep u, rep (v₁ + v₂)⁆, rep w⁆, hT_mem_W _ _ _⟩ : ↥W) =
      ⟨⁅⁅rep u, rep v₁⁆, rep w⁆, hT_mem_W _ _ _⟩ * ⟨⁅⁅rep u, rep v₂⁆, rep w⁆, hT_mem_W _ _ _⟩ := by
    intro u v₁ v₂ w
    apply Subtype.ext
    change ⁅⁅rep u, rep (v₁ + v₂)⁆, rep w⁆ = ⁅⁅rep u, rep v₁⁆, rep w⁆ * ⁅⁅rep u, rep v₂⁆, rep w⁆
    have hπ : π (rep (v₁ + v₂)) = π (rep v₁ * rep v₂) := by rw [map_mul, hrep, hrep, hrep]; rfl
    rw [hT_wd _ _ _ _ _ _ rfl hπ rfl, hT_mul2]
  have hT_add1 : ∀ u₁ u₂ v w : V,
      (⟨⁅⁅rep (u₁ + u₂), rep v⁆, rep w⁆, hT_mem_W _ _ _⟩ : ↥W) =
      ⟨⁅⁅rep u₁, rep v⁆, rep w⁆, hT_mem_W _ _ _⟩ * ⟨⁅⁅rep u₂, rep v⁆, rep w⁆, hT_mem_W _ _ _⟩ := by
    intro u₁ u₂ v w
    apply Subtype.ext
    change ⁅⁅rep (u₁ + u₂), rep v⁆, rep w⁆ = ⁅⁅rep u₁, rep v⁆, rep w⁆ * ⁅⁅rep u₂, rep v⁆, rep w⁆
    have hπ : π (rep (u₁ + u₂)) = π (rep u₁ * rep u₂) := by rw [map_mul, hrep, hrep, hrep]; rfl
    rw [hT_wd _ _ _ _ _ _ hπ rfl rfl, hT_mul1]
  let T : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V →ₗ[ZMod 3] Wa :=
    { toFun := fun u =>
        { toFun := fun v =>
            { toFun := fun w => Additive.ofMul ⟨⁅⁅rep u, rep v⁆, rep w⁆, hT_mem_W _ _ _⟩
              map_add' := fun w₁ w₂ => hT_add3 u v w₁ w₂
              map_smul' := fun c w => map_nsmul
                ({ toFun := fun w => Additive.ofMul ⟨⁅⁅rep u, rep v⁆, rep w⁆, hT_mem_W _ _ _⟩
                   map_zero' := by
                     have hπ : π (rep 0) = π 1 := by rw [hrep, map_one]; rfl
                     apply congrArg Additive.ofMul; apply Subtype.ext
                     change ⁅⁅rep u, rep v⁆, rep 0⁆ = 1
                     rw [hT_wd _ _ _ _ _ _ rfl rfl hπ]; simp
                   map_add' := fun w₁ w₂ => hT_add3 u v w₁ w₂ } : V →+ Wa) c.val w }
          map_add' := fun v₁ v₂ => LinearMap.ext fun w => hT_add2 u v₁ v₂ w
          map_smul' := fun c v => LinearMap.ext fun w => map_nsmul
              ({ toFun := fun v => Additive.ofMul ⟨⁅⁅rep u, rep v⁆, rep w⁆, hT_mem_W _ _ _⟩
                 map_zero' := by
                   have hπ : π (rep 0) = π 1 := by rw [hrep, map_one]; rfl
                   apply congrArg Additive.ofMul; apply Subtype.ext
                   change ⁅⁅rep u, rep 0⁆, rep w⁆ = 1
                   rw [hT_wd _ _ _ _ _ _ rfl hπ rfl]; simp
                 map_add' := fun v₁ v₂ => hT_add2 u v₁ v₂ w } : V →+ Wa) c.val v }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => LinearMap.ext fun w => hT_add1 u₁ u₂ v w
      map_smul' := fun c u => LinearMap.ext fun v => LinearMap.ext fun w => map_nsmul
          ({ toFun := fun u => Additive.ofMul ⟨⁅⁅rep u, rep v⁆, rep w⁆, hT_mem_W _ _ _⟩
             map_zero' := by
               have hπ : π (rep 0) = π 1 := by rw [hrep, map_one]; rfl
               apply congrArg Additive.ofMul; apply Subtype.ext
               change ⁅⁅rep 0, rep v⁆, rep w⁆ = 1
               rw [hT_wd _ _ _ _ _ _ hπ rfl rfl]; simp
             map_add' := fun u₁ u₂ => hT_add1 u₁ u₂ v w } : V →+ Wa) c.val u }
  have hT_alt12 : ∀ x z : V, T x x z = 0 := fun x z => by
    apply congrArg Additive.ofMul; apply Subtype.ext; simp
  have hT_alt23 : ∀ x y : V, T x y y = 0 := fun x y => by
    apply congrArg Additive.ofMul; apply Subtype.ext; exact h2E (rep x) (rep y)
  have hT_rad : ∀ x : V, (∀ y z : V, T x y z = 0) → x = 0 := by
    intro x hx
    have hZ2 : rep x ∈ Z₂ := by
      intro y; rw [Subgroup.mem_center_iff]; intro z
      have h0 : ⁅⁅rep x, y⁆, z⁆ = 1 := by
        have h1 := congrArg (fun w : Wa => (Additive.toMul w).1) (hx (Additive.ofMul (π y)) (Additive.ofMul (π z)))
        have h2 := hT_wd (rep x) (rep x) (rep (Additive.ofMul (π y))) y (rep (Additive.ofMul (π z))) z rfl (hrep _) (hrep _)
        exact h2.symm.trans h1
      change ⁅rep x, y⁆ * z * ⁅rep x, y⁆⁻¹ * z⁻¹ = 1 at h0
      calc z * ⁅rep x, y⁆ = (⁅rep x, y⁆ * z * ⁅rep x, y⁆⁻¹ * z⁻¹)⁻¹ * ⁅rep x, y⁆ * z := by group
        _ = 1⁻¹ * ⁅rep x, y⁆ * z := by rw [h0]
        _ = ⁅rep x, y⁆ * z := by group
    have h1 : Additive.toMul x = 1 := by rw [← hrep x]; exact (QuotientGroup.eq_one_iff _).mpr hZ2
    exact h1
  have hT_span : ∀ w : Wa, w ∈ Submodule.span (ZMod 3) {z | ∃ x y u : V, T x y u = z} := by
    intro w
    set S := Submodule.span (ZMod 3) {z : Wa | ∃ x y u : V, T x y u = z}
    have hmem_T : ∀ a b c : G, Additive.ofMul (⟨⁅⁅a, b⁆, c⁆, hT_mem_W a b c⟩ : ↥W) ∈ S := fun a b c =>
      Submodule.subset_span ⟨Additive.ofMul (π a), Additive.ofMul (π b), Additive.ofMul (π c),
        congrArg Additive.ofMul (hT_of_rep a b c)⟩
    have hcomm_in : ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries 1, ∀ z : G,
        (hx : ⁅x, z⁆ ∈ W) → Additive.ofMul (⟨⁅x, z⁆, hx⟩ : ↥W) ∈ S := by
      intro x hx
      rw [Subgroup.top_lowerCentralSeries_one] at hx
      change x ∈ ⁅(⊤ : Subgroup G), ⊤⁆ at hx
      rw [Subgroup.commutator_def] at hx
      refine Subgroup.closure_induction
        (p := fun x _ => ∀ z : G, (hx : ⁅x, z⁆ ∈ W) → Additive.ofMul (⟨⁅x, z⁆, hx⟩ : ↥W) ∈ S)
        (fun g hg z _ => by rcases hg with ⟨u, _, v, _, rfl⟩; exact hmem_T u v z)
        (fun z _ => by convert S.zero_mem; apply congrArg Additive.ofMul; apply Subtype.ext; simp)
        (fun a b haG hbG ha hb z hxz => ?_)
        (fun a haG ha z hxz => ?_)
        hx
      · have hax : ⁅a, z⁆ ∈ W := by
          change ⁅a, z⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
          exact Subgroup.subset_closure ⟨a, by rw [Subgroup.top_lowerCentralSeries_one]; exact haG, z, Subgroup.mem_top _, rfl⟩
        have hbx : ⁅b, z⁆ ∈ W := by
          change ⁅b, z⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
          exact Subgroup.subset_closure ⟨b, by rw [Subgroup.top_lowerCentralSeries_one]; exact hbG, z, Subgroup.mem_top _, rfl⟩
        have hmul : ⁅a * b, z⁆ = ⁅b, z⁆ * ⁅a, z⁆ := by
          have hc := Subgroup.mem_center_iff.mp (hW_le_Z hbx) a
          calc ⁅a * b, z⁆ = a * ⁅b, z⁆ * a⁻¹ * ⁅a, z⁆ := by simp only [commutatorElement_def]; group
            _ = (⁅b, z⁆ * a) * a⁻¹ * ⁅a, z⁆ := by rw [hc]
            _ = ⁅b, z⁆ * ⁅a, z⁆ := by group
        have heq : Additive.ofMul (⟨⁅a * b, z⁆, hxz⟩ : ↥W) =
            Additive.ofMul (⟨⁅b, z⁆, hbx⟩ : ↥W) + Additive.ofMul (⟨⁅a, z⁆, hax⟩ : ↥W) := by
          apply congrArg Additive.ofMul; apply Subtype.ext; exact hmul
        rw [heq]; exact S.add_mem (hb z hbx) (ha z hax)
      · have hax : ⁅a, z⁆ ∈ W := by
          change ⁅a, z⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
          exact Subgroup.subset_closure ⟨a, by rw [Subgroup.top_lowerCentralSeries_one]; exact haG, z, Subgroup.mem_top _, rfl⟩
        have heq : Additive.ofMul (⟨⁅a⁻¹, z⁆, hxz⟩ : ↥W) = -Additive.ofMul (⟨⁅a, z⁆, hax⟩ : ↥W) := by
          apply congrArg Additive.ofMul; apply Subtype.ext; exact twoEngel_inv_left h2E a z
        rw [heq]; exact S.neg_mem (ha z hax)
    have hw_mem : (Additive.toMul w).1 ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := (Additive.toMul w).2
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def] at hw_mem
    have hmain : ∀ x ∈ Subgroup.closure {g : G | ∃ a ∈ (⊤ : Subgroup G).lowerCentralSeries 1, ∃ b ∈ (⊤ : Subgroup G), ⁅a, b⁆ = g},
        (hx : x ∈ W) → Additive.ofMul (⟨x, hx⟩ : ↥W) ∈ S := by
      intro x hx
      refine Subgroup.closure_induction
        (p := fun x _ => (hx : x ∈ W) → Additive.ofMul (⟨x, hx⟩ : ↥W) ∈ S)
        (fun g hg hx => by rcases hg with ⟨a, ha, b, _, rfl⟩; exact hcomm_in a ha b hx)
        (fun _ => S.zero_mem)
        (fun a b haW hbW ha hb hab => by
          have ha' : a ∈ W := by
            change a ∈ (⊤ : Subgroup G).lowerCentralSeries 2
            rwa [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
          have hb' : b ∈ W := by
            change b ∈ (⊤ : Subgroup G).lowerCentralSeries 2
            rwa [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
          exact S.add_mem (ha ha') (hb hb'))
        (fun a haW ha hinv => by
          have ha' : a ∈ W := by
            change a ∈ (⊤ : Subgroup G).lowerCentralSeries 2
            rwa [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
          exact S.neg_mem (ha ha'))
        hx
    exact hmain (Additive.toMul w).1 hw_mem (Additive.toMul w).2
  -- Subspaces `Uᵢ := π(Gᵢ) ≤ V` and `Aᵢ := Gᵢ ⊓ Z₂`:
  let toSub : Subgroup (G ⧸ Z₂) → Submodule (ZMod 3) V := fun K =>
    { carrier := {v : V | Additive.toMul v ∈ K}
      zero_mem' := K.one_mem
      add_mem' := fun ha hb => K.mul_mem ha hb
      smul_mem' := fun c x hx => K.pow_mem hx c.val }
  let U₁ := toSub (G₁.map π); let U₂ := toSub (G₂.map π)
  let U₃ := toSub (G₃.map π); let U₄ := toSub (G₄.map π)
  let A₁ := G₁ ⊓ Z₂; let A₂ := G₂ ⊓ Z₂; let A₃ := G₃ ⊓ Z₂; let A₄ := G₄ ⊓ Z₂
  have hCP := thm_central_profile hmin hoff.1
  have hZ1 : G₁ ⊓ Z = ⊥ := hCP.1.1.1
  have hZ2 : G₂ ⊓ Z = ⊥ := hCP.1.1.2.1
  have hZ3 : G₃ ⊓ Z = ⊥ := hCP.1.1.2.2.1
  have hZ4 : G₄ ⊓ Z = ⊥ := hCP.1.1.2.2.2
  have hR_eq3 : ingletonRatio G₁ G₂ G₃ G₄ = 3 := hCP.2.2.2 3 Nat.prime_three h3
  -- `T` vanishes on `Uᵢ³` (since `⁅⁅g₁, g₂⁆, g₃⁆ ∈ Gᵢ ⊓ Z = ⊥`)!
  have hcomm_mem : ∀ (K : Subgroup G) {a b : G}, a ∈ K → b ∈ K → ⁅a, b⁆ ∈ K := fun K _ _ ha hb =>
    K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)
  have hT_van : ∀ (K : Subgroup G), K ⊓ Z = ⊥ →
      ∀ x ∈ toSub (K.map π), ∀ y ∈ toSub (K.map π), ∀ z ∈ toSub (K.map π), T x y z = 0 := by
    intro K hKZ x ⟨a, ha, hax⟩ y ⟨b, hb, hby⟩ z ⟨c, hc, hcz⟩
    apply congrArg Additive.ofMul; apply Subtype.ext
    change ⁅⁅rep x, rep y⁆, rep z⁆ = 1
    have h1 := hT_wd (rep x) a (rep y) b (rep z) c ((hrep x).trans hax.symm) ((hrep y).trans hby.symm) ((hrep z).trans hcz.symm)
    rw [h1]
    have hmemK : ⁅⁅a, b⁆, c⁆ ∈ K := hcomm_mem K (hcomm_mem K ha hb) hc
    have hmemZ : ⁅⁅a, b⁆, c⁆ ∈ Z := hW_le_Z (hT_mem_W a b c)
    exact Subgroup.mem_bot.mp (hKZ ▸ (⟨hmemK, hmemZ⟩ : ⁅⁅a, b⁆, c⁆ ∈ K ⊓ Z))
  have hT1 := hT_van G₁ hZ1; have hT2 := hT_van G₂ hZ2
  have hT3 := hT_van G₃ hZ3; have hT4 := hT_van G₄ hZ4
  -- Generation lemmas from `lem_minimal_1`!
  obtain ⟨⟨htri12_3, htri12_4, htri13_2, htri13_4, htri14_2, htri14_3, htri23_1, htri23_4, htri24_1, htri24_3⟩,
    ⟨hpair12, hpair13, hpair14, hpair23, hpair24, hpair34⟩⟩ := lem_minimal_1 hmin.1 hoff.1
  have hsup_U : ∀ A B : Subgroup G, A ⊔ B = ⊤ → toSub (A.map π) ⊔ toSub (B.map π) = ⊤ := by
    intro A B hAB
    rw [eq_top_iff]; intro v _
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective Z₂ (Additive.toMul v)
    have hmem : g ∈ A ⊔ B := hAB ▸ Subgroup.mem_top g
    have hmap : π g ∈ (A ⊔ B).map π := ⟨g, hmem, rfl⟩
    rw [Subgroup.map_sup] at hmap
    have hmul : ∃ a ∈ A.map π, ∃ b ∈ B.map π, a * b = π g := by
      haveI : (A.map π).Normal := ⟨fun x hx q => by rw [hQ_comm q x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
      exact (mem_sup_iff_mul_of_normal_left (N := A.map π) (B := B.map π) (π g)).mp hmap
    rcases hmul with ⟨a, ha, b, hb, hab⟩
    have hv_eq : v = Additive.ofMul a + Additive.ofMul b := by
      change Additive.toMul v = a * b; rw [← hg, hab]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
  have htri_U : ∀ A B C : Subgroup G, (A ⊓ B) ⊔ C = ⊤ →
      (toSub (A.map π) ⊓ toSub (B.map π)) ⊔ toSub (C.map π) = ⊤ := by
    intro A B C hABC
    have h1 := hsup_U (A ⊓ B) C hABC
    rw [eq_top_iff]; intro v _
    have hv := h1 ▸ Submodule.mem_top (R := ZMod 3) (x := v)
    exact sup_le_sup_right (fun x hx => Subgroup.map_inf_le A B π hx) (toSub (C.map π)) hv
  -- Apply `four_subspace_trilinear_coords`!
  have hcoords := four_subspace_trilinear_coords hWa_nt T hT_alt12 hT_alt23 hT_rad hT_span
    U₁ U₂ U₃ U₄ hT1 hT2 hT3 hT4
    (hsup_U G₁ G₂ hpair12) (hsup_U G₁ G₃ hpair13) (hsup_U G₁ G₄ hpair14)
    (hsup_U G₂ G₃ hpair23) (hsup_U G₂ G₄ hpair24)
    (htri_U G₁ G₂ G₃ htri12_3) (htri_U G₁ G₂ G₄ htri12_4)
    (htri_U G₁ G₃ G₄ htri13_4) (htri_U G₂ G₃ G₄ htri23_4)
  set L := V ⧸ U₄
  set r := Module.finrank (ZMod 3) L
  set t := Module.finrank (ZMod 3) Wa
  rcases hcoords with ⟨hr_pos, hdimV, hdimU1, hdimU2, hdimU3, hdimU4,
    hdim12, hdim13, hdim14, hdim23, hdim24, hdim34,
    hD123, hD124, hD134, hD234,
    B, eV, hU1_iff, hU2_iff, hU3_iff, hU4_iff, hT_coord,
    hB_sym12, hB_sym23, hB_rad, hB_span, hb_pos, hr_le_bt⟩
  set A2 := Submodule.span (ZMod 3) {f : L →ₗ[ZMod 3] Wa | ∃ x y : L, B x y = f}
  set b := Module.finrank (ZMod 3) ↥A2
  have ht_pos : 0 < t := Module.finrank_pos
  -- Step 2: `Aᵢ ⊓ Aⱼ = ⊥` for all `i ≠ j` (since `Aᵢ ≤ Z(Gᵢ)` and `Gᵢ ⊔ Gⱼ = ⊤`)!
  have hAi_central : ∀ (K : Subgroup G), K ⊓ Z = ⊥ → ∀ a ∈ K ⊓ Z₂, ∀ k ∈ K, a * k = k * a := by
    intro K hKZ a ⟨haK, haZ2⟩ k hk
    have hcomm_K : ⁅a, k⁆ ∈ K := hcomm_mem K haK hk
    have hcomm_Z : ⁅a, k⁆ ∈ Z := haZ2 k
    have h1 : ⁅a, k⁆ = 1 := Subgroup.mem_bot.mp (hKZ ▸ (⟨hcomm_K, hcomm_Z⟩ : ⁅a, k⁆ ∈ K ⊓ Z))
    change a * k * a⁻¹ * k⁻¹ = 1 at h1
    calc a * k = (a * k * a⁻¹ * k⁻¹) * k * a := by group
      _ = 1 * k * a := by rw [h1]
      _ = k * a := by group
  have hAi_inf_bot : ∀ (K₁ K₂ : Subgroup G), K₁ ⊓ Z = ⊥ → K₂ ⊓ Z = ⊥ → K₁ ⊔ K₂ = ⊤ →
      (K₁ ⊓ Z₂) ⊓ (K₂ ⊓ Z₂) = ⊥ := by
    intro K₁ K₂ hK1Z hK2Z hsup
    rw [eq_bot_iff]; intro a ⟨⟨ha1, haZ2⟩, ⟨ha2, _⟩⟩
    have haZ : a ∈ Z := by
      rw [Subgroup.mem_center_iff]; intro g
      have hcent : K₁ ⊔ K₂ ≤ Subgroup.centralizer {a} := by
        rw [sup_le_iff]; constructor
        · intro k hk; rw [Subgroup.mem_centralizer_iff]; intro y hy
          rw [Set.mem_singleton_iff] at hy; subst hy
          exact hAi_central K₁ hK1Z y ⟨ha1, haZ2⟩ k hk
        · intro k hk; rw [Subgroup.mem_centralizer_iff]; intro y hy
          rw [Set.mem_singleton_iff] at hy; subst hy
          exact hAi_central K₂ hK2Z y ⟨ha2, haZ2⟩ k hk
      rw [hsup] at hcent
      exact (Subgroup.mem_centralizer_iff.mp (hcent (Subgroup.mem_top g)) a rfl).symm
    exact Subgroup.mem_bot.mp (hK1Z ▸ (⟨ha1, haZ⟩ : a ∈ K₁ ⊓ Z))
  have hA12 : A₁ ⊓ A₂ = ⊥ := hAi_inf_bot G₁ G₂ hZ1 hZ2 hpair12
  have hA13 : A₁ ⊓ A₃ = ⊥ := hAi_inf_bot G₁ G₃ hZ1 hZ3 hpair13
  have hA14 : A₁ ⊓ A₄ = ⊥ := hAi_inf_bot G₁ G₄ hZ1 hZ4 hpair14
  have hA23 : A₂ ⊓ A₃ = ⊥ := hAi_inf_bot G₂ G₃ hZ2 hZ3 hpair23
  have hA24 : A₂ ⊓ A₄ = ⊥ := hAi_inf_bot G₂ G₄ hZ2 hZ4 hpair24
  have hA34 : A₃ ⊓ A₄ = ⊥ := hAi_inf_bot G₃ G₄ hZ3 hZ4 hpair34
  -- For any subgroup `K ≤ G`, `|K| = |K ⊓ Z₂| * |K.map π|` and `|toSub (K.map π)| = |K.map π|`!
  have hcard_K_split : ∀ K : Subgroup G, Nat.card ↥K = Nat.card ↥(K ⊓ Z₂) * Nat.card ↥(K.map π) := by
    intro K
    let φ : ↥K →* G ⧸ Z₂ := π.comp K.subtype
    have hker : Nat.card ↥φ.ker = Nat.card ↥(K ⊓ Z₂) :=
      Nat.card_congr
        ⟨fun x => ⟨x.1.1, x.1.2, (QuotientGroup.eq_one_iff x.1.1).mp x.2⟩,
         fun x => ⟨⟨x.1, x.2.1⟩, (QuotientGroup.eq_one_iff x.1).mpr x.2.2⟩,
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
    have hrange : Nat.card ↥φ.range = Nat.card ↥(K.map π) :=
      Nat.card_congr
        ⟨fun x => ⟨x.1, by rcases x.2 with ⟨⟨g, hg⟩, h⟩; exact ⟨g, hg, h⟩⟩,
         fun x => ⟨x.1, by rcases x.2 with ⟨g, hg, h⟩; exact ⟨⟨g, hg⟩, h⟩⟩,
         fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card (↥K ⧸ φ.ker) = Nat.card ↥φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [h2, hrange, hker, mul_comm] at h1
    exact h1
  have hcard_toSub : ∀ K : Subgroup (G ⧸ Z₂), Nat.card ↥K = 3 ^ Module.finrank (ZMod 3) ↥(toSub K) := fun K => by
    have h1 : Nat.card ↥K = Nat.card ↥(toSub K) :=
      Nat.card_congr ⟨fun x => ⟨Additive.ofMul x.1, x.2⟩, fun x => ⟨Additive.toMul x.1, x.2⟩,
        fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [h1]; exact card_eq_three_pow_finrank
  -- Active pairs satisfy `π(Gᵢⱼ) = Uᵢ ⊓ Uⱼ`, `|Gᵢⱼ| = 3^r`, `Gᵢⱼ` has exponent `3`, and `G₁₂₃ = G₁₂₄ = ⊥`!
  have hactive_pair : ∀ (K₁ K₂ K₃ : Subgroup G),
      (K₁ ⊓ Z₂) ⊓ (K₂ ⊓ Z₂) = ⊥ →
      (K₁ ⊓ K₂) ⊔ K₃ = ⊤ →
      Module.finrank (ZMod 3) ↥(toSub (K₁.map π) ⊓ toSub (K₂.map π)) = r →
      Module.finrank (ZMod 3) ↥(toSub (K₃.map π)) = 2 * r →
      toSub ((K₁ ⊓ K₂).map π) = toSub (K₁.map π) ⊓ toSub (K₂.map π) ∧
      Nat.card ↥(K₁ ⊓ K₂) = 3 ^ r ∧
      (∀ x ∈ K₁ ⊓ K₂, x ^ 3 = 1) := by
    intro K₁ K₂ K₃ hAinf hsup hdim12' hdim3'
    have hle : toSub ((K₁ ⊓ K₂).map π) ≤ toSub (K₁.map π) ⊓ toSub (K₂.map π) :=
      fun x hx => Subgroup.map_inf_le K₁ K₂ π hx
    have hsup_sub : toSub ((K₁ ⊓ K₂).map π) ⊔ toSub (K₃.map π) = ⊤ := hsup_U (K₁ ⊓ K₂) K₃ hsup
    have hdim_ge : r ≤ Module.finrank (ZMod 3) ↥(toSub ((K₁ ⊓ K₂).map π)) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (toSub ((K₁ ⊓ K₂).map π)) (toSub (K₃.map π))
      rw [hsup_sub, finrank_top, hdimV, hdim3'] at h
      linarith
    have hdim_le : Module.finrank (ZMod 3) ↥(toSub ((K₁ ⊓ K₂).map π)) ≤ r :=
      hdim12' ▸ Submodule.finrank_mono hle
    have heq : toSub ((K₁ ⊓ K₂).map π) = toSub (K₁.map π) ⊓ toSub (K₂.map π) :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hinf_Z2 : (K₁ ⊓ K₂) ⊓ Z₂ = ⊥ := by
      have : (K₁ ⊓ K₂) ⊓ Z₂ = (K₁ ⊓ Z₂) ⊓ (K₂ ⊓ Z₂) := by ext x; simp only [Subgroup.mem_inf]; tauto
      rw [this, hAinf]
    have hcard : Nat.card ↥(K₁ ⊓ K₂) = 3 ^ r := by
      rw [hcard_K_split, hinf_Z2, Subgroup.card_bot, one_mul, hcard_toSub, heq, hdim12']
    have hexp : ∀ x ∈ K₁ ⊓ K₂, x ^ 3 = 1 := fun x hx =>
      Subgroup.mem_bot.mp (hinf_Z2 ▸ (⟨(K₁ ⊓ K₂).pow_mem hx 3, hcube_Z2 x⟩ : x ^ 3 ∈ (K₁ ⊓ K₂) ⊓ Z₂))
    exact ⟨heq, hcard, hexp⟩
  obtain ⟨hπ12, hcard12, hexp12⟩ := hactive_pair G₁ G₂ G₃ hA12 htri12_3 hdim12 hdimU3
  obtain ⟨hπ13, hcard13, hexp13⟩ := hactive_pair G₁ G₃ G₄ hA13 htri13_4 hdim13 hdimU4
  obtain ⟨hπ14, hcard14, hexp14⟩ := hactive_pair G₁ G₄ G₂ hA14 htri14_2 hdim14 hdimU2
  obtain ⟨hπ23, hcard23, hexp23⟩ := hactive_pair G₂ G₃ G₄ hA23 htri23_4 hdim23 hdimU4
  obtain ⟨hπ24, hcard24, hexp24⟩ := hactive_pair G₂ G₄ G₁ hA24 htri24_1 hdim24 hdimU1
  -- `G₁₂₃ = ⊥` and `G₁₂₄ = ⊥`!
  have h123_bot : G₁ ⊓ G₂ ⊓ G₃ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨⟨hx1, hx2⟩, hx3⟩
    have hπx : Additive.ofMul (π x) ∈ (U₁ ⊓ U₂) ⊓ U₃ := ⟨⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩, ⟨x, hx3, rfl⟩⟩
    rw [hD123, Submodule.mem_bot] at hπx
    have hxZ2 : x ∈ Z₂ := (QuotientGroup.eq_one_iff x).mp hπx
    exact Subgroup.mem_bot.mp (hA12 ▸ (⟨⟨hx1, hxZ2⟩, ⟨hx2, hxZ2⟩⟩ : x ∈ A₁ ⊓ A₂))
  have h124_bot : G₁ ⊓ G₂ ⊓ G₄ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨⟨hx1, hx2⟩, hx4⟩
    have hπx : Additive.ofMul (π x) ∈ (U₁ ⊓ U₂) ⊓ U₄ := ⟨⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩, ⟨x, hx4, rfl⟩⟩
    rw [hD124, Submodule.mem_bot] at hπx
    have hxZ2 : x ∈ Z₂ := (QuotientGroup.eq_one_iff x).mp hπx
    exact Subgroup.mem_bot.mp (hA12 ▸ (⟨⟨hx1, hxZ2⟩, ⟨hx2, hxZ2⟩⟩ : x ∈ A₁ ⊓ A₂))
  -- Step 3: `G` has exponent `3` (since `G = ⟨G₁₂, G₁₃, G₂₃⟩` and each `Gᵢⱼ` has exponent `3`)!
  have hmin2 := lem_minimal_2 hoff
  have hgen_G : Subgroup.closure ((G₁ ⊓ G₂ : Set G) ∪ (G₁ ⊓ G₃ : Set G) ∪ (G₂ ⊓ G₃ : Set G)) = ⊤ := by
    rw [Subgroup.closure_union, Subgroup.closure_union]
    change Subgroup.closure ((G₁ ⊓ G₂ : Subgroup G) : Set G) ⊔
      Subgroup.closure ((G₁ ⊓ G₃ : Subgroup G) : Set G) ⊔
      Subgroup.closure ((G₂ ⊓ G₃ : Subgroup G) : Set G) = ⊤
    rw [Subgroup.closure_eq, Subgroup.closure_eq, Subgroup.closure_eq]
    have h1 : (G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₃) = G₁ := hmin2.2.2.1.symm
    rw [h1]
    have h2 : G₁ ⊔ (G₂ ⊓ G₃) = ⊤ := by
      have hG2_le : G₂ ≤ G₁ ⊔ (G₂ ⊓ G₃) :=
        calc G₂ = (G₁ ⊓ G₂) ⊔ (G₂ ⊓ G₃) := hmin2.2.2.2.2.2.1
          _ ≤ G₁ ⊔ (G₂ ⊓ G₃) := sup_le_sup_right inf_le_left (G₂ ⊓ G₃)
      exact eq_top_iff.mpr (hpair12 ▸ sup_le le_sup_left hG2_le)
    exact h2
  have hexp3_G : ∀ g : G, g ^ 3 = 1 :=
    twoEngel_exp3_of_gen h2E _ hgen_G (by
      rintro s ((hs | hs) | hs)
      · exact hexp12 s hs
      · exact hexp13 s hs
      · exact hexp23 s hs)
  -- Step 4: `Z₂ = G'`! Since `G' ≤ Z₂` and `G/G'` is generated by the images of `G₁₂, G₁₃, G₂₃` (each of order `3^r`)!
  have hZ2_eq_G' : Z₂ = commutator G := by
    apply le_antisymm _ hG'_le_Z2
    -- `|G ⧸ G'| ≤ |G₁₂| * |G₁₃| * |G₂₃| = 3^(3r) = |G ⧸ Z₂|`!
    have hcard_GZ2 : Nat.card (G ⧸ Z₂) = 3 ^ (3 * r) := by
      have : Nat.card (G ⧸ Z₂) = Nat.card V := Nat.card_congr Additive.toMul.symm
      rw [this, card_eq_three_pow_finrank, hdimV]
    have hcard_GG' : Nat.card (G ⧸ commutator G) ≤ 3 ^ (3 * r) := by
      let qG' := QuotientGroup.mk' (commutator G)
      have hcomm_Q : ∀ a b : G ⧸ commutator G, a * b = b * a := by
        intro a b
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ b
        have h1 : qG' ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_closure ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, rfl⟩)
        rw [map_commutatorElement, commutatorElement_def] at h1
        calc qG' x * qG' y = (qG' x * qG' y * (qG' x)⁻¹ * (qG' y)⁻¹) * qG' y * qG' x := by group
          _ = 1 * qG' y * qG' x := by rw [h1]
          _ = qG' y * qG' x := by group
      let f : ↥(G₁ ⊓ G₂) × ↥(G₁ ⊓ G₃) × ↥(G₂ ⊓ G₃) → G ⧸ commutator G :=
        fun p => qG' p.1.1 * qG' p.2.1.1 * qG' p.2.2.1
      have hf_surj : Function.Surjective f := by
        -- Image of `f` is a subgroup containing `qG'(G₁₂), qG'(G₁₃), qG'(G₂₃)`, hence `⊤`!
        let Img : Subgroup (G ⧸ commutator G) :=
          { carrier := Set.range f
            one_mem' := ⟨(1, 1, 1), by simp [f]⟩
            mul_mem' := by
              rintro _ _ ⟨⟨a₁, b₁, c₁⟩, rfl⟩ ⟨⟨a₂, b₂, c₂⟩, rfl⟩
              refine ⟨(a₁ * a₂, b₁ * b₂, c₁ * c₂), ?_⟩
              dsimp only [f]; simp only [Subgroup.coe_mul, map_mul]
              -- Abelian rearrangement using `hcomm_Q`:
              calc qG' a₁.1 * qG' a₂.1 * (qG' b₁.1 * qG' b₂.1) * (qG' c₁.1 * qG' c₂.1)
                  = qG' a₁.1 * (qG' a₂.1 * qG' b₁.1) * qG' b₂.1 * qG' c₁.1 * qG' c₂.1 := by group
                _ = qG' a₁.1 * (qG' b₁.1 * qG' a₂.1) * qG' b₂.1 * qG' c₁.1 * qG' c₂.1 := by rw [hcomm_Q (qG' a₂.1) (qG' b₁.1)]
                _ = qG' a₁.1 * qG' b₁.1 * (qG' a₂.1 * qG' b₂.1 * qG' c₁.1) * qG' c₂.1 := by group
                _ = qG' a₁.1 * qG' b₁.1 * (qG' c₁.1 * (qG' a₂.1 * qG' b₂.1)) * qG' c₂.1 := by rw [hcomm_Q (qG' a₂.1 * qG' b₂.1) (qG' c₁.1)]
                _ = (qG' a₁.1 * qG' b₁.1 * qG' c₁.1) * (qG' a₂.1 * qG' b₂.1 * qG' c₂.1) := by group
            inv_mem' := by
              rintro _ ⟨⟨a, b, c⟩, rfl⟩
              refine ⟨(a⁻¹, b⁻¹, c⁻¹), ?_⟩
              dsimp only [f]; simp only [Subgroup.coe_inv, map_inv]
              calc (qG' a.1)⁻¹ * (qG' b.1)⁻¹ * (qG' c.1)⁻¹
                  = (qG' a.1)⁻¹ * ((qG' b.1)⁻¹ * (qG' c.1)⁻¹) := by group
                _ = ((qG' b.1)⁻¹ * (qG' c.1)⁻¹) * (qG' a.1)⁻¹ := hcomm_Q _ _
                _ = (qG' c.1)⁻¹ * (qG' b.1)⁻¹ * (qG' a.1)⁻¹ := by rw [hcomm_Q (qG' b.1)⁻¹ (qG' c.1)⁻¹]
                _ = (qG' a.1 * qG' b.1 * qG' c.1)⁻¹ := by group }
        have htop : Img = ⊤ := by
          rw [eq_top_iff]; intro q _
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
          have hg : g ∈ Subgroup.closure ((G₁ ⊓ G₂ : Set G) ∪ (G₁ ⊓ G₃ : Set G) ∪ (G₂ ⊓ G₃ : Set G)) :=
            hgen_G ▸ Subgroup.mem_top g
          refine Subgroup.closure_induction
            (p := fun g _ => qG' g ∈ Img)
            (fun s hs => ?_)
            (by rw [map_one]; exact Img.one_mem)
            (fun a b _ _ ha hb => by rw [map_mul]; exact Img.mul_mem ha hb)
            (fun a _ ha => by rw [map_inv]; exact Img.inv_mem ha)
            hg
          rcases hs with (hs | hs) | hs
          · exact ⟨(⟨s, hs⟩, 1, 1), by simp [f]⟩
          · exact ⟨(1, ⟨s, hs⟩, 1), by simp [f]⟩
          · exact ⟨(1, 1, ⟨s, hs⟩), by simp [f]⟩
        intro q; exact (htop ▸ Subgroup.mem_top q : q ∈ Img)
      calc Nat.card (G ⧸ commutator G)
          ≤ Nat.card (↥(G₁ ⊓ G₂) × ↥(G₁ ⊓ G₃) × ↥(G₂ ⊓ G₃)) := Nat.card_le_card_of_surjective f hf_surj
        _ = 3 ^ r * (3 ^ r * 3 ^ r) := by rw [Nat.card_prod, Nat.card_prod, hcard12, hcard13, hcard23]
        _ = 3 ^ (3 * r) := by rw [← pow_add, ← pow_add]; congr 1; omega
    -- Since `commutator G ≤ Z₂` and `|G / commutator G| ≤ |G / Z₂|`, `commutator G = Z₂`!
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator G)
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₂
    have hle_card : Nat.card ↥Z₂ ≤ Nat.card ↥(commutator G) := by
      have hmul : Nat.card (G ⧸ Z₂) * Nat.card ↥Z₂ ≤ Nat.card (G ⧸ Z₂) * Nat.card ↥(commutator G) := by
        rw [← h2, h1]; exact Nat.mul_le_mul_right _ (hcard_GZ2 ▸ hcard_GG')
      exact Nat.le_of_mul_le_mul_left hmul Nat.card_pos
    exact (Subgroup.eq_of_le_of_card_ge hG'_le_Z2 hle_card).symm.le
  -- Step 5: `Aᵢ = commutator Gᵢ` for `i = 1, 2, 3`, and `ψ : G' →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa)`!
  -- First show `G'` is abelian (`[G', Z₂] = ⊥` since `G' = Z₂` and `Z₂` is abelian: wait, `[Z₂, G'] = 1`
  -- by Three Subgroups / `hopkins_levi_odd`: for `a ∈ Z₂, x, y ∈ G`, `⁅a, ⁅x, y⁆⁆ = ⁅⁅x, y⁆, a⁆⁻¹ = 1`!)
  have hZ2_comm : ∀ a b : ↥Z₂, a * b = b * a := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    rw [hZ2_eq_G'] at hb
    change b ∈ ⁅(⊤ : Subgroup G), ⊤⁆ at hb
    rw [Subgroup.commutator_def] at hb
    have hcent : b ∈ Subgroup.centralizer {a} := by
      refine Subgroup.closure_induction
        (p := fun b _ => b ∈ Subgroup.centralizer {a})
        (fun g hg => ?_)
        (Subgroup.centralizer {a}).one_mem
        (fun u v _ _ hu hv => (Subgroup.centralizer {a}).mul_mem hu hv)
        (fun u _ hu => (Subgroup.centralizer {a}).inv_mem hu)
        hb
      rcases hg with ⟨x, _, y, _, rfl⟩
      rw [Subgroup.mem_centralizer_iff]; intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      have h0 : ⁅⁅x, y⁆, z⁆ = 1 := by
        rw [← hT_cyc x y z]
        have hz' := Subgroup.mem_center_iff.mp (ha x) y
        calc ⁅⁅y, z⁆, x⁆ = ⁅⁅z, x⁆, y⁆ := (hT_cyc y z x).symm
          _ = ⁅z, x⁆ * y * ⁅z, x⁆⁻¹ * y⁻¹ := rfl
          _ = (y * ⁅z, x⁆) * ⁅z, x⁆⁻¹ * y⁻¹ := by rw [← hz']
          _ = 1 := by group
      change ⁅x, y⁆ * z * ⁅x, y⁆⁻¹ * z⁻¹ = 1 at h0
      calc z * ⁅x, y⁆ = (⁅x, y⁆ * z * ⁅x, y⁆⁻¹ * z⁻¹)⁻¹ * ⁅x, y⁆ * z := by group
        _ = 1⁻¹ * ⁅x, y⁆ * z := by rw [h0]
        _ = ⁅x, y⁆ * z := by group
    exact Subgroup.mem_centralizer_iff.mp hcent a rfl
  letI : CommGroup ↥Z₂ := { (inferInstance : Group ↥Z₂) with mul_comm := hZ2_comm }
  let Z₂a := Additive ↥Z₂
  have hZ2_3 : ∀ a : Z₂a, 3 • a = 0 := fun a => by
    change Additive.ofMul ((Additive.toMul a) ^ 3) = Additive.ofMul 1
    congr 1; apply Subtype.ext; exact hexp3_G (Additive.toMul a).1
  letI : Module (ZMod 3) Z₂a := zmod3Module hZ2_3
  -- Linear map `ψ : Z₂a →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa)` sending `a ↦ (v ↦ ⁅a, rep v⁆)`!
  have hψ_mem : ∀ (a : ↥Z₂) (g : G), ⁅a.1, g⁆ ∈ W := fun a g => by
    change ⁅a.1, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨a.1, by rw [Subgroup.top_lowerCentralSeries_one, ← hZ2_eq_G']; exact a.2, g, Subgroup.mem_top _, rfl⟩
  have hψ_wd : ∀ (a : ↥Z₂) (g₁ g₂ : G), π g₁ = π g₂ → ⁅a.1, g₁⁆ = ⁅a.1, g₂⁆ := by
    intro a g₁ g₂ h
    have hd_π : π (g₁ * g₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have hd : g₁ * g₂⁻¹ ∈ Z₂ := (QuotientGroup.eq_one_iff _).mp hd_π
    have hc : a.1 * (g₁ * g₂⁻¹) = (g₁ * g₂⁻¹) * a.1 := congrArg Subtype.val (hZ2_comm a ⟨g₁ * g₂⁻¹, hd⟩)
    have h0 : ⁅a.1, g₁ * g₂⁻¹⁆ = 1 := by simp only [commutatorElement_def]; rw [hc]; group
    have hmul : ⁅a.1, (g₁ * g₂⁻¹) * g₂⁆ = ⁅a.1, g₁ * g₂⁻¹⁆ * ⁅a.1, g₂⁆ := by
      have hc2 := Subgroup.mem_center_iff.mp (a.2 g₂) (g₁ * g₂⁻¹)
      calc ⁅a.1, (g₁ * g₂⁻¹) * g₂⁆ = ⁅a.1, g₁ * g₂⁻¹⁆ * ((g₁ * g₂⁻¹) * ⁅a.1, g₂⁆ * (g₁ * g₂⁻¹)⁻¹) := by
            simp only [commutatorElement_def]; group
        _ = ⁅a.1, g₁ * g₂⁻¹⁆ * ⁅a.1, g₂⁆ := by rw [hc2]; group
    rw [inv_mul_cancel_right, h0, one_mul] at hmul
    exact hmul
  have hψ_add_v : ∀ (a : ↥Z₂) (v₁ v₂ : V),
      (⟨⁅a.1, rep (v₁ + v₂)⁆, hψ_mem a _⟩ : ↥W) =
      ⟨⁅a.1, rep v₁⁆, hψ_mem a _⟩ * ⟨⁅a.1, rep v₂⁆, hψ_mem a _⟩ := by
    intro a v₁ v₂
    apply Subtype.ext
    change ⁅a.1, rep (v₁ + v₂)⁆ = ⁅a.1, rep v₁⁆ * ⁅a.1, rep v₂⁆
    have hπ : π (rep (v₁ + v₂)) = π (rep v₁ * rep v₂) := by rw [map_mul, hrep, hrep, hrep]; rfl
    rw [hψ_wd a _ _ hπ]
    have hc := Subgroup.mem_center_iff.mp (a.2 (rep v₂)) (rep v₁)
    calc ⁅a.1, rep v₁ * rep v₂⁆ = ⁅a.1, rep v₁⁆ * (rep v₁ * ⁅a.1, rep v₂⁆ * (rep v₁)⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = ⁅a.1, rep v₁⁆ * ⁅a.1, rep v₂⁆ := by rw [hc]; group
  have hψ_add_a : ∀ (a₁ a₂ : ↥Z₂) (v : V),
      (⟨⁅(a₁ * a₂).1, rep v⁆, hψ_mem (a₁ * a₂) _⟩ : ↥W) =
      ⟨⁅a₁.1, rep v⁆, hψ_mem a₁ _⟩ * ⟨⁅a₂.1, rep v⁆, hψ_mem a₂ _⟩ := by
    intro a₁ a₂ v
    apply Subtype.ext
    have hc := Subgroup.mem_center_iff.mp (a₂.2 (rep v)) a₁.1
    have hc2 := Subgroup.mem_center_iff.mp (a₂.2 (rep v)) ⁅a₁.1, rep v⁆
    calc ⁅a₁.1 * a₂.1, rep v⁆ = a₁.1 * ⁅a₂.1, rep v⁆ * a₁.1⁻¹ * ⁅a₁.1, rep v⁆ := by
          simp only [commutatorElement_def]; group
      _ = (⁅a₂.1, rep v⁆ * a₁.1) * a₁.1⁻¹ * ⁅a₁.1, rep v⁆ := by rw [hc]
      _ = ⁅a₂.1, rep v⁆ * ⁅a₁.1, rep v⁆ := by group
      _ = ⁅a₁.1, rep v⁆ * ⁅a₂.1, rep v⁆ := hc2.symm
  let ψ : Z₂a →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa) :=
    { toFun := fun a =>
        { toFun := fun v => Additive.ofMul ⟨⁅(Additive.toMul a).1, rep v⁆, hψ_mem _ _⟩
          map_add' := fun v₁ v₂ => hψ_add_v (Additive.toMul a) v₁ v₂
          map_smul' := fun c v => map_nsmul
            ({ toFun := fun v => Additive.ofMul ⟨⁅(Additive.toMul a).1, rep v⁆, hψ_mem _ _⟩
               map_zero' := by
                 have hπ : π (rep 0) = π 1 := by rw [hrep, map_one]; rfl
                 apply congrArg Additive.ofMul; apply Subtype.ext
                 change ⁅(Additive.toMul a).1, rep 0⁆ = 1
                 rw [hψ_wd _ _ _ hπ]; simp
               map_add' := fun v₁ v₂ => hψ_add_v (Additive.toMul a) v₁ v₂ } : V →+ Wa) c.val v }
      map_add' := fun a₁ a₂ => LinearMap.ext fun v => hψ_add_a (Additive.toMul a₁) (Additive.toMul a₂) v
      map_smul' := fun c a => LinearMap.ext fun v => map_nsmul
          ({ toFun := fun a => Additive.ofMul ⟨⁅(Additive.toMul a).1, rep v⁆, hψ_mem _ _⟩
             map_zero' := by apply congrArg Additive.ofMul; apply Subtype.ext; simp
             map_add' := fun a₁ a₂ => hψ_add_a (Additive.toMul a₁) (Additive.toMul a₂) v } : Z₂a →+ Wa) c.val a }
  -- Kernel of `ψ` is `{a ∈ Z₂ | a ∈ Z}`!
  have hψ_ker : ∀ a : Z₂a, ψ a = 0 ↔ (Additive.toMul a).1 ∈ Z := fun a => by
    constructor
    · intro h0
      rw [Subgroup.mem_center_iff]; intro g
      have hg : ⁅(Additive.toMul a).1, g⁆ = 1 := by
        have h1 := congrArg (fun f : V →ₗ[ZMod 3] Wa => (Additive.toMul (f (Additive.ofMul (π g)))).1) h0
        have h2 := hψ_wd (Additive.toMul a) (rep (Additive.ofMul (π g))) g (hrep _)
        exact h2.symm.trans h1
      change (Additive.toMul a).1 * g * (Additive.toMul a).1⁻¹ * g⁻¹ = 1 at hg
      calc g * (Additive.toMul a).1 = ((Additive.toMul a).1 * g * (Additive.toMul a).1⁻¹ * g⁻¹)⁻¹ * (Additive.toMul a).1 * g := by group
        _ = 1⁻¹ * (Additive.toMul a).1 * g := by rw [hg]
        _ = (Additive.toMul a).1 * g := by group
    · intro haZ
      apply LinearMap.ext; intro v
      have hc := Subgroup.mem_center_iff.mp haZ (rep v)
      apply congrArg Additive.ofMul; apply Subtype.ext
      change ⁅(Additive.toMul a).1, rep v⁆ = 1
      calc ⁅(Additive.toMul a).1, rep v⁆ = (Additive.toMul a).1 * rep v * (Additive.toMul a).1⁻¹ * (rep v)⁻¹ := rfl
        _ = (rep v * (Additive.toMul a).1) * (Additive.toMul a).1⁻¹ * (rep v)⁻¹ := by rw [← hc]
        _ = 1 := by group
  -- Show `A₁ = commutator G₁` (and similarly `A₂, A₃`), and compute `|A₁| = |A₂| = |A₃| = 3^b`!
  have hAi_eq_comm : ∀ (K K' K'' : Subgroup G),
      K ⊓ Z = ⊥ → K = K' ⊔ K'' →
      (∀ x ∈ K', ∀ y ∈ K', x * y = y * x) →
      (∀ x ∈ K'', ∀ y ∈ K'', x * y = y * x) →
      K' ⊓ Z₂ = ⊥ → K'' ⊓ Z₂ = ⊥ →
      toSub (K'.map π) ⊓ toSub (K''.map π) = ⊥ →
      K ⊓ Z₂ = Subgroup.closure {g : G | ∃ x ∈ K', ∃ y ∈ K'', ⁅x, y⁆ = g} := by
    intro K K' K'' hKZ hK hK'ab hK''ab hK'Z2 hK''Z2 hdisj
    let C := Subgroup.closure {g : G | ∃ x ∈ K', ∃ y ∈ K'', ⁅x, y⁆ = g}
    have hK'le : K' ≤ K := hK ▸ le_sup_left
    have hK''le : K'' ≤ K := hK ▸ le_sup_right
    have hC_le : C ≤ K ⊓ Z₂ := by
      rw [Subgroup.closure_le]
      rintro g ⟨x, hx, y, hy, rfl⟩
      exact ⟨hcomm_mem K (hK'le hx) (hK''le hy),
        hG'_le_Z2 (Subgroup.subset_closure ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, rfl⟩)⟩
    apply le_antisymm _ hC_le
    -- Every element of `K = K' ⊔ K''` has the form `x * y * c` (`x ∈ K'`, `y ∈ K''`, `c ∈ C`)!
    have hC_cent : ∀ c ∈ C, ∀ k ∈ K, c * k = k * c := fun c hc k hk =>
      hAi_central K hKZ c (hC_le hc) k hk
    let ProdSet : Subgroup G :=
      { carrier := {g : G | ∃ x ∈ K', ∃ y ∈ K'', ∃ c ∈ C, g = x * y * c}
        one_mem' := ⟨1, K'.one_mem, 1, K''.one_mem, 1, C.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨x₁, hx1, y₁, hy1, c₁, hc1, rfl⟩ ⟨x₂, hx2, y₂, hy2, c₂, hc2, rfl⟩
          -- `y₁ * x₂ = x₂ * y₁ * ⁅y₁, x₂⁆ = x₂ * y₁ * ⁅x₂, y₁⁆⁻¹`!
          have hcomm_mem : ⁅x₂, y₁⁆⁻¹ ∈ C := C.inv_mem (Subgroup.subset_closure ⟨x₂, hx2, y₁, hy1, rfl⟩)
          have hyx : y₁ * x₂ = x₂ * y₁ * ⁅x₂, y₁⁆⁻¹ := by
            have hinv : ⁅y₁, x₂⁆ = ⁅x₂, y₁⁆⁻¹ := (commutatorElement_inv x₂ y₁).symm
            have h1 : ⁅y₁, x₂⁆ * (x₂ * y₁) = y₁ * x₂ := by simp only [commutatorElement_def]; group
            have h2 := hC_cent ⁅x₂, y₁⁆⁻¹ hcomm_mem (x₂ * y₁) (K.mul_mem (hK'le hx2) (hK''le hy1))
            rw [← h1, hinv, h2]
          refine ⟨x₁ * x₂, K'.mul_mem hx1 hx2, y₁ * y₂, K''.mul_mem hy1 hy2,
            c₁ * ⁅x₂, y₁⁆⁻¹ * c₂, C.mul_mem (C.mul_mem hc1 hcomm_mem) hc2, ?_⟩
          have hc1_comm := hC_cent c₁ hc1 (x₂ * y₂) (K.mul_mem (hK'le hx2) (hK''le hy2))
          have hcomm_y2 := hC_cent ⁅x₂, y₁⁆⁻¹ hcomm_mem y₂ (hK''le hy2)
          calc x₁ * y₁ * c₁ * (x₂ * y₂ * c₂)
              = x₁ * y₁ * (c₁ * (x₂ * y₂)) * c₂ := by group
            _ = x₁ * y₁ * ((x₂ * y₂) * c₁) * c₂ := by rw [hc1_comm]
            _ = x₁ * (y₁ * x₂) * y₂ * c₁ * c₂ := by group
            _ = x₁ * (x₂ * y₁ * ⁅x₂, y₁⁆⁻¹) * y₂ * c₁ * c₂ := by rw [hyx]
            _ = x₁ * x₂ * y₁ * (⁅x₂, y₁⁆⁻¹ * y₂) * c₁ * c₂ := by group
            _ = x₁ * x₂ * y₁ * (y₂ * ⁅x₂, y₁⁆⁻¹) * c₁ * c₂ := by rw [hcomm_y2]
            _ = x₁ * x₂ * (y₁ * y₂) * (⁅x₂, y₁⁆⁻¹ * c₁) * c₂ := by group
            _ = x₁ * x₂ * (y₁ * y₂) * (c₁ * ⁅x₂, y₁⁆⁻¹ * c₂) := by
                rw [hC_cent ⁅x₂, y₁⁆⁻¹ hcomm_mem c₁ (hC_le hc1).1]; group
        inv_mem' := by
          rintro _ ⟨x, hx, y, hy, c, hc, rfl⟩
          have hcomm_mem : ⁅x⁻¹, y⁻¹⁆⁻¹ ∈ C := C.inv_mem (Subgroup.subset_closure ⟨x⁻¹, K'.inv_mem hx, y⁻¹, K''.inv_mem hy, rfl⟩)
          have hyx : y⁻¹ * x⁻¹ = x⁻¹ * y⁻¹ * ⁅x⁻¹, y⁻¹⁆⁻¹ := by
            have hinv : ⁅y⁻¹, x⁻¹⁆ = ⁅x⁻¹, y⁻¹⁆⁻¹ := (commutatorElement_inv x⁻¹ y⁻¹).symm
            have h1 : ⁅y⁻¹, x⁻¹⁆ * (x⁻¹ * y⁻¹) = y⁻¹ * x⁻¹ := by simp only [commutatorElement_def]; group
            have h2 := hC_cent ⁅x⁻¹, y⁻¹⁆⁻¹ hcomm_mem (x⁻¹ * y⁻¹) (K.mul_mem (hK'le (K'.inv_mem hx)) (hK''le (K''.inv_mem hy)))
            rw [← h1, hinv, h2]
          refine ⟨x⁻¹, K'.inv_mem hx, y⁻¹, K''.inv_mem hy, c⁻¹ * ⁅x⁻¹, y⁻¹⁆⁻¹, C.mul_mem (C.inv_mem hc) hcomm_mem, ?_⟩
          have hc_inv := hC_cent c⁻¹ (C.inv_mem hc) (y⁻¹ * x⁻¹) (K.mul_mem (hK''le (K''.inv_mem hy)) (hK'le (K'.inv_mem hx)))
          calc (x * y * c)⁻¹ = c⁻¹ * (y⁻¹ * x⁻¹) := by group
            _ = (y⁻¹ * x⁻¹) * c⁻¹ := hc_inv
            _ = x⁻¹ * y⁻¹ * (⁅x⁻¹, y⁻¹⁆⁻¹ * c⁻¹) := by rw [hyx]; group
            _ = x⁻¹ * y⁻¹ * (c⁻¹ * ⁅x⁻¹, y⁻¹⁆⁻¹) := by
                rw [hC_cent ⁅x⁻¹, y⁻¹⁆⁻¹ hcomm_mem c⁻¹ (hC_le (C.inv_mem hc)).1] }
    have hK_le : K ≤ ProdSet := by
      rw [hK, sup_le_iff]; constructor
      · intro x hx; exact ⟨x, hx, 1, K''.one_mem, 1, C.one_mem, by simp⟩
      · intro y hy; exact ⟨1, K'.one_mem, y, hy, 1, C.one_mem, by simp⟩
    intro g ⟨hgK, hgZ2⟩
    rcases hK_le hgK with ⟨x, hx, y, hy, c, hc, rfl⟩
    have hxyZ2 : x * y ∈ Z₂ := by
      have : x * y = (x * y * c) * c⁻¹ := by group
      rw [this]; exact Z₂.mul_mem hgZ2 (Z₂.inv_mem (hC_le hc).2)
    have hπxy : π x = π y⁻¹ := by
      have h1 : π (x * y) = 1 := (QuotientGroup.eq_one_iff _).mpr hxyZ2
      rw [map_mul] at h1; rw [map_inv]; exact eq_inv_of_mul_eq_one_left h1
    have hx_in : Additive.ofMul (π x) ∈ toSub (K'.map π) ⊓ toSub (K''.map π) :=
      ⟨⟨x, hx, rfl⟩, ⟨y⁻¹, K''.inv_mem hy, hπxy.symm⟩⟩
    rw [hdisj, Submodule.mem_bot] at hx_in
    have hx1 : x = 1 := Subgroup.mem_bot.mp (hK'Z2 ▸ (⟨hx, (QuotientGroup.eq_one_iff x).mp hx_in⟩ : x ∈ K' ⊓ Z₂))
    have hy1 : y = 1 := by
      have hyZ2 : y ∈ Z₂ := by rw [hx1, one_mul] at hxyZ2; exact hxyZ2
      exact Subgroup.mem_bot.mp (hK''Z2 ▸ (⟨hy, hyZ2⟩ : y ∈ K'' ⊓ Z₂))
    rw [hx1, hy1, one_mul, one_mul]; exact hc
  -- Notice `G₁₂, G₁₃, G₂₃` are abelian (since `Gᵢⱼ ⊓ Z₂ = ⊥` and `G' ≤ Z₂`, so `[Gᵢⱼ, Gᵢⱼ] = ⊥`)!
  have hab_of_inf_Z2 : ∀ K : Subgroup G, K ⊓ Z₂ = ⊥ → ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
    intro K hK x hx y hy
    have h1 : ⁅x, y⁆ = 1 := Subgroup.mem_bot.mp (hK ▸ (⟨hcomm_mem K hx hy,
      hG'_le_Z2 (Subgroup.subset_closure ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, rfl⟩)⟩ : ⁅x, y⁆ ∈ K ⊓ Z₂))
    change x * y * x⁻¹ * y⁻¹ = 1 at h1
    calc x * y = (x * y * x⁻¹ * y⁻¹) * y * x := by group
      _ = 1 * y * x := by rw [h1]
      _ = y * x := by group
  have h12_Z2 : (G₁ ⊓ G₂) ⊓ Z₂ = ⊥ := by
    have : (G₁ ⊓ G₂) ⊓ Z₂ = A₁ ⊓ A₂ := by
      ext x; change (x ∈ G₁ ∧ x ∈ G₂) ∧ x ∈ Z₂ ↔ (x ∈ G₁ ∧ x ∈ Z₂) ∧ (x ∈ G₂ ∧ x ∈ Z₂); tauto
    rw [this, hA12]
  have h13_Z2 : (G₁ ⊓ G₃) ⊓ Z₂ = ⊥ := by
    have : (G₁ ⊓ G₃) ⊓ Z₂ = A₁ ⊓ A₃ := by
      ext x; change (x ∈ G₁ ∧ x ∈ G₃) ∧ x ∈ Z₂ ↔ (x ∈ G₁ ∧ x ∈ Z₂) ∧ (x ∈ G₃ ∧ x ∈ Z₂); tauto
    rw [this, hA13]
  have h23_Z2 : (G₂ ⊓ G₃) ⊓ Z₂ = ⊥ := by
    have : (G₂ ⊓ G₃) ⊓ Z₂ = A₂ ⊓ A₃ := by
      ext x; change (x ∈ G₂ ∧ x ∈ G₃) ∧ x ∈ Z₂ ↔ (x ∈ G₂ ∧ x ∈ Z₂) ∧ (x ∈ G₃ ∧ x ∈ Z₂); tauto
    rw [this, hA23]
  have hA1_gen : A₁ = Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₂, ∃ y ∈ G₁ ⊓ G₃, ⁅x, y⁆ = g} :=
    hAi_eq_comm G₁ (G₁ ⊓ G₂) (G₁ ⊓ G₃) hZ1 hmin2.2.2.1 (hab_of_inf_Z2 _ h12_Z2) (hab_of_inf_Z2 _ h13_Z2)
      h12_Z2 h13_Z2 (by rw [hπ12, hπ13]; rw [← hD123]; ext v; simp only [Submodule.mem_inf]; tauto)
  have hA2_gen : A₂ = Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₂, ∃ y ∈ G₂ ⊓ G₃, ⁅x, y⁆ = g} :=
    hAi_eq_comm G₂ (G₁ ⊓ G₂) (G₂ ⊓ G₃) hZ2 hmin2.2.2.2.2.2.1 (hab_of_inf_Z2 _ h12_Z2) (hab_of_inf_Z2 _ h23_Z2)
      h12_Z2 h23_Z2 (by rw [hπ12, hπ23]; rw [← hD123]; ext v; simp only [Submodule.mem_inf]; tauto)
  have hA3_gen : A₃ = Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₃, ∃ y ∈ G₂ ⊓ G₃, ⁅x, y⁆ = g} :=
    hAi_eq_comm G₃ (G₁ ⊓ G₃) (G₂ ⊓ G₃) hZ3 hmin2.1 (hab_of_inf_Z2 _ h13_Z2) (hab_of_inf_Z2 _ h23_Z2)
      h13_Z2 h23_Z2 (by rw [hπ13, hπ23]; rw [← hD123]; ext v; simp only [Submodule.mem_inf]; tauto)
  -- Compute `|A₁| = |A₂| = |A₃| = 3^b` AND `|A₁ ⊔ A₂ ⊔ A₃| = 3^(3b)` via `ψ`!
  -- Define `subZ2 : Subgroup G → Submodule (ZMod 3) Z₂a` for subgroups `≤ Z₂`!
  let subZ2 : ∀ (K : Subgroup G), K ≤ Z₂ → Submodule (ZMod 3) Z₂a := fun K _ =>
    { carrier := {a : Z₂a | (Additive.toMul a).1 ∈ K}
      zero_mem' := K.one_mem
      add_mem' := fun ha hb => K.mul_mem ha hb
      smul_mem' := fun c a ha => K.pow_mem ha c.val }
  let S1 := subZ2 A₁ inf_le_right
  let S2 := subZ2 A₂ inf_le_right
  let S3 := subZ2 A₃ inf_le_right
  -- Coordinate projections `p1, p2, p3 : V →ₗ[ZMod 3] L`:
  let p1 : V →ₗ[ZMod 3] L := (LinearMap.fst (ZMod 3) L (L × L)).comp eV.toLinearMap
  let p2 : V →ₗ[ZMod 3] L := (LinearMap.fst (ZMod 3) L L).comp ((LinearMap.snd (ZMod 3) L (L × L)).comp eV.toLinearMap)
  let p3 : V →ₗ[ZMod 3] L := (LinearMap.snd (ZMod 3) L L).comp ((LinearMap.snd (ZMod 3) L (L × L)).comp eV.toLinearMap)
  -- For `a = ⁅x, y⁆` (`x ∈ G₁₂`, `y ∈ G₁₃`), `ψ a = (B (p1 x) (p2 y)).comp p3`!
  let emb3 : (L →ₗ[ZMod 3] Wa) →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa) :=
    { toFun := fun f => f.comp p3, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hψ_A1_img : S1.map ψ = A2.map emb3 := by
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      have ha_gen : (Additive.toMul a).1 ∈ Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₂, ∃ y ∈ G₁ ⊓ G₃, ⁅x, y⁆ = g} :=
        hA1_gen ▸ ha
      have hsub : ∀ g ∈ Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₂, ∃ y ∈ G₁ ⊓ G₃, ⁅x, y⁆ = g},
          (hg : g ∈ Z₂) → ψ (Additive.ofMul ⟨g, hg⟩) ∈ A2.map emb3 := by
        intro g hg
        refine Subgroup.closure_induction
          (p := fun g _ => (hg : g ∈ Z₂) → ψ (Additive.ofMul ⟨g, hg⟩) ∈ A2.map emb3)
          (fun g hg' hgZ2 => ?_)
          (fun _ => by rw [show Additive.ofMul (⟨1, Z₂.one_mem⟩ : ↥Z₂) = 0 from rfl, map_zero]; exact (A2.map emb3).zero_mem)
          (fun u v hu hv ihu ihv huv => by
            have huZ2 : u ∈ Z₂ := (hA1_gen.symm ▸ hu).2
            have hvZ2 : v ∈ Z₂ := (hA1_gen.symm ▸ hv).2
            convert (A2.map emb3).add_mem (ihu huZ2) (ihv hvZ2) using 1
            rw [← map_add]; rfl)
          (fun u hu ihu hinv => by
            have huZ2 : u ∈ Z₂ := (hA1_gen.symm ▸ hu).2
            convert (A2.map emb3).neg_mem (ihu huZ2) using 1
            rw [← map_neg]; rfl)
          hg
        rcases hg' with ⟨x, hx, y, hy, rfl⟩
        refine ⟨B (p1 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))),
          Submodule.subset_span ⟨_, _, rfl⟩, ?_⟩
        apply LinearMap.ext; intro v
        have h1 : ψ (Additive.ofMul ⟨⁅x, y⁆, hgZ2⟩) v = T (Additive.ofMul (π x)) (Additive.ofMul (π y)) v := by
          apply congrArg Additive.ofMul; apply Subtype.ext
          exact (hT_wd _ x _ y _ (rep v) (hrep _) (hrep _) rfl).symm
        rw [h1, hT_coord]
        have hx2 : p2 (Additive.ofMul (π x)) = 0 := (hU2_iff _).mpr ⟨x, hx.2, rfl⟩
        have hx3 : p3 (Additive.ofMul (π x)) = 0 := (hU1_iff _).mpr ⟨x, hx.1, rfl⟩
        have hy1 : p1 (Additive.ofMul (π y)) = 0 := (hU3_iff _).mpr ⟨y, hy.2, rfl⟩
        have hy3 : p3 (Additive.ofMul (π y)) = 0 := (hU1_iff _).mpr ⟨y, hy.1, rfl⟩
        change B (p1 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))) (p3 v) =
          B (p1 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))) (p3 v) -
          B (p1 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p2 v) -
          B (p2 (Additive.ofMul (π x))) (p1 (Additive.ofMul (π y))) (p3 v) +
          B (p2 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p1 v) +
          B (p3 (Additive.ofMul (π x))) (p1 (Additive.ofMul (π y))) (p2 v) -
          B (p3 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))) (p1 v)
        rw [hx2, hx3, hy1, hy3]; simp
      exact hsub (Additive.toMul a).1 ha_gen (Additive.toMul a).2
    · rintro _ ⟨f, hf, rfl⟩
      refine Submodule.span_induction
        (p := fun f _ => emb3 f ∈ S1.map ψ)
        (fun f hf => ?_)
        (by rw [map_zero]; exact (S1.map ψ).zero_mem)
        (fun f₁ f₂ _ _ h1 h2 => by rw [map_add]; exact (S1.map ψ).add_mem h1 h2)
        (fun c f _ h1 => by rw [map_smul]; exact (S1.map ψ).smul_mem c h1)
        hf
      rcases hf with ⟨u, v', rfl⟩
      have hu_mem : eV.symm (u, 0, 0) ∈ toSub ((G₁ ⊓ G₂).map π) := by
        rw [hπ12]; exact ⟨(hU1_iff _).mp (by simp), (hU2_iff _).mp (by simp)⟩
      have hv_mem : eV.symm (0, v', 0) ∈ toSub ((G₁ ⊓ G₃).map π) := by
        rw [hπ13]; exact ⟨(hU1_iff _).mp (by simp), (hU3_iff _).mp (by simp)⟩
      rcases hu_mem with ⟨x, hx, hxe⟩
      rcases hv_mem with ⟨y, hy, hye⟩
      have hxy_A1 : ⁅x, y⁆ ∈ A₁ := hA1_gen.symm ▸ Subgroup.subset_closure ⟨x, hx, y, hy, rfl⟩
      refine ⟨Additive.ofMul ⟨⁅x, y⁆, hxy_A1.2⟩, hxy_A1, ?_⟩
      apply LinearMap.ext; intro w
      have h1 : ψ (Additive.ofMul ⟨⁅x, y⁆, hxy_A1.2⟩) w = T (Additive.ofMul (π x)) (Additive.ofMul (π y)) w := by
        apply congrArg Additive.ofMul; apply Subtype.ext
        exact (hT_wd _ x _ y _ (rep w) (hrep _) (hrep _) rfl).symm
      rw [h1, hT_coord]
      have hx_e : eV (Additive.ofMul (π x)) = (u, 0, 0) := by
        have : Additive.ofMul (π x) = eV.symm (u, 0, 0) := hxe
        rw [this, LinearEquiv.apply_symm_apply]
      have hy_e : eV (Additive.ofMul (π y)) = (0, v', 0) := by
        have : Additive.ofMul (π y) = eV.symm (0, v', 0) := hye
        rw [this, LinearEquiv.apply_symm_apply]
      rw [hx_e, hy_e]; simp [emb3, p3]
  -- Symmetrically for `A₂` (supported on `p2`) and `A₃` (supported on `p1`)!
  let emb1 : (L →ₗ[ZMod 3] Wa) →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa) :=
    { toFun := fun f => f.comp p1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let emb2 : (L →ₗ[ZMod 3] Wa) →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa) :=
    { toFun := fun f => f.comp p2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hψ_A2_img : S2.map ψ = A2.map emb2 := by
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      have ha_gen : (Additive.toMul a).1 ∈ Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₂, ∃ y ∈ G₂ ⊓ G₃, ⁅x, y⁆ = g} :=
        hA2_gen ▸ ha
      have hsub : ∀ g ∈ Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₂, ∃ y ∈ G₂ ⊓ G₃, ⁅x, y⁆ = g},
          (hg : g ∈ Z₂) → ψ (Additive.ofMul ⟨g, hg⟩) ∈ A2.map emb2 := by
        intro g hg
        refine Subgroup.closure_induction
          (p := fun g _ => (hg : g ∈ Z₂) → ψ (Additive.ofMul ⟨g, hg⟩) ∈ A2.map emb2)
          (fun g hg' hgZ2 => ?_)
          (fun _ => by rw [show Additive.ofMul (⟨1, Z₂.one_mem⟩ : ↥Z₂) = 0 from rfl, map_zero]; exact (A2.map emb2).zero_mem)
          (fun u v hu hv ihu ihv huv => by
            have huZ2 : u ∈ Z₂ := (hA2_gen.symm ▸ hu).2
            have hvZ2 : v ∈ Z₂ := (hA2_gen.symm ▸ hv).2
            convert (A2.map emb2).add_mem (ihu huZ2) (ihv hvZ2) using 1
            rw [← map_add]; rfl)
          (fun u hu ihu hinv => by
            have huZ2 : u ∈ Z₂ := (hA2_gen.symm ▸ hu).2
            convert (A2.map emb2).neg_mem (ihu huZ2) using 1
            rw [← map_neg]; rfl)
          hg
        rcases hg' with ⟨x, hx, y, hy, rfl⟩
        refine ⟨-(B (p1 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y)))),
          A2.neg_mem (Submodule.subset_span ⟨_, _, rfl⟩), ?_⟩
        apply LinearMap.ext; intro v
        have h1 : ψ (Additive.ofMul ⟨⁅x, y⁆, hgZ2⟩) v = T (Additive.ofMul (π x)) (Additive.ofMul (π y)) v := by
          apply congrArg Additive.ofMul; apply Subtype.ext
          exact (hT_wd _ x _ y _ (rep v) (hrep _) (hrep _) rfl).symm
        rw [h1, hT_coord]
        have hx2 : p2 (Additive.ofMul (π x)) = 0 := (hU2_iff _).mpr ⟨x, hx.2, rfl⟩
        have hx3 : p3 (Additive.ofMul (π x)) = 0 := (hU1_iff _).mpr ⟨x, hx.1, rfl⟩
        have hy1 : p1 (Additive.ofMul (π y)) = 0 := (hU3_iff _).mpr ⟨y, hy.2, rfl⟩
        have hy2 : p2 (Additive.ofMul (π y)) = 0 := (hU2_iff _).mpr ⟨y, hy.1, rfl⟩
        change -B (p1 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p2 v) =
          B (p1 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))) (p3 v) -
          B (p1 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p2 v) -
          B (p2 (Additive.ofMul (π x))) (p1 (Additive.ofMul (π y))) (p3 v) +
          B (p2 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p1 v) +
          B (p3 (Additive.ofMul (π x))) (p1 (Additive.ofMul (π y))) (p2 v) -
          B (p3 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))) (p1 v)
        rw [hx2, hx3, hy1, hy2]; simp
      exact hsub (Additive.toMul a).1 ha_gen (Additive.toMul a).2
    · rintro _ ⟨f, hf, rfl⟩
      refine Submodule.span_induction
        (p := fun f _ => emb2 f ∈ S2.map ψ)
        (fun f hf => ?_)
        (by rw [map_zero]; exact (S2.map ψ).zero_mem)
        (fun f₁ f₂ _ _ h1 h2 => by rw [map_add]; exact (S2.map ψ).add_mem h1 h2)
        (fun c f _ h1 => by rw [map_smul]; exact (S2.map ψ).smul_mem c h1)
        hf
      rcases hf with ⟨u, v', rfl⟩
      have hu_mem : eV.symm (u, 0, 0) ∈ toSub ((G₁ ⊓ G₂).map π) := by
        rw [hπ12]; exact ⟨(hU1_iff _).mp (by simp), (hU2_iff _).mp (by simp)⟩
      have hv_mem : eV.symm (0, 0, -v') ∈ toSub ((G₂ ⊓ G₃).map π) := by
        rw [hπ23]; exact ⟨(hU2_iff _).mp (by simp), (hU3_iff _).mp (by simp)⟩
      rcases hu_mem with ⟨x, hx, hxe⟩
      rcases hv_mem with ⟨y, hy, hye⟩
      have hxy_A2 : ⁅x, y⁆ ∈ A₂ := hA2_gen.symm ▸ Subgroup.subset_closure ⟨x, hx, y, hy, rfl⟩
      refine ⟨Additive.ofMul ⟨⁅x, y⁆, hxy_A2.2⟩, hxy_A2, ?_⟩
      apply LinearMap.ext; intro w
      have h1 : ψ (Additive.ofMul ⟨⁅x, y⁆, hxy_A2.2⟩) w = T (Additive.ofMul (π x)) (Additive.ofMul (π y)) w := by
        apply congrArg Additive.ofMul; apply Subtype.ext
        exact (hT_wd _ x _ y _ (rep w) (hrep _) (hrep _) rfl).symm
      rw [h1, hT_coord]
      have hx_e : eV (Additive.ofMul (π x)) = (u, 0, 0) := by
        have : Additive.ofMul (π x) = eV.symm (u, 0, 0) := hxe; rw [this, LinearEquiv.apply_symm_apply]
      have hy_e : eV (Additive.ofMul (π y)) = (0, 0, -v') := by
        have : Additive.ofMul (π y) = eV.symm (0, 0, -v') := hye; rw [this, LinearEquiv.apply_symm_apply]
      rw [hx_e, hy_e]; simp [emb2, p2]
  have hψ_A3_img : S3.map ψ = A2.map emb1 := by
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      have ha_gen : (Additive.toMul a).1 ∈ Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₃, ∃ y ∈ G₂ ⊓ G₃, ⁅x, y⁆ = g} :=
        hA3_gen ▸ ha
      have hsub : ∀ g ∈ Subgroup.closure {g : G | ∃ x ∈ G₁ ⊓ G₃, ∃ y ∈ G₂ ⊓ G₃, ⁅x, y⁆ = g},
          (hg : g ∈ Z₂) → ψ (Additive.ofMul ⟨g, hg⟩) ∈ A2.map emb1 := by
        intro g hg
        refine Subgroup.closure_induction
          (p := fun g _ => (hg : g ∈ Z₂) → ψ (Additive.ofMul ⟨g, hg⟩) ∈ A2.map emb1)
          (fun g hg' hgZ2 => ?_)
          (fun _ => by rw [show Additive.ofMul (⟨1, Z₂.one_mem⟩ : ↥Z₂) = 0 from rfl, map_zero]; exact (A2.map emb1).zero_mem)
          (fun u v hu hv ihu ihv huv => by
            have huZ2 : u ∈ Z₂ := (hA3_gen.symm ▸ hu).2
            have hvZ2 : v ∈ Z₂ := (hA3_gen.symm ▸ hv).2
            convert (A2.map emb1).add_mem (ihu huZ2) (ihv hvZ2) using 1
            rw [← map_add]; rfl)
          (fun u hu ihu hinv => by
            have huZ2 : u ∈ Z₂ := (hA3_gen.symm ▸ hu).2
            convert (A2.map emb1).neg_mem (ihu huZ2) using 1
            rw [← map_neg]; rfl)
          hg
        rcases hg' with ⟨x, hx, y, hy, rfl⟩
        refine ⟨B (p2 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))),
          Submodule.subset_span ⟨_, _, rfl⟩, ?_⟩
        apply LinearMap.ext; intro v
        have h1 : ψ (Additive.ofMul ⟨⁅x, y⁆, hgZ2⟩) v = T (Additive.ofMul (π x)) (Additive.ofMul (π y)) v := by
          apply congrArg Additive.ofMul; apply Subtype.ext
          exact (hT_wd _ x _ y _ (rep v) (hrep _) (hrep _) rfl).symm
        rw [h1, hT_coord]
        have hx1 : p1 (Additive.ofMul (π x)) = 0 := (hU3_iff _).mpr ⟨x, hx.2, rfl⟩
        have hx3 : p3 (Additive.ofMul (π x)) = 0 := (hU1_iff _).mpr ⟨x, hx.1, rfl⟩
        have hy1 : p1 (Additive.ofMul (π y)) = 0 := (hU3_iff _).mpr ⟨y, hy.2, rfl⟩
        have hy2 : p2 (Additive.ofMul (π y)) = 0 := (hU2_iff _).mpr ⟨y, hy.1, rfl⟩
        change B (p2 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p1 v) =
          B (p1 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))) (p3 v) -
          B (p1 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p2 v) -
          B (p2 (Additive.ofMul (π x))) (p1 (Additive.ofMul (π y))) (p3 v) +
          B (p2 (Additive.ofMul (π x))) (p3 (Additive.ofMul (π y))) (p1 v) +
          B (p3 (Additive.ofMul (π x))) (p1 (Additive.ofMul (π y))) (p2 v) -
          B (p3 (Additive.ofMul (π x))) (p2 (Additive.ofMul (π y))) (p1 v)
        rw [hx1, hx3, hy1, hy2]; simp
      exact hsub (Additive.toMul a).1 ha_gen (Additive.toMul a).2
    · rintro _ ⟨f, hf, rfl⟩
      refine Submodule.span_induction
        (p := fun f _ => emb1 f ∈ S3.map ψ)
        (fun f hf => ?_)
        (by rw [map_zero]; exact (S3.map ψ).zero_mem)
        (fun f₁ f₂ _ _ h1 h2 => by rw [map_add]; exact (S3.map ψ).add_mem h1 h2)
        (fun c f _ h1 => by rw [map_smul]; exact (S3.map ψ).smul_mem c h1)
        hf
      rcases hf with ⟨u, v', rfl⟩
      have hu_mem : eV.symm (0, u, 0) ∈ toSub ((G₁ ⊓ G₃).map π) := by
        rw [hπ13]; exact ⟨(hU1_iff _).mp (by simp), (hU3_iff _).mp (by simp)⟩
      have hv_mem : eV.symm (0, 0, v') ∈ toSub ((G₂ ⊓ G₃).map π) := by
        rw [hπ23]; exact ⟨(hU2_iff _).mp (by simp), (hU3_iff _).mp (by simp)⟩
      rcases hu_mem with ⟨x, hx, hxe⟩
      rcases hv_mem with ⟨y, hy, hye⟩
      have hxy_A3 : ⁅x, y⁆ ∈ A₃ := hA3_gen.symm ▸ Subgroup.subset_closure ⟨x, hx, y, hy, rfl⟩
      refine ⟨Additive.ofMul ⟨⁅x, y⁆, hxy_A3.2⟩, hxy_A3, ?_⟩
      apply LinearMap.ext; intro w
      have h1 : ψ (Additive.ofMul ⟨⁅x, y⁆, hxy_A3.2⟩) w = T (Additive.ofMul (π x)) (Additive.ofMul (π y)) w := by
        apply congrArg Additive.ofMul; apply Subtype.ext
        exact (hT_wd _ x _ y _ (rep w) (hrep _) (hrep _) rfl).symm
      rw [h1, hT_coord]
      have hx_e : eV (Additive.ofMul (π x)) = (0, u, 0) := by
        have : Additive.ofMul (π x) = eV.symm (0, u, 0) := hxe; rw [this, LinearEquiv.apply_symm_apply]
      have hy_e : eV (Additive.ofMul (π y)) = (0, 0, v') := by
        have : Additive.ofMul (π y) = eV.symm (0, 0, v') := hye; rw [this, LinearEquiv.apply_symm_apply]
      rw [hx_e, hy_e]; simp [emb1, p1]
  -- `emb1, emb2, emb3` are injective and have disjoint supports!
  have hemb1_inj : Function.Injective emb1 := fun f₁ f₂ h => by
    apply LinearMap.ext; intro x; have := congrArg (fun g : V →ₗ[ZMod 3] Wa => g (eV.symm (x, 0, 0))) h
    simpa [emb1, p1] using this
  have hemb2_inj : Function.Injective emb2 := fun f₁ f₂ h => by
    apply LinearMap.ext; intro x; have := congrArg (fun g : V →ₗ[ZMod 3] Wa => g (eV.symm (0, x, 0))) h
    simpa [emb2, p2] using this
  have hemb3_inj : Function.Injective emb3 := fun f₁ f₂ h => by
    apply LinearMap.ext; intro x; have := congrArg (fun g : V →ₗ[ZMod 3] Wa => g (eV.symm (0, 0, x))) h
    simpa [emb3, p3] using this
  have hdimS : ∀ (K : Subgroup G) (hKZ : K ⊓ Z = ⊥) (e : (L →ₗ[ZMod 3] Wa) →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa)),
      Function.Injective e → (subZ2 (K ⊓ Z₂) inf_le_right).map ψ = A2.map e →
      Nat.card ↥(K ⊓ Z₂) = 3 ^ b := by
    intro K hKZ e he hmap
    let SK := subZ2 (K ⊓ Z₂) inf_le_right
    have hinj : Function.Injective (ψ.comp SK.subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro a ha
      have haZ : (Additive.toMul a.1).1 ∈ Z := (hψ_ker a.1).mp ha
      have h1 : (Additive.toMul a.1).1 = 1 := Subgroup.mem_bot.mp (hKZ ▸ (⟨a.2.1, haZ⟩ : (Additive.toMul a.1).1 ∈ K ⊓ Z))
      exact Subtype.ext (congrArg Additive.ofMul (Subtype.ext h1))
    have hdim1 : Module.finrank (ZMod 3) ↥SK = Module.finrank (ZMod 3) ↥(SK.map ψ) := by
      have hr : LinearMap.range (ψ.comp SK.subtype) = SK.map ψ := by
        ext y; simp [Submodule.mem_map]
      rw [← hr, LinearMap.finrank_range_of_inj hinj]
    have hdim2 : Module.finrank (ZMod 3) ↥(A2.map e) = b := by
      have hr : LinearMap.range (e.comp A2.subtype) = A2.map e := by
        ext y; constructor
        · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      rw [← hr, LinearMap.finrank_range_of_inj (fun x y h => Subtype.ext (he h))]
    have hcard_eq : Nat.card ↥(K ⊓ Z₂) = Nat.card ↥SK :=
      Nat.card_congr ⟨fun x => ⟨Additive.ofMul ⟨x.1, x.2.2⟩, x.2⟩,
        fun x => ⟨(Additive.toMul x.1).1, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [hcard_eq, card_eq_three_pow_finrank, hdim1, hmap, hdim2]
  have hcardA1 : Nat.card ↥A₁ = 3 ^ b := hdimS G₁ hZ1 emb3 hemb3_inj hψ_A1_img
  have hcardA2 : Nat.card ↥A₂ = 3 ^ b := hdimS G₂ hZ2 emb2 hemb2_inj hψ_A2_img
  have hcardA3 : Nat.card ↥A₃ = 3 ^ b := hdimS G₃ hZ3 emb1 hemb1_inj hψ_A3_img
  -- Step 6: `r = e + 2 * b + 1` from `R = 3`!
  set e := Module.finrank (ZMod 3) ↥(toSub ((G₃ ⊓ G₄).map π))
  have hcard34_map : Nat.card ↥((G₃ ⊓ G₄).map π) = 3 ^ e := hcard_toSub _
  have hcard34 : Nat.card ↥(G₃ ⊓ G₄) = 3 ^ e := by
    have h34_Z2 : (G₃ ⊓ G₄) ⊓ Z₂ = ⊥ := by
      have : (G₃ ⊓ G₄) ⊓ Z₂ = A₃ ⊓ A₄ := by
        ext x; change (x ∈ G₃ ∧ x ∈ G₄) ∧ x ∈ Z₂ ↔ (x ∈ G₃ ∧ x ∈ Z₂) ∧ (x ∈ G₄ ∧ x ∈ Z₂); tauto
      rw [this, hA34]
    rw [hcard_K_split, h34_Z2, Subgroup.card_bot, one_mul, hcard34_map]
  have hcardG1 : Nat.card ↥G₁ = 3 ^ (2 * r + b) := by
    rw [hcard_K_split, hcardA1, hcard_toSub, hdimU1, mul_comm, ← pow_add]
  have hcardG2 : Nat.card ↥G₂ = 3 ^ (2 * r + b) := by
    rw [hcard_K_split, hcardA2, hcard_toSub, hdimU2, mul_comm, ← pow_add]
  have hr_eq_e2b1 : r = e + 2 * b + 1 := by
    unfold ingletonRatio at hR_eq3
    rw [hcard12, hcard13, hcard14, hcard23, hcard24, hcardG1, hcardG2, hcard34,
      h123_bot, h124_bot, Subgroup.card_bot] at hR_eq3
    have hden_ne : ((3 ^ (2 * r + b) * 3 ^ (2 * r + b) * 3 ^ e * 1 * 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_iff hden_ne] at hR_eq3
    have hnat : 3 ^ r * 3 ^ r * 3 ^ r * 3 ^ r * 3 ^ r =
        3 * (3 ^ (2 * r + b) * 3 ^ (2 * r + b) * 3 ^ e * 1 * 1) := by exact_mod_cast hR_eq3
    have hlhs : 3 ^ r * 3 ^ r * 3 ^ r * 3 ^ r * 3 ^ r = 3 ^ (5 * r) := by
      simp only [← pow_add]; congr 1; omega
    have hrhs : 3 * (3 ^ (2 * r + b) * 3 ^ (2 * r + b) * 3 ^ e * 1 * 1) =
        3 ^ (4 * r + 2 * b + e + 1) := by
      simp only [mul_one, ← pow_add, ← pow_succ']; congr 1; omega
    rw [hlhs, hrhs] at hnat
    have hexp_eq := Nat.pow_right_injective (by omega : 2 ≤ 3) hnat
    omega
  -- Step 7: `Z = W` and `|G| = 3^(3r + 3b + t)`!
  -- Show `G' = Z₂` is generated by `A₁ ⊔ A₂ ⊔ A₃ ⊔ W`, and `ψ` is injective on `S1 ⊔ S2 ⊔ S3`!
  have hS123_disj : Module.finrank (ZMod 3) ↥((S1 ⊔ S2 ⊔ S3).map ψ) = 3 * b := by
    rw [Submodule.map_sup, Submodule.map_sup, hψ_A1_img, hψ_A2_img, hψ_A3_img]
    have hinf12 : A2.map emb3 ⊓ A2.map emb2 = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨⟨f₃, _, h3⟩, ⟨f₂, _, h2⟩⟩
      apply LinearMap.ext; intro v
      have hv0 : f₃ (p3 v) = 0 := by
        have := congrArg (fun g : V →ₗ[ZMod 3] Wa => g (eV.symm (0, 0, p3 v))) (h3.trans h2.symm)
        simpa [emb3, emb2, p3, p2] using this
      rw [← h3]; exact hv0
    have hinf12_3 : (A2.map emb3 ⊔ A2.map emb2) ⊓ A2.map emb1 = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨h32, ⟨f₁, _, h1⟩⟩
      rcases Submodule.mem_sup.mp h32 with ⟨_, ⟨f₃, _, rfl⟩, _, ⟨f₂, _, rfl⟩, h32eq⟩
      apply LinearMap.ext; intro v
      have hv0 : f₁ (p1 v) = 0 := by
        have := congrArg (fun g : V →ₗ[ZMod 3] Wa => g (eV.symm (p1 v, 0, 0))) (h32eq.trans h1.symm)
        simpa [emb3, emb2, emb1, p3, p2, p1] using this.symm
      rw [← h1]; exact hv0
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A2.map emb3) (A2.map emb2)
    rw [hinf12, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A2.map emb3 ⊔ A2.map emb2) (A2.map emb1)
    rw [hinf12_3, finrank_bot, add_zero] at h2
    have hd : ∀ (e : (L →ₗ[ZMod 3] Wa) →ₗ[ZMod 3] (V →ₗ[ZMod 3] Wa)), Function.Injective e →
        Module.finrank (ZMod 3) ↥(A2.map e) = b := fun e he => by
      have hr : LinearMap.range (e.comp A2.subtype) = A2.map e := by
        ext y; constructor
        · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      rw [← hr, LinearMap.finrank_range_of_inj (fun x y h => Subtype.ext (he h))]
    rw [hd emb3 hemb3_inj, hd emb2 hemb2_inj] at h1
    rw [hd emb1 hemb1_inj] at h2
    omega
  -- Show `Z₂ = A₁ ⊔ A₂ ⊔ A₃ ⊔ W` (so `Z = W` and `|Z₂| = 3^(3b + t)`)!
  have hZ2_gen_AW : Z₂ = A₁ ⊔ A₂ ⊔ A₃ ⊔ W := by
    apply le_antisymm _ (sup_le (sup_le (sup_le inf_le_right inf_le_right) inf_le_right) (hW_le_Z.trans (center_le_secondCenter G)))
    -- `A₁ ⊔ A₂ ⊔ A₃ ⊔ W` is normal in `G` (since `W = γ₃(G)` and `[Z₂, G] ≤ W`)!
    let K := A₁ ⊔ A₂ ⊔ A₃ ⊔ W
    have hWK : W ≤ K := le_sup_right
    have hA3K : A₃ ≤ K := le_sup_right.trans le_sup_left
    have hA2K : A₂ ≤ K := le_sup_right.trans (le_sup_left.trans le_sup_left)
    have hA1K : A₁ ≤ K := le_sup_left.trans (le_sup_left.trans le_sup_left)
    have hK_norm : K.Normal := ⟨fun k hk g => by
      have hcomm : ⁅g, k⁆ ∈ W := by
        have hkZ2 : k ∈ Z₂ := (sup_le (sup_le (sup_le inf_le_right inf_le_right) inf_le_right)
          (hW_le_Z.trans (center_le_secondCenter G))) hk
        have h1 : ⁅k, g⁆ ∈ W := hψ_mem ⟨k, hkZ2⟩ g
        have h2 : ⁅g, k⁆ = ⁅k, g⁆⁻¹ := (commutatorElement_inv k g).symm
        rw [h2]; exact W.inv_mem h1
      have heq : g * k * g⁻¹ = ⁅g, k⁆ * k := by simp only [commutatorElement_def]; group
      rw [heq]; exact K.mul_mem (hWK hcomm) hk⟩
    -- In `G ⧸ K`, the three subgroups `G₁₂, G₁₃, G₂₃` commute pairwise (since `[G₁₂, G₁₃] ≤ A₁ ≤ K`,
    -- `[G₁₂, G₂₃] ≤ A₂ ≤ K`, `[G₁₃, G₂₃] ≤ A₃ ≤ K`), so `G ⧸ K` is abelian, hence `G' ≤ K`!
    let qK := QuotientGroup.mk' K
    have hK_ab : ∀ x y : G ⧸ K, x * y = y * x := by
      -- Generators `qK(G₁₂), qK(G₁₃), qK(G₂₃)` commute pairwise!
      let S_set : Set G := (G₁ ⊓ G₂ : Set G) ∪ (G₁ ⊓ G₃ : Set G) ∪ (G₂ ⊓ G₃ : Set G)
      have hpair_comm : ∀ a ∈ S_set, ∀ b ∈ S_set, qK a * qK b = qK b * qK a := by
        intro a ha b hb
        have hcomm_K : ⁅a, b⁆ ∈ K := by
          rcases ha with (ha | ha) | ha <;> rcases hb with (hb | hb) | hb
          · rw [show ⁅a, b⁆ = 1 by simp only [commutatorElement_def]; rw [hab_of_inf_Z2 _ h12_Z2 a ha b hb]; group]; exact K.one_mem
          · exact hA1K (hA1_gen.symm ▸ Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩)
          · exact hA2K (hA2_gen.symm ▸ Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩)
          · have : ⁅b, a⁆ ∈ A₁ := hA1_gen.symm ▸ Subgroup.subset_closure ⟨b, hb, a, ha, rfl⟩
            rw [← commutatorElement_inv b a]; exact K.inv_mem (hA1K this)
          · rw [show ⁅a, b⁆ = 1 by simp only [commutatorElement_def]; rw [hab_of_inf_Z2 _ h13_Z2 a ha b hb]; group]; exact K.one_mem
          · exact hA3K (hA3_gen.symm ▸ Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩)
          · have : ⁅b, a⁆ ∈ A₂ := hA2_gen.symm ▸ Subgroup.subset_closure ⟨b, hb, a, ha, rfl⟩
            rw [← commutatorElement_inv b a]; exact K.inv_mem (hA2K this)
          · have : ⁅b, a⁆ ∈ A₃ := hA3_gen.symm ▸ Subgroup.subset_closure ⟨b, hb, a, ha, rfl⟩
            rw [← commutatorElement_inv b a]; exact K.inv_mem (hA3K this)
          · rw [show ⁅a, b⁆ = 1 by simp only [commutatorElement_def]; rw [hab_of_inf_Z2 _ h23_Z2 a ha b hb]; group]; exact K.one_mem
        have h1 : qK ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm_K
        rw [map_commutatorElement, commutatorElement_def] at h1
        calc qK a * qK b = (qK a * qK b * (qK a)⁻¹ * (qK b)⁻¹) * qK b * qK a := by group
          _ = 1 * qK b * qK a := by rw [h1]
          _ = qK b * qK a := by group
      -- By closure induction twice on `hgen_G`, all elements of `G ⧸ K` commute!
      have hleft : ∀ a ∈ S_set, ∀ y : G, qK a * qK y = qK y * qK a := by
        intro a ha y
        have hy : y ∈ Subgroup.closure S_set := hgen_G ▸ Subgroup.mem_top y
        refine Subgroup.closure_induction
          (p := fun y _ => qK a * qK y = qK y * qK a)
          (fun b hb => hpair_comm a ha b hb)
          (by simp)
          (fun u v _ _ hu hv => by rw [map_mul, ← mul_assoc, hu, mul_assoc, hv, ← mul_assoc])
          (fun u _ hu => by
            rw [map_inv]
            calc qK a * (qK u)⁻¹ = (qK u)⁻¹ * (qK u * qK a) * (qK u)⁻¹ := by group
              _ = (qK u)⁻¹ * (qK a * qK u) * (qK u)⁻¹ := by rw [← hu]
              _ = (qK u)⁻¹ * qK a := by group)
          hy
      intro x y
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective K x
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective K y
      have hg1 : g₁ ∈ Subgroup.closure S_set := hgen_G ▸ Subgroup.mem_top g₁
      refine Subgroup.closure_induction
        (p := fun g₁ _ => qK g₁ * qK g₂ = qK g₂ * qK g₁)
        (fun a ha => hleft a ha g₂)
        (by simp)
        (fun u v _ _ hu hv => by rw [map_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc])
        (fun u _ hu => by
          rw [map_inv]
          calc (qK u)⁻¹ * qK g₂ = (qK u)⁻¹ * (qK g₂ * qK u) * (qK u)⁻¹ := by group
            _ = (qK u)⁻¹ * (qK u * qK g₂) * (qK u)⁻¹ := by rw [← hu]
            _ = qK g₂ * (qK u)⁻¹ := by group)
        hg1
    change Z₂ ≤ K
    rw [hZ2_eq_G']
    change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ K
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨x, _, y, _, rfl⟩
    change ⁅x, y⁆ ∈ K
    rw [← QuotientGroup.eq_one_iff]
    change qK ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_def, hK_ab (qK x) (qK y)]; group
  -- Hence `Z = W` and `|Z₂| = 3^(3b + t)`!
  have hZ_eq_W : Z = W := by
    apply le_antisymm _ hW_le_Z
    intro z hz
    have hzZ2 : z ∈ Z₂ := center_le_secondCenter G hz
    have hmem : Additive.ofMul (⟨z, hzZ2⟩ : ↥Z₂) ∈ S1 ⊔ S2 ⊔ S3 ⊔ subZ2 W (hW_le_Z.trans (center_le_secondCenter G)) := by
      have hzK : z ∈ A₁ ⊔ A₂ ⊔ A₃ ⊔ W := hZ2_gen_AW ▸ hzZ2
      -- Convert subgroup sup in abelian `Z₂` to submodule sup!
      have hsup_eq : ∀ (P Q : Subgroup G) (hP : P ≤ Z₂) (hQ : Q ≤ Z₂),
          subZ2 (P ⊔ Q) (sup_le hP hQ) = subZ2 P hP ⊔ subZ2 Q hQ := by
        intro P Q hP hQ
        apply le_antisymm
        · intro a ha
          have ha' : (Additive.toMul a).1 ∈ P ⊔ Q := ha
          haveI : (P.subgroupOf Z₂).Normal := ⟨fun x hx g => by
            rw [hZ2_comm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
          have ha_sub : Additive.toMul a ∈ P.subgroupOf Z₂ ⊔ Q.subgroupOf Z₂ := by
            have h1 : (P ⊔ Q).subgroupOf Z₂ = P.subgroupOf Z₂ ⊔ Q.subgroupOf Z₂ := by
              rw [← Subgroup.map_subtype_inj]
              simp [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le, hP, hQ, sup_le hP hQ]
            rw [← h1]; exact ha'
          obtain ⟨p, hp, q, hq, hpq⟩ := (mem_sup_iff_mul_of_normal_left (N := P.subgroupOf Z₂) (B := Q.subgroupOf Z₂) (Additive.toMul a)).mp ha_sub
          have : a = Additive.ofMul p + Additive.ofMul q := by
            change Additive.toMul a = p * q; exact hpq.symm
          rw [this]; exact Submodule.add_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hq)
        · exact sup_le (fun a ha => (le_sup_left : P ≤ P ⊔ Q) ha) (fun a ha => (le_sup_right : Q ≤ P ⊔ Q) ha)
      have h12 : A₁ ⊔ A₂ ≤ Z₂ := sup_le inf_le_right inf_le_right
      have h123 : A₁ ⊔ A₂ ⊔ A₃ ≤ Z₂ := sup_le h12 inf_le_right
      have hW_Z2 : W ≤ Z₂ := hW_le_Z.trans (center_le_secondCenter G)
      have hsup123 : subZ2 (A₁ ⊔ A₂ ⊔ A₃ ⊔ W) (sup_le h123 hW_Z2) =
          S1 ⊔ S2 ⊔ S3 ⊔ subZ2 W hW_Z2 := by
        rw [hsup_eq (A₁ ⊔ A₂ ⊔ A₃) W h123 hW_Z2, hsup_eq (A₁ ⊔ A₂) A₃ h12 inf_le_right,
          hsup_eq A₁ A₂ inf_le_right inf_le_right]
      rw [← hsup123]; exact hzK
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huw⟩
    -- Apply `ψ` to `u + w = z`: since `z, w ∈ Z`, `ψ u = 0`, so `u = 0` (as `dim (S1⊔S2⊔S3) ≤ 3b = dim ((S1⊔S2⊔S3).map ψ)`)!
    have hψu : ψ u = 0 := by
      have h1 : ψ (u + w) = 0 := (hψ_ker _).mpr (by rw [huw]; exact hz)
      have h2 : ψ w = 0 := (hψ_ker w).mpr (hW_le_Z hw)
      rw [map_add, h2, add_zero] at h1; exact h1
    have hdim_S123_le : Module.finrank (ZMod 3) ↥(S1 ⊔ S2 ⊔ S3) ≤ 3 * b := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S1 S2
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (S1 ⊔ S2) S3
      have hd1 : Module.finrank (ZMod 3) ↥S1 = b := by
        have hc : Nat.card ↥S1 = 3 ^ b := by
          rw [← hcardA1]; exact Nat.card_congr ⟨fun x => ⟨(Additive.toMul x.1).1, x.2⟩,
            fun x => ⟨Additive.ofMul ⟨x.1, x.2.2⟩, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        rw [card_eq_three_pow_finrank] at hc; exact Nat.pow_right_injective (by omega) hc
      have hd2 : Module.finrank (ZMod 3) ↥S2 = b := by
        have hc : Nat.card ↥S2 = 3 ^ b := by
          rw [← hcardA2]; exact Nat.card_congr ⟨fun x => ⟨(Additive.toMul x.1).1, x.2⟩,
            fun x => ⟨Additive.ofMul ⟨x.1, x.2.2⟩, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        rw [card_eq_three_pow_finrank] at hc; exact Nat.pow_right_injective (by omega) hc
      have hd3 : Module.finrank (ZMod 3) ↥S3 = b := by
        have hc : Nat.card ↥S3 = 3 ^ b := by
          rw [← hcardA3]; exact Nat.card_congr ⟨fun x => ⟨(Additive.toMul x.1).1, x.2⟩,
            fun x => ⟨Additive.ofMul ⟨x.1, x.2.2⟩, x.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        rw [card_eq_three_pow_finrank] at hc; exact Nat.pow_right_injective (by omega) hc
      omega
    have hψ_inj_S123 : Function.Injective (ψ.comp (S1 ⊔ S2 ⊔ S3).subtype) := by
      have hr := LinearMap.finrank_range_add_finrank_ker (ψ.comp (S1 ⊔ S2 ⊔ S3).subtype)
      have hrange : LinearMap.range (ψ.comp (S1 ⊔ S2 ⊔ S3).subtype) = (S1 ⊔ S2 ⊔ S3).map ψ := by
        ext y; constructor
        · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      rw [hrange, hS123_disj] at hr
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hu0 : u = 0 := congrArg Subtype.val (hψ_inj_S123 (show (ψ.comp (S1 ⊔ S2 ⊔ S3).subtype) ⟨u, hu⟩ =
      (ψ.comp (S1 ⊔ S2 ⊔ S3).subtype) 0 by change ψ u = ψ 0; rw [hψu, map_zero]))
    rw [hu0, zero_add] at huw
    have : z = (Additive.toMul w).1 := congrArg (fun a : Z₂a => (Additive.toMul a).1) huw.symm
    rw [this]; exact hw
  have hcardZ : Nat.card ↥Z = 3 ^ t := by
    rw [hZ_eq_W]
    have : Nat.card ↥W = Nat.card Wa := Nat.card_congr Additive.toMul.symm
    rw [this]; exact card_eq_three_pow_finrank
  have hcardZ2 : Nat.card ↥Z₂ = 3 ^ (3 * b + t) := by
    -- By rank-nullity on `ψ : Z₂a →ₗ (V →ₗ Wa)`, `ker ψ = Z` (dim `t`) and `range ψ = (S1 ⊔ S2 ⊔ S3).map ψ` (dim `3b`)!
    have hker_eq : LinearMap.ker ψ = subZ2 Z (center_le_secondCenter G) := by
      ext a; exact hψ_ker a
    have hrange_eq : LinearMap.range ψ = (S1 ⊔ S2 ⊔ S3).map ψ := by
      apply le_antisymm _ (fun y ⟨a, _, hy⟩ => ⟨a, hy⟩)
      rintro _ ⟨a, rfl⟩
      -- `a ∈ Z₂ = A₁ ⊔ A₂ ⊔ A₃ ⊔ W`:
      have ha_mem : a ∈ S1 ⊔ S2 ⊔ S3 ⊔ subZ2 W (hW_le_Z.trans (center_le_secondCenter G)) := by
        have hsup_eq : ∀ (P Q : Subgroup G) (hP : P ≤ Z₂) (hQ : Q ≤ Z₂),
            subZ2 (P ⊔ Q) (sup_le hP hQ) = subZ2 P hP ⊔ subZ2 Q hQ := by
          intro P Q hP hQ
          apply le_antisymm
          · intro x hx
            haveI : (P.subgroupOf Z₂).Normal := ⟨fun u hu g => by
              rw [hZ2_comm g u, mul_assoc, mul_inv_cancel, mul_one]; exact hu⟩
            have hx_sub : Additive.toMul x ∈ P.subgroupOf Z₂ ⊔ Q.subgroupOf Z₂ := by
              have h1 : (P ⊔ Q).subgroupOf Z₂ = P.subgroupOf Z₂ ⊔ Q.subgroupOf Z₂ := by
                rw [← Subgroup.map_subtype_inj]
                simp [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le, hP, hQ, sup_le hP hQ]
              rw [← h1]; exact hx
            obtain ⟨p, hp, q, hq, hpq⟩ := (mem_sup_iff_mul_of_normal_left (N := P.subgroupOf Z₂) (B := Q.subgroupOf Z₂) (Additive.toMul x)).mp hx_sub
            have : x = Additive.ofMul p + Additive.ofMul q := by change Additive.toMul x = p * q; exact hpq.symm
            rw [this]; exact Submodule.add_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hq)
          · exact sup_le (fun x hx => (le_sup_left : P ≤ P ⊔ Q) hx) (fun x hx => (le_sup_right : Q ≤ P ⊔ Q) hx)
        have h12 : A₁ ⊔ A₂ ≤ Z₂ := sup_le inf_le_right inf_le_right
        have h123 : A₁ ⊔ A₂ ⊔ A₃ ≤ Z₂ := sup_le h12 inf_le_right
        have hW_Z2 : W ≤ Z₂ := hW_le_Z.trans (center_le_secondCenter G)
        have hsup123 : subZ2 (A₁ ⊔ A₂ ⊔ A₃ ⊔ W) (sup_le h123 hW_Z2) =
            S1 ⊔ S2 ⊔ S3 ⊔ subZ2 W hW_Z2 := by
          rw [hsup_eq (A₁ ⊔ A₂ ⊔ A₃) W h123 hW_Z2, hsup_eq (A₁ ⊔ A₂) A₃ h12 inf_le_right,
            hsup_eq A₁ A₂ inf_le_right inf_le_right]
        rw [← hsup123]
        change (Additive.toMul a).1 ∈ A₁ ⊔ A₂ ⊔ A₃ ⊔ W
        rw [← hZ2_gen_AW]; exact (Additive.toMul a).2
      rcases Submodule.mem_sup.mp ha_mem with ⟨u, hu, w, hw, rfl⟩
      refine ⟨u, hu, ?_⟩
      rw [map_add, (hψ_ker w).mpr (hW_le_Z hw), add_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hrange_eq, hS123_disj, hker_eq] at hrn
    have hdim_ker : Module.finrank (ZMod 3) ↥(subZ2 Z (center_le_secondCenter G)) = t := by
      have hc : Nat.card ↥(subZ2 Z (center_le_secondCenter G)) = 3 ^ t := by
        rw [← hcardZ]
        exact Nat.card_congr ⟨fun x => ⟨(Additive.toMul x.1).1, x.2⟩,
          fun x => ⟨Additive.ofMul ⟨x.1, center_le_secondCenter G x.2⟩, x.2⟩,
          fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      rw [card_eq_three_pow_finrank] at hc
      exact Nat.pow_right_injective (by omega) hc
    have hcard_Z2a : Nat.card ↥Z₂ = Nat.card Z₂a := Nat.card_congr Additive.toMul.symm
    rw [hcard_Z2a, card_eq_three_pow_finrank, ← hrn, hdim_ker]
  have hcardG : Nat.card G = 3 ^ (3 * r + 3 * b + t) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₂
    have h2 : Nat.card (G ⧸ Z₂) = 3 ^ (3 * r) := by
      have : Nat.card (G ⧸ Z₂) = Nat.card V := Nat.card_congr Additive.toMul.symm
      rw [this, card_eq_three_pow_finrank, hdimV]
    rw [h1, h2, hcardZ2, ← pow_add]; congr 1; omega
  have hZ2_idx : Z₂.index = 3 ^ (3 * r) := by
    have : Z₂.index = Nat.card (G ⧸ Z₂) := rfl
    rw [this]; have h2 : Nat.card (G ⧸ Z₂) = Nat.card V := Nat.card_congr Additive.toMul.symm
    rw [h2, card_eq_three_pow_finrank, hdimV]
  -- Step 8: `e + t ≤ r`!
  -- By `thm_central_profile` (b), every order-3 subgroup `N ≤ Z` has `centralLiftDiff G₃ G₄ N = N`,
  -- so `centralLiftDiff G₃ G₄ Z le_rfl = Z`!
  have het_le_r : e + t ≤ r := by
    have hmap_inf_eq_sup_inf : ∀ (N : Subgroup G) [N.Normal], N ⊓ G₄ = ⊥ →
        Nat.card ↥(G₃.map (QuotientGroup.mk' N) ⊓ G₄.map (QuotientGroup.mk' N)) =
        Nat.card ↥((N ⊔ G₃) ⊓ G₄) := fun N _ hN4 => by
      let πN := QuotientGroup.mk' N
      symm
      refine Nat.card_congr (Equiv.ofBijective
        (fun x : ↥((N ⊔ G₃) ⊓ G₄) =>
          (⟨πN x.1, by
            rcases (mem_sup_iff_mul_of_normal_left x.1).mp x.2.1 with ⟨n, hn, g₃, hg₃, hx⟩
            refine ⟨⟨g₃, hg₃, ?_⟩, ⟨x.1, x.2.2, rfl⟩⟩
            have hn1 : πN n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
            rw [← hx, map_mul, hn1, one_mul]⟩ :
            ↥(G₃.map πN ⊓ G₄.map πN)))
        ⟨fun a b h => by
          apply Subtype.ext
          have hab : πN a.1 = πN b.1 := congrArg Subtype.val h
          have hq : πN (a.1 * b.1⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
          have hmem : a.1 * b.1⁻¹ ∈ N ⊓ G₄ :=
            ⟨(QuotientGroup.eq_one_iff _).mp hq, G₄.mul_mem a.2.2 (G₄.inv_mem b.2.2)⟩
          exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hN4 ▸ hmem)),
         fun ⟨q, ⟨g₃, hg₃, hq₃⟩, ⟨g₄, hg₄, hq₄⟩⟩ => by
          have hq_eq : πN (g₄ * g₃⁻¹) = 1 := by rw [map_mul, map_inv, hq₄, hq₃, mul_inv_cancel]
          have hdiff : g₄ * g₃⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp hq_eq
          have hmem : g₄ ∈ (N ⊔ G₃) ⊓ G₄ :=
            ⟨by rw [show g₄ = (g₄ * g₃⁻¹) * g₃ by group]
                exact (N ⊔ G₃).mul_mem ((le_sup_left : N ≤ N ⊔ G₃) hdiff) ((le_sup_right : G₃ ≤ N ⊔ G₃) hg₃), hg₄⟩
          exact ⟨⟨g₄, hmem⟩, Subtype.ext hq₄⟩⟩)
    have hLD_eq_Z : centralLiftDiff G₃ G₄ Z le_rfl = Z := by
      apply le_antisymm (fun z hz => hz.1)
      intro z hz
      by_cases hz1 : z = 1
      · rw [hz1]; exact (centralLiftDiff G₃ G₄ Z le_rfl).one_mem
      · let N := Subgroup.zpowers z
        have hNZ : N ≤ Z := Subgroup.zpowers_le.mpr hz
        have hN_card : Nat.card ↥N = 3 := by
          rw [Nat.card_zpowers]
          have hdvd : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one (hexp3_G z)
          rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1 | h3'
          · exact absurd (orderOf_eq_one_iff.mp h1) hz1
          · exact h3'
        have hpb := hCP.2.1 N 3 Nat.prime_three hNZ hN_card
        haveI : N.Normal := normal_of_le_center hNZ
        have hN3 : N ⊓ G₃ = ⊥ := eq_bot_iff.mpr fun x ⟨hxN, hx3⟩ =>
          Subgroup.mem_bot.mp (hZ3 ▸ (⟨hx3, hNZ hxN⟩ : x ∈ G₃ ⊓ Z))
        have hN4 : N ⊓ G₄ = ⊥ := eq_bot_iff.mpr fun x ⟨hxN, hx4⟩ =>
          Subgroup.mem_bot.mp (hZ4 ▸ (⟨hx4, hNZ hxN⟩ : x ∈ G₄ ⊓ Z))
        have hld := card_sup_inf_eq_liftDiff (A := G₃) (B := G₄) hNZ hN3
        rw [← hmap_inf_eq_sup_inf N hN4, hpb.2.2.2.2.2.2.2.1] at hld
        have hcard_ld : Nat.card ↥(centralLiftDiff G₃ G₄ N hNZ) = 3 :=
          Nat.eq_of_mul_eq_mul_right Nat.card_pos (hld.symm.trans (by ring))
        have hle_N : centralLiftDiff G₃ G₄ N hNZ ≤ N := fun x hx => hx.1
        have heq_N : centralLiftDiff G₃ G₄ N hNZ = N :=
          Subgroup.eq_of_le_of_card_ge hle_N (by rw [hcard_ld, hN_card])
        have hz_in : z ∈ centralLiftDiff G₃ G₄ N hNZ := by rw [heq_N]; exact Subgroup.mem_zpowers z
        exact ⟨hz, hz_in.2⟩
    -- Let `πZ := QuotientGroup.mk' Z`; then `|G₃.map πZ ⊓ G₄.map πZ| = |Z| * |G₃ ⊓ G₄| = 3^(t + e)`!
    letI : Z.Normal := normal_of_le_center le_rfl
    let πZ := QuotientGroup.mk' Z
    have hcard_34Z : Nat.card ↥(G₃.map πZ ⊓ G₄.map πZ) = 3 ^ (t + e) := by
      have hZ3' : Z ⊓ G₃ = ⊥ := by rw [inf_comm]; exact hZ3
      have hZ4' : Z ⊓ G₄ = ⊥ := by rw [inf_comm]; exact hZ4
      have hld := card_sup_inf_eq_liftDiff (A := G₃) (B := G₄) (N := Z) le_rfl hZ3'
      rw [← hmap_inf_eq_sup_inf Z hZ4', hLD_eq_Z, hcardZ, hcard34, ← pow_add] at hld
      exact hld
    -- Now show the projection `φ : (G₃.map πZ ⊓ G₄.map πZ) →* (G ⧸ Z₂)` is INJECTIVE and lands in `U₃ ⊓ U₄`!
    let projZ : G ⧸ Z →* G ⧸ Z₂ :=
      QuotientGroup.lift Z π (fun z hz => (QuotientGroup.eq_one_iff z).mpr (center_le_secondCenter G hz))
    have hproj_inj : Function.Injective (projZ.comp (G₃.map πZ ⊓ G₄.map πZ).subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      rintro ⟨q, ⟨⟨g₃, hg₃, hq₃⟩, ⟨g₄, hg₄, hq₄⟩⟩⟩ hker
      apply Subtype.ext
      -- `projZ q = 1 ⇒ g₃ ∈ Z₂` and `g₄ ∈ Z₂`!
      have hg₃_Z2 : g₃ ∈ Z₂ := (QuotientGroup.eq_one_iff g₃).mp (by
        change projZ (πZ g₃) = 1; rw [hq₃]; exact hker)
      have hg₄_Z2 : g₄ ∈ Z₂ := (QuotientGroup.eq_one_iff g₄).mp (by
        change projZ (πZ g₄) = 1; rw [hq₄]; exact hker)
      -- Moreover `πZ g₃ = πZ g₄ ⇒ g₃ * g₄⁻¹ ∈ Z`, so `g₃ = g₄ * z` with `z ∈ Z`, hence `g₃` centralizes BOTH `G₃` and `G₄`!
      have hz_π : πZ (g₃ * g₄⁻¹) = 1 := by rw [map_mul, map_inv, hq₃, hq₄, mul_inv_cancel]
      have hz_mem : g₃ * g₄⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp hz_π
      have hg₃_Z : g₃ ∈ Z := by
        rw [Subgroup.mem_center_iff]; intro g
        have hcent : G₃ ⊔ G₄ ≤ Subgroup.centralizer {g₃} := by
          rw [sup_le_iff]; constructor
          · intro k hk; rw [Subgroup.mem_centralizer_iff]; intro y hy
            rw [Set.mem_singleton_iff] at hy; subst hy
            exact hAi_central G₃ hZ3 y ⟨hg₃, hg₃_Z2⟩ k hk
          · intro k hk; rw [Subgroup.mem_centralizer_iff]; intro y hy
            rw [Set.mem_singleton_iff] at hy; subst hy
            have hg₃_eq : y = (y * g₄⁻¹) * g₄ := by group
            rw [hg₃_eq]
            have h1 := Subgroup.mem_center_iff.mp hz_mem k
            have h2 := hAi_central G₄ hZ4 g₄ ⟨hg₄, hg₄_Z2⟩ k hk
            calc (y * g₄⁻¹) * g₄ * k = (y * g₄⁻¹) * (g₄ * k) := by group
              _ = (y * g₄⁻¹) * (k * g₄) := by rw [h2]
              _ = ((y * g₄⁻¹) * k) * g₄ := by group
              _ = (k * (y * g₄⁻¹)) * g₄ := by rw [← h1]
              _ = k * ((y * g₄⁻¹) * g₄) := by group
        rw [hpair34] at hcent
        exact (Subgroup.mem_centralizer_iff.mp (hcent (Subgroup.mem_top g)) g₃ rfl).symm
      change q = 1
      rw [← hq₃]; exact (QuotientGroup.eq_one_iff g₃).mpr hg₃_Z
    have hproj_mem : ∀ x : ↥(G₃.map πZ ⊓ G₄.map πZ), Additive.ofMul (projZ x.1) ∈ U₃ ⊓ U₄ := by
      rintro ⟨q, ⟨⟨g₃, hg₃, hq₃⟩, ⟨g₄, hg₄, hq₄⟩⟩⟩
      exact ⟨⟨g₃, hg₃, hq₃ ▸ rfl⟩, ⟨g₄, hg₄, hq₄ ▸ rfl⟩⟩
    have hle_card : Nat.card ↥(G₃.map πZ ⊓ G₄.map πZ) ≤ Nat.card ↥(U₃ ⊓ U₄) :=
      Nat.card_le_card_of_injective (fun x => ⟨Additive.ofMul (projZ x.1), hproj_mem x⟩)
        (fun a b h => hproj_inj (congrArg (fun u : ↥(U₃ ⊓ U₄) => Additive.toMul u.1) h))
    rw [hcard_34Z, card_eq_three_pow_finrank, hdim34] at hle_card
    have hpow := (Nat.pow_le_pow_iff_right (by omega : 1 < 3)).mp hle_card
    linarith [hpow]
  -- Step 9: Transport `B : L³ → Wa` to `B' : (Fin r → ZMod 3)³ → (Fin t → ZMod 3)` and build Gorenstein algebra!
  have hGor := nagata_gorenstein_of_sym_trilinear (rfl : Module.finrank (ZMod 3) L = r)
    (rfl : Module.finrank (ZMod 3) Wa = t) hr_pos B hB_sym12 hB_sym23 hB_rad hB_span rfl
  let eL : (Fin r → ZMod 3) ≃ₗ[ZMod 3] L :=
    (Module.finBasisOfFinrankEq (ZMod 3) L (rfl : Module.finrank (ZMod 3) L = r)).equivFun.symm
  let eW : Wa ≃ₗ[ZMod 3] (Fin t → ZMod 3) :=
    (Module.finBasisOfFinrankEq (ZMod 3) Wa (rfl : Module.finrank (ZMod 3) Wa = t)).equivFun
  let eZ : ↥Z ≃* Multiplicative (Fin t → ZMod 3) :=
    (MulEquiv.subgroupCongr hZ_eq_W).trans (AddEquiv.toMultiplicativeRight eW.toAddEquiv)
  let B' : (Fin r → ZMod 3) →ₗ[ZMod 3] (Fin r → ZMod 3) →ₗ[ZMod 3]
           (Fin r → ZMod 3) →ₗ[ZMod 3] (Fin t → ZMod 3) :=
    { toFun := fun x =>
        { toFun := fun y => eW.toLinearMap.comp ((B (eL x) (eL y)).comp eL.toLinearMap)
          map_add' := fun y₁ y₂ => by ext z; simp
          map_smul' := fun c y => by ext z; simp }
      map_add' := fun x₁ x₂ => by ext y z; simp
      map_smul' := fun c x => by ext y z; simp }
  have hB'_sym12 : ∀ x y z, B' x y z = B' y x z := fun x y z => congrArg eW (hB_sym12 (eL x) (eL y) (eL z))
  have hB'_sym23 : ∀ x y z, B' x y z = B' x z y := fun x y z => congrArg eW (hB_sym23 (eL x) (eL y) (eL z))
  have hB'_rad : ∀ x, (∀ y z, B' x y z = 0) → x = 0 := fun x hx =>
    eL.injective (by rw [map_zero]; exact hB_rad (eL x) (fun y z =>
      eW.injective (by rw [map_zero]; simpa [B'] using hx (eL.symm y) (eL.symm z))))
  have hB'_span : ∀ w, w ∈ Submodule.span (ZMod 3) {z | ∃ x y u, B' x y u = z} := fun w => by
    have hw := hB_span (eW.symm w)
    have hmap : ∀ u ∈ Submodule.span (ZMod 3) {z | ∃ x y u' : L, B x y u' = z},
        eW u ∈ Submodule.span (ZMod 3) {z | ∃ x y u' : Fin r → ZMod 3, B' x y u' = z} := by
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ => eW u ∈ Submodule.span (ZMod 3) {z | ∃ x y u', B' x y u' = z})
        (fun z hz => by
          rcases hz with ⟨x, y, u', rfl⟩
          exact Submodule.subset_span ⟨eL.symm x, eL.symm y, eL.symm u', by simp [B']⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1)
        hu
    simpa using hmap (eW.symm w) hw
  have hB'_dim : Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      {f : (Fin r → ZMod 3) →ₗ[ZMod 3] (Fin t → ZMod 3) | ∃ x y, B' x y = f}) = b := by
    let conjE : (L →ₗ[ZMod 3] Wa) ≃ₗ[ZMod 3] ((Fin r → ZMod 3) →ₗ[ZMod 3] (Fin t → ZMod 3)) :=
      { toFun := fun f => eW.toLinearMap.comp (f.comp eL.toLinearMap)
        invFun := fun g => eW.symm.toLinearMap.comp (g.comp eL.symm.toLinearMap)
        map_add' := fun _ _ => by ext z; simp
        map_smul' := fun _ _ => by ext z; simp
        left_inv := fun f => by ext z; simp
        right_inv := fun g => by ext z; simp }
    have hmap : A2.map conjE.toLinearMap =
        Submodule.span (ZMod 3) {f : (Fin r → ZMod 3) →ₗ[ZMod 3] (Fin t → ZMod 3) | ∃ x y, B' x y = f} := by
      rw [Submodule.map_span]
      congr 1; ext f; constructor
      · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩; exact ⟨eL.symm x, eL.symm y, by ext z; simp [B', conjE]⟩
      · rintro ⟨x, y, rfl⟩; exact ⟨B (eL x) (eL y), ⟨eL x, eL y, rfl⟩, by ext z; simp [B', conjE]⟩
    rw [← hmap]
    have hr : LinearMap.range (conjE.toLinearMap.comp A2.subtype) = A2.map conjE.toLinearMap := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    rw [← hr, LinearMap.finrank_range_of_inj (fun x y h => Subtype.ext (conjE.injective h))]
  exact ⟨hexp3_G, r, b, t, e, hr_pos, hb_pos, ht_pos, hZ2_idx, hZ_eq_W, hcardZ, ⟨eZ⟩, hZ2_eq_G',
    hcardG, hcard34_map, hr_eq_e2b1, het_le_r, hr_le_bt,
    ⟨B', hB'_sym12, hB'_sym23, hB'_rad, hB'_span, hB'_dim⟩, hGor⟩

/-! ### Reduction from odd-order `2`-Engel violators to minimal `2`-Engel `3`-group sections -/

/-- A group is a section of `H` if it is the image of a subgroup of `H`.
The first isomorphism theorem identifies it with that subgroup modulo the kernel. -/
def IsGroupSection (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ S : Subgroup H, ∃ π : S →* G, Function.Surjective π

private theorem groupSection_subgroup {H : Type*} [Group H] (S : Subgroup H) : IsGroupSection S H :=
  ⟨S, MonoidHom.id S, fun s => ⟨s, rfl⟩⟩

private theorem groupSection_refl (G : Type*) [Group G] : IsGroupSection G G :=
  ⟨⊤, (⊤ : Subgroup G).subtype, fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩⟩

private theorem groupSection_quotient {H : Type*} [Group H] (N : Subgroup H) [N.Normal] :
    IsGroupSection (H ⧸ N) H := by
  refine ⟨⊤, (QuotientGroup.mk' N).comp (⊤ : Subgroup H).subtype, ?_⟩
  intro q
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N q
  exact ⟨⟨x, Subgroup.mem_top x⟩, hx⟩

private theorem groupSection_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (hGH : IsGroupSection G H) (hHK : IsGroupSection H K) : IsGroupSection G K := by
  obtain ⟨S, π, hπ⟩ := hGH
  obtain ⟨T, ρ, hρ⟩ := hHK
  let U := S.comap ρ
  let e : U ≃* U.map T.subtype := U.equivMapOfInjective T.subtype Subtype.val_injective
  let ρS : U →* S := (ρ.comp U.subtype).codRestrict S (fun x => x.property)
  have hρS : Function.Surjective ρS := by
    intro s
    obtain ⟨x, hx⟩ := hρ s.val
    have hxU : x ∈ U := show ρ x ∈ S from hx.symm ▸ s.property
    exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
  exact ⟨U.map T.subtype, π.comp (ρS.comp e.symm.toMonoidHom), hπ.comp (hρS.comp e.symm.surjective)⟩

/-- Any finite odd-order `2`-Engel violator `H` has a minimal `2`-Engel `3`-group violator
    section `G` with `|G| ≤ |H|`, `|γ₃(G)| ≤ |γ₃(H)|`, and `[G : Z₂(G)] ≤ [H : Z₂(H)]`. -/
lemma exists_min_2engel_3group_section {H : Type} [Group H] [Finite H]
    (hodd : Odd (Nat.card H)) (h2E : IsTwoEngel H)
    (hviol : IsIngletonViolator H) (hP : PaajanenInput) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 3 G ∧ IsTwoEngel G ∧ IsMinimalViolator G ∧ IsGroupSection G H ∧
      Nat.card G ≤ Nat.card H ∧
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) ≤
        Nat.card ↥((⊤ : Subgroup H).lowerCentralSeries 2) ∧
      (secondCenter G).index ≤ (secondCenter H).index := by
  classical
  -- Step 1: `H` is nilpotent (`γ₄(H) = ⊥` by `hopkins_levi_odd`), so some Sylow `p`-subgroup `P` of `H` is a violator!
  obtain ⟨hγ4, hγ3_exp⟩ := hopkins_levi_odd hodd h2E
  haveI hnilp : Group.IsNilpotent H := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3, hγ4⟩
  have hex_sylow : ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p H), IsIngletonViolator ↥P.toSubgroup := by
    by_contra hall; push Not at hall
    have hsat : GroupSatisfiesIngleton H := groupSatisfiesIngleton_of_nilpotent_sylow (by
      intro p hp P
      by_contra hns
      exact hall p hp P ((not_groupSatisfiesIngleton_iff ↥P.toSubgroup).mp hns))
    exact (not_groupSatisfiesIngleton_iff H).mpr hviol hsat
  obtain ⟨p, hpFact, P, hP_viol⟩ := hex_sylow
  have hp : p.Prime := hpFact.out
  -- Step 2: `p = 3` (if `p ≠ 3`, then `γ₃(P) = ⊥`, so `class(P) ≤ 2 < p`, contradicting `PaajanenInput`!).
  have hp_eq3 : p = 3 := by
    by_contra hne3
    have hp_odd : Odd p := by
      have hdvd : p ∣ Nat.card H := by
        have hP_nt : 1 < Nat.card ↥P.toSubgroup := by
          by_contra hle1
          letI : Fintype ↥P.toSubgroup := Fintype.ofFinite _
          have hsub : Subsingleton ↥P.toSubgroup :=
            Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
          rcases hP_viol with ⟨G₁, G₂, G₃, G₄, hoff⟩
          apply hoff
          have hcard1 : ∀ K : Subgroup ↥P.toSubgroup, Nat.card ↥K = 1 := fun K => Nat.card_unique
          unfold SatisfiesGroupIngleton
          simp only [hcard1]; norm_num
        obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
        have hk_pos : 0 < k := by by_contra h0; rw [show k = 0 by omega, pow_zero] at hk; omega
        exact (dvd_pow_self p hk_pos.ne').trans (hk ▸ Subgroup.card_subgroup_dvd_card P.toSubgroup)
      exact Odd.of_dvd_nat hodd hdvd
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      rcases hp_odd with ⟨m, hm⟩; omega
    have hγ3P_bot : (⊤ : Subgroup ↥P.toSubgroup).lowerCentralSeries 2 = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      -- `x` has both `p`-power order (in `P`) and order dividing `3` (in `γ₃(H)`)!
      have hx_H : x.1 ∈ (⊤ : Subgroup H).lowerCentralSeries 2 := by
        have h1 : ((⊤ : Subgroup ↥P.toSubgroup).lowerCentralSeries 1).map P.toSubgroup.subtype ≤
            (⊤ : Subgroup H).lowerCentralSeries 1 := by
          rw [Subgroup.top_lowerCentralSeries_one, Subgroup.top_lowerCentralSeries_one]
          change Subgroup.map P.toSubgroup.subtype ⁅(⊤ : Subgroup ↥P.toSubgroup), ⊤⁆ ≤ ⁅(⊤ : Subgroup H), ⊤⁆
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        have h2 : ((⊤ : Subgroup ↥P.toSubgroup).lowerCentralSeries 2).map P.toSubgroup.subtype ≤
            (⊤ : Subgroup H).lowerCentralSeries 2 := by
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator]
          exact Subgroup.commutator_mono h1 le_top
        exact h2 ⟨x, hx, rfl⟩
      have hx3 : x ^ 3 = 1 := Subtype.ext (hγ3_exp x.1 hx_H)
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp P.isPGroup x
      have hdvd3 : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
      have hcop : Nat.Coprime (p ^ k) 3 :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => hne3 ((Nat.prime_three.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))).pow_left k
      rw [← hk] at hcop
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd3))
    haveI hP_nilp : Group.IsNilpotent ↥P.toSubgroup := P.isPGroup.isNilpotent
    have hcl : Group.nilpotencyClass ↥P.toSubgroup ≤ 2 :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hγ3P_bot
    have hsat := hP.ingleton_of_class_lt_prime (p := p) P.isPGroup (by omega)
    exact (not_groupSatisfiesIngleton_iff ↥P.toSubgroup).mpr hP_viol hsat
  subst hp_eq3
  -- Step 3: Descend by strong induction on `n = Nat.card K` to a minimal `2`-Engel `3`-group violator section!
  have hind : ∀ n : ℕ, ∀ (K : Type) [Group K] [Finite K],
      Nat.card K = n → IsPGroup 3 K → IsTwoEngel K → IsIngletonViolator K →
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        IsPGroup 3 G ∧ IsTwoEngel G ∧ IsMinimalViolator G ∧ IsGroupSection G K ∧
        Nat.card G ≤ Nat.card K ∧
        Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) ≤
          Nat.card ↥((⊤ : Subgroup K).lowerCentralSeries 2) ∧
        (secondCenter G).index ≤ (secondCenter K).index := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K _ _ hn hK3 hK2E hKviol
      by_cases hsub : ∃ L : Subgroup K, L < ⊤ ∧ IsIngletonViolator ↥L
      · rcases hsub with ⟨L, hLlt, hLviol⟩
        have hLcard : Nat.card ↥L < n := by
          rw [← hn]; simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt hLlt
        have hL3 : IsPGroup 3 ↥L := hK3.to_subgroup L
        have hL2E : IsTwoEngel ↥L := fun x y => Subtype.ext (hK2E x.1 y.1)
        obtain ⟨G, iG, iFG, hG3, hG2E, hGmin, hGsec, hGcard, hGγ3, hGZ2⟩ := ih (Nat.card ↥L) hLcard ↥L rfl hL3 hL2E hLviol
        exact ⟨G, iG, iFG, hG3, hG2E, hGmin, groupSection_trans hGsec (groupSection_subgroup L),
          hGcard.trans (le_of_lt (hn ▸ hLcard)),
          hGγ3.trans (gamma3_card_le_of_subgroup L), hGZ2.trans (secondCenter_index_le_of_subgroup L)⟩
      · push Not at hsub
        by_cases hquot : ∃ (N : Subgroup K) (_ : N.Normal), N ≠ ⊥ ∧ IsIngletonViolator (K ⧸ N)
        · rcases hquot with ⟨N, hNnorm, hNne, hQviol⟩
          have hQcard : Nat.card (K ⧸ N) < n := by
            rw [← hn]
            have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
            have hNgt1 : 1 < Nat.card ↥N := by
              obtain ⟨x, hx, hx1⟩ : ∃ x ∈ N, x ≠ 1 := by
                by_contra hall; push Not at hall; exact hNne (eq_bot_iff.mpr fun x hx => hall x hx)
              haveI : Nontrivial ↥N := ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
              exact Finite.one_lt_card
            have hQpos : 0 < Nat.card (K ⧸ N) := Nat.card_pos
            nlinarith
          have hQ3 : IsPGroup 3 (K ⧸ N) := hK3.to_quotient N
          have hQ2E : IsTwoEngel (K ⧸ N) := fun x y => by
            obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
            obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
            rw [← map_commutatorElement, ← map_commutatorElement, hK2E a b, map_one]
          obtain ⟨G, iG, iFG, hG3, hG2E, hGmin, hGsec, hGcard, hGγ3, hGZ2⟩ :=
            ih (Nat.card (K ⧸ N)) hQcard (K ⧸ N) rfl hQ3 hQ2E hQviol
          exact ⟨G, iG, iFG, hG3, hG2E, hGmin, groupSection_trans hGsec (groupSection_quotient N),
            hGcard.trans (le_of_lt (hn ▸ hQcard)),
            hGγ3.trans (gamma3_card_le_of_quotient N), hGZ2.trans (secondCenter_index_le_of_quotient N)⟩
        · push Not at hquot
          exact ⟨K, inferInstance, inferInstance, hK3, hK2E, ⟨⟨hKviol, hsub⟩, fun N _ hN => hquot N _ hN⟩,
            groupSection_refl K, le_rfl, le_rfl, le_rfl⟩
  have hP2E : IsTwoEngel ↥P := fun x y => Subtype.ext (h2E x.1 y.1)
  obtain ⟨G, iG, iFG, hG3, hG2E, hGmin, hGsec, hGcard, hGγ3, hGZ2⟩ :=
    hind (Nat.card ↥P) ↥P rfl P.isPGroup hP2E hP_viol
  exact ⟨G, iG, iFG, hG3, hG2E, hGmin, groupSection_trans hGsec (groupSection_subgroup P.toSubgroup),
    hGcard.trans (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card P.toSubgroup)),
    hGγ3.trans (gamma3_card_le_of_subgroup P.toSubgroup),
    hGZ2.trans (secondCenter_index_le_of_subgroup P.toSubgroup)⟩

/-! ### Theorem 8(b): `|γ₃(H)| ≤ 9` implies Ingleton satisfaction -/

/-- **Theorem 8(b) (Odd-order `2`-Engel groups with `|γ₃(H)| ≤ 9`).**
    Every finite odd-order `2`-Engel group `H` with `|γ₃(H)| ≤ 9` satisfies the group
    Ingleton inequality (given `PaajanenInput`). -/
theorem thm_2engel_b {H : Type} [Group H] [Finite H]
    (hodd : Odd (Nat.card H)) (h2E : IsTwoEngel H)
    (hγ3 : Nat.card ↥((⊤ : Subgroup H).lowerCentralSeries 2) ≤ 9)
    (hP : PaajanenInput) :
    GroupSatisfiesIngleton H := by
  by_contra hnot
  have hviol : IsIngletonViolator H := (not_groupSatisfiesIngleton_iff H).mp hnot
  obtain ⟨G, iG, iFG, hG3, hG2E, hGmin, _, _, hGγ3, _⟩ :=
    exists_min_2engel_3group_section hodd h2E hviol hP
  obtain ⟨G₁, G₂, G₃, G₄, hoff⟩ := exists_minCardSumOffender hGmin.1.1
  obtain ⟨_, r, b, t, e, hr, hb, ht, _, hZ_eq, hcardZ, _, _, _, _, hr_eq, _, hr_le_bt, _, _⟩ :=
    thm_2engel_a hG3 hG2E hGmin hoff hP
  -- `2b + 1 ≤ r ≤ b * t` forces `t ≥ 3`, so `|γ₃(G)| = 3^t ≥ 27 > 9 ≥ |γ₃(H)|`!
  have ht3 : 3 ≤ t := by nlinarith
  have h27 : 27 ≤ Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) := by
    rw [← hZ_eq, hcardZ]
    exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by omega) ht3)
  omega

/-- **Theorem 8(b) (Exponent-`3` specialization).**
    Every finite group `H` of exponent `3` with `|γ₃(H)| ≤ 9` satisfies the group Ingleton
    inequality (given `PaajanenInput`). -/
theorem thm_2engel_b_exp3 {H : Type} [Group H] [Finite H]
    (hexp : ∀ g : H, g ^ 3 = 1)
    (hγ3 : Nat.card ↥((⊤ : Subgroup H).lowerCentralSeries 2) ≤ 9)
    (hP : PaajanenInput) :
    GroupSatisfiesIngleton H := by
  have hodd : Odd (Nat.card H) := by
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3 : IsPGroup 3 H := by
      rw [IsPGroup.iff_orderOf]
      intro x
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp x)) with h1 | h3'
      · exact ⟨0, by simp [h1]⟩
      · exact ⟨1, by simp [h3']⟩
    obtain ⟨k, hk⟩ := h3.exists_card_eq
    rw [hk]; exact (by decide : Odd 3).pow
  exact thm_2engel_b hodd (exp_three_isTwoEngel hexp) hγ3 hP

/-! ### Theorem 8(c): Lower bounds `r + t ≥ 20`, `b ≥ 8`, `r ≥ 17`, `[H : Z₂] ≥ 3^51`, `|H| ≥ 3^78` -/

/-- **Theorem 8(c) (Green–Macaulay lower bounds for odd-order `2`-Engel violators).**
    Every finite odd-order `2`-Engel violator `H` has a minimal `2`-Engel `3`-group violator
    section `G` whose parameters in Theorem 8(a) satisfy `r + t ≥ 20`, `b ≥ 8`, and `r ≥ 17`;
    consequently `[H : Z₂(H)] ≥ 3^{51}` and `|H| ≥ 3^{78}` (given `PaajanenInput` and
    `GreenMacaulayInput`). -/
theorem thm_2engel_c {H : Type} [Group H] [Finite H]
    (hodd : Odd (Nat.card H)) (h2E : IsTwoEngel H)
    (hviol : IsIngletonViolator H)
    (hP : PaajanenInput) (hGM : GreenMacaulayInput) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 3 G ∧ IsTwoEngel G ∧ IsMinimalViolator G ∧ IsGroupSection G H ∧
      Nat.card G ≤ Nat.card H ∧ (secondCenter G).index ≤ (secondCenter H).index ∧
      ∃ G₁ G₂ G₃ G₄ : Subgroup G, IsMinCardSumOffender G₁ G₂ G₃ G₄ ∧
        ∃ r b t e : ℕ, 0 < r ∧ 0 < b ∧ 0 < t ∧
          (secondCenter G).index = 3 ^ (3 * r) ∧
          Nat.card G = 3 ^ (3 * r + 3 * b + t) ∧
          Nat.card ↥((G₃ ⊓ G₄).map (QuotientGroup.mk' (secondCenter G))) = 3 ^ e ∧
          r = e + 2 * b + 1 ∧ e + t ≤ r ∧ r ≤ b * t ∧
          20 ≤ r + t ∧ 8 ≤ b ∧ 17 ≤ r) ∧
    3 ^ 51 ≤ (secondCenter H).index ∧
    3 ^ 78 ≤ Nat.card H := by
  obtain ⟨G, iG, iFG, hG3, hG2E, hGmin, hGsec, hGcard_le, _, hGZ2_le⟩ :=
    exists_min_2engel_3group_section hodd h2E hviol hP
  obtain ⟨G₁, G₂, G₃, G₄, hoff⟩ := exists_minCardSumOffender hGmin.1.1
  obtain ⟨_, r, b, t, e, hr, hb, ht, hZ2_idx, _, _, _, _, hcardG, hcard34, hr_eq, het, hr_le_bt, _, hGor⟩ :=
    thm_2engel_a hG3 hG2E hGmin hoff hP
  have ht3 : 3 ≤ t := by nlinarith
  have hdef : 2 * b + 4 ≤ r + t := by omega
  obtain ⟨q, hq_lo, hq_hi, hq_mac⟩ := hGM.hyperplane_bound hGor (by omega)
  obtain ⟨hn20, hh16⟩ := greenMacaulay_bound_20_16 (by omega : 2 ≤ 2 * b) (by omega) hdef hq_lo hq_hi hq_mac
  have hb8 : 8 ≤ b := by omega
  have hr17 : 17 ≤ r := by omega
  have hidx51 : 3 ^ 51 ≤ (secondCenter H).index := by
    calc 3 ^ 51 ≤ 3 ^ (3 * r) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (secondCenter G).index := hZ2_idx.symm
      _ ≤ (secondCenter H).index := hGZ2_le
  have hcard78 : 3 ^ 78 ≤ Nat.card H := by
    calc 3 ^ 78 ≤ 3 ^ (3 * r + 3 * b + t) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = Nat.card G := hcardG.symm
      _ ≤ Nat.card H := hGcard_le
  exact ⟨⟨G, iG, iFG, hG3, hG2E, hGmin, hGsec, hGcard_le, hGZ2_le,
    G₁, G₂, G₃, G₄, hoff, r, b, t, e, hr, hb, ht, hZ2_idx, hcardG, hcard34, hr_eq, het, hr_le_bt, hn20, hb8, hr17⟩,
    hidx51, hcard78⟩

/-- **Theorem 8(c) (Exponent-`3` specialization).** -/
theorem thm_2engel_c_exp3 {H : Type} [Group H] [Finite H]
    (hexp : ∀ g : H, g ^ 3 = 1)
    (hviol : IsIngletonViolator H)
    (hP : PaajanenInput) (hGM : GreenMacaulayInput) :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 3 G ∧ IsTwoEngel G ∧ IsMinimalViolator G ∧ IsGroupSection G H ∧
      Nat.card G ≤ Nat.card H ∧ (secondCenter G).index ≤ (secondCenter H).index ∧
      ∃ G₁ G₂ G₃ G₄ : Subgroup G, IsMinCardSumOffender G₁ G₂ G₃ G₄ ∧
        ∃ r b t e : ℕ, 0 < r ∧ 0 < b ∧ 0 < t ∧
          (secondCenter G).index = 3 ^ (3 * r) ∧
          Nat.card G = 3 ^ (3 * r + 3 * b + t) ∧
          Nat.card ↥((G₃ ⊓ G₄).map (QuotientGroup.mk' (secondCenter G))) = 3 ^ e ∧
          r = e + 2 * b + 1 ∧ e + t ≤ r ∧ r ≤ b * t ∧
          20 ≤ r + t ∧ 8 ≤ b ∧ 17 ≤ r) ∧
    3 ^ 51 ≤ (secondCenter H).index ∧
    3 ^ 78 ≤ Nat.card H := by
  have hodd : Odd (Nat.card H) := by
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3 : IsPGroup 3 H := by
      rw [IsPGroup.iff_orderOf]
      intro x
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp x)) with h1 | h3'
      · exact ⟨0, by simp [h1]⟩
      · exact ⟨1, by simp [h3']⟩
    obtain ⟨k, hk⟩ := h3.exists_card_eq
    rw [hk]; exact (by decide : Odd 3).pow
  exact thm_2engel_c hodd (exp_three_isTwoEngel hexp) hviol hP hGM

end InfoTheory.PaperProofs.IngletonOddOrderGroups

open Lean InfoTheory.PaperProofs.IngletonOddOrderGroups in
run_cmd do
  for decl in [``thm_2engel_a, ``exists_min_2engel_3group_section, ``thm_2engel_b,
      ``thm_2engel_b_exp3, ``thm_2engel_c, ``thm_2engel_c_exp3] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
