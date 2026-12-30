import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Preliminaries and Structural Reductions (Lemmas 1–3)

This module formalizes:
- **Lemma 1** (`lem:basic`): Basic satisfaction criteria (subgroup product `G₁G₂`, trivial active
  intersection, any inclusion `Gᵢ ≤ Gⱼ`, cyclic `G₁` or `G₂`).
- **Lemma 2** (`lem:quotient`): Normal containment quotient reduction and corollaries
  (`G' ≰ Gᵢ` in nonabelian offenders, core-free entries and `Gᵢ ∩ Z(G) = 1` in minimal violators).
- **Lemma 3** (`lem:minimal`): Generation (`⟨Gᵢⱼ, Gₖ⟩ = G` and `⟨Gᵢ, Gⱼ⟩ = G`), tight joins for
  card-sum-minimal offenders, and at least two nonabelian entries.
- **Direct product / Sylow factorization**: Ingleton ratio splits over coprime direct products
  and over Sylow subgroups of a finite nilpotent group.
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped commutatorElement Pointwise

/-! ### Helper cardinality and lattice lemmas for subgroups -/

section Helpers

variable {G : Type*} [Group G] [Finite G]

/-- When `N` is normal, `x ∈ N ⊔ B ↔ ∃ n ∈ N, ∃ b ∈ B, n * b = x`. -/
theorem mem_sup_iff_mul_of_normal_left {N B : Subgroup G} [N.Normal] (x : G) :
    x ∈ N ⊔ B ↔ ∃ n ∈ N, ∃ b ∈ B, n * b = x := by
  constructor
  · intro hx
    let P : Subgroup G :=
      { carrier := {y | ∃ n ∈ N, ∃ b ∈ B, n * b = y}
        one_mem' := ⟨1, N.one_mem, 1, B.one_mem, one_mul 1⟩
        mul_mem' := by
          rintro _ _ ⟨n₁, hn₁, b₁, hb₁, rfl⟩ ⟨n₂, hn₂, b₂, hb₂, rfl⟩
          refine ⟨n₁ * (b₁ * n₂ * b₁⁻¹), N.mul_mem hn₁ (‹N.Normal›.conj_mem n₂ hn₂ b₁),
            b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
          group
        inv_mem' := by
          rintro _ ⟨n, hn, b, hb, rfl⟩
          refine ⟨b⁻¹ * n⁻¹ * b, by simpa using ‹N.Normal›.conj_mem n⁻¹ (N.inv_mem hn) b⁻¹,
            b⁻¹, B.inv_mem hb, ?_⟩
          group }
    have hle : N ⊔ B ≤ P := sup_le
      (fun n hn => ⟨n, hn, 1, B.one_mem, mul_one n⟩)
      (fun b hb => ⟨1, N.one_mem, b, hb, one_mul b⟩)
    exact hle hx
  · rintro ⟨n, hn, b, hb, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hb)

/-- Dedekind modular law for subgroups: if `N` is normal and `N ≤ A`, then
    `(N ⊔ B) ⊓ A = N ⊔ (B ⊓ A)`. -/
theorem sup_inf_of_le_of_normal {N A B : Subgroup G} [N.Normal] (hNA : N ≤ A) :
    (N ⊔ B) ⊓ A = N ⊔ (B ⊓ A) := by
  apply le_antisymm
  · intro x ⟨hxNB, hxA⟩
    rcases (mem_sup_iff_mul_of_normal_left x).mp hxNB with ⟨n, hn, b, hb, rfl⟩
    have hbA : b ∈ A := by
      have : n⁻¹ * (n * b) ∈ A := A.mul_mem (A.inv_mem (hNA hn)) hxA
      simpa using this
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn)
      (Subgroup.mem_sup_right ⟨hb, hbA⟩)
  · exact sup_le (le_inf le_sup_left hNA) (inf_le_inf_right A le_sup_right)

/-- Order of `N ⊔ H` when `N` is normal: `|N ⊔ H| * |N ⊓ H| = |N| * |H|`. -/
theorem card_sup_mul_card_inf_of_normal_left (N H : Subgroup G) [N.Normal] :
    Nat.card ↥(N ⊔ H) * Nat.card ↥(N ⊓ H) = Nat.card ↥N * Nat.card ↥H := by
  rw [sup_comm, inf_comm, card_sup_mul_card_inf_of_normal H N, mul_comm]

/-- For `N` normal and `X ≤ Y`, `|N ⊔ X| / |X| ≥ |N ⊔ Y| / |Y|` in product form:
    `|N ⊔ Y| * |X| ≤ |N ⊔ X| * |Y|`. -/
theorem card_sup_mul_le_of_le {N X Y : Subgroup G} [N.Normal] (hXY : X ≤ Y) :
    Nat.card ↥(N ⊔ Y) * Nat.card ↥X ≤ Nat.card ↥(N ⊔ X) * Nat.card ↥Y := by
  have h1 := card_sup_mul_card_inf_of_normal_left N X
  have h2 := card_sup_mul_card_inf_of_normal_left N Y
  have hinf : Nat.card ↥(N ⊓ X) ≤ Nat.card ↥(N ⊓ Y) :=
    Subgroup.card_le_of_le (inf_le_inf_left N hXY)
  have hNpos : 0 < Nat.card ↥N := Nat.card_pos
  have hmul : Nat.card ↥N * (Nat.card ↥(N ⊔ Y) * Nat.card ↥X) ≤
      Nat.card ↥N * (Nat.card ↥(N ⊔ X) * Nat.card ↥Y) := by
    calc Nat.card ↥N * (Nat.card ↥(N ⊔ Y) * Nat.card ↥X)
        = (Nat.card ↥N * Nat.card ↥X) * Nat.card ↥(N ⊔ Y) := by ring
      _ = (Nat.card ↥(N ⊔ X) * Nat.card ↥(N ⊓ X)) * Nat.card ↥(N ⊔ Y) := by rw [← h1]
      _ ≤ (Nat.card ↥(N ⊔ X) * Nat.card ↥(N ⊓ Y)) * Nat.card ↥(N ⊔ Y) := by gcongr
      _ = Nat.card ↥(N ⊔ X) * (Nat.card ↥(N ⊔ Y) * Nat.card ↥(N ⊓ Y)) := by ring
      _ = Nat.card ↥(N ⊔ X) * (Nat.card ↥N * Nat.card ↥Y) := by rw [h2]
      _ = Nat.card ↥N * (Nat.card ↥(N ⊔ X) * Nat.card ↥Y) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hNpos

/-- For `N` normal and `X ≤ Y`, `|N ⊔ X| / |X| ≥ |N ⊔ Y| / |Y|` in `ℚ`. -/
theorem card_sup_div_ge_of_le {N X Y : Subgroup G} [N.Normal] (hXY : X ≤ Y) :
    (Nat.card ↥(N ⊔ Y) : ℚ) / (Nat.card ↥Y : ℚ) ≤
      (Nat.card ↥(N ⊔ X) : ℚ) / (Nat.card ↥X : ℚ) := by
  have hXpos : (0 : ℚ) < Nat.card ↥X := by exact_mod_cast Nat.card_pos (α := ↥X)
  have hYpos : (0 : ℚ) < Nat.card ↥Y := by exact_mod_cast Nat.card_pos (α := ↥Y)
  rw [div_le_div_iff₀ hYpos hXpos]
  exact_mod_cast card_sup_mul_le_of_le hXY

/-- For a subgroup `H ≤ G`, pulling back four subgroups `(G₁, G₂, G₃, G₄)` to `H` via
    `Subgroup.subgroupOf H` gives the exact same `ingletonRatio` as `(H ⊓ G₁, ..., H ⊓ G₄)`. -/
theorem ingletonRatio_subgroupOf (H G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio (G₁.subgroupOf H) (G₂.subgroupOf H) (G₃.subgroupOf H) (G₄.subgroupOf H) =
      ingletonRatio (H ⊓ G₁) (H ⊓ G₂) (H ⊓ G₃) (H ⊓ G₄) := by
  have hcard : ∀ K : Subgroup G, Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    intro K
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, ?_, ?_⟩
    · intro ⟨⟨_, _⟩, _⟩; rfl
    · intro ⟨_, _, _⟩; rfl
  have hinf2 : ∀ A B : Subgroup G, (A.subgroupOf H) ⊓ (B.subgroupOf H) = (A ⊓ B).subgroupOf H :=
    fun _ _ => rfl
  have hinf3 : ∀ A B C : Subgroup G,
      (A.subgroupOf H) ⊓ (B.subgroupOf H) ⊓ (C.subgroupOf H) = (A ⊓ B ⊓ C).subgroupOf H :=
    fun _ _ _ => rfl
  have hHinf2 : ∀ A B : Subgroup G, (H ⊓ A) ⊓ (H ⊓ B) = H ⊓ (A ⊓ B) := by
    intro A B; exact inf_inf_distrib_left H A B |>.symm
  have hHinf3 : ∀ A B C : Subgroup G, (H ⊓ A) ⊓ (H ⊓ B) ⊓ (H ⊓ C) = H ⊓ (A ⊓ B ⊓ C) := by
    intro A B C
    rw [inf_inf_distrib_left H A B |>.symm, inf_inf_distrib_left H (A ⊓ B) C |>.symm]
  unfold ingletonRatio
  simp only [hinf3, hinf2, hHinf3, hHinf2, hcard]

/-- In a finite cyclic group `C`, for any `d ∣ Nat.card C`, the set `{y : C | y ^ d = 1}` has
    cardinality `d`. -/
theorem card_pow_eq_one_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    [DecidableEq C] {d : ℕ} (hd : d ∣ Nat.card C) :
    haveI : Fintype C := Fintype.ofFinite C
    (Finset.univ.filter (fun y : C => y ^ d = 1)).card = d := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hord : orderOf g = Nat.card C := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q, hq⟩ := hd
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0
    have : q = 0 := Nat.le_zero.mp h0
    rw [this, mul_zero] at hq
    exact Nat.card_pos.ne' hq
  have hd_pos : 0 < d := by
    by_contra h0; push Not at h0
    have : d = 0 := Nat.le_zero.mp h0
    rw [this, zero_mul] at hq
    exact Nat.card_pos.ne' hq
  -- Show `{y | y ^ d = 1} = image (fun k => g ^ (k * q)) (range d)`
  have himg : Finset.univ.filter (fun y : C => y ^ d = 1) =
      (Finset.range d).image (fun k => g ^ (k * q)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hy
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
      have hpos_ord : 0 < orderOf g := by rw [hord]; exact Nat.card_pos
      let r : ℕ := Int.toNat (m % (orderOf g : ℤ))
      have hr_lt : r < orderOf g := by
        have h1 : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by omega)
        have h2 : m % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos m (by omega)
        omega
      have hy_eq : g ^ r = y := by
        rw [← hm]
        have h1 : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by omega)
        have hcast : (r : ℤ) = m % (orderOf g : ℤ) := Int.toNat_of_nonneg h1
        rw [← zpow_natCast, hcast, zpow_mod_orderOf]
      have hpow : g ^ (r * d) = 1 := by rw [pow_mul, hy_eq, hy]
      have hdvd_rd : d * q ∣ r * d := by
        rw [← hq, ← hord]; exact orderOf_dvd_of_pow_eq_one hpow
      have hq_dvd_r : q ∣ r := by
        rw [mul_comm r d] at hdvd_rd
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd_rd
      obtain ⟨k, hk⟩ := hq_dvd_r
      refine ⟨k, ?_, ?_⟩
      · have : q * k < d * q := by rw [← hk, ← hq, ← hord]; exact hr_lt
        rw [mul_comm d q] at this
        exact Nat.lt_of_mul_lt_mul_left this
      · rw [mul_comm, ← hk, hy_eq]
    · rintro ⟨k, _, rfl⟩
      rw [← pow_mul, mul_assoc, mul_comm q d, ← hq, ← hord, mul_comm, pow_mul, pow_orderOf_eq_one,
        one_pow]
  rw [himg, Finset.card_image_of_injOn]
  · exact Finset.card_range d
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hlt1 : k₁ * q < orderOf g := by rw [hord, hq]; exact Nat.mul_lt_mul_of_pos_right hk₁ hq_pos
    have hlt2 : k₂ * q < orderOf g := by rw [hord, hq]; exact Nat.mul_lt_mul_of_pos_right hk₂ hq_pos
    have hmul_eq : k₁ * q = k₂ * q := by
      have h1 : (g ^ (k₁ * q)) * (g ^ (k₂ * q))⁻¹ = 1 := by rw [heq, mul_inv_cancel]
      rcases le_total (k₁ * q) (k₂ * q) with hle | hle
      · have hpow : g ^ (k₂ * q - k₁ * q) = 1 := by
          have : g ^ (k₁ * q) * g ^ (k₂ * q - k₁ * q) = g ^ (k₂ * q) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          rw [heq] at this
          simpa using mul_left_cancel (a := g ^ (k₂ * q)) (by simpa using this)
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        have hlt : k₂ * q - k₁ * q < orderOf g := Nat.sub_lt_of_lt hlt2
        have h0 : k₂ * q - k₁ * q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hpow : g ^ (k₁ * q - k₂ * q) = 1 := by
          have : g ^ (k₂ * q) * g ^ (k₁ * q - k₂ * q) = g ^ (k₁ * q) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          rw [← heq] at this
          simpa using mul_left_cancel (a := g ^ (k₁ * q)) (by simpa using this)
        have hdvd := orderOf_dvd_of_pow_eq_one hpow
        have hlt : k₁ * q - k₂ * q < orderOf g := Nat.sub_lt_of_lt hlt1
        have h0 : k₁ * q - k₂ * q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul_eq

/-- In a finite cyclic group, `x ∈ A ↔ x ^ |A| = 1` for every subgroup `A`. -/
theorem mem_iff_pow_card_eq_one_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    (A : Subgroup C) (x : C) : x ∈ A ↔ x ^ Nat.card ↥A = 1 := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype ↥A := Fintype.ofFinite ↥A
  let S : Finset C := Finset.univ.filter (fun y : C => y ^ Nat.card ↥A = 1)
  let SA : Finset C := Finset.univ.filter (fun y : C => y ∈ A)
  have hsub : SA ⊆ S := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (⟨y, hy.2⟩ : ↥A) ^ Nat.card ↥A = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact congrArg Subtype.val h1
  have hcardSA : SA.card = Nat.card ↥A := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun y : C => y ∈ A)).symm
  have hcardS : S.card = Nat.card ↥A :=
    card_pow_eq_one_of_isCyclic (Subgroup.card_subgroup_dvd_card A)
  have heq : SA = S := Finset.eq_of_subset_of_card_le hsub (by rw [hcardSA, hcardS])
  have hmem : x ∈ SA ↔ x ∈ S := by rw [heq]
  simpa [SA, S] using hmem

/-- In a finite cyclic group, the order of the intersection of two subgroups is the gcd of
    their orders. -/
theorem card_inf_eq_gcd_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    (A B : Subgroup C) : Nat.card ↥(A ⊓ B) = Nat.gcd (Nat.card ↥A) (Nat.card ↥B) := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype ↥(A ⊓ B) := Fintype.ofFinite ↥(A ⊓ B)
  have hiff : ∀ y : C, y ∈ A ⊓ B ↔ y ^ Nat.gcd (Nat.card ↥A) (Nat.card ↥B) = 1 := by
    intro y
    rw [Subgroup.mem_inf, mem_iff_pow_card_eq_one_of_isCyclic A y,
      mem_iff_pow_card_eq_one_of_isCyclic B y,
      ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
      ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype (fun y : C => y ∈ A ⊓ B)]
  have heq : Finset.univ.filter (fun y : C => y ∈ A ⊓ B) =
      Finset.univ.filter (fun y : C => y ^ Nat.gcd (Nat.card ↥A) (Nat.card ↥B) = 1) := by
    ext y; simp [hiff]
  rw [heq]
  exact card_pow_eq_one_of_isCyclic ((Nat.gcd_dvd_left _ _).trans (Subgroup.card_subgroup_dvd_card A))

end Helpers

/-! ### Lemma 1 (`lem:basic`): Basic satisfaction criteria -/

section Lemma1

variable {G : Type*} [Group G] [Finite G]

/-- **Lemma 1(1):** If `G₁G₂` is a subgroup (in particular if `G₁` or `G₂` is normal, or `G` is
    abelian), then `(G₁, G₂, G₃, G₄)` satisfies Ingleton. -/
theorem lem_basic_1 (G₁ G₂ G₃ G₄ : Subgroup G)
    (h : Nat.card ↥(G₁ ⊔ G₂) * Nat.card ↥(G₁ ⊓ G₂) ≤ Nat.card ↥G₁ * Nat.card ↥G₂) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ :=
  satisfiesGroupIngleton_of_card_sup G₁ G₂ G₃ G₄ h

/-- Helper for Lemma 1(2): `G₁ ⊓ G₃ = ⊥` implies Ingleton. -/
theorem satisfiesGroupIngleton_of_inf13_eq_bot (G₁ G₂ G₃ G₄ : Subgroup G)
    (h : G₁ ⊓ G₃ = ⊥) : SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  have h123 : G₁ ⊓ G₂ ⊓ G₃ = ⊥ :=
    le_bot_iff.mp (h ▸ le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  have ha := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₂) (K := G₁ ⊓ G₄) (L := G₁)
    inf_le_left inf_le_left
  have hb := card_mul_card_le_card_mul_card_inf (H := G₂ ⊓ G₃) (K := G₂ ⊓ G₄) (L := G₂)
    inf_le_left inf_le_left
  have h234 : Nat.card ↥(G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄)) ≤ Nat.card ↥(G₃ ⊓ G₄) :=
    Subgroup.card_le_of_le (inf_le_inf inf_le_right inf_le_right)
  have h124_eq : G₁ ⊓ G₂ ⊓ (G₁ ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [h124_eq] at ha
  unfold SatisfiesGroupIngleton
  rw [h, h123, Subgroup.card_bot]
  calc Nat.card ↥(G₁ ⊓ G₂) * 1 * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)
      = (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₄)) *
          (Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) *
          (Nat.card ↥G₂ * Nat.card ↥(G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄))) := Nat.mul_le_mul ha hb
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) *
          (Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) * 1 *
          Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by ring

/-- **Lemma 1(2):** If any active intersection `Gᵢⱼ` (`{i,j} ≠ {3,4}`) is trivial, then
    `(G₁, G₂, G₃, G₄)` satisfies Ingleton. -/
theorem lem_basic_2 (G₁ G₂ G₃ G₄ : Subgroup G)
    (h : G₁ ⊓ G₂ = ⊥ ∨ G₁ ⊓ G₃ = ⊥ ∨ G₁ ⊓ G₄ = ⊥ ∨ G₂ ⊓ G₃ = ⊥ ∨ G₂ ⊓ G₄ = ⊥) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rcases h with h12 | h13 | h14 | h23 | h24
  · exact satisfiesGroupIngleton_of_inf_eq_bot G₁ G₂ G₃ G₄ h12
  · exact satisfiesGroupIngleton_of_inf13_eq_bot G₁ G₂ G₃ G₄ h13
  · exact (satisfiesGroupIngleton_swap34 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_inf13_eq_bot G₁ G₂ G₄ G₃ h14)
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_inf13_eq_bot G₂ G₁ G₃ G₄ h23)
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      ((satisfiesGroupIngleton_swap34 G₂ G₁ G₃ G₄).mp
        (satisfiesGroupIngleton_of_inf13_eq_bot G₂ G₁ G₄ G₃ h24))

/-- Helper for Lemma 1(3): `G₁ ≤ G₃` implies Ingleton. -/
theorem satisfiesGroupIngleton_of_le13 (G₁ G₂ G₃ G₄ : Subgroup G) (h : G₁ ≤ G₃) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  have h13 : G₁ ⊓ G₃ = G₁ := inf_eq_left.mpr h
  have h123 : G₁ ⊓ G₂ ⊓ G₃ = G₁ ⊓ G₂ := inf_eq_left.mpr (inf_le_left.trans h)
  have ha := card_mul_card_le_card_mul_card_inf (H := G₂ ⊓ G₃) (K := G₂ ⊓ G₄) (L := G₂)
    inf_le_left inf_le_left
  have hb := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₄) (K := G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄))
    (L := G₃ ⊓ G₄) (inf_le_inf_right G₄ h) (inf_le_inf inf_le_right inf_le_right)
  have hle : Nat.card ↥(G₁ ⊓ G₄ ⊓ (G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄))) ≤ Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) :=
    Subgroup.card_le_of_le (by
      intro x hx
      exact ⟨⟨hx.1.1, hx.2.1.1⟩, hx.1.2⟩)
  unfold SatisfiesGroupIngleton
  rw [h13, h123]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)
      = Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₄) *
          (Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)) := by ring
    _ ≤ Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₄) *
          (Nat.card ↥G₂ * Nat.card ↥(G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄))) := by gcongr
    _ = Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂) *
          (Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄))) := by ring
    _ ≤ Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂) *
          (Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₄ ⊓ (G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄)))) := by gcongr
    _ ≤ Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂) *
          (Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
          Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by ring

/-- Helper for Lemma 1(3): `G₃ ≤ G₁` implies Ingleton. -/
theorem satisfiesGroupIngleton_of_le31 (G₁ G₂ G₃ G₄ : Subgroup G) (h : G₃ ≤ G₁) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  have h13 : G₁ ⊓ G₃ = G₃ := inf_eq_right.mpr h
  have h123 : G₁ ⊓ G₂ ⊓ G₃ = G₂ ⊓ G₃ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨⟨h h3, h2⟩, h3⟩⟩
  have ha := card_mul_card_le_card_mul_card_inf (H := G₃) (K := G₁ ⊓ G₄) (L := G₁) h inf_le_left
  have h314 : G₃ ⊓ (G₁ ⊓ G₄) = G₃ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h3, _, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ => ⟨h3, h h3, h4⟩⟩
  rw [h314] at ha
  have hb := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₂) (K := G₂ ⊓ G₄) (L := G₂)
    inf_le_right inf_le_left
  have h124 : G₁ ⊓ G₂ ⊓ (G₂ ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [h124] at hb
  unfold SatisfiesGroupIngleton
  rw [h13, h123]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)
      = (Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₄)) *
          (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₂ ⊓ G₄)) * Nat.card ↥(G₂ ⊓ G₃) := by ring
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥(G₃ ⊓ G₄)) *
          (Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) * Nat.card ↥(G₂ ⊓ G₃) := by gcongr
    _ = Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
          Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by ring

/-- Helper for Lemma 1(3): `G₃ ≤ G₄` implies Ingleton. -/
theorem satisfiesGroupIngleton_of_le34 (G₁ G₂ G₃ G₄ : Subgroup G) (h : G₃ ≤ G₄) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  have h34 : G₃ ⊓ G₄ = G₃ := inf_eq_left.mpr h
  have ha := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₃) (K := G₂ ⊓ G₃) (L := G₃)
    inf_le_right inf_le_right
  have h123 : G₁ ⊓ G₃ ⊓ (G₂ ⊓ G₃) = G₁ ⊓ G₂ ⊓ G₃ := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [h123] at ha
  have hb := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₂) (K := G₁ ⊓ G₄) (L := G₁)
    inf_le_left inf_le_left
  have h124 : G₁ ⊓ G₂ ⊓ (G₁ ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [h124] at hb
  have hc : Nat.card ↥(G₂ ⊓ G₄) ≤ Nat.card ↥G₂ := Subgroup.card_le_of_le inf_le_left
  unfold SatisfiesGroupIngleton
  rw [h34]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)
      = (Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₄)) * Nat.card ↥(G₂ ⊓ G₄) := by ring
    _ ≤ (Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
          (Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) * Nat.card ↥G₂ := by gcongr
    _ = Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥G₃ *
          Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by ring

/-- **Lemma 1(3):** If `Gᵢ ≤ Gⱼ` for any pair `i ≠ j` in `{1, 2, 3, 4}`, then
    `(G₁, G₂, G₃, G₄)` satisfies Ingleton. -/
theorem lem_basic_3 (G₁ G₂ G₃ G₄ : Subgroup G)
    (h : G₁ ≤ G₂ ∨ G₂ ≤ G₁ ∨ G₁ ≤ G₃ ∨ G₃ ≤ G₁ ∨ G₁ ≤ G₄ ∨ G₄ ≤ G₁ ∨
         G₂ ≤ G₃ ∨ G₃ ≤ G₂ ∨ G₂ ≤ G₄ ∨ G₄ ≤ G₂ ∨ G₃ ≤ G₄ ∨ G₄ ≤ G₃) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rcases h with h12 | h21 | h13 | h31 | h14 | h41 | h23 | h32 | h24 | h42 | h34 | h43
  · exact satisfiesGroupIngleton_of_le G₁ G₂ G₃ G₄ h12
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_le G₂ G₁ G₃ G₄ h21)
  · exact satisfiesGroupIngleton_of_le13 G₁ G₂ G₃ G₄ h13
  · exact satisfiesGroupIngleton_of_le31 G₁ G₂ G₃ G₄ h31
  · exact (satisfiesGroupIngleton_swap34 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_le13 G₁ G₂ G₄ G₃ h14)
  · exact (satisfiesGroupIngleton_swap34 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_le31 G₁ G₂ G₄ G₃ h41)
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_le13 G₂ G₁ G₃ G₄ h23)
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_le31 G₂ G₁ G₃ G₄ h32)
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      ((satisfiesGroupIngleton_swap34 G₂ G₁ G₃ G₄).mp
        (satisfiesGroupIngleton_of_le13 G₂ G₁ G₄ G₃ h24))
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      ((satisfiesGroupIngleton_swap34 G₂ G₁ G₃ G₄).mp
        (satisfiesGroupIngleton_of_le31 G₂ G₁ G₄ G₃ h42))
  · exact satisfiesGroupIngleton_of_le34 G₁ G₂ G₃ G₄ h34
  · exact (satisfiesGroupIngleton_swap34 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_le34 G₁ G₂ G₄ G₃ h43)

/-- Helper: positive integer divisibility from `factorization` inequality at all primes. -/
theorem dvd_of_forall_prime_factorization_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → m.factorization p ≤ n.factorization p) : m ∣ n := by
  rw [← Nat.factorization_le_iff_dvd hm hn]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Helper for Lemma 1(4): `IsCyclic G₁` implies Ingleton. -/
theorem satisfiesGroupIngleton_of_isCyclic_left (G₁ G₂ G₃ G₄ : Subgroup G)
    [IsCyclic G₁] : SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  let A₂ : Subgroup G₁ := G₂.subgroupOf G₁
  let A₃ : Subgroup G₁ := G₃.subgroupOf G₁
  let A₄ : Subgroup G₁ := G₄.subgroupOf G₁
  have hcard : ∀ K : Subgroup G, Nat.card ↥(K.subgroupOf G₁) = Nat.card ↥(G₁ ⊓ K) := by
    intro K
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, ?_, ?_⟩
    · intro ⟨⟨_, _⟩, _⟩; rfl
    · intro ⟨_, _, _⟩; rfl
  have h12 : Nat.card ↥A₂ = Nat.card ↥(G₁ ⊓ G₂) := hcard G₂
  have h13 : Nat.card ↥A₃ = Nat.card ↥(G₁ ⊓ G₃) := hcard G₃
  have h14 : Nat.card ↥A₄ = Nat.card ↥(G₁ ⊓ G₄) := hcard G₄
  have h123 : Nat.card ↥(A₂ ⊓ A₃) = Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) := by
    have : A₂ ⊓ A₃ = (G₂ ⊓ G₃).subgroupOf G₁ := rfl
    rw [this, hcard (G₂ ⊓ G₃), inf_assoc]
  have h124 : Nat.card ↥(A₂ ⊓ A₄) = Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by
    have : A₂ ⊓ A₄ = (G₂ ⊓ G₄).subgroupOf G₁ := rfl
    rw [this, hcard (G₂ ⊓ G₄), inf_assoc]
  have h134 : Nat.card ↥(A₃ ⊓ A₄) = Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) := by
    have : A₃ ⊓ A₄ = (G₃ ⊓ G₄).subgroupOf G₁ := rfl
    rw [this, hcard (G₃ ⊓ G₄), inf_assoc]
  have h1234 : Nat.card ↥(A₂ ⊓ A₃ ⊓ A₄) = Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄) := by
    have : A₂ ⊓ A₃ ⊓ A₄ = (G₂ ⊓ G₃ ⊓ G₄).subgroupOf G₁ := rfl
    rw [this, hcard (G₂ ⊓ G₃ ⊓ G₄)]
    have heq : G₁ ⊓ (G₂ ⊓ G₃ ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄ := by
      ext x; simp only [Subgroup.mem_inf]; tauto
    rw [heq]
  -- Core cyclic inequality: |G₁₂||G₁₃||G₁₄||G₁₂₃₄| ≤ |G₁||G₁₂₃||G₁₂₄||G₁₃₄|
  have hcyc_dvd :
      Nat.card ↥A₂ * Nat.card ↥A₃ * Nat.card ↥A₄ * Nat.card ↥(A₂ ⊓ A₃ ⊓ A₄) ∣
        Nat.card ↥G₁ * Nat.card ↥(A₂ ⊓ A₃) * Nat.card ↥(A₂ ⊓ A₄) * Nat.card ↥(A₃ ⊓ A₄) := by
    have hpos1 : Nat.card ↥G₁ ≠ 0 := Nat.card_pos.ne'
    have hpos2 : Nat.card ↥A₂ ≠ 0 := Nat.card_pos.ne'
    have hpos3 : Nat.card ↥A₃ ≠ 0 := Nat.card_pos.ne'
    have hpos4 : Nat.card ↥A₄ ≠ 0 := Nat.card_pos.ne'
    have hpos23 : Nat.card ↥(A₂ ⊓ A₃) ≠ 0 := Nat.card_pos.ne'
    have hpos24 : Nat.card ↥(A₂ ⊓ A₄) ≠ 0 := Nat.card_pos.ne'
    have hpos34 : Nat.card ↥(A₃ ⊓ A₄) ≠ 0 := Nat.card_pos.ne'
    have hpos234 : Nat.card ↥(A₂ ⊓ A₃ ⊓ A₄) ≠ 0 := Nat.card_pos.ne'
    have hmul_ne1 : Nat.card ↥A₂ * Nat.card ↥A₃ ≠ 0 := mul_ne_zero hpos2 hpos3
    have hmul_ne2 : Nat.card ↥A₂ * Nat.card ↥A₃ * Nat.card ↥A₄ ≠ 0 := mul_ne_zero hmul_ne1 hpos4
    have hmul_ne3 : Nat.card ↥G₁ * Nat.card ↥(A₂ ⊓ A₃) ≠ 0 := mul_ne_zero hpos1 hpos23
    have hmul_ne4 : Nat.card ↥G₁ * Nat.card ↥(A₂ ⊓ A₃) * Nat.card ↥(A₂ ⊓ A₄) ≠ 0 :=
      mul_ne_zero hmul_ne3 hpos24
    refine dvd_of_forall_prime_factorization_le (mul_ne_zero hmul_ne2 hpos234)
      (mul_ne_zero hmul_ne4 hpos34) (fun p _ => ?_)
    rw [Nat.factorization_mul hmul_ne2 hpos234, Nat.factorization_mul hmul_ne1 hpos4,
      Nat.factorization_mul hpos2 hpos3,
      Nat.factorization_mul hmul_ne4 hpos34, Nat.factorization_mul hmul_ne3 hpos24,
      Nat.factorization_mul hpos1 hpos23]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hv_gcd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 →
        (Nat.gcd x y).factorization p = min (x.factorization p) (y.factorization p) := by
      intro x y hx hy
      rw [Nat.factorization_gcd hx hy, Finsupp.inf_apply]
    rw [card_inf_eq_gcd_of_isCyclic (A₂ ⊓ A₃) A₄, card_inf_eq_gcd_of_isCyclic A₂ A₃,
      card_inf_eq_gcd_of_isCyclic A₂ A₄, card_inf_eq_gcd_of_isCyclic A₃ A₄]
    rw [hv_gcd _ _ (Nat.gcd_ne_zero_left hpos2) hpos4, hv_gcd _ _ hpos2 hpos3,
      hv_gcd _ _ hpos2 hpos4, hv_gcd _ _ hpos3 hpos4]
    have hb : (Nat.card ↥A₂).factorization p ≤ (Nat.card ↥G₁).factorization p :=
      (Nat.factorization_le_iff_dvd hpos2 hpos1).mpr (Subgroup.card_subgroup_dvd_card A₂) p
    have hc : (Nat.card ↥A₃).factorization p ≤ (Nat.card ↥G₁).factorization p :=
      (Nat.factorization_le_iff_dvd hpos3 hpos1).mpr (Subgroup.card_subgroup_dvd_card A₃) p
    have hd : (Nat.card ↥A₄).factorization p ≤ (Nat.card ↥G₁).factorization p :=
      (Nat.factorization_le_iff_dvd hpos4 hpos1).mpr (Subgroup.card_subgroup_dvd_card A₄) p
    omega
  have hcyc : Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄) ≤
      Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) := by
    rw [← h12, ← h13, ← h14, ← h1234, ← h123, ← h124, ← h134]
    exact Nat.le_of_dvd (by
      have h1 : 0 < Nat.card ↥G₁ := Nat.card_pos
      have h2 : 0 < Nat.card ↥(A₂ ⊓ A₃) := Nat.card_pos
      have h3 : 0 < Nat.card ↥(A₂ ⊓ A₄) := Nat.card_pos
      have h4 : 0 < Nat.card ↥(A₃ ⊓ A₄) := Nat.card_pos
      positivity) hcyc_dvd
  have h2 := card_mul_card_le_card_mul_card_inf (H := G₂ ⊓ G₃) (K := G₂ ⊓ G₄) (L := G₂)
    inf_le_left inf_le_left
  have h234_eq : G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄) = G₂ ⊓ G₃ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [h234_eq] at h2
  have h34 := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₃ ⊓ G₄) (K := G₂ ⊓ G₃ ⊓ G₄)
    (L := G₃ ⊓ G₄) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  have h1234_eq : G₁ ⊓ G₃ ⊓ G₄ ⊓ (G₂ ⊓ G₃ ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [h1234_eq] at h34
  have hpos_1234 : 0 < Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄) := Nat.card_pos
  have hpos_134 : 0 < Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) := Nat.card_pos
  have hpos_234 : 0 < Nat.card ↥(G₂ ⊓ G₃ ⊓ G₄) := Nat.card_pos
  unfold SatisfiesGroupIngleton
  have hmul :
      (Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄)) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
          Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)) ≤
      (Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄)) *
        (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
          Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by
    calc (Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄)) *
          (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
            Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄))
        = (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
            Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄)) *
          (Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)) * Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) := by ring
      _ ≤ (Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) *
            Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄)) *
          (Nat.card ↥G₂ * Nat.card ↥(G₂ ⊓ G₃ ⊓ G₄)) * Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) := by gcongr
      _ = Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) *
            Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) *
          (Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₃ ⊓ G₄)) := by ring
      _ ≤ Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) *
            Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄) *
          (Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄)) := by gcongr
      _ = (Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₃ ⊓ G₄)) *
          (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
            Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hpos_1234 hpos_134)

/-- **Lemma 1(4):** If `G₁` or `G₂` is cyclic, then `(G₁, G₂, G₃, G₄)` satisfies Ingleton. -/
theorem lem_basic_4 (G₁ G₂ G₃ G₄ : Subgroup G) (h : IsCyclic G₁ ∨ IsCyclic G₂) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rcases h with h1 | h2
  · exact satisfiesGroupIngleton_of_isCyclic_left G₁ G₂ G₃ G₄
  · exact (satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
      (satisfiesGroupIngleton_of_isCyclic_left G₂ G₁ G₃ G₄)

end Lemma1

/-! ### Lemma 2 (`lem:quotient`): Normal containment quotient reduction -/

section Lemma2

variable {G : Type*} [Group G] [Finite G]

/-- Replacing `G₂` by `N ⊔ G₂` when `N ◁ G` and `N ≤ G₁` cannot decrease `ingletonRatio`. -/
theorem ingletonRatio_le_sup2_of_le1 {N G₁ G₂ G₃ G₄ : Subgroup G} [N.Normal] (hN : N ≤ G₁) :
    ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio G₁ (N ⊔ G₂) G₃ G₄ := by
  have h12 : G₁ ⊓ (N ⊔ G₂) = N ⊔ (G₁ ⊓ G₂) := by
    rw [inf_comm, sup_inf_of_le_of_normal hN, inf_comm]
  -- Core inequalities:
  -- (a) |N ⊔ G₂| * |G₁ ⊓ G₂| ≤ |N ⊔ (G₁ ⊓ G₂)| * |G₂|
  have ha : Nat.card ↥(N ⊔ G₂) * Nat.card ↥(G₁ ⊓ G₂) ≤
      Nat.card ↥(G₁ ⊓ (N ⊔ G₂)) * Nat.card ↥G₂ := by
    rw [h12]
    exact card_sup_mul_le_of_le inf_le_right
  -- (b) For j ∈ {3, 4}: |G₁ ⊓ (N ⊔ G₂) ⊓ Gj| * |G₂ ⊓ Gj| ≤ |(N ⊔ G₂) ⊓ Gj| * |G₁ ⊓ G₂ ⊓ Gj|
  have hb : ∀ Gj : Subgroup G,
      Nat.card ↥(G₁ ⊓ (N ⊔ G₂) ⊓ Gj) * Nat.card ↥(G₂ ⊓ Gj) ≤
        Nat.card ↥((N ⊔ G₂) ⊓ Gj) * Nat.card ↥(G₁ ⊓ G₂ ⊓ Gj) := by
    intro Gj
    have hstep := card_mul_card_le_card_mul_card_inf
      (H := G₁ ⊓ (N ⊔ G₂) ⊓ Gj) (K := G₂ ⊓ Gj) (L := (N ⊔ G₂) ⊓ Gj)
      (inf_le_inf_right Gj inf_le_right) (inf_le_inf_right Gj le_sup_right)
    have hinf_eq : G₁ ⊓ (N ⊔ G₂) ⊓ Gj ⊓ (G₂ ⊓ Gj) = G₁ ⊓ G₂ ⊓ Gj := by
      ext x; simp only [Subgroup.mem_inf]
      exact ⟨fun ⟨⟨⟨h1, _⟩, hj⟩, h2, _⟩ => ⟨⟨h1, h2⟩, hj⟩,
        fun ⟨⟨h1, h2⟩, hj⟩ => ⟨⟨⟨h1, Subgroup.mem_sup_right h2⟩, hj⟩, h2, hj⟩⟩
    rwa [hinf_eq] at hstep
  have hb3 := hb G₃
  have hb4 := hb G₄
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos G₁ (N ⊔ G₂) G₃ G₄)]
  norm_cast
  unfold ingletonNum ingletonDen
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥G₁ * Nat.card ↥(N ⊔ G₂) * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ (N ⊔ G₂) ⊓ G₃) * Nat.card ↥(G₁ ⊓ (N ⊔ G₂) ⊓ G₄))
      = (Nat.card ↥(N ⊔ G₂) * Nat.card ↥(G₁ ⊓ G₂)) *
        (Nat.card ↥(G₁ ⊓ (N ⊔ G₂) ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃)) *
        (Nat.card ↥(G₁ ⊓ (N ⊔ G₂) ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₄)) *
        (Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₃ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥(G₁ ⊓ (N ⊔ G₂)) * Nat.card ↥G₂) *
        (Nat.card ↥((N ⊔ G₂) ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
        (Nat.card ↥((N ⊔ G₂) ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) *
        (Nat.card ↥G₁ * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₃ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥(G₁ ⊓ (N ⊔ G₂)) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥((N ⊔ G₂) ⊓ G₃) * Nat.card ↥((N ⊔ G₂) ⊓ G₄) *
      (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring

/-- Replacing `G₃` by `N ⊔ G₃` when `N ◁ G` and `N ≤ G₁, G₂` cannot decrease `ingletonRatio`. -/
theorem ingletonRatio_le_sup3_of_le12 {N G₁ G₂ G₃ G₄ : Subgroup G} [N.Normal]
    (hN1 : N ≤ G₁) (hN2 : N ≤ G₂) :
    ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio G₁ G₂ (N ⊔ G₃) G₄ := by
  have h13 : G₁ ⊓ (N ⊔ G₃) = N ⊔ (G₁ ⊓ G₃) := by
    rw [inf_comm, sup_inf_of_le_of_normal hN1, inf_comm]
  have h23 : G₂ ⊓ (N ⊔ G₃) = N ⊔ (G₂ ⊓ G₃) := by
    rw [inf_comm, sup_inf_of_le_of_normal hN2, inf_comm]
  have h123 : G₁ ⊓ G₂ ⊓ (N ⊔ G₃) = N ⊔ (G₁ ⊓ G₂ ⊓ G₃) := by
    rw [inf_comm, sup_inf_of_le_of_normal (le_inf hN1 hN2), inf_comm]
  -- |(N ⊔ G₃) ⊓ G₄| / |G₃ ⊓ G₄| ≤ |N ⊔ G₃| / |G₃|
  have h34 : Nat.card ↥((N ⊔ G₃) ⊓ G₄) * Nat.card ↥G₃ ≤
      Nat.card ↥(N ⊔ G₃) * Nat.card ↥(G₃ ⊓ G₄) := by
    have hstep := card_mul_card_le_card_mul_card_inf
      (H := (N ⊔ G₃) ⊓ G₄) (K := G₃) (L := N ⊔ G₃) inf_le_left le_sup_right
    have heq : (N ⊔ G₃) ⊓ G₄ ⊓ G₃ = G₃ ⊓ G₄ := by
      ext x; simp only [Subgroup.mem_inf]
      exact ⟨fun ⟨⟨_, h4⟩, h3⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ => ⟨⟨Subgroup.mem_sup_right h3, h4⟩, h3⟩⟩
    rwa [heq] at hstep
  -- Key modular bound: |N ⊓ G₁₃| * |N ⊓ G₂₃| ≤ |N ⊓ G₃| * |N ⊓ G₁₂₃|
  have hmod := card_mul_card_le_card_mul_card_inf
    (H := N ⊓ (G₁ ⊓ G₃)) (K := N ⊓ (G₂ ⊓ G₃)) (L := N ⊓ G₃)
    (inf_le_inf_left N inf_le_right) (inf_le_inf_left N inf_le_right)
  have hmod_inf : N ⊓ (G₁ ⊓ G₃) ⊓ (N ⊓ (G₂ ⊓ G₃)) = N ⊓ (G₁ ⊓ G₂ ⊓ G₃) := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [hmod_inf] at hmod
  -- Convert via |N ⊔ X| * |N ⊓ X| = |N| * |X|
  have hc13 := card_sup_mul_card_inf_of_normal_left N (G₁ ⊓ G₃)
  have hc23 := card_sup_mul_card_inf_of_normal_left N (G₂ ⊓ G₃)
  have hc123 := card_sup_mul_card_inf_of_normal_left N (G₁ ⊓ G₂ ⊓ G₃)
  have hc3 := card_sup_mul_card_inf_of_normal_left N G₃
  -- Therefore: |N ⊔ G₃| * |N ⊔ G₁₂₃| * |G₁₃| * |G₂₃| ≤ |N ⊔ G₁₃| * |N ⊔ G₂₃| * |G₃| * |G₁₂₃|
  have hcore :
      Nat.card ↥(N ⊔ G₃) * Nat.card ↥(N ⊔ (G₁ ⊓ G₂ ⊓ G₃)) *
        Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃) ≤
      Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) *
        Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) := by
    have hN2pos : 0 < Nat.card ↥N * Nat.card ↥N * Nat.card ↥(N ⊓ G₃) *
        Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃)) := by
      have h1 : 0 < Nat.card ↥N := Nat.card_pos
      have h2 : 0 < Nat.card ↥(N ⊓ G₃) := Nat.card_pos
      have h3 : 0 < Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃)) := Nat.card_pos
      positivity
    have hmul :
        (Nat.card ↥N * Nat.card ↥N * Nat.card ↥(N ⊓ G₃) * Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃))) *
          (Nat.card ↥(N ⊔ G₃) * Nat.card ↥(N ⊔ (G₁ ⊓ G₂ ⊓ G₃)) *
            Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃)) ≤
        (Nat.card ↥N * Nat.card ↥N * Nat.card ↥(N ⊓ G₃) * Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃))) *
          (Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) *
            Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) := by
      calc (Nat.card ↥N * Nat.card ↥N * Nat.card ↥(N ⊓ G₃) * Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃))) *
            (Nat.card ↥(N ⊔ G₃) * Nat.card ↥(N ⊔ (G₁ ⊓ G₂ ⊓ G₃)) *
              Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃))
          = (Nat.card ↥(N ⊔ G₃) * Nat.card ↥(N ⊓ G₃)) *
            (Nat.card ↥(N ⊔ (G₁ ⊓ G₂ ⊓ G₃)) * Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃))) *
            (Nat.card ↥N * Nat.card ↥(G₁ ⊓ G₃)) * (Nat.card ↥N * Nat.card ↥(G₂ ⊓ G₃)) := by ring
        _ = (Nat.card ↥N * Nat.card ↥G₃) * (Nat.card ↥N * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
            (Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊓ (G₁ ⊓ G₃))) *
            (Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) * Nat.card ↥(N ⊓ (G₂ ⊓ G₃))) := by
              rw [hc3, hc123, ← hc13, ← hc23]
        _ = (Nat.card ↥N * Nat.card ↥N * Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) *
              Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
            (Nat.card ↥(N ⊓ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊓ (G₂ ⊓ G₃))) := by ring
        _ ≤ (Nat.card ↥N * Nat.card ↥N * Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) *
              Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
            (Nat.card ↥(N ⊓ G₃) * Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃))) := by gcongr
        _ = (Nat.card ↥N * Nat.card ↥N * Nat.card ↥(N ⊓ G₃) * Nat.card ↥(N ⊓ (G₁ ⊓ G₂ ⊓ G₃))) *
            (Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) *
              Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hN2pos
  -- Combine hcore and h34
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos G₁ G₂ (N ⊔ G₃) G₄)]
  norm_cast
  unfold ingletonNum ingletonDen
  rw [h13, h23, h123]
  have hG3pos : 0 < Nat.card ↥G₃ * Nat.card ↥(N ⊔ G₃) := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hmul :
      (Nat.card ↥G₃ * Nat.card ↥(N ⊔ G₃)) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
          Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
          (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥((N ⊔ G₃) ⊓ G₄) *
            Nat.card ↥(N ⊔ (G₁ ⊓ G₂ ⊓ G₃)) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))) ≤
      (Nat.card ↥G₃ * Nat.card ↥(N ⊔ G₃)) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(G₁ ⊓ G₄) *
          Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) * Nat.card ↥(G₂ ⊓ G₄) *
          (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
            Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))) := by
    calc (Nat.card ↥G₃ * Nat.card ↥(N ⊔ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
            Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
            (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥((N ⊔ G₃) ⊓ G₄) *
              Nat.card ↥(N ⊔ (G₁ ⊓ G₂ ⊓ G₃)) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)))
        = (Nat.card ↥((N ⊔ G₃) ⊓ G₄) * Nat.card ↥G₃) *
          (Nat.card ↥(N ⊔ G₃) * Nat.card ↥(N ⊔ (G₁ ⊓ G₂ ⊓ G₃)) *
            Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₄) *
            Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring
      _ ≤ (Nat.card ↥(N ⊔ G₃) * Nat.card ↥(G₃ ⊓ G₄)) *
          (Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) *
            Nat.card ↥G₃ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₄) *
            Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by gcongr
      _ = (Nat.card ↥G₃ * Nat.card ↥(N ⊔ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(N ⊔ (G₁ ⊓ G₃)) * Nat.card ↥(G₁ ⊓ G₄) *
            Nat.card ↥(N ⊔ (G₂ ⊓ G₃)) * Nat.card ↥(G₂ ⊓ G₄) *
            (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
              Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hG3pos

/-- Replacing `G₁` by `N ⊔ G₁` when `N ◁ G` and `N ≤ G₃` cannot decrease `ingletonRatio`. -/
theorem ingletonRatio_le_sup1_of_le3 {N G₁ G₂ G₃ G₄ : Subgroup G} [N.Normal] (hN : N ≤ G₃) :
    ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio (N ⊔ G₁) G₂ G₃ G₄ := by
  have h13 : (N ⊔ G₁) ⊓ G₃ = N ⊔ (G₁ ⊓ G₃) := sup_inf_of_le_of_normal hN
  have ha : Nat.card ↥(N ⊔ G₁) * Nat.card ↥(G₁ ⊓ G₃) ≤
      Nat.card ↥((N ⊔ G₁) ⊓ G₃) * Nat.card ↥G₁ := by
    rw [h13]; exact card_sup_mul_le_of_le inf_le_left
  have hb : Nat.card ↥((N ⊔ G₁) ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂) ≤
      Nat.card ↥((N ⊔ G₁) ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) := by
    have hstep := card_mul_card_le_card_mul_card_inf
      (H := (N ⊔ G₁) ⊓ G₂ ⊓ G₃) (K := G₁ ⊓ G₂) (L := (N ⊔ G₁) ⊓ G₂)
      inf_le_left (inf_le_inf_right G₂ le_sup_right)
    have heq : (N ⊔ G₁) ⊓ G₂ ⊓ G₃ ⊓ (G₁ ⊓ G₂) = G₁ ⊓ G₂ ⊓ G₃ := by
      ext x; simp only [Subgroup.mem_inf]
      exact ⟨fun ⟨⟨⟨_, h2⟩, h3⟩, h1, _⟩ => ⟨⟨h1, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨Subgroup.mem_sup_right h1, h2⟩, h3⟩, h1, h2⟩⟩
    rwa [heq] at hstep
  have hc : Nat.card ↥((N ⊔ G₁) ⊓ G₂ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₄) ≤
      Nat.card ↥((N ⊔ G₁) ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by
    have hstep := card_mul_card_le_card_mul_card_inf
      (H := (N ⊔ G₁) ⊓ G₂ ⊓ G₄) (K := G₁ ⊓ G₄) (L := (N ⊔ G₁) ⊓ G₄)
      (inf_le_inf_right G₄ inf_le_left) (inf_le_inf_right G₄ le_sup_right)
    have heq : (N ⊔ G₁) ⊓ G₂ ⊓ G₄ ⊓ (G₁ ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₄ := by
      ext x; simp only [Subgroup.mem_inf]
      exact ⟨fun ⟨⟨⟨_, h2⟩, h4⟩, h1, _⟩ => ⟨⟨h1, h2⟩, h4⟩,
        fun ⟨⟨h1, h2⟩, h4⟩ => ⟨⟨⟨Subgroup.mem_sup_right h1, h2⟩, h4⟩, h1, h4⟩⟩
    rwa [heq] at hstep
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos (N ⊔ G₁) G₂ G₃ G₄)]
  norm_cast
  unfold ingletonNum ingletonDen
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥(N ⊔ G₁) * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥((N ⊔ G₁) ⊓ G₂ ⊓ G₃) * Nat.card ↥((N ⊔ G₁) ⊓ G₂ ⊓ G₄))
      = (Nat.card ↥(N ⊔ G₁) * Nat.card ↥(G₁ ⊓ G₃)) *
        (Nat.card ↥((N ⊔ G₁) ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂)) *
        (Nat.card ↥((N ⊔ G₁) ⊓ G₂ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₄)) *
        (Nat.card ↥G₂ * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) * Nat.card ↥(G₃ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥((N ⊔ G₁) ⊓ G₃) * Nat.card ↥G₁) *
        (Nat.card ↥((N ⊔ G₁) ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
        (Nat.card ↥((N ⊔ G₁) ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) *
        (Nat.card ↥G₂ * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) * Nat.card ↥(G₃ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥((N ⊔ G₁) ⊓ G₂) * Nat.card ↥((N ⊔ G₁) ⊓ G₃) * Nat.card ↥((N ⊔ G₁) ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring

/-- When `N ◁ G` and `N ≤ Hᵢ` for all `i`, passing to `G ⧸ N` preserves `ingletonRatio`. -/
theorem ingletonRatio_quotient_eq {N : Subgroup G} [N.Normal] (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio (G₁.map (QuotientGroup.mk' N)) (G₂.map (QuotientGroup.mk' N))
      (G₃.map (QuotientGroup.mk' N)) (G₄.map (QuotientGroup.mk' N)) =
    ingletonRatio (N ⊔ G₁) (N ⊔ G₂) (N ⊔ G₃) (N ⊔ G₄) := by
  let π := QuotientGroup.mk' N
  have hcomap_map : ∀ H : Subgroup G, (H.map π).comap π = N ⊔ H := by
    intro H
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hcard : ∀ K : Subgroup (G ⧸ N),
      Nat.card ↥(K.comap π) = Nat.card ↥N * Nat.card ↥K := by
    intro K
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (K.comap π))
    -- Use comap_injective / first isomorphism theorem for K.comap π → K
    let f : ↥(K.comap π) →* ↥K :=
      { toFun := fun x => ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker : Nat.card ↥f.ker = Nat.card ↥N := by
      refine Nat.card_congr ⟨fun x => ⟨x.1.1, by
            have h1 : π x.1.1 = 1 := Subtype.ext_iff.mp x.2
            exact (QuotientGroup.eq_one_iff x.1.1).mp h1⟩,
        fun x => ⟨⟨x.1, by
            change π x.1 ∈ K
            have h1 : π x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
            rw [h1]; exact K.one_mem⟩,
          Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr x.2)⟩, ?_, ?_⟩
      · intro ⟨⟨_, _⟩, _⟩; rfl
      · intro ⟨_, _⟩; rfl
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker, hq, hker, mul_comm]
  have hcard_map : ∀ H : Subgroup G,
      Nat.card ↥(N ⊔ H) = Nat.card ↥N * Nat.card ↥(H.map π) := by
    intro H; rw [← hcomap_map H, hcard (H.map π)]
  have hcard_inf2 : ∀ A B : Subgroup G,
      Nat.card ↥((N ⊔ A) ⊓ (N ⊔ B)) = Nat.card ↥N * Nat.card ↥(A.map π ⊓ B.map π) := by
    intro A B
    have : (A.map π ⊓ B.map π).comap π = (N ⊔ A) ⊓ (N ⊔ B) := by
      rw [Subgroup.comap_inf, hcomap_map, hcomap_map]
    rw [← this, hcard]
  have hcard_inf3 : ∀ A B C : Subgroup G,
      Nat.card ↥((N ⊔ A) ⊓ (N ⊔ B) ⊓ (N ⊔ C)) =
        Nat.card ↥N * Nat.card ↥(A.map π ⊓ B.map π ⊓ C.map π) := by
    intro A B C
    have : (A.map π ⊓ B.map π ⊓ C.map π).comap π = (N ⊔ A) ⊓ (N ⊔ B) ⊓ (N ⊔ C) := by
      rw [Subgroup.comap_inf, Subgroup.comap_inf, hcomap_map, hcomap_map, hcomap_map]
    rw [← this, hcard]
  unfold ingletonRatio
  rw [hcard_inf2 G₁ G₂, hcard_inf2 G₁ G₃, hcard_inf2 G₁ G₄, hcard_inf2 G₂ G₃, hcard_inf2 G₂ G₄,
    hcard_map G₁, hcard_map G₂, hcard_inf2 G₃ G₄, hcard_inf3 G₁ G₂ G₃, hcard_inf3 G₁ G₂ G₄]
  have hNne : (Nat.card ↥N : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := ↥N)).ne'
  push_cast
  field_simp [hNne]
  ring

/-- **Lemma 2 (`lem:quotient`):** Normal containment quotient reduction.
    If `N ◁ G` and `N ≤ Gᵢ` for some `i ∈ {1,2,3,4}`, then
    `R(NG₁/N, ...) = R(NG₁, ...) ≥ R(G₁, ...)`. -/
theorem lem_quotient {N : Subgroup G} [N.Normal] (G₁ G₂ G₃ G₄ : Subgroup G)
    (hN : N ≤ G₁ ∨ N ≤ G₂ ∨ N ≤ G₃ ∨ N ≤ G₄) :
    ingletonRatio (G₁.map (QuotientGroup.mk' N)) (G₂.map (QuotientGroup.mk' N))
      (G₃.map (QuotientGroup.mk' N)) (G₄.map (QuotientGroup.mk' N)) =
      ingletonRatio (N ⊔ G₁) (N ⊔ G₂) (N ⊔ G₃) (N ⊔ G₄) ∧
    ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio (N ⊔ G₁) (N ⊔ G₂) (N ⊔ G₃) (N ⊔ G₄) := by
  refine ⟨ingletonRatio_quotient_eq G₁ G₂ G₃ G₄, ?_⟩
  have case1 : ∀ H₁ H₂ H₃ H₄ : Subgroup G, N ≤ H₁ →
      ingletonRatio H₁ H₂ H₃ H₄ ≤ ingletonRatio (N ⊔ H₁) (N ⊔ H₂) (N ⊔ H₃) (N ⊔ H₄) := by
    intro H₁ H₂ H₃ H₄ h1
    rw [sup_eq_right.mpr h1]
    have s1 := ingletonRatio_le_sup2_of_le1 (N := N) (G₁ := H₁) (G₂ := H₂) (G₃ := H₃) (G₄ := H₄) h1
    have s2 := ingletonRatio_le_sup3_of_le12 (N := N) (G₁ := H₁) (G₂ := N ⊔ H₂) (G₃ := H₃) (G₄ := H₄) h1 le_sup_left
    have s3 := ingletonRatio_le_sup3_of_le12 (N := N) (G₁ := H₁) (G₂ := N ⊔ H₂) (G₃ := H₄) (G₄ := N ⊔ H₃) h1 le_sup_left
    have sw1 := ingletonRatio_swap34 H₁ (N ⊔ H₂) (N ⊔ H₃) H₄
    have sw2 := ingletonRatio_swap34 H₁ (N ⊔ H₂) (N ⊔ H₃) (N ⊔ H₄)
    rw [sw1, sw2] at s3
    exact (s1.trans s2).trans s3
  rcases hN with h1 | h2 | h3 | h4
  · exact case1 G₁ G₂ G₃ G₄ h1
  · have hswap1 := ingletonRatio_swap12 G₁ G₂ G₃ G₄
    have hswap2 := ingletonRatio_swap12 (N ⊔ G₁) (N ⊔ G₂) (N ⊔ G₃) (N ⊔ G₄)
    rw [← hswap1, ← hswap2]
    exact case1 G₂ G₁ G₃ G₄ h2
  · have h1 := ingletonRatio_le_sup1_of_le3 (N := N) (G₁ := G₁) (G₂ := G₂) (G₃ := G₃) (G₄ := G₄) h3
    have h2 := case1 (N ⊔ G₁) G₂ G₃ G₄ le_sup_left
    have h3' : N ⊔ (N ⊔ G₁) = N ⊔ G₁ := by rw [← sup_assoc, sup_idem]
    rw [h3'] at h2
    exact h1.trans h2
  · have hswap1 := ingletonRatio_swap34 G₁ G₂ G₃ G₄
    have hswap2 := ingletonRatio_swap34 (N ⊔ G₁) (N ⊔ G₂) (N ⊔ G₃) (N ⊔ G₄)
    rw [← hswap1, ← hswap2]
    have h1 := ingletonRatio_le_sup1_of_le3 (N := N) (G₁ := G₁) (G₂ := G₂) (G₃ := G₄) (G₄ := G₃) h4
    have h2 := case1 (N ⊔ G₁) G₂ G₄ G₃ le_sup_left
    have h3' : N ⊔ (N ⊔ G₁) = N ⊔ G₁ := by rw [← sup_assoc, sup_idem]
    rw [h3'] at h2
    exact h1.trans h2

/-- Corollary of Lemma 2: if `N ◁ G`, `N ≤ Gᵢ`, and `(G₁, G₂, G₃, G₄)` is an offender, then
    `G ⧸ N` is a violator. -/
theorem lem_quotient_violator {N : Subgroup G} [N.Normal] {G₁ G₂ G₃ G₄ : Subgroup G}
    (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) (hN : N ≤ G₁ ∨ N ≤ G₂ ∨ N ≤ G₃ ∨ N ≤ G₄) :
    IsIngletonViolator (G ⧸ N) := by
  have ⟨heq, hle⟩ := lem_quotient G₁ G₂ G₃ G₄ hN
  refine ⟨G₁.map (QuotientGroup.mk' N), G₂.map (QuotientGroup.mk' N),
    G₃.map (QuotientGroup.mk' N), G₄.map (QuotientGroup.mk' N), ?_⟩
  unfold IsIngletonOffender at hoff ⊢
  rw [← one_lt_ingletonRatio_iff] at hoff ⊢
  rw [heq]
  exact lt_of_lt_of_le hoff hle

/-- Corollary of Lemma 2: no subgroup in an offender of a nonabelian group can contain `G'`. -/
theorem lem_quotient_commutator_not_le {G₁ G₂ G₃ G₄ : Subgroup G}
    (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    ¬ (commutator G ≤ G₁ ∨ commutator G ≤ G₂ ∨ commutator G ≤ G₃ ∨ commutator G ≤ G₄) := by
  intro hN
  have hviol : IsIngletonViolator (G ⧸ commutator G) := lem_quotient_violator hoff hN
  rcases hviol with ⟨H₁, H₂, H₃, H₄, hH⟩
  have hcomm : ∀ a b : G ⧸ commutator G, a * b = b * a := fun a b => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) b
    have hc : ⁅x, y⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have h1 : QuotientGroup.mk' (commutator G) ⁅x, y⁆ = 1 :=
      (QuotientGroup.eq_one_iff ⁅x, y⁆).mpr hc
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    set u := QuotientGroup.mk' (commutator G) x
    set v := QuotientGroup.mk' (commutator G) y
    calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      _ = 1 * (v * u) := by rw [h1]
      _ = v * u := one_mul _
  have hnorm : H₂.Normal := ⟨fun n hn g => by
    have : g * n * g⁻¹ = n := by rw [hcomm g n]; group
    rwa [this]⟩
  exact hH (satisfiesGroupIngleton_of_normal_right H₁ H₂ H₃ H₄)

/-- Corollary of Lemma 2: in a minimal violator, no nontrivial normal subgroup lies in any `Gᵢ`,
    and in particular `Gᵢ ⊓ Z(G) = ⊥`. -/
theorem lem_quotient_core_free {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄)
    {N : Subgroup G} [N.Normal] (hN : N ≤ G₁ ∨ N ≤ G₂ ∨ N ≤ G₃ ∨ N ≤ G₄) : N = ⊥ := by
  by_contra hne
  exact hmin.2 N hne (lem_quotient_violator hoff hN)

theorem lem_quotient_inf_center_eq_bot {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    G₁ ⊓ Subgroup.center G = ⊥ ∧ G₂ ⊓ Subgroup.center G = ⊥ ∧
    G₃ ⊓ Subgroup.center G = ⊥ ∧ G₄ ⊓ Subgroup.center G = ⊥ := by
  have hcent : ∀ H : Subgroup G, (H ⊓ Subgroup.center G).Normal := by
    intro H
    constructor
    intro x hx g
    have hcomm : g * x * g⁻¹ = x := by
      have := Subgroup.mem_center_iff.mp hx.2 g
      calc g * x * g⁻¹ = (x * g) * g⁻¹ := by rw [this]
        _ = x := by group
    rwa [hcomm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · haveI := hcent G₁; exact lem_quotient_core_free hmin hoff (Or.inl inf_le_left)
  · haveI := hcent G₂; exact lem_quotient_core_free hmin hoff (Or.inr (Or.inl inf_le_left))
  · haveI := hcent G₃; exact lem_quotient_core_free hmin hoff (Or.inr (Or.inr (Or.inl inf_le_left)))
  · haveI := hcent G₄; exact lem_quotient_core_free hmin hoff (Or.inr (Or.inr (Or.inr inf_le_left)))

end Lemma2

/-! ### Lemma 3 (`lem:minimal`): Generation, tight joins, and nonabelian entries -/

section Lemma3

variable {G : Type*} [Group G] [Finite G]

/-- Helper: if `H ≤ G` satisfies `ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio (H ⊓ G₁) ...`,
    and `G` is a subgroup-minimal violator with offender `(G₁, G₂, G₃, G₄)`, then `H = ⊤`. -/
theorem eq_top_of_ratio_le_inter {H G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsSubgroupMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄)
    (hle : ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio (H ⊓ G₁) (H ⊓ G₂) (H ⊓ G₃) (H ⊓ G₄)) :
    H = ⊤ := by
  by_contra hne
  have hlt : H < ⊤ := lt_top_iff_ne_top.mpr hne
  apply hmin.2 H hlt
  refine ⟨G₁.subgroupOf H, G₂.subgroupOf H, G₃.subgroupOf H, G₄.subgroupOf H, ?_⟩
  unfold IsIngletonOffender at hoff ⊢
  rw [← one_lt_ingletonRatio_iff] at hoff ⊢
  rw [ingletonRatio_subgroupOf]
  exact lt_of_lt_of_le hoff hle

/-- Case 1 of Lemma 3(1): `H = G₁₂ ⊔ G₃` gives `H = ⊤`. -/
theorem lem_minimal_1_12_3 {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsSubgroupMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    (G₁ ⊓ G₂) ⊔ G₃ = ⊤ := by
  let H := (G₁ ⊓ G₂) ⊔ G₃
  have h12 : G₁ ⊓ G₂ ≤ H := le_sup_left
  have h3 : G₃ ≤ H := le_sup_right
  have ha := card_mul_card_le_card_mul_card_inf (H := H ⊓ G₁) (K := G₁ ⊓ G₄) (L := G₁)
    inf_le_right inf_le_left
  have hb := card_mul_card_le_card_mul_card_inf (H := H ⊓ G₂) (K := G₂ ⊓ G₄) (L := G₂)
    inf_le_right inf_le_left
  have ha_eq : (H ⊓ G₁) ⊓ (G₁ ⊓ G₄) = (H ⊓ G₁) ⊓ (H ⊓ G₄) := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  have hb_eq : (H ⊓ G₂) ⊓ (G₂ ⊓ G₄) = (H ⊓ G₂) ⊓ (H ⊓ G₄) := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [ha_eq] at ha; rw [hb_eq] at hb
  have e12 : (H ⊓ G₁) ⊓ (H ⊓ G₂) = G₁ ⊓ G₂ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ => ⟨h1, h2⟩, fun h => ⟨⟨h12 h, h.1⟩, h12 h, h.2⟩⟩
  have e13 : (H ⊓ G₁) ⊓ (H ⊓ G₃) = G₁ ⊓ G₃ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h1⟩, _, h3'⟩ => ⟨h1, h3'⟩, fun h => ⟨⟨h3 h.2, h.1⟩, h3 h.2, h.2⟩⟩
  have e23 : (H ⊓ G₂) ⊓ (H ⊓ G₃) = G₂ ⊓ G₃ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h2⟩, _, h3'⟩ => ⟨h2, h3'⟩, fun h => ⟨⟨h3 h.2, h.1⟩, h3 h.2, h.2⟩⟩
  have e34 : (H ⊓ G₃) ⊓ (H ⊓ G₄) = G₃ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h3'⟩, _, h4⟩ => ⟨h3', h4⟩, fun h => ⟨⟨h3 h.1, h.1⟩, h3 h.1, h.2⟩⟩
  have e123 : (H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₃) = G₁ ⊓ G₂ ⊓ G₃ := by
    rw [e12]; ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h, _, h3'⟩ => ⟨h, h3'⟩, fun h => ⟨h.1, h3 h.2, h.2⟩⟩
  have e124 : (H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₄ := by
    rw [e12]; ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h, _, h4⟩ => ⟨h, h4⟩, fun h => ⟨h.1, h12 h.1, h.2⟩⟩
  refine eq_top_of_ratio_le_inter hmin hoff ?_
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos (H ⊓ G₁) (H ⊓ G₂) (H ⊓ G₃) (H ⊓ G₄))]
  norm_cast
  unfold ingletonNum ingletonDen
  rw [e123, e124, e12, e13, e23, e34]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥(H ⊓ G₁) * Nat.card ↥(H ⊓ G₂) * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))
      = (Nat.card ↥(H ⊓ G₁) * Nat.card ↥(G₁ ⊓ G₄)) *
        (Nat.card ↥(H ⊓ G₂) * Nat.card ↥(G₂ ⊓ G₄)) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃) *
          Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₄))) *
        (Nat.card ↥G₂ * Nat.card ↥((H ⊓ G₂) ⊓ (H ⊓ G₄))) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃) *
          Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₄)) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥((H ⊓ G₂) ⊓ (H ⊓ G₄)) *
      (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring

/-- Case 2 of Lemma 3(1): `H = G₁₃ ⊔ G₂` gives `H = ⊤`. -/
theorem lem_minimal_1_13_2 {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsSubgroupMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    (G₁ ⊓ G₃) ⊔ G₂ = ⊤ := by
  let H := (G₁ ⊓ G₃) ⊔ G₂
  have h13 : G₁ ⊓ G₃ ≤ H := le_sup_left
  have h2 : G₂ ≤ H := le_sup_right
  have ha := card_mul_card_le_card_mul_card_inf (H := H ⊓ G₁) (K := G₁ ⊓ G₄) (L := G₁)
    inf_le_right inf_le_left
  have ha_eq : (H ⊓ G₁) ⊓ (G₁ ⊓ G₄) = (H ⊓ G₁) ⊓ (H ⊓ G₄) := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [ha_eq] at ha
  have h34 : Nat.card ↥((H ⊓ G₃) ⊓ (H ⊓ G₄)) ≤ Nat.card ↥(G₃ ⊓ G₄) :=
    Subgroup.card_le_of_le (inf_le_inf inf_le_right inf_le_right)
  have e2 : H ⊓ G₂ = G₂ := inf_eq_right.mpr h2
  have e12 : (H ⊓ G₁) ⊓ (H ⊓ G₂) = G₁ ⊓ G₂ := by
    rw [e2]; ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h1⟩, h2'⟩ => ⟨h1, h2'⟩, fun h => ⟨⟨h2 h.2, h.1⟩, h.2⟩⟩
  have e13 : (H ⊓ G₁) ⊓ (H ⊓ G₃) = G₁ ⊓ G₃ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h1⟩, _, h3'⟩ => ⟨h1, h3'⟩, fun h => ⟨⟨h13 h, h.1⟩, h13 h, h.2⟩⟩
  have e23 : (H ⊓ G₂) ⊓ (H ⊓ G₃) = G₂ ⊓ G₃ := by
    rw [e2]; ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h2', _, h3'⟩ => ⟨h2', h3'⟩, fun h => ⟨h.1, h2 h.1, h.2⟩⟩
  have e24 : (H ⊓ G₂) ⊓ (H ⊓ G₄) = G₂ ⊓ G₄ := by
    rw [e2]; ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h2', _, h4'⟩ => ⟨h2', h4'⟩, fun h => ⟨h.1, h2 h.1, h.2⟩⟩
  have e123 : (H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₃) = G₁ ⊓ G₂ ⊓ G₃ := by
    rw [e12]; ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h, _, h3'⟩ => ⟨h, h3'⟩, fun h => ⟨h.1, h2 h.1.2, h.2⟩⟩
  have e124 : (H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₄ := by
    rw [e12]; ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h, _, h4'⟩ => ⟨h, h4'⟩, fun h => ⟨h.1, h2 h.1.2, h.2⟩⟩
  refine eq_top_of_ratio_le_inter hmin hoff ?_
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos (H ⊓ G₁) (H ⊓ G₂) (H ⊓ G₃) (H ⊓ G₄))]
  norm_cast
  unfold ingletonNum ingletonDen
  rw [e123, e124, e12, e13, e23, e24, e2]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥(H ⊓ G₁) * Nat.card ↥G₂ * Nat.card ↥((H ⊓ G₃) ⊓ (H ⊓ G₄)) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))
      = (Nat.card ↥(H ⊓ G₁) * Nat.card ↥(G₁ ⊓ G₄)) * Nat.card ↥((H ⊓ G₃) ⊓ (H ⊓ G₄)) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₄))) * Nat.card ↥(G₃ ⊓ G₄) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥G₂ * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₄)) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring

/-- Case 3 of Lemma 3(1): `H = G₁₃ ⊔ G₄` gives `H = ⊤`. -/
theorem lem_minimal_1_13_4 {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsSubgroupMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    (G₁ ⊓ G₃) ⊔ G₄ = ⊤ := by
  let H := (G₁ ⊓ G₃) ⊔ G₄
  have h13 : G₁ ⊓ G₃ ≤ H := le_sup_left
  have h4 : G₄ ≤ H := le_sup_right
  have ha := card_mul_card_le_card_mul_card_inf (H := H ⊓ G₁) (K := G₁ ⊓ G₂) (L := G₁)
    inf_le_right inf_le_left
  have hb := card_mul_card_le_card_mul_card_inf (H := H ⊓ G₂) (K := G₂ ⊓ G₃) (L := G₂)
    inf_le_right inf_le_left
  have ha_eq : (H ⊓ G₁) ⊓ (G₁ ⊓ G₂) = (H ⊓ G₁) ⊓ (H ⊓ G₂) := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  have hb_eq : (H ⊓ G₂) ⊓ (G₂ ⊓ G₃) = (H ⊓ G₂) ⊓ (H ⊓ G₃) := by
    ext x; simp only [Subgroup.mem_inf]; tauto
  rw [ha_eq] at ha; rw [hb_eq] at hb
  have h123 : Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₃)) ≤ Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) :=
    Subgroup.card_le_of_le (inf_le_inf (inf_le_inf inf_le_right inf_le_right) inf_le_right)
  have e13 : (H ⊓ G₁) ⊓ (H ⊓ G₃) = G₁ ⊓ G₃ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h1⟩, _, h3'⟩ => ⟨h1, h3'⟩, fun h => ⟨⟨h13 h, h.1⟩, h13 h, h.2⟩⟩
  have e14 : (H ⊓ G₁) ⊓ (H ⊓ G₄) = G₁ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h1⟩, _, h4'⟩ => ⟨h1, h4'⟩, fun h => ⟨⟨h4 h.2, h.1⟩, h4 h.2, h.2⟩⟩
  have e24 : (H ⊓ G₂) ⊓ (H ⊓ G₄) = G₂ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h2⟩, _, h4'⟩ => ⟨h2, h4'⟩, fun h => ⟨⟨h4 h.2, h.1⟩, h4 h.2, h.2⟩⟩
  have e34 : (H ⊓ G₃) ⊓ (H ⊓ G₄) = G₃ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨⟨_, h3'⟩, _, h4'⟩ => ⟨h3', h4'⟩, fun h => ⟨⟨h4 h.2, h.1⟩, h4 h.2, h.2⟩⟩
  have e124 : (H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₄) = G₁ ⊓ G₂ ⊓ G₄ := by
    ext x; simp only [Subgroup.mem_inf]
    exact ⟨fun ⟨⟨⟨_, h1⟩, _, h2⟩, _, h4'⟩ => ⟨⟨h1, h2⟩, h4'⟩,
      fun ⟨⟨h1, h2⟩, h4'⟩ => ⟨⟨⟨h4 h4', h1⟩, h4 h4', h2⟩, h4 h4', h4'⟩⟩
  refine eq_top_of_ratio_le_inter hmin hoff ?_
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos (H ⊓ G₁) (H ⊓ G₂) (H ⊓ G₃) (H ⊓ G₄))]
  norm_cast
  unfold ingletonNum ingletonDen
  rw [e13, e14, e24, e34, e124]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥(H ⊓ G₁) * Nat.card ↥(H ⊓ G₂) * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₃)) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))
      = (Nat.card ↥(H ⊓ G₁) * Nat.card ↥(G₁ ⊓ G₂)) *
        (Nat.card ↥(H ⊓ G₂) * Nat.card ↥(G₂ ⊓ G₃)) *
        Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₂) ⊓ (H ⊓ G₃)) *
        (Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₂))) *
        (Nat.card ↥G₂ * Nat.card ↥((H ⊓ G₂) ⊓ (H ⊓ G₃))) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) *
        (Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥((H ⊓ G₁) ⊓ (H ⊓ G₂)) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥((H ⊓ G₂) ⊓ (H ⊓ G₃)) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring

/-- **Lemma 3(1):** In a subgroup-minimal violator, `⟨Gᵢⱼ, Gₖ⟩ = G` for all 10 active-pair +
    third-index triples, and `⟨Gᵢ, Gⱼ⟩ = G` for all 6 pairs `i ≠ j`. -/
theorem lem_minimal_1 {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsSubgroupMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    ((G₁ ⊓ G₂) ⊔ G₃ = ⊤ ∧ (G₁ ⊓ G₂) ⊔ G₄ = ⊤ ∧
     (G₁ ⊓ G₃) ⊔ G₂ = ⊤ ∧ (G₁ ⊓ G₃) ⊔ G₄ = ⊤ ∧
     (G₁ ⊓ G₄) ⊔ G₂ = ⊤ ∧ (G₁ ⊓ G₄) ⊔ G₃ = ⊤ ∧
     (G₂ ⊓ G₃) ⊔ G₁ = ⊤ ∧ (G₂ ⊓ G₃) ⊔ G₄ = ⊤ ∧
     (G₂ ⊓ G₄) ⊔ G₁ = ⊤ ∧ (G₂ ⊓ G₄) ⊔ G₃ = ⊤) ∧
    (G₁ ⊔ G₂ = ⊤ ∧ G₁ ⊔ G₃ = ⊤ ∧ G₁ ⊔ G₄ = ⊤ ∧ G₂ ⊔ G₃ = ⊤ ∧ G₂ ⊔ G₄ = ⊤ ∧ G₃ ⊔ G₄ = ⊤) := by
  have hoff12 : IsIngletonOffender G₂ G₁ G₃ G₄ := fun h =>
    hoff ((satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp h)
  have hoff34 : IsIngletonOffender G₁ G₂ G₄ G₃ := fun h =>
    hoff ((satisfiesGroupIngleton_swap34 G₁ G₂ G₃ G₄).mp h)
  have hoff1234 : IsIngletonOffender G₂ G₁ G₄ G₃ := fun h =>
    hoff12 ((satisfiesGroupIngleton_swap34 G₂ G₁ G₃ G₄).mp h)
  have h12_3 := lem_minimal_1_12_3 hmin hoff
  have h12_4 := lem_minimal_1_12_3 hmin hoff34
  have h13_2 := lem_minimal_1_13_2 hmin hoff
  have h13_4 := lem_minimal_1_13_4 hmin hoff
  have h14_2 := lem_minimal_1_13_2 hmin hoff34
  have h14_3 := lem_minimal_1_13_4 hmin hoff34
  have h23_1 := lem_minimal_1_13_2 hmin hoff12
  have h23_4 := lem_minimal_1_13_4 hmin hoff12
  have h24_1 := lem_minimal_1_13_2 hmin hoff1234
  have h24_3 := lem_minimal_1_13_4 hmin hoff1234
  refine ⟨⟨h12_3, h12_4, h13_2, h13_4, h14_2, h14_3, h23_1, h23_4, h24_1, h24_3⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq_top_iff.mpr (h13_2 ▸ sup_le_sup_right inf_le_left G₂)
  · exact eq_top_iff.mpr (h12_3 ▸ sup_le_sup_right inf_le_left G₃)
  · exact eq_top_iff.mpr (h12_4 ▸ sup_le_sup_right inf_le_left G₄)
  · exact eq_top_iff.mpr (h12_3 ▸ sup_le_sup_right inf_le_right G₃)
  · exact eq_top_iff.mpr (h12_4 ▸ sup_le_sup_right inf_le_right G₄)
  · exact eq_top_iff.mpr (h13_4 ▸ sup_le_sup_right inf_le_right G₄)

/-- Helper for Lemma 3(2): shrinking `G₃` to `G₁₃ ⊔ G₂₃` cannot decrease `ingletonRatio`. -/
theorem ingletonRatio_le_tight3 (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio G₁ G₂ ((G₁ ⊓ G₃) ⊔ (G₂ ⊓ G₃)) G₄ := by
  let B := (G₁ ⊓ G₃) ⊔ (G₂ ⊓ G₃)
  have hB : B ≤ G₃ := sup_le inf_le_right inf_le_right
  have e13 : G₁ ⊓ B = G₁ ⊓ G₃ := le_antisymm (inf_le_inf_left G₁ hB) (le_inf inf_le_left le_sup_left)
  have e23 : G₂ ⊓ B = G₂ ⊓ G₃ := le_antisymm (inf_le_inf_left G₂ hB) (le_inf inf_le_left le_sup_right)
  have e123 : G₁ ⊓ G₂ ⊓ B = G₁ ⊓ G₂ ⊓ G₃ := by
    rw [inf_assoc, e23, ← inf_assoc]
  have h34 : Nat.card ↥(B ⊓ G₄) ≤ Nat.card ↥(G₃ ⊓ G₄) :=
    Subgroup.card_le_of_le (inf_le_inf_right G₄ hB)
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos G₁ G₂ B G₄)]
  norm_cast
  unfold ingletonNum ingletonDen
  rw [e13, e23, e123]
  gcongr

/-- Helper for Lemma 3(2): shrinking `G₁` to `(G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₃)` cannot decrease `ingletonRatio`. -/
theorem ingletonRatio_le_tight1_23 (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio ((G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₃)) G₂ G₃ G₄ := by
  let B := (G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₃)
  have hB : B ≤ G₁ := sup_le inf_le_left inf_le_left
  have e12 : B ⊓ G₂ = G₁ ⊓ G₂ := le_antisymm (inf_le_inf_right G₂ hB) (le_inf le_sup_left inf_le_right)
  have e13 : B ⊓ G₃ = G₁ ⊓ G₃ := le_antisymm (inf_le_inf_right G₃ hB) (le_inf le_sup_right inf_le_right)
  have e123 : B ⊓ G₂ ⊓ G₃ = G₁ ⊓ G₂ ⊓ G₃ := by rw [e12]
  have e124 : B ⊓ G₂ ⊓ G₄ = G₁ ⊓ G₂ ⊓ G₄ := by rw [e12]
  have ha := card_mul_card_le_card_mul_card_inf (H := B) (K := G₁ ⊓ G₄) (L := G₁) hB inf_le_left
  have ha_eq : B ⊓ (G₁ ⊓ G₄) = B ⊓ G₄ := by
    rw [← inf_assoc, inf_eq_left.mpr hB]
  rw [ha_eq] at ha
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos B G₂ G₃ G₄)]
  norm_cast
  unfold ingletonNum ingletonDen
  rw [e123, e124, e12, e13]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥B * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))
      = (Nat.card ↥B * Nat.card ↥(G₁ ⊓ G₄)) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥(B ⊓ G₄)) *
        (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(B ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring

/-- Helper for Lemma 3(2): shrinking `G₁` to `(G₁ ⊓ G₃) ⊔ (G₁ ⊓ G₄)` cannot decrease `ingletonRatio`. -/
theorem ingletonRatio_le_tight1_34 (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio ((G₁ ⊓ G₃) ⊔ (G₁ ⊓ G₄)) G₂ G₃ G₄ := by
  let B := (G₁ ⊓ G₃) ⊔ (G₁ ⊓ G₄)
  have hB : B ≤ G₁ := sup_le inf_le_left inf_le_left
  have e13 : B ⊓ G₃ = G₁ ⊓ G₃ := le_antisymm (inf_le_inf_right G₃ hB) (le_inf le_sup_left inf_le_right)
  have e14 : B ⊓ G₄ = G₁ ⊓ G₄ := le_antisymm (inf_le_inf_right G₄ hB) (le_inf le_sup_right inf_le_right)
  have h123 : Nat.card ↥(B ⊓ G₂ ⊓ G₃) ≤ Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) :=
    Subgroup.card_le_of_le (inf_le_inf_right G₃ (inf_le_inf_right G₂ hB))
  have h124 : Nat.card ↥(B ⊓ G₂ ⊓ G₄) ≤ Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) :=
    Subgroup.card_le_of_le (inf_le_inf_right G₄ (inf_le_inf_right G₂ hB))
  have ha := card_mul_card_le_card_mul_card_inf (H := B) (K := G₁ ⊓ G₂) (L := G₁) hB inf_le_left
  have ha_eq : B ⊓ (G₁ ⊓ G₂) = B ⊓ G₂ := by
    rw [← inf_assoc, inf_eq_left.mpr hB]
  rw [ha_eq] at ha
  rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
    div_le_div_iff₀ (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)
      (by exact_mod_cast ingletonDen_pos B G₂ G₃ G₄)]
  norm_cast
  unfold ingletonNum ingletonDen
  rw [e13, e14]
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥B * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(B ⊓ G₂ ⊓ G₃) * Nat.card ↥(B ⊓ G₂ ⊓ G₄))
      = (Nat.card ↥B * Nat.card ↥(G₁ ⊓ G₂)) *
        Nat.card ↥(B ⊓ G₂ ⊓ G₃) * Nat.card ↥(B ⊓ G₂ ⊓ G₄) *
        (Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄)) := by ring
    _ ≤ (Nat.card ↥G₁ * Nat.card ↥(B ⊓ G₂)) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) *
        (Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
          Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄)) := by gcongr
    _ = Nat.card ↥(B ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) *
      (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
        Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by ring

/-- **Lemma 3(2):** If `(G₁, G₂, G₃, G₄)` minimizes `∑ |Gᵢ|` among offenders in `G`, then
    all eight tight-join equations hold. -/
theorem lem_minimal_2 {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsMinCardSumOffender G₁ G₂ G₃ G₄) :
    G₃ = (G₁ ⊓ G₃) ⊔ (G₂ ⊓ G₃) ∧
    G₄ = (G₁ ⊓ G₄) ⊔ (G₂ ⊓ G₄) ∧
    G₁ = (G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₃) ∧
    G₁ = (G₁ ⊓ G₂) ⊔ (G₁ ⊓ G₄) ∧
    G₁ = (G₁ ⊓ G₃) ⊔ (G₁ ⊓ G₄) ∧
    G₂ = (G₁ ⊓ G₂) ⊔ (G₂ ⊓ G₃) ∧
    G₂ = (G₁ ⊓ G₂) ⊔ (G₂ ⊓ G₄) ∧
    G₂ = (G₂ ⊓ G₃) ⊔ (G₂ ⊓ G₄) := by
  have hoff := hmin.1
  have hsum := hmin.2
  have eq_of_le_of_ratio1 : ∀ B ≤ G₁, ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio B G₂ G₃ G₄ → G₁ = B := by
    intro B hB hle
    have hBoff : IsIngletonOffender B G₂ G₃ G₄ := by
      unfold IsIngletonOffender at hoff ⊢
      rw [← one_lt_ingletonRatio_iff] at hoff ⊢
      exact lt_of_lt_of_le hoff hle
    have hle_sum := hsum B G₂ G₃ G₄ hBoff
    exact (Subgroup.eq_of_le_of_card_ge hB (by omega)).symm
  have eq_of_le_of_ratio2 : ∀ B ≤ G₂, ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio G₁ B G₃ G₄ → G₂ = B := by
    intro B hB hle
    have hBoff : IsIngletonOffender G₁ B G₃ G₄ := by
      unfold IsIngletonOffender at hoff ⊢
      rw [← one_lt_ingletonRatio_iff] at hoff ⊢
      exact lt_of_lt_of_le hoff hle
    have hle_sum := hsum G₁ B G₃ G₄ hBoff
    exact (Subgroup.eq_of_le_of_card_ge hB (by omega)).symm
  have eq_of_le_of_ratio3 : ∀ B ≤ G₃, ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio G₁ G₂ B G₄ → G₃ = B := by
    intro B hB hle
    have hBoff : IsIngletonOffender G₁ G₂ B G₄ := by
      unfold IsIngletonOffender at hoff ⊢
      rw [← one_lt_ingletonRatio_iff] at hoff ⊢
      exact lt_of_lt_of_le hoff hle
    have hle_sum := hsum G₁ G₂ B G₄ hBoff
    exact (Subgroup.eq_of_le_of_card_ge hB (by omega)).symm
  have eq_of_le_of_ratio4 : ∀ B ≤ G₄, ingletonRatio G₁ G₂ G₃ G₄ ≤ ingletonRatio G₁ G₂ G₃ B → G₄ = B := by
    intro B hB hle
    have hBoff : IsIngletonOffender G₁ G₂ G₃ B := by
      unfold IsIngletonOffender at hoff ⊢
      rw [← one_lt_ingletonRatio_iff] at hoff ⊢
      exact lt_of_lt_of_le hoff hle
    have hle_sum := hsum G₁ G₂ G₃ B hBoff
    exact (Subgroup.eq_of_le_of_card_ge hB (by omega)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq_of_le_of_ratio3 _ (sup_le inf_le_right inf_le_right) (ingletonRatio_le_tight3 G₁ G₂ G₃ G₄)
  · exact eq_of_le_of_ratio4 _ (sup_le inf_le_right inf_le_right) (by
      rw [← ingletonRatio_swap34 G₁ G₂ G₃ G₄, ← ingletonRatio_swap34 G₁ G₂ G₃]
      exact ingletonRatio_le_tight3 G₁ G₂ G₄ G₃)
  · exact eq_of_le_of_ratio1 _ (sup_le inf_le_left inf_le_left) (ingletonRatio_le_tight1_23 G₁ G₂ G₃ G₄)
  · exact eq_of_le_of_ratio1 _ (sup_le inf_le_left inf_le_left) (by
      rw [← ingletonRatio_swap34 G₁ G₂ G₃ G₄, ← ingletonRatio_swap34 _ G₂ G₃ G₄]
      exact ingletonRatio_le_tight1_23 G₁ G₂ G₄ G₃)
  · exact eq_of_le_of_ratio1 _ (sup_le inf_le_left inf_le_left) (ingletonRatio_le_tight1_34 G₁ G₂ G₃ G₄)
  · exact eq_of_le_of_ratio2 _ (sup_le inf_le_right inf_le_left) (by
      rw [← ingletonRatio_swap12 G₁ G₂ G₃ G₄, ← ingletonRatio_swap12 G₁ _ G₃ G₄, inf_comm G₁ G₂]
      exact ingletonRatio_le_tight1_23 G₂ G₁ G₃ G₄)
  · exact eq_of_le_of_ratio2 _ (sup_le inf_le_right inf_le_left) (by
      rw [← ingletonRatio_swap12 G₁ G₂ G₃ G₄, ← ingletonRatio_swap12 G₁ _ G₃ G₄,
        ← ingletonRatio_swap34 G₂ G₁ G₃ G₄, ← ingletonRatio_swap34 _ G₁ G₃ G₄, inf_comm G₁ G₂]
      exact ingletonRatio_le_tight1_23 G₂ G₁ G₄ G₃)
  · exact eq_of_le_of_ratio2 _ (sup_le inf_le_left inf_le_left) (by
      rw [← ingletonRatio_swap12 G₁ G₂ G₃ G₄, ← ingletonRatio_swap12 G₁ _ G₃ G₄]
      exact ingletonRatio_le_tight1_34 G₂ G₁ G₃ G₄)

/-- Helper: if two subgroups `A, B` commute elementwise (`∀ a ∈ A, ∀ b ∈ B, a * b = b * a`),
    then `A ⊔ B` has order `|A| * |B| / |A ⊓ B|`, i.e., `|A ⊔ B| * |A ⊓ B| ≤ |A| * |B|`. -/
theorem card_sup_mul_card_inf_le_of_commute {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) ≤ Nat.card ↥A * Nat.card ↥B := by
  -- Every element of `A ⊔ B` is `a * b` with `a ∈ A, b ∈ B`, because `{a * b}` is a subgroup
  let P : Subgroup G :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
        rw [mul_assoc, ← mul_assoc b₁ a₂, ← hcomm a₂ ha₂ b₁ hb₁, mul_assoc a₂ b₁, ← mul_assoc]
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev, hcomm a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)] }
  have hsup : A ⊔ B ≤ P := sup_le
    (fun a ha => ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
  -- The multiplication map `A × B → P` has fibers of size `|A ⊓ B|`
  have hcardP : Nat.card ↥P * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
    let φ : ↥A × ↥B → ↥P := fun p => ⟨p.1.1 * p.2.1, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨_, a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    classical
    haveI : Fintype ↥A := Fintype.ofFinite _
    haveI : Fintype ↥B := Fintype.ofFinite _
    haveI : Fintype ↥P := Fintype.ofFinite _
    haveI : Fintype ↥(A ⊓ B) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    have hfib : ∀ y : ↥P, (Finset.univ.filter (fun p : ↥A × ↥B => φ p = y)).card =
        Fintype.card ↥(A ⊓ B) := by
      intro y
      obtain ⟨⟨a₀, b₀⟩, hy⟩ := hsurj y
      rw [← hy]
      refine Finset.card_bij
        (fun p hp =>
          (⟨a₀.1⁻¹ * p.1.1, A.mul_mem (A.inv_mem a₀.2) p.1.2, by
            have hmul : p.1.1 * p.2.1 = a₀.1 * b₀.1 := Subtype.ext_iff.mp (Finset.mem_filter.mp hp).2
            have heq' : a₀.1⁻¹ * p.1.1 = b₀.1 * p.2.1⁻¹ := by
              calc a₀.1⁻¹ * p.1.1 = a₀.1⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
                _ = a₀.1⁻¹ * (a₀.1 * b₀.1) * p.2.1⁻¹ := by rw [hmul]
                _ = b₀.1 * p.2.1⁻¹ := by group
            rw [heq']
            exact B.mul_mem b₀.2 (B.inv_mem p.2.2)⟩ : ↥(A ⊓ B)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1.1 * p₁.2.1 = a₀.1 * b₀.1 := Subtype.ext_iff.mp (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.1 * p₂.2.1 = a₀.1 * b₀.1 := Subtype.ext_iff.mp (Finset.mem_filter.mp hp₂).2
        have ha_eq : p₁.1 = p₂.1 := by
          apply Subtype.ext
          have := Subtype.ext_iff.mp heq
          exact mul_left_cancel this
        have hb_eq : p₁.2 = p₂.2 := by
          apply Subtype.ext
          have : p₁.1.1 * p₁.2.1 = p₁.1.1 * p₂.2.1 := by rw [h1, ← h2, ha_eq]
          exact mul_left_cancel this
        exact Prod.ext ha_eq hb_eq
      · intro d _
        refine ⟨(⟨a₀.1 * d.1, A.mul_mem a₀.2 d.2.1⟩, ⟨d.1⁻¹ * b₀.1, B.mul_mem (B.inv_mem d.2.2) b₀.2⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Subtype.ext (by dsimp [φ]; group)⟩
        · apply Subtype.ext; group
    have hsum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod] at hsum
    rw [hsum]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B)
      ≤ Nat.card ↥P * Nat.card ↥(A ⊓ B) := Nat.mul_le_mul_right _ (Subgroup.card_le_of_le hsup)
    _ = Nat.card ↥A * Nat.card ↥B := hcardP

/-- Helper: subgroup `H` is abelian (all elements commute). -/
def IsAbelianSubgroup (H : Subgroup G) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

/-- **Lemma 3(3):** In a subgroup-minimal violator with an offender minimizing `∑ |Gᵢ|`,
    at most two of `G₁, G₂, G₃, G₄` are abelian (i.e., at least two are nonabelian). -/
theorem lem_minimal_3 {G₁ G₂ G₃ G₄ : Subgroup G}
    (hsub : IsSubgroupMinimalViolator G) (hmin : IsMinCardSumOffender G₁ G₂ G₃ G₄) :
    ¬ (IsAbelianSubgroup G₁ ∧ IsAbelianSubgroup G₂ ∧ IsAbelianSubgroup G₃) ∧
    ¬ (IsAbelianSubgroup G₁ ∧ IsAbelianSubgroup G₂ ∧ IsAbelianSubgroup G₄) ∧
    ¬ (IsAbelianSubgroup G₁ ∧ IsAbelianSubgroup G₃ ∧ IsAbelianSubgroup G₄) ∧
    ¬ (IsAbelianSubgroup G₂ ∧ IsAbelianSubgroup G₃ ∧ IsAbelianSubgroup G₄) := by
  have hoff := hmin.1
  have hgen := lem_minimal_1 hsub hoff
  have htight := lem_minimal_2 hmin
  -- Helper: if A and B commute with C, then A ⊔ B commutes with C
  have sup_comm : ∀ A B C : Subgroup G,
      (∀ a ∈ A, ∀ c ∈ C, a * c = c * a) →
      (∀ b ∈ B, ∀ c ∈ C, b * c = c * b) →
      (∀ x ∈ A ⊔ B, ∀ c ∈ C, x * c = c * x) := by
    intro A B C hA hB x hx c hc
    have hmem : x ∈ Subgroup.centralizer {c} := by
      have hle : A ⊔ B ≤ Subgroup.centralizer {c} := sup_le
        (fun a ha => by
          rw [Subgroup.mem_centralizer_iff]; intro y hy
          rw [Set.mem_singleton_iff.mp hy]; exact (hA a ha c hc).symm)
        (fun b hb => by
          rw [Subgroup.mem_centralizer_iff]; intro y hy
          rw [Set.mem_singleton_iff.mp hy]; exact (hB b hb c hc).symm)
      exact hle hx
    exact (Subgroup.mem_centralizer_iff.mp hmem c (Set.mem_singleton c)).symm
  -- Case (G₁, G₂, G₃) abelian => G is abelian => contradiction
  have case123 : ∀ H₁ H₂ H₃ H₄ : Subgroup G,
      IsIngletonOffender H₁ H₂ H₃ H₄ →
      (H₁ ⊓ H₂) ⊔ H₃ = ⊤ → H₃ = (H₁ ⊓ H₃) ⊔ (H₂ ⊓ H₃) →
      IsAbelianSubgroup H₁ → IsAbelianSubgroup H₂ → IsAbelianSubgroup H₃ → False := by
    intro H₁ H₂ H₃ H₄ hoff' h12_3 h3eq ha1 ha2 ha3
    -- H₁₂, H₁₃, H₂₃ pairwise commute, so H₃ = H₁₃ ⊔ H₂₃ commutes with H₁₂, hence H₁₂ ⊔ H₃ = ⊤ is abelian
    have h12_13 : ∀ a ∈ H₁ ⊓ H₂, ∀ b ∈ H₁ ⊓ H₃, a * b = b * a := fun a ha b hb => ha1 a ha.1 b hb.1
    have h12_23 : ∀ a ∈ H₁ ⊓ H₂, ∀ b ∈ H₂ ⊓ H₃, a * b = b * a := fun a ha b hb => ha2 a ha.2 b hb.1
    have h12_3' : ∀ a ∈ H₁ ⊓ H₂, ∀ c ∈ H₃, a * c = c * a := by
      intro a ha c hc
      rw [h3eq] at hc
      exact (sup_comm (H₁ ⊓ H₃) (H₂ ⊓ H₃) (H₁ ⊓ H₂)
        (fun x hx y hy => (h12_13 y hy x hx).symm)
        (fun x hx y hy => (h12_23 y hy x hx).symm) c hc a ha).symm
    have hcommG : ∀ x y : G, x * y = y * x := by
      intro x y
      have hx : x ∈ (H₁ ⊓ H₂) ⊔ H₃ := h12_3 ▸ Subgroup.mem_top x
      have hy : y ∈ (H₁ ⊓ H₂) ⊔ H₃ := h12_3 ▸ Subgroup.mem_top y
      have hH12 : ∀ a ∈ H₁ ⊓ H₂, ∀ z ∈ (H₁ ⊓ H₂) ⊔ H₃, a * z = z * a := fun a ha z hz =>
        (sup_comm (H₁ ⊓ H₂) H₃ (H₁ ⊓ H₂)
          (fun u hu v hv => ha1 u hu.1 v hv.1)
          (fun u hu v hv => (h12_3' v hv u hu).symm) z hz a ha).symm
      have hH3 : ∀ b ∈ H₃, ∀ z ∈ (H₁ ⊓ H₂) ⊔ H₃, b * z = z * b := fun b hb z hz =>
        (sup_comm (H₁ ⊓ H₂) H₃ H₃
          (fun u hu v hv => h12_3' u hu v hv)
          (fun u hu v hv => ha3 u hu v hv) z hz b hb).symm
      exact sup_comm (H₁ ⊓ H₂) H₃ ((H₁ ⊓ H₂) ⊔ H₃) hH12 hH3 x hx y hy
    exact hoff' (lem_basic_1 H₁ H₂ H₃ H₄ (card_sup_mul_card_inf_le_of_commute (fun a _ b _ => hcommG a b)))
  -- Case (G₂, G₃, G₄) abelian => G₁ and G₂ commute elementwise => G₁G₂ is a subgroup => contradiction
  have case234 : ∀ H₁ H₂ H₃ H₄ : Subgroup G,
      IsIngletonOffender H₁ H₂ H₃ H₄ →
      H₁ = (H₁ ⊓ H₂) ⊔ (H₁ ⊓ H₃) → H₁ = (H₁ ⊓ H₂) ⊔ (H₁ ⊓ H₄) →
      H₂ = (H₂ ⊓ H₃) ⊔ (H₂ ⊓ H₄) →
      IsAbelianSubgroup H₂ → IsAbelianSubgroup H₃ → IsAbelianSubgroup H₄ → False := by
    intro H₁ H₂ H₃ H₄ hoff' h1_23 h1_24 h2_34 ha2 ha3 ha4
    have h23_1 : ∀ x ∈ H₁, ∀ y ∈ H₂ ⊓ H₃, x * y = y * x := by
      rw [h1_23]
      exact sup_comm (H₁ ⊓ H₂) (H₁ ⊓ H₃) (H₂ ⊓ H₃)
        (fun a ha b hb => ha2 a ha.2 b hb.1)
        (fun a ha b hb => ha3 a ha.2 b hb.2)
    have h24_1 : ∀ x ∈ H₁, ∀ y ∈ H₂ ⊓ H₄, x * y = y * x := by
      rw [h1_24]
      exact sup_comm (H₁ ⊓ H₂) (H₁ ⊓ H₄) (H₂ ⊓ H₄)
        (fun a ha b hb => ha2 a ha.2 b hb.1)
        (fun a ha b hb => ha4 a ha.2 b hb.2)
    have h12_comm : ∀ x ∈ H₁, ∀ y ∈ H₂, x * y = y * x := by
      intro x hx y hy
      rw [h2_34] at hy
      exact (sup_comm (H₂ ⊓ H₃) (H₂ ⊓ H₄) H₁
        (fun a ha b hb => (h23_1 b hb a ha).symm)
        (fun a ha b hb => (h24_1 b hb a ha).symm) y hy x hx).symm
    exact hoff' (lem_basic_1 H₁ H₂ H₃ H₄ (card_sup_mul_card_inf_le_of_commute h12_comm))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ha1, ha2, ha3⟩
    exact case123 G₁ G₂ G₃ G₄ hoff hgen.1.1 htight.1 ha1 ha2 ha3
  · rintro ⟨ha1, ha2, ha4⟩
    have hoff34 : IsIngletonOffender G₁ G₂ G₄ G₃ := fun h =>
      hoff ((satisfiesGroupIngleton_swap34 G₁ G₂ G₃ G₄).mp h)
    exact case123 G₁ G₂ G₄ G₃ hoff34 hgen.1.2.1 htight.2.1 ha1 ha2 ha4
  · rintro ⟨ha1, ha3, ha4⟩
    have hoff12 : IsIngletonOffender G₂ G₁ G₃ G₄ := fun h =>
      hoff ((satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp h)
    exact case234 G₂ G₁ G₃ G₄ hoff12
      (by rw [inf_comm G₂ G₁]; exact htight.2.2.2.2.2.1)
      (by rw [inf_comm G₂ G₁]; exact htight.2.2.2.2.2.2.1)
      htight.2.2.2.2.1 ha1 ha3 ha4
  · rintro ⟨ha2, ha3, ha4⟩
    exact case234 G₁ G₂ G₃ G₄ hoff htight.2.2.1 htight.2.2.2.1 htight.2.2.2.2.2.2.2 ha2 ha3 ha4

end Lemma3

/-! ### Coprime direct product and Sylow factorization -/

section Factorization

/-- In a direct product `A × B` of finite groups of coprime order, every subgroup splits as
    `H = H₁.prod H₂` where `H₁ = H.map fst` and `H₂ = H.map snd`. -/
theorem subgroup_prod_eq_of_coprime {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) (H : Subgroup (A × B)) :
    H = (H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)) := by
  apply le_antisymm
  · intro ⟨a, b⟩ hab
    exact ⟨⟨(a, b), hab, rfl⟩, ⟨(a, b), hab, rfl⟩⟩
  · rintro ⟨a, b⟩ ⟨⟨⟨a', b₁⟩, h1, rfl⟩, ⟨⟨a₂, b'⟩, h2, rfl⟩⟩
    have hA_pow : ∀ x : A, x ^ Nat.card A = 1 := fun x => by
      haveI : Fintype A := Fintype.ofFinite A
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hB_pow : ∀ y : B, y ^ Nat.card B = 1 := fun y => by
      haveI : Fintype B := Fintype.ofFinite B
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hA_zpow : ∀ (x : A) (k : ℤ), x ^ (k * (Nat.card A : ℤ)) = 1 := by
      intro x k
      rw [mul_comm, zpow_mul, zpow_natCast, hA_pow, one_zpow]
    have hB_zpow : ∀ (y : B) (k : ℤ), y ^ (k * (Nat.card B : ℤ)) = 1 := by
      intro y k
      rw [mul_comm, zpow_mul, zpow_natCast, hB_pow, one_zpow]
    have hbez : (Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B) +
        (Nat.card B : ℤ) * Nat.gcdB (Nat.card A) (Nat.card B) = 1 := by
      have := Nat.gcd_eq_gcd_ab (Nat.card A) (Nat.card B)
      rw [hcop.gcd_eq_one] at this
      exact_mod_cast this.symm
    let u : ℤ := Nat.gcdA (Nat.card A) (Nat.card B)
    let v : ℤ := Nat.gcdB (Nat.card A) (Nat.card B)
    have hleft : (a', (1 : B)) ∈ H := by
      have hmem : (a', b₁) ^ ((Nat.card B : ℤ) * v) ∈ H := H.zpow_mem h1 _
      have ha : a' ^ ((Nat.card B : ℤ) * v) = a' := by
        have h1' : (Nat.card B : ℤ) * v = 1 - u * (Nat.card A : ℤ) := by linarith
        rw [h1', zpow_sub, zpow_one, hA_zpow]; simp
      have hb : b₁ ^ ((Nat.card B : ℤ) * v) = 1 := by
        rw [mul_comm]; exact hB_zpow b₁ v
      have heq : (a', b₁) ^ ((Nat.card B : ℤ) * v) = (a', (1 : B)) :=
        Prod.ext ha hb
      rwa [heq] at hmem
    have hright : ((1 : A), b') ∈ H := by
      have hmem : (a₂, b') ^ ((Nat.card A : ℤ) * u) ∈ H := H.zpow_mem h2 _
      have ha : a₂ ^ ((Nat.card A : ℤ) * u) = 1 := by
        rw [mul_comm]; exact hA_zpow a₂ u
      have hb : b' ^ ((Nat.card A : ℤ) * u) = b' := by
        have h1' : (Nat.card A : ℤ) * u = 1 - v * (Nat.card B : ℤ) := by linarith
        rw [h1', zpow_sub, zpow_one, hB_zpow]; simp
      have heq : (a₂, b') ^ ((Nat.card A : ℤ) * u) = ((1 : A), b') :=
        Prod.ext ha hb
      rwa [heq] at hmem
    have hprod := H.mul_mem hleft hright
    simpa using hprod

/-- Ingleton satisfaction splits over coprime direct products of finite groups. -/
theorem groupSatisfiesIngleton_prod_of_coprime {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] (hcop : Nat.Coprime (Nat.card A) (Nat.card B))
    (hA : GroupSatisfiesIngleton A) (hB : GroupSatisfiesIngleton B) :
    GroupSatisfiesIngleton (A × B) := by
  intro G₁ G₂ G₃ G₄
  have hsplit : ∀ H : Subgroup (A × B),
      Nat.card ↥H = Nat.card ↥(H.map (MonoidHom.fst A B)) * Nat.card ↥(H.map (MonoidHom.snd A B)) := by
    intro H
    conv_lhs => rw [subgroup_prod_eq_of_coprime hcop H]
    rw [← Nat.card_prod]
    exact Nat.card_congr (Subgroup.prodEquiv (H.map (MonoidHom.fst A B)) (H.map (MonoidHom.snd A B))).toEquiv
  have hinf_fst : ∀ X Y : Subgroup (A × B),
      (X ⊓ Y).map (MonoidHom.fst A B) = X.map (MonoidHom.fst A B) ⊓ Y.map (MonoidHom.fst A B) := by
    intro X Y
    apply le_antisymm (Subgroup.map_inf_le _ _ _)
    rintro a ⟨⟨⟨a₁, b₁⟩, hx, ha1⟩, ⟨⟨a₂, b₂⟩, hy, ha2⟩⟩
    dsimp at ha1 ha2
    have hx1 : (a, (1 : B)) ∈ X := by
      rw [subgroup_prod_eq_of_coprime hcop X]
      exact ⟨⟨(a₁, b₁), hx, ha1⟩, Subgroup.one_mem _⟩
    have hy1 : (a, (1 : B)) ∈ Y := by
      rw [subgroup_prod_eq_of_coprime hcop Y]
      exact ⟨⟨(a₂, b₂), hy, ha2⟩, Subgroup.one_mem _⟩
    exact ⟨(a, 1), ⟨hx1, hy1⟩, rfl⟩
  have hinf_snd : ∀ X Y : Subgroup (A × B),
      (X ⊓ Y).map (MonoidHom.snd A B) = X.map (MonoidHom.snd A B) ⊓ Y.map (MonoidHom.snd A B) := by
    intro X Y
    apply le_antisymm (Subgroup.map_inf_le _ _ _)
    rintro b ⟨⟨⟨a₁, b₁⟩, hx, hb1⟩, ⟨⟨a₂, b₂⟩, hy, hb2⟩⟩
    dsimp at hb1 hb2
    have hx1 : ((1 : A), b) ∈ X := by
      rw [subgroup_prod_eq_of_coprime hcop X]
      exact ⟨Subgroup.one_mem _, ⟨(a₁, b₁), hx, hb1⟩⟩
    have hy1 : ((1 : A), b) ∈ Y := by
      rw [subgroup_prod_eq_of_coprime hcop Y]
      exact ⟨Subgroup.one_mem _, ⟨(a₂, b₂), hy, hb2⟩⟩
    exact ⟨(1, b), ⟨hx1, hy1⟩, rfl⟩
  have h1 := hA (G₁.map (MonoidHom.fst A B)) (G₂.map (MonoidHom.fst A B))
    (G₃.map (MonoidHom.fst A B)) (G₄.map (MonoidHom.fst A B))
  have h2 := hB (G₁.map (MonoidHom.snd A B)) (G₂.map (MonoidHom.snd A B))
    (G₃.map (MonoidHom.snd A B)) (G₄.map (MonoidHom.snd A B))
  unfold SatisfiesGroupIngleton at h1 h2 ⊢
  simp only [hsplit, hinf_fst, hinf_snd]
  calc _ = (Nat.card ↥(G₁.map (MonoidHom.fst A B) ⊓ G₂.map (MonoidHom.fst A B)) *
              Nat.card ↥(G₁.map (MonoidHom.fst A B) ⊓ G₃.map (MonoidHom.fst A B)) *
              Nat.card ↥(G₁.map (MonoidHom.fst A B) ⊓ G₄.map (MonoidHom.fst A B)) *
              Nat.card ↥(G₂.map (MonoidHom.fst A B) ⊓ G₃.map (MonoidHom.fst A B)) *
              Nat.card ↥(G₂.map (MonoidHom.fst A B) ⊓ G₄.map (MonoidHom.fst A B))) *
            (Nat.card ↥(G₁.map (MonoidHom.snd A B) ⊓ G₂.map (MonoidHom.snd A B)) *
              Nat.card ↥(G₁.map (MonoidHom.snd A B) ⊓ G₃.map (MonoidHom.snd A B)) *
              Nat.card ↥(G₁.map (MonoidHom.snd A B) ⊓ G₄.map (MonoidHom.snd A B)) *
              Nat.card ↥(G₂.map (MonoidHom.snd A B) ⊓ G₃.map (MonoidHom.snd A B)) *
              Nat.card ↥(G₂.map (MonoidHom.snd A B) ⊓ G₄.map (MonoidHom.snd A B))) := by ring
    _ ≤ (Nat.card ↥(G₁.map (MonoidHom.fst A B)) * Nat.card ↥(G₂.map (MonoidHom.fst A B)) *
          Nat.card ↥(G₃.map (MonoidHom.fst A B) ⊓ G₄.map (MonoidHom.fst A B)) *
          Nat.card ↥(G₁.map (MonoidHom.fst A B) ⊓ G₂.map (MonoidHom.fst A B) ⊓ G₃.map (MonoidHom.fst A B)) *
          Nat.card ↥(G₁.map (MonoidHom.fst A B) ⊓ G₂.map (MonoidHom.fst A B) ⊓ G₄.map (MonoidHom.fst A B))) *
        (Nat.card ↥(G₁.map (MonoidHom.snd A B)) * Nat.card ↥(G₂.map (MonoidHom.snd A B)) *
          Nat.card ↥(G₃.map (MonoidHom.snd A B) ⊓ G₄.map (MonoidHom.snd A B)) *
          Nat.card ↥(G₁.map (MonoidHom.snd A B) ⊓ G₂.map (MonoidHom.snd A B) ⊓ G₃.map (MonoidHom.snd A B)) *
          Nat.card ↥(G₁.map (MonoidHom.snd A B) ⊓ G₂.map (MonoidHom.snd A B) ⊓ G₄.map (MonoidHom.snd A B))) :=
      Nat.mul_le_mul h1 h2
    _ = _ := by ring

/-- Ingleton satisfaction splits over finite direct products of pairwise coprime finite groups. -/
theorem groupSatisfiesIngleton_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (hcop : Pairwise (fun i j => Nat.Coprime (Nat.card (A i)) (Nat.card (A j))))
    (hA : ∀ i, GroupSatisfiesIngleton (A i)) :
    GroupSatisfiesIngleton (∀ i, A i) := by
  suffices h : ∀ (s : Finset ι), GroupSatisfiesIngleton (∀ i : s, A i) by
    have e : (∀ i : (Finset.univ : Finset ι), A i) ≃* (∀ i : ι, A i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        invFun := fun f i => f i.1
        left_inv := fun f => by ext ⟨i, hi⟩; rfl
        right_inv := fun f => by ext i; rfl
        map_mul' := fun _ _ => rfl }
    intro G₁ G₂ G₃ G₄
    by_contra hnot
    have hv : IsIngletonViolator (∀ i : ι, A i) := ⟨G₁, G₂, G₃, G₄, hnot⟩
    rw [← isIngletonViolator_of_mulEquiv e] at hv
    rcases hv with ⟨H₁, H₂, H₃, H₄, hH⟩
    exact hH (h Finset.univ H₁ H₂ H₃ H₄)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G₁ G₂ G₃ G₄
    have hbot : G₁ ≤ G₂ := fun x _ => by
      have : x = 1 := by ext ⟨i, hi⟩; exact False.elim (Finset.notMem_empty i hi)
      rw [this]; exact G₂.one_mem
    exact satisfiesGroupIngleton_of_le G₁ G₂ G₃ G₄ hbot
  | @insert a t ha ih =>
    have e : (A a × (∀ i : t, A i)) ≃* (∀ i : (insert a t : Finset ι), A i) :=
      { toFun := fun p i =>
          if h : i.1 = a then cast (congrArg A h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun f => (f ⟨a, Finset.mem_insert_self a t⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun ⟨x, g⟩ => by
          ext
          · simp
          · rename_i i
            have hne : i.1 ≠ a := fun heq => ha (heq ▸ i.2)
            simp [hne]
        right_inv := fun f => by
          ext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        map_mul' := fun ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ => by
          ext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h] }
    have hcop_at : Nat.Coprime (Nat.card (A a)) (Nat.card (∀ i : t, A i)) := by
      letI : ∀ i : t, Fintype (A i) := fun i => Fintype.ofFinite (A i)
      rw [Nat.card_pi]
      refine Nat.Coprime.prod_right (fun i _ => ?_)
      have hne : a ≠ i.1 := fun heq => ha (heq ▸ i.2)
      exact hcop hne
    have hprod := groupSatisfiesIngleton_prod_of_coprime hcop_at (hA a) ih
    intro G₁ G₂ G₃ G₄
    by_contra hnot
    have hv : IsIngletonViolator (∀ i : (insert a t : Finset ι), A i) := ⟨G₁, G₂, G₃, G₄, hnot⟩
    rw [← isIngletonViolator_of_mulEquiv e] at hv
    rcases hv with ⟨H₁, H₂, H₃, H₄, hH⟩
    exact hH (hprod H₁ H₂ H₃ H₄)

/-- Sylow factorization for finite nilpotent groups: if every Sylow `p`-subgroup satisfies
    Ingleton, then `G` satisfies Ingleton. -/
theorem groupSatisfiesIngleton_of_nilpotent_sylow {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G]
    (hSyl : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), GroupSatisfiesIngleton P) :
    GroupSatisfiesIngleton G := by
  classical
  have hn : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p G), P.Normal := fun _ => inferInstance
  let e := Sylow.directProductOfNormal hn
  have hpi : GroupSatisfiesIngleton (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, P) := by
    refine groupSatisfiesIngleton_pi_of_pairwise_coprime
      (A := fun p : (Nat.card G).primeFactors => ∀ P : Sylow p G, P) ?_ ?_
    · intro p₁ p₂ hne
      have hp1 : Fact (Nat.Prime p₁.1) := ⟨Nat.prime_of_mem_primeFactors p₁.2⟩
      have hp2 : Fact (Nat.Prime p₂.1) := ⟨Nat.prime_of_mem_primeFactors p₂.2⟩
      let P₁ : Sylow p₁.1 G := default
      let P₂ : Sylow p₂.1 G := default
      letI : Unique (Sylow p₁.1 G) := Sylow.unique_of_normal P₁ (hn P₁)
      letI : Unique (Sylow p₂.1 G) := Sylow.unique_of_normal P₂ (hn P₂)
      have hcard1 : Nat.card (∀ P : Sylow p₁.1 G, P) = Nat.card P₁ := by
        refine Nat.card_congr ⟨fun f => f P₁, fun x P => (Subsingleton.elim P₁ P) ▸ x, ?_, ?_⟩
        · intro f; ext P; cases Subsingleton.elim P₁ P; rfl
        · intro x; rfl
      have hcard2 : Nat.card (∀ P : Sylow p₂.1 G, P) = Nat.card P₂ := by
        refine Nat.card_congr ⟨fun f => f P₂, fun x P => (Subsingleton.elim P₂ P) ▸ x, ?_, ?_⟩
        · intro f; ext P; cases Subsingleton.elim P₂ P; rfl
        · intro x; rfl
      rw [hcard1, hcard2]
      obtain ⟨k₁, hk₁⟩ := P₁.isPGroup.exists_card_eq
      obtain ⟨k₂, hk₂⟩ := P₂.isPGroup.exists_card_eq
      rw [hk₁, hk₂]
      have hpne : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      exact ((Nat.coprime_primes hp1.out hp2.out).mpr hpne).pow k₁ k₂
    · intro p
      have hp : Fact (Nat.Prime p.1) := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      let P₀ : Sylow p.1 G := default
      letI : Unique (Sylow p.1 G) := Sylow.unique_of_normal P₀ (hn P₀)
      let eP : P₀ ≃* (∀ P : Sylow p.1 G, P) :=
        { toFun := fun x P => (Subsingleton.elim P₀ P) ▸ x
          invFun := fun f => f P₀
          left_inv := fun _ => rfl
          right_inv := fun f => by ext P; cases Subsingleton.elim P₀ P; rfl
          map_mul' := fun x y => by ext P; cases Subsingleton.elim P₀ P; rfl }
      intro G₁ G₂ G₃ G₄
      by_contra hnot
      have hv : IsIngletonViolator (∀ P : Sylow p.1 G, P) := ⟨G₁, G₂, G₃, G₄, hnot⟩
      rw [← isIngletonViolator_of_mulEquiv eP] at hv
      rcases hv with ⟨H₁, H₂, H₃, H₄, hH⟩
      exact hH (hSyl p.1 P₀ H₁ H₂ H₃ H₄)
  intro G₁ G₂ G₃ G₄
  by_contra hnot
  have hv : IsIngletonViolator G := ⟨G₁, G₂, G₃, G₄, hnot⟩
  rw [← isIngletonViolator_of_mulEquiv e] at hv
  rcases hv with ⟨H₁, H₂, H₃, H₄, hH⟩
  exact hH (hpi H₁ H₂ H₃ H₄)

end Factorization

end InfoTheory.PaperProofs.IngletonOddOrderGroups
