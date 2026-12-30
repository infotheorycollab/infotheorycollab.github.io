import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Blocks
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.CitedInputs

/-! **Proposition 1** (combinatorial rate ceiling for solvable orbits): for every solvable
`G ≤ Sym(α)` and every `v`, `log₂ |vG| ≤ |α| (1 - 1/160)`.

The proof works orbit by orbit, inside `α`. On the orbit `O` of `x` (size `N`):

* `N ≤ 40`: all of `G` preserves the weight on `O`, so `O` loses one bit (parity).
* otherwise take the first block size `s ≥ 41` in a chain of minimal overgroups of `G_x`,
  with predecessor block size `b ≤ 40`, and put `k = N/s`, `d = s/b`:
  * `s ≤ 160`: the core of the block stabilizer has index at most `4^k` (Dixon) and
    preserves weights on blocks, each losing 3 bits (`C(s, s/2) ≤ 2^{s-3}`);
  * `s > 160`: the core of the child-block stabilizer has index at most
    `4^k (d^4)^k` (Dixon on the blocks and Pálfy in each block) and preserves weights on the
    `d k` child blocks; `4 d^4 C(b, b/2)^d ≤ 2^{d b - ⌈d/4⌉}` (`child_block_count`).

A `Cert H S g` records such a weight certificate for an invariant set `S`; certificates of
disjoint invariant sets combine (`cert_union`), and `cert_invariant` covers every invariant
set by induction on its size. The group-theoretic inputs are the hypotheses
`DixonSolvableBound` and `PalfyPrimitiveBound`. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open scoped BigOperators
open Real

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] {H : Subgroup (Equiv.Perm α)}

section Index

/-- Index of the core of a two-level block stabilizer. -/
theorem index_core_two_level (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    [Group.IsSolvable H] {A₁ A₂ : Subgroup H} (h12 : A₁ ≤ A₂) (hmax : IsCoatom (A₁.subgroupOf A₂)) :
    A₁.normalCore.index ≤ 4 ^ (A₂.index - 1) * (A₁.relIndex A₂ ^ 4) ^ A₂.index := by
  classical
  set K₂ := A₂.normalCore
  set C : Subgroup H := ((A₁.subgroupOf A₂).normalCore).map A₂.subtype
  let f : H ⧸ A₂ → Subgroup H := fun c => C.map (MulAut.conj c.out).toMonoidHom
  -- the conjugates of `C` over a transversal lie in the core of `A₁`
  have hinf : (⨅ c, f c) ≤ A₁.normalCore := by
    intro y hy
    rw [Subgroup.mem_iInf] at hy
    intro g
    set c : H ⧸ A₂ := ((g⁻¹ : H) : H ⧸ A₂)
    have hm : (c.out)⁻¹ * g⁻¹ ∈ A₂ := by
      have : ((c.out : H) : H ⧸ A₂) = ((g⁻¹ : H) : H ⧸ A₂) := QuotientGroup.out_eq' c
      exact QuotientGroup.eq.mp this
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp (hy c)
    obtain ⟨z', hz', rfl⟩ := Subgroup.mem_map.mp hz
    set m : A₂ := ⟨(c.out)⁻¹ * g⁻¹, hm⟩
    have := hz' m⁻¹
    rw [Subgroup.mem_subgroupOf] at this
    have e : g * ((MulAut.conj c.out).toMonoidHom (A₂.subtype z')) * g⁻¹ =
        ((m⁻¹ * z' * m⁻¹⁻¹ : A₂) : H) := by
      simp [m, MulAut.conj_apply, mul_assoc]
    rw [e]
    exact this
  have hK₂ : ∀ g : H, K₂ ≤ A₂.map (MulAut.conj g).toMonoidHom := by
    intro g y hy
    refine Subgroup.mem_map.mpr ⟨g⁻¹ * y * g, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    exact A₂.normalCore_le (by simpa [mul_assoc] using (A₂.normalCore_normal.conj_mem y hy g⁻¹))
  have hconj : ∀ c : H ⧸ A₂, (f c).relIndex K₂ ≤ A₁.relIndex A₂ ^ 4 := by
    intro c
    calc (f c).relIndex K₂ ≤ (f c).relIndex (A₂.map (MulAut.conj c.out).toMonoidHom) :=
          Subgroup.relIndex_le_of_le_right (hK₂ c.out) Subgroup.index_ne_zero_of_finite
      _ = C.relIndex A₂ := Subgroup.relIndex_map_map_of_injective _ _
          (MulAut.conj c.out).injective
      _ = (A₁.subgroupOf A₂).normalCore.index := by
          rw [Subgroup.relIndex]
          congr 1
          exact Subgroup.comap_map_eq_self_of_injective A₂.subtype_injective _
      _ ≤ (A₁.subgroupOf A₂).index ^ 4 := hP A₂ inferInstance _ hmax
      _ = A₁.relIndex A₂ ^ 4 := rfl
  have hrel : A₁.normalCore.relIndex K₂ ≤ (A₁.relIndex A₂ ^ 4) ^ A₂.index := by
    calc A₁.normalCore.relIndex K₂ ≤ (⨅ c, f c).relIndex K₂ :=
          Subgroup.relIndex_le_of_le_left hinf Subgroup.index_ne_zero_of_finite
      _ ≤ ∏ c, (f c).relIndex K₂ := Subgroup.relIndex_iInf_le f
      _ ≤ ∏ _c : H ⧸ A₂, A₁.relIndex A₂ ^ 4 := Finset.prod_le_prod fun c _ => hconj c
      _ = (A₁.relIndex A₂ ^ 4) ^ A₂.index := by
          rw [Finset.prod_const, Finset.card_univ, Subgroup.index_eq_card,
            Nat.card_eq_fintype_card]
  have hmul := Subgroup.relIndex_mul_index (Subgroup.normalCore_mono h12)
  have hdix := hD H inferInstance A₂
  rw [← hmul, mul_comm]
  exact Nat.mul_le_mul hdix hrel

end Index

section Cert

/-- A weight certificate for the set `S`: a subgroup `K ≤ H` and a cover of `S` by sets that
`K` maps into themselves, with `[H : K] ∏_j C(|β_j|, ⌊|β_j|/2⌋) 2^g ≤ 2^{|S|}`. -/
def Cert (H : Subgroup (Equiv.Perm α)) (S : Finset α) (g : ℕ) : Prop :=
  ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (K : Subgroup H) (β : J → Finset α),
    (∀ j, β j ⊆ S) ∧ (∀ y ∈ S, ∃ j, y ∈ β j) ∧
    (∀ k ∈ K, ∀ j, ∀ y ∈ β j, (k : Equiv.Perm α) y ∈ β j) ∧
    K.index * (∏ j, (β j).card.choose ((β j).card / 2)) * 2 ^ g ≤ 2 ^ S.card

theorem cert_empty : Cert H ∅ 0 := by
  refine ⟨PEmpty, inferInstance, inferInstance, ⊤, fun _ => ∅, fun j => j.elim,
    fun y hy => absurd hy (Finset.notMem_empty y), fun _ _ j => j.elim, ?_⟩
  simp

theorem cert_union {S₁ S₂ : Finset α} {g₁ g₂ : ℕ} (hS : Disjoint S₁ S₂)
    (h₁ : Cert H S₁ g₁) (h₂ : Cert H S₂ g₂) : Cert H (S₁ ∪ S₂) (g₁ + g₂) := by
  obtain ⟨J₁, _, _, K₁, β₁, hs₁, hc₁, hm₁, hb₁⟩ := h₁
  obtain ⟨J₂, _, _, K₂, β₂, hs₂, hc₂, hm₂, hb₂⟩ := h₂
  refine ⟨J₁ ⊕ J₂, inferInstance, inferInstance, K₁ ⊓ K₂, Sum.elim β₁ β₂, ?_, ?_, ?_, ?_⟩
  · rintro (j | j)
    · exact (hs₁ j).trans Finset.subset_union_left
    · exact (hs₂ j).trans Finset.subset_union_right
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨j, hj⟩ := hc₁ y hy; exact ⟨Sum.inl j, hj⟩
    · obtain ⟨j, hj⟩ := hc₂ y hy; exact ⟨Sum.inr j, hj⟩
  · rintro k ⟨hk₁, hk₂⟩ (j | j) y hy
    · exact hm₁ k hk₁ j y hy
    · exact hm₂ k hk₂ j y hy
  · rw [Fintype.prod_sum_type, Finset.card_union_of_disjoint hS, pow_add, pow_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    calc (K₁ ⊓ K₂).index * ((∏ j, (β₁ j).card.choose ((β₁ j).card / 2)) *
          ∏ j, (β₂ j).card.choose ((β₂ j).card / 2)) * (2 ^ g₁ * 2 ^ g₂)
        ≤ (K₁.index * K₂.index) * ((∏ j, (β₁ j).card.choose ((β₁ j).card / 2)) *
          ∏ j, (β₂ j).card.choose ((β₂ j).card / 2)) * (2 ^ g₁ * 2 ^ g₂) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Subgroup.index_inf_le))
      _ = (K₁.index * (∏ j, (β₁ j).card.choose ((β₁ j).card / 2)) * 2 ^ g₁) *
          (K₂.index * (∏ j, (β₂ j).card.choose ((β₂ j).card / 2)) * 2 ^ g₂) := by ring
      _ ≤ 2 ^ S₁.card * 2 ^ S₂.card := Nat.mul_le_mul hb₁ hb₂

/-- The certificate of one orbit. -/
theorem cert_orbit (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u}) [Group.IsSolvable H]
    (x : α) : ∃ g, Cert H (orbitF H x) g ∧ (orbitF H x).card ≤ 160 * g := by
  classical
  set N := (orbitF H x).card with hN
  have hxO : x ∈ orbitF H x := mem_orbitF.mpr ⟨1, rfl⟩
  have hN1 : 1 ≤ N := Finset.card_pos.mpr ⟨x, hxO⟩
  by_cases hsmall : N < 41
  · -- parity on the whole orbit
    refine ⟨1, ⟨PUnit, inferInstance, inferInstance, ⊤, fun _ => orbitF H x, fun _ => le_rfl,
      fun y hy => ⟨PUnit.unit, hy⟩, fun k _ _ y hy => ?_, ?_⟩, by omega⟩
    · obtain ⟨g, rfl⟩ := mem_orbitF.mp hy
      exact mem_orbitF.mpr ⟨k * g, by simp⟩
    · rw [Subgroup.index_top, Finset.univ_unique, Finset.prod_singleton, one_mul, ← hN]
      have := choose_le_two_pow_pred hN1 (N / 2)
      calc N.choose (N / 2) * 2 ^ 1 ≤ 2 ^ (N - 1) * 2 := Nat.mul_le_mul_right _ this
        _ = 2 ^ N := by rw [← pow_succ]; congr 1; omega
  · push Not at hsmall
    obtain ⟨A₁, A₂, h0, h12, hne, hcov, hb, hs⟩ :=
      exists_cover_chain x 41 hsmall (pstab H x) le_rfl (by rw [sz_pstab]; norm_num)
    have hA₁ : pstab H x ≤ A₁ := h0
    have hA₂ : pstab H x ≤ A₂ := h0.trans h12
    set s := sz A₂ x
    set b := sz A₁ x
    set d := A₁.relIndex A₂
    set k := A₂.index
    have hsdb : s = d * b := sz_mul hA₁ h12
    have hNks : N = k * s := card_orbitF hA₂
    have hk1 : 1 ≤ k := Subgroup.index_pos
    have hb1 : 1 ≤ b := Finset.card_pos.mpr ⟨x, mem_blk.mpr ⟨1, rfl, rfl⟩⟩
    have hidx₁ : A₁.index = d * k := (Subgroup.relIndex_mul_index h12).symm
    by_cases hmid : s ≤ 160
    · -- blocks of `A₂`, weights on blocks of size `s ∈ [41, 160]`
      refine ⟨k, ⟨H ⧸ A₂, inferInstance, inferInstance, A₂.normalCore, blk A₂ x,
        fun c => blk_subset_orbitF A₂ x c, fun y hy => ?_, fun k hk c y hy => core_maps_blk hk c hy,
        ?_⟩, ?_⟩
      · rw [orbitF_eq_biUnion A₂ x, Finset.mem_biUnion] at hy
        obtain ⟨c, -, hc⟩ := hy; exact ⟨c, hc⟩
      · have hprod : (∏ c : H ⧸ A₂, (blk A₂ x c).card.choose ((blk A₂ x c).card / 2)) ≤
            (2 ^ (s - 3)) ^ k := by
          calc (∏ c : H ⧸ A₂, (blk A₂ x c).card.choose ((blk A₂ x c).card / 2))
              = ∏ _c : H ⧸ A₂, s.choose (s / 2) := by
                refine Finset.prod_congr rfl fun c _ => ?_
                rw [card_blk]; rfl
            _ ≤ ∏ _c : H ⧸ A₂, 2 ^ (s - 3) := Finset.prod_le_prod fun c _ => choose_half_le hs _
            _ = (2 ^ (s - 3)) ^ k := by
                rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
                  ← Subgroup.index_eq_card]
        have hdix : A₂.normalCore.index ≤ 4 ^ k := (hD H inferInstance A₂).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
        calc A₂.normalCore.index * (∏ c : H ⧸ A₂,
              (blk A₂ x c).card.choose ((blk A₂ x c).card / 2)) * 2 ^ k
            ≤ 4 ^ k * (2 ^ (s - 3)) ^ k * 2 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hdix hprod)
          _ = 2 ^ (2 * k + (s - 3) * k + k) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          _ = 2 ^ N := by congr 1; rw [hNks]; zify [show 3 ≤ s by omega]; ring
      · rw [hNks]
        calc k * s ≤ k * 160 := Nat.mul_le_mul_left _ hmid
          _ = 160 * k := mul_comm _ _
    · -- child blocks of `A₁`, weights on child blocks, `d b > 160`
      push Not at hmid
      have hb40 : b ≤ 40 := by omega
      have hcount := child_block_count hb1 hb40 (by rw [← hsdb]; exact hmid)
      have hmax := isCoatom_subgroupOf h12 hne hcov
      have hidx := index_core_two_level hD hP h12 hmax
      refine ⟨k * ((d + 3) / 4), ⟨H ⧸ A₁, inferInstance, inferInstance, A₁.normalCore, blk A₁ x,
        fun c => blk_subset_orbitF A₁ x c, fun y hy => ?_, fun k hk c y hy => core_maps_blk hk c hy,
        ?_⟩, ?_⟩
      · rw [orbitF_eq_biUnion A₁ x, Finset.mem_biUnion] at hy
        obtain ⟨c, -, hc⟩ := hy; exact ⟨c, hc⟩
      · have hprod : (∏ c : H ⧸ A₁, (blk A₁ x c).card.choose ((blk A₁ x c).card / 2)) =
            (b.choose (b / 2)) ^ (d * k) := by
          calc (∏ c : H ⧸ A₁, (blk A₁ x c).card.choose ((blk A₁ x c).card / 2))
              = ∏ _c : H ⧸ A₁, b.choose (b / 2) := by
                refine Finset.prod_congr rfl fun c _ => ?_
                rw [card_blk]; rfl
            _ = (b.choose (b / 2)) ^ (d * k) := by
                rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
                  ← Subgroup.index_eq_card, hidx₁]
        have hidx' : A₁.normalCore.index ≤ (4 * d ^ 4) ^ k := by
          refine hidx.trans ?_
          calc 4 ^ (k - 1) * (d ^ 4) ^ k ≤ 4 ^ k * (d ^ 4) ^ k :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
            _ = (4 * d ^ 4) ^ k := (mul_pow _ _ _).symm
        rw [hprod]
        calc A₁.normalCore.index * (b.choose (b / 2)) ^ (d * k) * 2 ^ (k * ((d + 3) / 4))
            ≤ (4 * d ^ 4) ^ k * (b.choose (b / 2)) ^ (d * k) * 2 ^ (k * ((d + 3) / 4)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hidx')
          _ = (4 * d ^ 4 * (b.choose (b / 2)) ^ d * 2 ^ ((d + 3) / 4)) ^ k := by
              rw [mul_pow _ (2 ^ ((d + 3) / 4)), mul_pow _ ((b.choose (b / 2)) ^ d), ← pow_mul,
                ← pow_mul, mul_comm k ((d + 3) / 4)]
          _ ≤ (2 ^ (d * b)) ^ k := Nat.pow_le_pow_left hcount k
          _ = 2 ^ N := by rw [← pow_mul, hNks, hsdb, mul_comm k]
      · rw [hNks, hsdb]
        have he : d ≤ 4 * ((d + 3) / 4) := by omega
        calc k * (d * b) ≤ k * (4 * ((d + 3) / 4) * 40) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul he hb40)
          _ = 160 * (k * ((d + 3) / 4)) := by ring

/-- Every invariant set has a certificate with `|S| ≤ 160 g`. -/
theorem cert_invariant (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    [Group.IsSolvable H] : ∀ S : Finset α, (∀ h : H, ∀ y ∈ S, (h : Equiv.Perm α) y ∈ S) →
      ∃ g, Cert H S g ∧ S.card ≤ 160 * g := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, cert_empty, by simp at hn; omega⟩
    · have hO : orbitF H x ⊆ S := by
        intro y hy
        obtain ⟨g, rfl⟩ := mem_orbitF.mp hy
        exact hS g x hx
      set S' := S \ orbitF H x
      have hS' : ∀ h : H, ∀ y ∈ S', (h : Equiv.Perm α) y ∈ S' := by
        intro h y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hS h y hy.1, fun hhy => hy.2 ?_⟩
        obtain ⟨g, hg⟩ := mem_orbitF.mp hhy
        exact mem_orbitF.mpr ⟨h⁻¹ * g, by simp [hg]⟩
      have hlt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hO ⟨x, mem_orbitF.mpr ⟨1, rfl⟩⟩)
      obtain ⟨g', hc', hg'⟩ := ih _ hlt S' rfl hS'
      obtain ⟨g, hc, hg⟩ := cert_orbit (H := H) hD hP x
      have hdisj : Disjoint (orbitF H x) S' := Finset.disjoint_sdiff
      have hunion : orbitF H x ∪ S' = S := Finset.union_sdiff_of_subset hO
      refine ⟨g + g', hunion ▸ cert_union hdisj hc hc', ?_⟩
      rw [← hn, ← hunion, Finset.card_union_of_disjoint hdisj]
      nlinarith

end Cert

/-- **Proposition 1, counting form.** -/
theorem prop1_nat (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    (G : Subgroup (Equiv.Perm α)) [Group.IsSolvable G] (v : α → Bool) :
    ∃ g, (orb v G).card * 2 ^ g ≤ 2 ^ Fintype.card α ∧ Fintype.card α ≤ 160 * g := by
  obtain ⟨g, ⟨J, _, _, K, β, -, hcov, hmaps, hbound⟩, hg⟩ :=
    cert_invariant (H := G) hD hP Finset.univ (fun _ _ _ => Finset.mem_univ _)
  refine ⟨g, ?_, by simpa using hg⟩
  have h1 := card_orb_le_index_mul v K
  have h2 : (orb v (K.map G.subtype)).card ≤ ∏ j, (β j).card.choose (wt (β j) v) :=
    card_le_prod_choose β (fun y => hcov y (Finset.mem_univ y)) _ _
      (fun w hw j => wt_of_mem_orb v (fun k hk y hy => hmaps k hk j y hy) hw)
  have h3 : (∏ j, (β j).card.choose (wt (β j) v)) ≤
      ∏ j, (β j).card.choose ((β j).card / 2) :=
    Finset.prod_le_prod fun j _ => Nat.choose_le_middle _ _
  calc (orb v G).card * 2 ^ g ≤ K.index * (∏ j, (β j).card.choose ((β j).card / 2)) * 2 ^ g :=
        Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ (h2.trans h3)))
    _ ≤ 2 ^ (Finset.univ : Finset α).card := hbound
    _ = 2 ^ Fintype.card α := by rw [Finset.card_univ]

/-- **Proposition 1.** For every solvable `G ≤ Sym(α)` and every word `v`,
`log₂ |vG| ≤ |α| (1 - 1/160)`, given the published bounds of Dixon and Pálfy. -/
theorem prop1 (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    (G : Subgroup (Equiv.Perm α)) [Group.IsSolvable G] (v : α → Bool) :
    logb 2 ((orb v G).card : ℝ) ≤ Fintype.card α * (1 - 1 / 160) := by
  obtain ⟨g, h1, h2⟩ := prop1_nat hD hP G v
  have hpos : (0 : ℝ) < (orb v G).card := by exact_mod_cast (orb_nonempty v G).card_pos
  have h1' : ((orb v G).card : ℝ) ≤ 2 ^ ((Fintype.card α : ℝ) - g) := by
    rw [Real.rpow_sub (by norm_num), le_div_iff₀ (by positivity), Real.rpow_natCast,
      Real.rpow_natCast]
    exact_mod_cast h1
  have h2' : (Fintype.card α : ℝ) ≤ 160 * g := by exact_mod_cast h2
  calc logb 2 ((orb v G).card : ℝ) ≤ logb 2 ((2 : ℝ) ^ ((Fintype.card α : ℝ) - g)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h1'
    _ = (Fintype.card α : ℝ) - g := Real.logb_rpow (by norm_num) (by norm_num)
    _ ≤ Fintype.card α * (1 - 1 / 160) := by nlinarith

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
