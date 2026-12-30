import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureSplit
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Wreath

/-! The full wreath group of a class in block coordinates.

If every block of the class has `B` coordinates, carrying a fixed block to every other block by
local elements identifies `Ω` with `Fin m × Fin B` so that the group `locWreath` acts as
`N ≀ S_m`, where `N ≤ S_B` is the group of local maps of the fixed block to itself
(`PureTop.exists_wreath`). The orbit codes of `v` under `locWreath` and of the relabeled word
under `N ≀ S_m` have the same size and the same success probability. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
  {G : Subgroup (Perm α)} {ρ : G →* Perm Δ} {Ω : Finset α} {f : α → Δ} {J : Subgroup G}

/-- The group of local maps of the block `Y₀` to itself, in the coordinates `e₀`. -/
def locN (hT : PureTop ρ Ω f J) (Y₀ : Δ) {B : ℕ} (e₀ : Fin B ≃ {z // z ∈ fib Ω f Y₀}) :
    Subgroup (Perm (Fin B)) where
  carrier := {σ | ∃ g ∈ J, (∃ Z, Fixes Ω f (g : Perm α) Z) ∧
    ∀ b, (g : Perm α) (e₀ b) = e₀ (σ b)}
  mul_mem' := by
    rintro σ σ' ⟨g, hgJ, ⟨Z, hZ⟩, hg⟩ ⟨g', hgJ', ⟨Z', hZ'⟩, hg'⟩
    have hpre : ∀ z ∈ Ω, f z = Y₀ → f ((g' : Perm α) z) = Y₀ := by
      intro z hz hfz
      obtain ⟨b, hb⟩ := e₀.surjective ⟨z, mem_fib.mpr ⟨hz, hfz⟩⟩
      have : z = (e₀ b : α) := by rw [hb]
      rw [this, hg' b]
      exact (mem_fib.mp (e₀ (σ' b)).2).2
    obtain ⟨k, hkJ, hkZ, hk⟩ := hT.loc_mul (hT.loc_of_mem hgJ' hZ' Y₀) hpre
      (hT.loc_of_mem hgJ hZ Y₀)
    refine ⟨k, hkJ, hkZ, fun b => ?_⟩
    obtain ⟨h1, h2⟩ := mem_fib.mp (e₀ b).2
    rw [← hk _ h1 h2, Perm.mul_apply, hg' b, hg (σ' b)]
    rfl
  one_mem' := ⟨1, J.one_mem, ⟨Y₀, fun _ _ _ => rfl⟩, fun _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨g, hgJ, ⟨Z, hZ⟩, hg⟩
    refine ⟨g⁻¹, J.inv_mem hgJ, ⟨Z, fun z hz hfz => inv_fix (hZ z hz hfz)⟩, fun b => ?_⟩
    rw [Subgroup.coe_inv, Perm.inv_eq_iff_eq, hg, perm_apply_inv]

theorem PureTop.locN_of_loc (hT : PureTop ρ Ω f J) {Y₀ : Δ} {B : ℕ}
    (e₀ : Fin B ≃ {z // z ∈ fib Ω f Y₀}) {a : Perm α} (ha : Loc Ω f J a Y₀)
    (hpre : ∀ z ∈ Ω, f z = Y₀ → f (a z) = Y₀) :
    ∃ σ ∈ locN hT Y₀ e₀, ∀ b, a (e₀ b) = e₀ (σ b) := by
  obtain ⟨g, hgJ, hZ, hag⟩ := ha
  have hgY : ρ g Y₀ = Y₀ := by
    obtain ⟨z, hz, hfz⟩ := hT.surj Y₀
    have h1 := hpre z hz hfz
    rw [hag z hz hfz, hT.equiv g z hz, hfz] at h1
    exact h1
  set τ := (g : Perm α).subtypePerm (hT.mem_fib_iff g hgY)
  have hval : ∀ b, (g : Perm α) (e₀ b) = e₀ ((e₀.symm.permCongr τ) b) := by
    intro b
    simp [Equiv.permCongr_apply, τ]
  refine ⟨e₀.symm.permCongr τ, ⟨g, hgJ, hZ, hval⟩, fun b => ?_⟩
  obtain ⟨h1, h2⟩ := mem_fib.mp (e₀ b).2
  rw [hag _ h1 h2, hval]

/-- **The class as a full wreath product.** -/
theorem PureTop.exists_wreath (hT : PureTop ρ Ω f J) (v : α → Bool) {m B : ℕ}
    (hm : Fintype.card Δ = m) (hB : ∀ Y, (fib Ω f Y).card = B)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (N : Subgroup (Perm (Fin B))) (w : Fin m × Fin B → Bool),
      (orb v (locWreath hT)).card = (orb w (wreath N)).card ∧
      succ p hp0 hp1 α (orb v (locWreath hT)) =
        succ p hp0 hp1 (Fin m × Fin B) (orb w (wreath N)) := by
  classical
  have hbig := hT.big
  obtain ⟨Y₀, -⟩ := exists_avoid (∅ : Finset Δ) (by rw [Finset.card_empty]; omega)
  let u : Fin m ≃ Δ := (Fintype.equivFinOfCardEq hm).symm
  let e₀ : Fin B ≃ {z // z ∈ fib Ω f Y₀} := ((fib Ω f Y₀).equivFinOfCardEq (hB Y₀)).symm
  choose t htJ htY htZ using fun V => hT.exists_carry Y₀ V
  have he₀ : ∀ b, (e₀ b : α) ∈ Ω ∧ f (e₀ b) = Y₀ := fun b => mem_fib.mp (e₀ b).2
  -- block coordinates
  let ε : Fin m × Fin B → α := fun x => (t (u x.1) : Perm α) (e₀ x.2)
  have hεΩ : ∀ x, ε x ∈ Ω := fun x => hT.inv _ _ (he₀ x.2).1
  have hεf : ∀ x, f (ε x) = u x.1 := fun x => by
    show f ((t (u x.1) : Perm α) (e₀ x.2)) = _
    rw [hT.equiv _ _ (he₀ x.2).1, (he₀ x.2).2, htY]
  have hinj : Function.Injective fun x => (⟨ε x, hεΩ x⟩ : {z // z ∈ Ω}) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have h1 : ε (i, b) = ε (i', b') := congrArg Subtype.val h
    have h2 : i = i' := u.injective (by rw [← hεf (i, b), h1, hεf (i', b')])
    subst h2
    have h3 : (e₀ b : α) = e₀ b' := (t (u i) : Perm α).injective h1
    rw [e₀.injective (Subtype.ext h3)]
  have hsurj : Function.Surjective fun x => (⟨ε x, hεΩ x⟩ : {z // z ∈ Ω}) := by
    rintro ⟨z, hz⟩
    have hy : (t (f z) : Perm α)⁻¹ z ∈ fib Ω f Y₀ := mem_fib.mpr
      ⟨hT.inv_mem_Ω _ hz, by rw [hT.equiv_inv _ hz, Perm.inv_eq_iff_eq, htY]⟩
    refine ⟨(u.symm (f z), e₀.symm ⟨_, hy⟩), Subtype.ext ?_⟩
    show (t (u (u.symm (f z))) : Perm α) (e₀ (e₀.symm ⟨_, hy⟩)) = z
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact perm_apply_inv _ _
  let e : Fin m × Fin B ≃ {z // z ∈ Ω} := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have he : ∀ x, (e x : α) = ε x := fun x => rfl
  set N := locN hT Y₀ e₀
  have htloc : ∀ V, Loc Ω f J (t V : Perm α) Y₀ := fun V => by
    obtain ⟨Z, hZ⟩ := htZ V; exact hT.loc_of_mem (htJ V) hZ Y₀
  have httop : ∀ V, ∀ z ∈ Ω, f z = Y₀ → f ((t V : Perm α) z) = V := fun V z hz hfz => by
    rw [hT.equiv _ z hz, hfz, htY]
  have htinv : ∀ V, Loc Ω f J (t V : Perm α)⁻¹ V := fun V => hT.loc_inv (htloc V) (httop V)
  have httop' : ∀ V, ∀ z ∈ Ω, f z = V → f ((t V : Perm α)⁻¹ z) = Y₀ := fun V z hz hfz => by
    rw [hT.equiv_inv _ hz, hfz, Perm.inv_eq_iff_eq, htY]
  -- from the group to wreath coordinates
  have hto : ∀ q ∈ locWreath hT, ∃ g ∈ wreath (m := m) N, ∀ x, q (ε x) = ε (g x) := by
    rintro q ⟨-, ⟨π, hπ⟩, hl⟩
    have h1 : ∀ i, ∃ σ ∈ N, ∀ b, ((t (π (u i)) : Perm α)⁻¹ * (q * (t (u i) : Perm α))) (e₀ b) =
        e₀ (σ b) := by
      intro i
      refine hT.locN_of_loc e₀ (hT.loc_mul (V := π (u i))
        (hT.loc_mul (htloc (u i)) (httop _) (hl _)) (fun z hz hfz => ?_) (htinv _))
        (fun z hz hfz => ?_)
      · rw [Perm.mul_apply, (hπ _ (hT.inv _ z hz)).2, httop _ z hz hfz]
      · rw [Perm.mul_apply, Perm.mul_apply]
        have h2 := hπ _ (hT.inv (t (u i)) z hz)
        rw [httop _ z hz hfz] at h2
        exact httop' _ _ h2.1 h2.2
    choose h hhN hh using h1
    refine ⟨shear ((u.trans π).trans u.symm) h, ⟨_, h, hhN, rfl⟩, fun x => ?_⟩
    rw [shear_apply]
    show q ((t (u x.1) : Perm α) (e₀ x.2)) =
      (t (u (u.symm (π (u x.1)))) : Perm α) (e₀ (h x.1 x.2))
    rw [Equiv.apply_symm_apply, ← hh x.1 x.2, Perm.mul_apply, perm_apply_inv, Perm.mul_apply]
  -- and back
  have hfrom : ∀ g ∈ wreath (m := m) N, ∃ q ∈ locWreath hT, ∀ x, q (ε x) = ε (g x) := by
    rintro _ ⟨π, h, hhN, rfl⟩
    set q : Perm α := Perm.ofSubtype (e.permCongr (shear π h)) with hq
    have hqε : ∀ x, q (ε x) = ε (shear π h x) := by
      intro x
      rw [hq, Perm.ofSubtype_apply_of_mem _ (hεΩ x), ← he (shear π h x)]
      congr 1
      rw [Equiv.permCongr_apply]
      have : e.symm ⟨ε x, hεΩ x⟩ = x := by rw [Equiv.symm_apply_eq]; rfl
      rw [this]
    refine ⟨q, ⟨fun z hz => Perm.ofSubtype_apply_of_not_mem _ hz,
      ⟨(u.symm.trans π).trans u, fun z hz => ?_⟩, fun U => ?_⟩, hqε⟩
    · obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
      have hx' : ε x = z := congrArg Subtype.val hx
      rw [← hx', hqε]
      refine ⟨hεΩ _, ?_⟩
      rw [hεf, hεf, shear_apply]
      simp
    · obtain ⟨g, hgJ, ⟨Z, hZ⟩, hg⟩ := hhN (u.symm U)
      have hgpre : ∀ z ∈ Ω, f z = Y₀ → f ((g : Perm α) z) = Y₀ := by
        intro z hz hfz
        obtain ⟨b, hb⟩ := e₀.surjective ⟨z, mem_fib.mpr ⟨hz, hfz⟩⟩
        have : z = (e₀ b : α) := by rw [hb]
        rw [this, hg b]
        exact (he₀ _).2
      have h1 : Loc Ω f J ((t (u (π (u.symm U))) : Perm α) * ((g : Perm α) * (t U : Perm α)⁻¹))
          U := by
        refine hT.loc_mul (V := Y₀) (hT.loc_mul (htinv U) (httop' U) (hT.loc_of_mem hgJ hZ Y₀))
          (fun z hz hfz => ?_) (htloc _)
        rw [Perm.mul_apply]
        exact hgpre _ (hT.inv_mem_Ω _ hz) (httop' U z hz hfz)
      refine h1.congr fun z hz hfz => ?_
      obtain ⟨⟨i, b⟩, hx⟩ := hsurj ⟨z, hz⟩
      have hx' : ε (i, b) = z := congrArg Subtype.val hx
      have hiU : u i = U := by rw [← hfz, ← hx', hεf]
      have hi : u.symm U = i := by rw [← hiU, Equiv.symm_apply_apply]
      rw [← hx', hqε, shear_apply]
      show (t (u (π i)) : Perm α) (e₀ (h i b)) =
        (t (u (π (u.symm U))) : Perm α) ((g : Perm α) ((t U : Perm α)⁻¹ ((t (u i) : Perm α) (e₀ b))))
      rw [hiU, perm_inv_apply, hg b, hi]
  have hQΩ : locWreath hT ≤ outsideFix Ω := fun q hq => hq.1
  have himg : ((orb v (locWreath hT)).image (rIn Ω)).map (relabelW e.symm).toEmbedding =
      orb (fun x => v (ε x)) (wreath N) := by
    ext w
    simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding, relabelW_apply, mem_orb]
    constructor
    · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨g, hg, hqg⟩ := hto q hq
      exact ⟨g, hg, funext fun x => congrArg v (hqg x)⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨q, hq, hqg⟩ := hfrom g hg
      exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, funext fun x => congrArg v (hqg x)⟩
  have hne : ((orb v (locWreath hT)).image (rIn Ω)).Nonempty := (orb_nonempty _ _).image _
  refine ⟨N, fun x => v (ε x), ?_, ?_⟩
  · rw [← himg, Finset.card_map]
    conv_lhs => rw [orb_eq_glue_of_le v hQΩ]
    rw [card_glue, Finset.card_singleton, mul_one]
  · rw [← himg, succ_relabel p hp0 hp1 _ _ hne]
    conv_lhs => rw [orb_eq_glue_of_le v hQΩ]
    rw [succ_glue p hp0 hp1 _ _ _ hne (Finset.singleton_nonempty _), succ_singleton, mul_one]

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
