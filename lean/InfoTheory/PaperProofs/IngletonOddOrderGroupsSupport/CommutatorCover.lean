import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.CentralProfile
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.CitedInputs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic

/-!
# Section IV: Commutator-Cover Obstruction and `p`-Group Bounds
(Lemma 5, Lemma 6, and Theorem 7)

This module formalizes:
- **Lemma 5 (`lem:cover`):** Commutator cover lemma: for a finite `p`-group `G` and `K ≤ G`,
  if `[K, K] γ₃(G) (G')^p ≥ G'`, then `K ≥ G'`.
- **Lemma 6 (`lem:3gen`):** Three-generator Frattini geometry for subgroup-minimal `p`-group
  violators with `d(G) = 3`.
- **Theorem 7 (`thm:commutator-cover`):**
  (a) Alternating `𝔽_p`-bilinear commutator map `β : V × V → W` and non-spanning of `β(Uᵢ, Uᵢ)`;
  (b) `w(G) ≥ 2`, `d(G) ≥ 3`, `c(G) ≥ p` (given `PaajanenInput`), `|G| ≥ p^{d+w+c-2} ≥ p^{p+3}`,
      and equivalent criterion;
  (c) Every finite `p`-group of order `≤ p^{p+2}`, every finite nilpotent group with Sylow
      `p`-subgroups of order `≤ p^{p+2}`, and every `M × A` (`|M| ≤ p^{p+2}`, `A` finite abelian)
      satisfies Ingleton;
  (d) Rigid lower-central profile and `p`-power constraint on at least three of the four Frattini
      planes at the first open order `|G| = p^{p+3}` (`p` odd).
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped commutatorElement

/-! ### Frattini subgroup properties for finite `p`-groups -/

section Frattini

variable {G : Type*} [Group G] [Finite G]

/-- Every proper subgroup of a finite group is contained in a maximal subgroup (coatom). -/
theorem exists_le_coatom {H : Subgroup G} (hH : H < ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M := by
  classical
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  let C : Finset (Subgroup G) := Finset.univ.filter (fun K : Subgroup G => H ≤ K ∧ K < ⊤)
  have hCne : C.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hH⟩⟩
  obtain ⟨M, hMC, hMmax⟩ := C.exists_max_image (fun K => Nat.card ↥K) hCne
  have hHM : H ≤ M := (Finset.mem_filter.mp hMC).2.1
  have hMlt : M < ⊤ := (Finset.mem_filter.mp hMC).2.2
  refine ⟨M, hHM, hMlt.ne, fun K hMK => ?_⟩
  by_contra hKne
  have hKC : K ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hHM.trans hMK.le, lt_top_iff_ne_top.mpr hKne⟩
  have hle := hMmax K hKC
  have hlt : Nat.card ↥M < Nat.card ↥K := by
    have hle' := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hMK.le)
    have hne' : Nat.card ↥M ≠ Nat.card ↥K := fun heq =>
      hMK.ne (Subgroup.eq_of_le_of_card_ge hMK.le heq.ge)
    omega
  omega

/-- **Frattini non-generator property** for finite groups: if `H ⊔ Φ(G) = ⊤`, then `H = ⊤`. -/
theorem eq_top_of_sup_frattini_eq_top {H : Subgroup G} (h : H ⊔ frattini G = ⊤) : H = ⊤ := by
  by_contra hne
  obtain ⟨M, hHM, hMcoat⟩ := exists_le_coatom (lt_top_iff_ne_top.mpr hne)
  have hPhi : frattini G ≤ M := sInf_le hMcoat
  have htop : (⊤ : Subgroup G) ≤ M := h ▸ sup_le hHM hPhi
  exact hMcoat.1 (top_unique htop)

/-- The Frattini subgroup is normal in `G`. -/
instance frattini_normal (G : Type*) [Group G] : (frattini G).Normal := by
  constructor
  intro x hx g
  rw [frattini, Subgroup.mem_sInf] at hx ⊢
  intro M hM
  -- Conjugate M by g⁻¹: M' = M.comap (MulAut.conj g) is also a coatom!
  let e := MulAut.conj g
  let M' : Subgroup G := M.comap e.toMonoidHom
  have hM' : IsCoatom M' := by
    refine ⟨fun htop => hM.1 (eq_top_iff.mpr fun y _ => by
      have h1 : e.symm y ∈ M' := htop ▸ Subgroup.mem_top (e.symm y)
      change e (e.symm y) ∈ M at h1
      rwa [e.apply_symm_apply] at h1), fun K hM'K => ?_⟩
    have hlt : M < K.map e.toMonoidHom := by
      refine lt_of_le_of_ne (fun y hy => ⟨e.symm y, hM'K.le (by
        change e (e.symm y) ∈ M; rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩)
        (fun heq => hM'K.ne (le_antisymm hM'K.le (fun y hy => by
          have : e y ∈ M := heq ▸ ⟨y, hy, rfl⟩
          exact this)))
    have htop := hM.2 (K.map e.toMonoidHom) hlt
    rw [eq_top_iff]; intro y _
    obtain ⟨z, hzK, hzeq⟩ := (htop ▸ Subgroup.mem_top (e y) : e y ∈ K.map e.toMonoidHom)
    have : z = y := e.injective hzeq
    exact this ▸ hzK
  exact hx M' hM'

/-- In a finite `p`-group, every maximal subgroup `M` is normal of index `p`. -/
theorem coatom_normal_and_index_eq_prime {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p G)
    {M : Subgroup G} (hM : IsCoatom M) : M.Normal ∧ M.index = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Group.IsNilpotent G := hpg.isNilpotent
  have hMnorm : M.Normal := (Group.isNilpotent_of_finite_tfae.out 1 3 rfl rfl).mp inferInstance M hM
  refine ⟨hMnorm, ?_⟩
  have hQpg : IsPGroup p (G ⧸ M) := hpg.of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
  obtain ⟨j, hj⟩ := hQpg.exists_card_eq
  have hjpos : 0 < j := by
    by_contra h0; push Not at h0
    have hj0 : j = 0 := Nat.le_zero.mp h0
    rw [hj0, pow_zero] at hj
    exact hM.1 (Subgroup.index_eq_one.mp hj)
  have hj_eq : j = 1 := by
    by_contra hne1
    have hdvd_p : p ∣ Nat.card (G ⧸ M) := by rw [hj]; exact dvd_pow_self p (by omega)
    haveI : Fintype (G ⧸ M) := Fintype.ofFinite _
    obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card (G := G ⧸ M) p
      (by rwa [← Nat.card_eq_fintype_card])
    let L : Subgroup (G ⧸ M) := Subgroup.zpowers q
    have hLcard : Nat.card ↥L = p := by rw [Nat.card_zpowers, hq_ord]
    let K : Subgroup G := L.comap (QuotientGroup.mk' M)
    have hMK : M < K := by
      refine lt_of_le_of_ne (fun m hm => by
        change QuotientGroup.mk m ∈ L
        rw [(QuotientGroup.eq_one_iff m).mpr hm]; exact L.one_mem) (fun heq => ?_)
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective M q
      have hxK : x ∈ K := by change QuotientGroup.mk' M x ∈ L; rw [hx]; exact Subgroup.mem_zpowers q
      rw [← heq] at hxK
      have hq1 : q = 1 := by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxK
      rw [hq1, orderOf_one] at hq_ord
      exact hp.ne_one hq_ord.symm
    have hKtop : K = ⊤ := hM.2 K hMK
    have hLtop : L = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
      exact (hKtop ▸ Subgroup.mem_top x : x ∈ K)
    rw [hLtop, Subgroup.card_top, hj] at hLcard
    have : p ^ j = p ^ 1 := by rw [pow_one]; exact hLcard
    exact hne1 (Nat.pow_right_injective hp.two_le this)
  rw [hj_eq, pow_one] at hj
  exact hj

/-- In a finite `p`-group, `Φ(G) = G' ⊔ G^p` (in particular `G' ≤ Φ(G)` and `G^p ≤ Φ(G)`). -/
theorem commutator_sup_pow_le_frattini {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p G) :
    commutator G ⊔ powSubgroup (⊤ : Subgroup G) p ≤ frattini G := by
  rw [frattini, le_sInf_iff]
  intro M hM
  obtain ⟨hMnorm, hMidx⟩ := coatom_normal_and_index_eq_prime hp hpg hM
  haveI : Fact p.Prime := ⟨hp⟩
  have hQcyc : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hMidx
  refine sup_le ?_ ?_
  · refine Subgroup.commutator_le.mpr (fun x _ y _ => ?_)
    have hcomm : ∀ a b : G ⧸ M, a * b = b * a := fun a b => by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ M)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
      rw [← zpow_add, add_comm, zpow_add]
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' M) ⁅x, y⁆ = 1
    simp only [commutatorElement_def, map_mul, map_inv]
    rw [hcomm (QuotientGroup.mk' M x) (QuotientGroup.mk' M y)]; group
  · rw [powSubgroup, Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    change x ^ p ∈ M
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' M x) ^ p = 1
    haveI : Fintype (G ⧸ M) := Fintype.ofFinite _
    have hcard_Q : Fintype.card (G ⧸ M) = p := by
      rw [← Nat.card_eq_fintype_card]; exact hMidx
    rw [← hcard_Q]
    exact pow_card_eq_one

/-- Conversely, in a finite `p`-group, `Φ(G) = G' ⊔ G^p`. -/
theorem frattini_eq_commutator_sup_pow {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p G) :
    frattini G = commutator G ⊔ powSubgroup (⊤ : Subgroup G) p := by
  apply le_antisymm _ (commutator_sup_pow_le_frattini hp hpg)
  -- Let N = G' ⊔ G^p; N is normal, and G ⧸ N is an elementary abelian p-group!
  -- Every nontrivial element of an elementary abelian p-group lies outside some hyperplane (index-p subgroup),
  -- whose preimage in G is a maximal subgroup (coatom) containing N!
  let N := commutator G ⊔ powSubgroup (⊤ : Subgroup G) p
  haveI hNnorm : N.Normal := by
    constructor
    intro n hn g
    have hcomm : ⁅g, n⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n)
    have h1 : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
    rw [h1]
    exact N.mul_mem (Subgroup.mem_sup_left hcomm) hn
  -- If x ∉ N, then q = π(x) ≠ 1 in G ⧸ N. Since G ⧸ N is an elementary abelian p-group (𝔽_p-vector space),
  -- there is a maximal subgroup of G ⧸ N not containing q, whose preimage is a coatom of G not containing x!
  intro x hx
  by_contra hxN
  let π := QuotientGroup.mk' N
  have hq_ne : π x ≠ 1 := fun h1 => hxN ((QuotientGroup.eq_one_iff x).mp h1)
  -- In the finite group Q = G ⧸ N, pick a maximal subgroup among those not containing π x!
  -- Wait: since Q is abelian of exponent p, any subgroup maximal among those not containing q has index p!
  -- Proof: let K be maximal among subgroups of Q not containing q. For any y ∉ K, q ∈ K ⊔ ⟨y⟩, so
  -- q = k * y^a with 0 < a < p; since gcd(a, p) = 1, y ∈ K ⊔ ⟨q⟩! Thus K ⊔ ⟨q⟩ = ⊤, so K is a coatom!
  classical
  letI : Fintype (Subgroup (G ⧸ N)) := Fintype.ofFinite _
  let C : Finset (Subgroup (G ⧸ N)) := Finset.univ.filter (fun K => π x ∉ K)
  have hCne : C.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hq_ne (Subgroup.mem_bot.mp h)⟩⟩
  obtain ⟨K, hKC, hKmax⟩ := C.exists_max_image (fun L => Nat.card ↥L) hCne
  have hqx_not : π x ∉ K := (Finset.mem_filter.mp hKC).2
  have hQ_comm : ∀ a b : G ⧸ N, a * b = b * a := fun a b => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N b
    have h1 : π ⁅u, v⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)))
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    calc π u * π v = (π u * π v * (π u)⁻¹ * (π v)⁻¹) * (π v * π u) := by group
      _ = 1 * (π v * π u) := by rw [h1]
      _ = π v * π u := one_mul _
  have hQ_exp : ∀ a : G ⧸ N, a ^ p = 1 := fun a => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N a
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨u, Subgroup.mem_top u, rfl⟩))
  have hKcoat : IsCoatom K := by
    refine ⟨fun htop => hqx_not (htop ▸ Subgroup.mem_top _), fun L hKL => ?_⟩
    have hqxL : π x ∈ L := by
      by_contra hnot
      have hLC : L ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle := hKmax L hLC
      have hlt : Nat.card ↥K < Nat.card ↥L := by
        have hle' := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hKL.le)
        have hne' : Nat.card ↥K ≠ Nat.card ↥L := fun heq =>
          hKL.ne (Subgroup.eq_of_le_of_card_ge hKL.le heq.ge)
        omega
      omega
    -- Show L = ⊤: for any y : G ⧸ N, if y ∉ K then π x ∈ K ⊔ zpowers y, so π x = k * y^a with ¬ p ∣ a,
    -- hence y ∈ K ⊔ zpowers (π x) ≤ L!
    rw [eq_top_iff]; intro y _
    by_cases hyK : y ∈ K
    · exact hKL.le hyK
    · have hlt_y : K < K ⊔ Subgroup.zpowers y :=
        lt_of_le_of_ne le_sup_left (fun heq => hyK (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers y)))
      have hqx_y : π x ∈ K ⊔ Subgroup.zpowers y := by
        by_contra hnot
        have hC' : K ⊔ Subgroup.zpowers y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle := hKmax _ hC'
        have hlt : Nat.card ↥K < Nat.card ↥(K ⊔ Subgroup.zpowers y) := by
          have hle' := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hlt_y.le)
          have hne' : Nat.card ↥K ≠ Nat.card ↥(K ⊔ Subgroup.zpowers y) := fun heq =>
            hlt_y.ne (Subgroup.eq_of_le_of_card_ge hlt_y.le heq.ge)
          omega
        omega
      haveI hKnorm : K.Normal := ⟨fun n hn g => by rw [hQ_comm g n]; simpa using hn⟩
      rcases (mem_sup_iff_mul_of_normal_left (π x)).mp hqx_y with ⟨k, hk, z, hz, hkz⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      -- Reduce m mod p: y ^ m = y ^ r with 0 ≤ r < p
      let r : ℕ := Int.toNat (m % (p : ℤ))
      have hr_lt : r < p := by
        have h1 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (by exact_mod_cast hp.ne_zero)
        have h2 : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hp.pos)
        omega
      have hy_eq : y ^ m = y ^ r := by
        have h1 : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (by exact_mod_cast hp.ne_zero)
        have hdiv : m = (p : ℤ) * (m / (p : ℤ)) + (r : ℤ) := by
          have := Int.mul_ediv_add_emod m (p : ℤ)
          rw [Int.toNat_of_nonneg h1]; omega
        rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hQ_exp y, one_zpow, one_mul, zpow_natCast]
      rw [hy_eq] at hkz
      have hr_ne0 : r ≠ 0 := by
        intro h0; rw [h0, pow_zero, mul_one] at hkz
        exact hqx_not (hkz ▸ hk)
      -- Since 0 < r < p and p is prime, gcd(r, p) = 1, so ∃ u : ℕ, (r * u) % p = 1!
      have hcop : Nat.Coprime r p := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hr_lt) |>.symm
      let u : ℤ := Nat.gcdA r p
      let v : ℤ := Nat.gcdB r p
      have hbez : (r : ℤ) * u + (p : ℤ) * v = 1 := by
        have := Nat.gcd_eq_gcd_ab r p; rw [hcop.gcd_eq_one] at this; exact_mod_cast this.symm
      have hy_in : y = (k⁻¹ * π x) ^ u := by
        have h1 : k⁻¹ * π x = y ^ (r : ℤ) := by rw [← hkz, zpow_natCast]; group
        rw [h1, ← zpow_mul]
        have h2 : (r : ℤ) * u = 1 - (p : ℤ) * v := by linarith
        rw [h2, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hQ_exp y, one_zpow]; simp
      rw [hy_in]
      exact L.zpow_mem (L.mul_mem (L.inv_mem (hKL.le hk)) hqxL) u
  -- Pull back K along π to get a coatom M of G not containing x!
  let M : Subgroup G := K.comap π
  have hMcoat : IsCoatom M := by
    refine ⟨fun htop => hqx_not (by have := htop ▸ Subgroup.mem_top x; exact this), fun J hMJ => ?_⟩
    have hKlt : K < J.map π := by
      refine lt_of_le_of_ne (fun q hq => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact ⟨u, hMJ.le hq, rfl⟩) (fun heq => hMJ.ne (le_antisymm hMJ.le (fun u hu => by
          have : π u ∈ K := heq ▸ ⟨u, hu, rfl⟩
          exact this)))
    have htop := hKcoat.2 (J.map π) hKlt
    rw [eq_top_iff]; intro g _
    obtain ⟨u, huJ, huq⟩ := (htop ▸ Subgroup.mem_top (π g) : π g ∈ J.map π)
    have hdiff : g * u⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change π (g * u⁻¹) = 1; rw [map_mul, map_inv, huq, mul_inv_cancel])
    have hNle : N ≤ M := fun n hn => by
      change π n ∈ K
      have h1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [h1]; exact K.one_mem
    have h1 : g = (g * u⁻¹) * u := by group
    rw [h1]
    exact J.mul_mem (hMJ.le (hNle hdiff)) huJ
  have hxM : x ∈ M := (sInf_le hMcoat : frattini G ≤ M) hx
  exact hqx_not hxM

end Frattini

/-! ### Lemma 5 (`lem:cover`): Commutator cover lemma -/

section Lemma5

/-- **Lemma 5 (`lem:cover`):** Let `G` be a finite `p`-group and `K ≤ G`.
    If `G' ≤ [K, K] ⊔ γ₃(G) ⊔ (G')^p`, then `G' ≤ K`. -/
theorem lem_cover {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hpg : IsPGroup p G) (K : Subgroup G)
    (hcov : commutator G ≤ (commutator K).map K.subtype ⊔ commCoverKernel G p) :
    commutator G ≤ K := by
  haveI : Fact p.Prime := ⟨hp⟩
  let M : Subgroup G := K ⊔ commutator G
  haveI hMnorm : M.Normal := by
    constructor
    intro m hm g
    have h1 : g * m * g⁻¹ = ⁅g, m⁆ * m := by rw [commutatorElement_def]; group
    rw [h1]
    exact M.mul_mem (Subgroup.mem_sup_right
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top m))) hm
  let D : Subgroup G := (commutator M).map M.subtype
  haveI hDnorm : D.Normal := by
    constructor
    intro d hd g
    rcases hd with ⟨z, hz, rfl⟩
    -- Conjugation by g restricts to an automorphism of M, hence preserves commutator M!
    let c : M →* M :=
      { toFun := fun m => ⟨g * m.1 * g⁻¹, hMnorm.conj_mem m.1 m.2 g⟩
        map_one' := Subtype.ext (by change g * 1 * g⁻¹ = 1; group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    have hcz : c z ∈ commutator M := by
      have hle : (commutator M).map c ≤ commutator M := by
        rw [Subgroup.map_le_iff_le_comap]
        exact Subgroup.commutator_le.mpr (fun a _ b _ => by
          change c ⁅a, b⁆ ∈ commutator M
          have : c ⁅a, b⁆ = ⁅c a, c b⁆ := by simp [commutatorElement_def]
          rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      exact hle ⟨z, hz, rfl⟩
    exact ⟨c z, hcz, rfl⟩
  -- Pass to Gbar = G ⧸ D
  let π := QuotientGroup.mk' D
  have hQpg : IsPGroup p (G ⧸ D) := hpg.of_surjective π (QuotientGroup.mk'_surjective D)
  -- [K, K] ≤ D, so its image in G ⧸ D is ⊥!
  have hKcomm_le_D : (commutator K).map K.subtype ≤ D := by
    rw [Subgroup.map_le_iff_le_comap]
    exact Subgroup.commutator_le.mpr (fun a _ b _ => by
      change ⁅a.1, b.1⁆ ∈ D
      exact ⟨⁅(⟨a.1, Subgroup.mem_sup_left a.2⟩ : M), (⟨b.1, Subgroup.mem_sup_left b.2⟩ : M)⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩)
  -- Show commutator (G ⧸ D) ≤ lowerCentralSeries (⊤ : Subgroup (G ⧸ D)) 2 ⊔ powSubgroup (commutator (G ⧸ D)) p
  have hmap_comm : (commutator G).map π = commutator (G ⧸ D) := by
    apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap]
      exact Subgroup.commutator_le.mpr (fun x _ y _ => by
        change π ⁅x, y⁆ ∈ commutator (G ⧸ D)
        have : π ⁅x, y⁆ = ⁅π x, π y⁆ := by simp [commutatorElement_def]
        rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    · exact Subgroup.commutator_le.mpr (fun a _ b _ => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective D b
        exact ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y),
          by change π ⁅x, y⁆ = ⁅π x, π y⁆; simp [commutatorElement_def]⟩)
  have hmap_lcs2 : ((⊤ : Subgroup G).lowerCentralSeries 2).map π ≤
      (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 := by
    rw [Subgroup.map_le_iff_le_comap]
    change ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G)⁆ ≤ _
    exact Subgroup.commutator_le.mpr (fun x hx y _ => by
      change π ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 1, (⊤ : Subgroup (G ⧸ D))⁆
      have : π ⁅x, y⁆ = ⁅π x, π y⁆ := by simp [commutatorElement_def]
      rw [this]
      rw [Subgroup.top_lowerCentralSeries_one] at hx ⊢
      exact Subgroup.commutator_mem_commutator (hmap_comm ▸ ⟨x, hx, rfl⟩) (Subgroup.mem_top _))
  have hmap_pow : (powSubgroup (commutator G) p).map π ≤ powSubgroup (commutator (G ⧸ D)) p := by
    rw [powSubgroup, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨π h, hmap_comm ▸ ⟨h, hh, rfl⟩, map_pow π h p⟩
  have hcov_Q : commutator (G ⧸ D) ≤
      (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 ⊔ powSubgroup (commutator (G ⧸ D)) p := by
    calc commutator (G ⧸ D)
        = (commutator G).map π := hmap_comm.symm
      _ ≤ ((commutator K).map K.subtype ⊔ commCoverKernel G p).map π := Subgroup.map_mono hcov
      _ = ((commutator K).map K.subtype).map π ⊔ (commCoverKernel G p).map π := Subgroup.map_sup _ _ _
      _ = ⊥ ⊔ (commCoverKernel G p).map π := by
          congr 1; rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
          exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hKcomm_le_D hx))
      _ = ((⊤ : Subgroup G).lowerCentralSeries 2).map π ⊔ (powSubgroup (commutator G) p).map π := by
          rw [bot_sup_eq, commCoverKernel, Subgroup.map_sup]
      _ ≤ (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 ⊔ powSubgroup (commutator (G ⧸ D)) p :=
          sup_le_sup hmap_lcs2 hmap_pow
  -- Let Y = commutator (G ⧸ D). Inside Y, γ₃(G ⧸ D) ⊔ Φ(Y) = Y, so γ₃(G ⧸ D) = Y!
  let Y := commutator (G ⧸ D)
  have hY_eq : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 = Y := by
    have hY_le : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 ≤ Y := by
      dsimp only [Y]; rw [← Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup (G ⧸ D)) (by omega : 1 ≤ 2)
    have hsub_top : ((⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2).subgroupOf Y ⊔ frattini Y = ⊤ := by
      rw [eq_top_iff]; intro y _
      have hy : y.1 ∈ (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 ⊔ powSubgroup Y p := hcov_Q y.2
      have hpow_le : powSubgroup (⊤ : Subgroup Y) p ≤ frattini Y :=
        le_sup_right.trans (commutator_sup_pow_le_frattini hp (hQpg.to_subgroup Y))
      -- Pull back hy to Y
      have hle_map : ((⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2).subgroupOf Y ⊔
          powSubgroup (⊤ : Subgroup Y) p = ⊤ := by
        rw [eq_top_iff]; intro y' _
        have hy' : y'.1 ∈ (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 ⊔ powSubgroup Y p := hcov_Q y'.2
        have hsup_le : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 ⊔ powSubgroup Y p ≤
            (((⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2).subgroupOf Y ⊔
              powSubgroup (⊤ : Subgroup Y) p).map Y.subtype := by
          rw [Subgroup.map_sup]
          refine sup_le ?_ ?_
          · intro z hz; exact Subgroup.mem_sup_left ⟨⟨z, hY_le hz⟩, hz, rfl⟩
          · rw [powSubgroup, Subgroup.closure_le]
            rintro _ ⟨h, hh, rfl⟩
            exact Subgroup.mem_sup_right ⟨⟨h, hh⟩ ^ p, Subgroup.subset_closure ⟨⟨h, hh⟩, Subgroup.mem_top _, rfl⟩, rfl⟩
        obtain ⟨u, hu, huy⟩ := hsup_le hy'
        have : u = y' := Subtype.ext huy
        exact this ▸ hu
      have htop : (⊤ : Subgroup Y) ≤ ((⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2).subgroupOf Y ⊔ frattini Y :=
        hle_map ▸ sup_le_sup_left hpow_le _
      exact htop (Subgroup.mem_top y)
    have hsub_eq := eq_top_of_sup_frattini_eq_top hsub_top
    apply le_antisymm hY_le
    intro z hz
    have : (⟨z, hz⟩ : Y) ∈ ((⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2).subgroupOf Y :=
      hsub_eq ▸ Subgroup.mem_top _
    exact this
  -- Nilpotency of G ⧸ D forces Y = ⊥!
  have hY_bot : Y = ⊥ := by
    have hconst : ∀ k : ℕ, (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (k + 1) = Y := by
      intro k
      induction k with
      | zero => exact Subgroup.top_lowerCentralSeries_one
      | succ k ih =>
        change ⁅(⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (k + 1), (⊤ : Subgroup (G ⧸ D))⁆ = Y
        rw [ih]
        have h1 : ⁅Y, (⊤ : Subgroup (G ⧸ D))⁆ = (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 := by
          change ⁅commutator (G ⧸ D), ⊤⁆ = ⁅(⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 1, ⊤⁆
          rw [Subgroup.top_lowerCentralSeries_one]
        rw [h1, hY_eq]
    haveI : Group.IsNilpotent (G ⧸ D) := hQpg.isNilpotent
    have hnil : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (Group.nilpotencyClass (G ⧸ D)) = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr le_rfl
    have hle : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (Group.nilpotencyClass (G ⧸ D) + 1) ≤
        (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (Group.nilpotencyClass (G ⧸ D)) :=
      Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _)
    rw [hconst, hnil] at hle
    exact le_bot_iff.mp hle
  -- Therefore commutator G ≤ D!
  have hG'_le_D : commutator G ≤ D := by
    intro g hg
    have h1 : π g ∈ Y := by dsimp only [Y]; rw [← hmap_comm]; exact ⟨g, hg, rfl⟩
    rw [hY_bot, Subgroup.mem_bot] at h1
    exact (QuotientGroup.eq_one_iff g).mp h1
  -- Inside M = K ⊔ G', G' ≤ D = [M, M] ≤ Φ(M), so K.subgroupOf M ⊔ Φ(M) = ⊤ ⇒ K.subgroupOf M = ⊤ ⇒ G' ≤ K!
  have hK_top : K.subgroupOf M = ⊤ := by
    apply eq_top_of_sup_frattini_eq_top
    rw [eq_top_iff]; intro m _
    have hD_le_Phi : commutator M ≤ frattini M :=
      le_sup_left.trans (commutator_sup_pow_le_frattini hp (hpg.to_subgroup M))
    have hM_le : M ≤ (K.subgroupOf M ⊔ commutator M).map M.subtype := by
      rw [Subgroup.map_sup]
      refine sup_le ?_ ?_
      · intro k hk; exact Subgroup.mem_sup_left ⟨⟨k, Subgroup.mem_sup_left hk⟩, hk, rfl⟩
      · exact hG'_le_D.trans le_sup_right
    obtain ⟨u, hu, hum⟩ := hM_le m.2
    have : u = m := Subtype.ext hum
    exact (sup_le_sup_left hD_le_Phi _) (this ▸ hu)
  intro g hg
  have : (⟨g, Subgroup.mem_sup_right hg⟩ : M) ∈ K.subgroupOf M := hK_top ▸ Subgroup.mem_top _
  exact this

end Lemma5

/-! ### Elementary abelian `p`-group `ZMod p`-vector space structure -/

section ElemAb

/-- Construct the `Module (ZMod p) (Additive E)` instance on any commutative group `E` of exponent
    dividing `p`. -/
noncomputable def elemAbModule {E : Type*} [CommGroup E] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : E, x ^ p = 1) : Module (ZMod p) (Additive E) :=
  haveI : Fact p.Prime := ⟨hp⟩
  { smul := fun c x => Additive.ofMul ((Additive.toMul x) ^ c.val)
    one_smul := fun x => by
      change Additive.ofMul ((Additive.toMul x) ^ (1 : ZMod p).val) = x
      rw [ZMod.val_one, pow_one]; rfl
    mul_smul := fun c₁ c₂ x => by
      change Additive.ofMul ((Additive.toMul x) ^ (c₁ * c₂).val) =
        Additive.ofMul (((Additive.toMul x) ^ c₂.val) ^ c₁.val)
      rw [ZMod.val_mul, ← pow_mul, mul_comm c₂.val c₁.val]
      have hq := Nat.div_add_mod (c₁.val * c₂.val) p
      congr 1
      calc (Additive.toMul x) ^ ((c₁.val * c₂.val) % p)
          = (Additive.toMul x) ^ (p * ((c₁.val * c₂.val) / p) + (c₁.val * c₂.val) % p) := by
            rw [pow_add, pow_mul, hexp, one_pow, one_mul]
        _ = (Additive.toMul x) ^ (c₁.val * c₂.val) := by rw [hq]
    smul_zero := fun c => by
      change Additive.ofMul ((1 : E) ^ c.val) = Additive.ofMul 1
      rw [one_pow]
    smul_add := fun c x y => by
      change Additive.ofMul ((Additive.toMul x * Additive.toMul y) ^ c.val) =
        Additive.ofMul ((Additive.toMul x) ^ c.val * (Additive.toMul y) ^ c.val)
      rw [mul_pow]
    add_smul := fun c₁ c₂ x => by
      change Additive.ofMul ((Additive.toMul x) ^ (c₁ + c₂).val) =
        Additive.ofMul ((Additive.toMul x) ^ c₁.val * (Additive.toMul x) ^ c₂.val)
      rw [ZMod.val_add, ← pow_add]
      have hq := Nat.div_add_mod (c₁.val + c₂.val) p
      congr 1
      calc (Additive.toMul x) ^ ((c₁.val + c₂.val) % p)
          = (Additive.toMul x) ^ (p * ((c₁.val + c₂.val) / p) + (c₁.val + c₂.val) % p) := by
            rw [pow_add, pow_mul, hexp, one_pow, one_mul]
        _ = (Additive.toMul x) ^ (c₁.val + c₂.val) := by rw [hq]
    zero_smul := fun x => by
      change Additive.ofMul ((Additive.toMul x) ^ (0 : ZMod p).val) = Additive.ofMul 1
      simp }

/-- A subgroup of an elementary abelian `p`-group `E` is a `ZMod p`-submodule of `Additive E`. -/
def subgroupToSubmodule {E : Type*} [CommGroup E] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ x : E, x ^ p = 1) (H : Subgroup E) :
    @Submodule (ZMod p) (Additive E) _ _ (elemAbModule hp hexp) :=
  letI := elemAbModule hp hexp
  { carrier := {x : Additive E | Additive.toMul x ∈ H}
    add_mem' := fun hx hy => H.mul_mem hx hy
    zero_mem' := H.one_mem
    smul_mem' := fun c _ hx => H.pow_mem hx c.val }

lemma card_eq_pow_finrank_elemAb {E : Type*} [CommGroup E] [Finite E] {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : E, x ^ p = 1) :
    letI := elemAbModule hp hexp
    haveI : Fact p.Prime := ⟨hp⟩
    Nat.card E = p ^ Module.finrank (ZMod p) (Additive E) := by
  letI := elemAbModule hp hexp
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (Additive E) := Fintype.ofFinite _
  have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive E)
  rw [ZMod.card p, ← Nat.card_eq_fintype_card, Nat.card_congr Additive.toMul] at h1
  exact h1

lemma card_subgroup_eq_pow_finrank_elemAb {E : Type*} [CommGroup E] [Finite E] {p : ℕ}
    (hp : p.Prime) (hexp : ∀ x : E, x ^ p = 1) (H : Subgroup E) :
    letI := elemAbModule hp hexp
    haveI : Fact p.Prime := ⟨hp⟩
    Nat.card ↥H = p ^ Module.finrank (ZMod p) ↥(subgroupToSubmodule hp hexp H) := by
  letI := elemAbModule hp hexp
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype ↥(subgroupToSubmodule hp hexp H) := Fintype.ofFinite _
  have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := ↥(subgroupToSubmodule hp hexp H))
  rw [ZMod.card p, ← Nat.card_eq_fintype_card] at h1
  have h2 : Nat.card ↥(subgroupToSubmodule hp hexp H) = Nat.card ↥H :=
    Nat.card_congr ⟨fun x => ⟨Additive.toMul x.1, x.2⟩, fun x => ⟨Additive.ofMul x.1, x.2⟩,
      fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  exact h2.symm.trans h1

/-- Basic properties of `G ⧸ frattini G`: commutative and of exponent dividing `p`. -/
lemma quot_frattini_comm_and_exp {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpg : IsPGroup p G) :
    haveI : (frattini G).Normal := frattini_normal G
    (∀ a b : G ⧸ frattini G, a * b = b * a) ∧ (∀ a : G ⧸ frattini G, a ^ p = 1) := by
  haveI : (frattini G).Normal := frattini_normal G
  have hle := commutator_sup_pow_le_frattini hp hpg
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) b
    have hcomm : ⁅x, y⁆ ∈ frattini G :=
      hle (Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))
    have h1 : (QuotientGroup.mk' (frattini G)) ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    have h2 : (QuotientGroup.mk' (frattini G) x) * (QuotientGroup.mk' (frattini G) y) *
        (QuotientGroup.mk' (frattini G) x)⁻¹ = QuotientGroup.mk' (frattini G) y :=
      eq_of_mul_inv_eq_one h1
    exact mul_inv_eq_iff_eq_mul.mp h2
  · intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) a
    have hp_mem : x ^ p ∈ frattini G :=
      hle (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x, Subgroup.mem_top x, rfl⟩))
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hp_mem

/-- `commCoverKernel G p = γ₃(G) ⊔ (G')^p` is a normal subgroup of `G` contained in `commutator G`. -/
lemma commCoverKernel_le_commutator {G : Type*} [Group G] (p : ℕ) :
    commCoverKernel G p ≤ commutator G := by
  refine sup_le ?_ ?_
  · rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (by omega : 1 ≤ 2)
  · rw [powSubgroup, Subgroup.closure_le]
    rintro _ ⟨h, hh, rfl⟩; exact (commutator G).pow_mem hh p

lemma commCoverKernel_normal {G : Type*} [Group G] (p : ℕ) :
    (commCoverKernel G p).Normal := by
  constructor
  intro n hn g
  have h1 : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
  rw [h1]
  have hgn : ⁅g, n⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    have hn' : n ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
      (Subgroup.top_lowerCentralSeries_one (G := G)).symm ▸ commCoverKernel_le_commutator p hn
    have hng : ⁅n, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
      Subgroup.commutator_mem_commutator hn' (Subgroup.mem_top g)
    have hinv : ⁅g, n⁆ = ⁅n, g⁆⁻¹ := by rw [commutatorElement_def, commutatorElement_def]; group
    rw [hinv]; exact ((⊤ : Subgroup G).lowerCentralSeries 2).inv_mem hng
  exact (commCoverKernel G p).mul_mem (Subgroup.mem_sup_left hgn) hn

/-- `W_G := G' ⧸ N(G)` is commutative and of exponent dividing `p`. -/
lemma quot_commCoverKernel_comm_and_exp {G : Type*} [Group G] (p : ℕ) :
    haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
    let Wg := ↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)
    (∀ a b : Wg, a * b = b * a) ∧ (∀ a : Wg, a ^ p = 1) := by
  haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
  let Nsub := (commCoverKernel G p).subgroupOf (commutator G)
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Nsub a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Nsub b
    have hcomm : ⁅x.1, y.1⁆ ∈ commCoverKernel G p := by
      have hx1 : x.1 ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
        (Subgroup.top_lowerCentralSeries_one (G := G)).symm ▸ x.2
      exact Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator hx1 (Subgroup.mem_top y.1))
    have h1 : (QuotientGroup.mk' Nsub) ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    have h2 : (QuotientGroup.mk' Nsub x) * (QuotientGroup.mk' Nsub y) *
        (QuotientGroup.mk' Nsub x)⁻¹ = QuotientGroup.mk' Nsub y :=
      eq_of_mul_inv_eq_one h1
    exact mul_inv_eq_iff_eq_mul.mp h2
  · intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Nsub a
    have hp_mem : x.1 ^ p ∈ commCoverKernel G p :=
      Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x.1, x.2, rfl⟩)
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hp_mem

end ElemAb

/-! ### Lemma 6 (`lem:3gen`): Three-generator Frattini geometry -/

section Lemma6

/-- **Lemma 6 (Three-generator Frattini geometry).**
    Let `G` be a subgroup-minimal `p`-group violator with `d(G) = 3` (i.e. `|G ⧸ Φ(G)| = p ^ 3`),
    and let `π : G →* G ⧸ Φ(G)`. For every offender `(G₁, G₂, G₃, G₄)` in `G`:
    - the four spaces `Uᵢ = π(Gᵢ)` are distinct planes (`|Uᵢ| = p ^ 2`) with trivial triple
      intersections (`Uᵢ ⊓ Uⱼ ⊓ Uₖ = ⊥`),
    - `π(Gᵢⱼ) = Uᵢ ⊓ Uⱼ` for every active pair `{i, j}`,
    - `G₃ ⊓ G₄ ≤ Φ(G)`,
    - `R(G₁ ⊓ Φ(G), G₂ ⊓ Φ(G), G₃ ⊓ Φ(G), G₄ ⊓ Φ(G)) = 1`, and
    - `R(G₁, G₂, G₃, G₄) = p`. -/
theorem lem_3gen {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpg : IsPGroup p G) (hmin : IsSubgroupMinimalViolator G)
    (hd3 : Nat.card (G ⧸ frattini G) = p ^ 3)
    {G₁ G₂ G₃ G₄ : Subgroup G} (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    haveI : (frattini G).Normal := frattini_normal G
    let π := QuotientGroup.mk' (frattini G)
    let U₁ := G₁.map π
    let U₂ := G₂.map π
    let U₃ := G₃.map π
    let U₄ := G₄.map π
    -- Four distinct planes of order `p^2`:
    (Nat.card ↥U₁ = p ^ 2 ∧ Nat.card ↥U₂ = p ^ 2 ∧ Nat.card ↥U₃ = p ^ 2 ∧ Nat.card ↥U₄ = p ^ 2) ∧
    (U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₁ ≠ U₄ ∧ U₂ ≠ U₃ ∧ U₂ ≠ U₄ ∧ U₃ ≠ U₄) ∧
    -- Zero triple intersections:
    (U₁ ⊓ U₂ ⊓ U₃ = ⊥ ∧ U₁ ⊓ U₂ ⊓ U₄ = ⊥ ∧ U₁ ⊓ U₃ ⊓ U₄ = ⊥ ∧ U₂ ⊓ U₃ ⊓ U₄ = ⊥) ∧
    -- Active pair images equal intersections:
    ((G₁ ⊓ G₂).map π = U₁ ⊓ U₂ ∧ (G₁ ⊓ G₃).map π = U₁ ⊓ U₃ ∧ (G₁ ⊓ G₄).map π = U₁ ⊓ U₄ ∧
     (G₂ ⊓ G₃).map π = U₂ ⊓ U₃ ∧ (G₂ ⊓ G₄).map π = U₂ ⊓ U₄) ∧
    -- `G₃₄ ≤ Φ(G)`, Frattini ratio `= 1`, and `R = p`:
    G₃ ⊓ G₄ ≤ frattini G ∧
    ingletonRatio (G₁ ⊓ frattini G) (G₂ ⊓ frattini G) (G₃ ⊓ frattini G) (G₄ ⊓ frattini G) = 1 ∧
    ingletonRatio G₁ G₂ G₃ G₄ = (p : ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (frattini G).Normal := frattini_normal G
  let π := QuotientGroup.mk' (frattini G)
  have ⟨hV_comm, hV_exp⟩ := quot_frattini_comm_and_exp hp hpg
  letI : CommGroup (G ⧸ frattini G) := { (inferInstance : Group _) with mul_comm := hV_comm }
  letI : Module (ZMod p) (Additive (G ⧸ frattini G)) := elemAbModule hp hV_exp
  let U₁ := G₁.map π
  let U₂ := G₂.map π
  let U₃ := G₃.map π
  let U₄ := G₄.map π
  -- Dimension of any subgroup `X ≤ G ⧸ Φ(G)` is `log_p |X|`:
  have hdim_V : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) = 3 := by
    have h1 := card_eq_pow_finrank_elemAb hp hV_exp
    rw [hd3] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  -- Helper: every `X ≤ G ⧸ Φ(G)` has `|X| = p ^ d` with `d ≤ 3`, and `d = 3 ↔ X = ⊤`, `d = 0 ↔ X = ⊥`.
  let dim : Subgroup (G ⧸ frattini G) → ℕ := fun X =>
    Module.finrank (ZMod p) ↥(subgroupToSubmodule hp hV_exp X)
  have hcard_dim : ∀ X : Subgroup (G ⧸ frattini G), Nat.card ↥X = p ^ dim X :=
    fun X => card_subgroup_eq_pow_finrank_elemAb hp hV_exp X
  have hdim_le3 : ∀ X : Subgroup (G ⧸ frattini G), dim X ≤ 3 := fun X => by
    have hle : p ^ dim X ≤ p ^ 3 := by
      rw [← hcard_dim X, ← hd3]; exact Subgroup.card_le_card_group X
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  have hdim_eq3_iff : ∀ X : Subgroup (G ⧸ frattini G), dim X = 3 ↔ X = ⊤ := fun X => by
    constructor
    · intro h3
      have hcard : Nat.card ↥X = Nat.card (G ⧸ frattini G) := by rw [hcard_dim, h3, hd3]
      exact Subgroup.eq_top_of_card_eq X hcard
    · rintro rfl
      have h1 := hcard_dim ⊤
      rw [Nat.card_congr (Subgroup.topEquiv (G := G ⧸ frattini G)).toEquiv, hd3] at h1
      exact (Nat.pow_right_injective hp.two_le h1).symm
  have hdim_eq0_iff : ∀ X : Subgroup (G ⧸ frattini G), dim X = 0 ↔ X = ⊥ := fun X => by
    constructor
    · intro h0
      have hcard : Nat.card ↥X = 1 := by rw [hcard_dim, h0, pow_zero]
      haveI : Subsingleton ↥X := Finite.card_le_one_iff_subsingleton.mp hcard.le
      rw [eq_bot_iff]; intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : X) 1)
    · rintro rfl
      have h1 := hcard_dim ⊥
      rw [Subgroup.card_bot] at h1
      have : p ^ dim ⊥ = p ^ 0 := by rw [pow_zero]; exact h1.symm
      exact Nat.pow_right_injective hp.two_le this
  have hdim_mono : ∀ X Y : Subgroup (G ⧸ frattini G), X ≤ Y → dim X ≤ dim Y := fun X Y hXY => by
    have hle : p ^ dim X ≤ p ^ dim Y := by
      rw [← hcard_dim X, ← hcard_dim Y]; exact Subgroup.card_le_of_le hXY
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  have hdim_add : ∀ X Y : Subgroup (G ⧸ frattini G),
      dim (X ⊔ Y) + dim (X ⊓ Y) = dim X + dim Y := fun X Y => by
    -- Use `Submodule.finrank_sup_add_finrank_inf_eq`!
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq
      (subgroupToSubmodule hp hV_exp X) (subgroupToSubmodule hp hV_exp Y)
    have hsup_eq : subgroupToSubmodule hp hV_exp X ⊔ subgroupToSubmodule hp hV_exp Y =
        subgroupToSubmodule hp hV_exp (X ⊔ Y) := by
      apply le_antisymm
      · exact sup_le (fun x hx => show Additive.toMul x ∈ X ⊔ Y from Subgroup.mem_sup_left hx)
          (fun x hx => show Additive.toMul x ∈ X ⊔ Y from Subgroup.mem_sup_right hx)
      · intro x hx
        haveI : X.Normal := ⟨fun a ha g => by rw [mul_comm g a, mul_assoc, mul_inv_cancel, mul_one]; exact ha⟩
        obtain ⟨a, ha, b, hb, hab⟩ := (mem_sup_iff_mul_of_normal_left (N := X) (B := Y) (Additive.toMul x)).mp hx
        have hx_eq : x = Additive.ofMul a + Additive.ofMul b := by
          change x = Additive.ofMul (a * b); rw [hab]; rfl
        rw [hx_eq]
        exact Submodule.add_mem_sup ha hb
    have hinf_eq : subgroupToSubmodule hp hV_exp X ⊓ subgroupToSubmodule hp hV_exp Y =
        subgroupToSubmodule hp hV_exp (X ⊓ Y) := rfl
    rw [hsup_eq, hinf_eq] at hsub
    exact hsub
  -- Every `Gᵢ` is proper (Lemma 1(3)), so `Uᵢ < ⊤` by Burnside basis (`eq_top_of_sup_frattini_eq_top`), hence `dim Uᵢ ≤ 2`!
  have hU_lt : ∀ H : Subgroup G, H ≠ ⊤ → dim (H.map π) ≤ 2 := by
    intro H hH
    have hne : H.map π ≠ ⊤ := by
      intro htop; apply hH
      apply eq_top_of_sup_frattini_eq_top
      rw [eq_top_iff]; intro g _
      have : π g ∈ H.map π := htop ▸ Subgroup.mem_top _
      rcases this with ⟨h, hh, hπ⟩
      have hf : h⁻¹ * g ∈ frattini G := (QuotientGroup.eq_one_iff _).mp (by
        change π (h⁻¹ * g) = 1; rw [map_mul, map_inv, hπ, inv_mul_cancel])
      have hg : g = h * (h⁻¹ * g) := by group
      rw [hg]; exact (H ⊔ frattini G).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hf)
    have hle := hdim_le3 (H.map π)
    have hne3 : dim (H.map π) ≠ 3 := fun h3 => hne ((hdim_eq3_iff _).mp h3)
    omega
  have hne_top : G₁ ≠ ⊤ ∧ G₂ ≠ ⊤ ∧ G₃ ≠ ⊤ ∧ G₄ ≠ ⊤ := by
    refine ⟨fun h => hoff (satisfiesGroupIngleton_of_le31 G₁ G₂ G₃ G₄ (h ▸ le_top)),
            fun h => hoff ((satisfiesGroupIngleton_swap12 G₁ G₂ G₃ G₄).mp
              (satisfiesGroupIngleton_of_le31 G₂ G₁ G₃ G₄ (h ▸ le_top))),
            fun h => hoff (satisfiesGroupIngleton_of_le13 G₁ G₂ G₃ G₄ (h ▸ le_top)),
            fun h => hoff (satisfiesGroupIngleton_of_le34 G₁ G₂ G₃ G₄ (h ▸ le_top))⟩
  have hdU1_le2 := hU_lt G₁ hne_top.1
  have hdU2_le2 := hU_lt G₂ hne_top.2.1
  have hdU3_le2 := hU_lt G₃ hne_top.2.2.1
  have hdU4_le2 := hU_lt G₄ hne_top.2.2.2
  -- By Lemma 3(1), every pair `Uᵢ ⊔ Uⱼ = ⊤` (`dim = 3`) and every active `(Gᵢ ⊓ Gⱼ).map π ⊔ Uₖ = ⊤`!
  have ⟨hlm1, hpair⟩ := lem_minimal_1 hmin hoff
  have hmap_sup_top : ∀ X Y : Subgroup G, X ⊔ Y = ⊤ → X.map π ⊔ Y.map π = ⊤ := fun X Y h => by
    rw [← Subgroup.map_sup, h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hU12_top := hmap_sup_top G₁ G₂ hpair.1
  have hU13_top := hmap_sup_top G₁ G₃ hpair.2.1
  have hU14_top := hmap_sup_top G₁ G₄ hpair.2.2.1
  have hU23_top := hmap_sup_top G₂ G₃ hpair.2.2.2.1
  have hU24_top := hmap_sup_top G₂ G₄ hpair.2.2.2.2.1
  have hU34_top := hmap_sup_top G₃ G₄ hpair.2.2.2.2.2
  -- Show `dim Uᵢ = 2` for all `i ∈ {1, 2, 3, 4}`!
  -- If `dim U₁ ≤ 1`, then `U₁ ⊔ U₂ = ⊤` forces `dim U₂ = 2`, `dim U₃ = 2`, `dim U₄ = 2`,
  -- and `(G₂ ⊓ G₃).map π ≤ U₂ ⊓ U₃` has `dim ≤ 1`, contradicting `(G₂ ⊓ G₃).map π ⊔ U₁ = ⊤`!
  have hdim_eq2 : dim U₁ = 2 ∧ dim U₂ = 2 ∧ dim U₃ = 2 ∧ dim U₄ = 2 := by
    have haux : ∀ (A B C : Subgroup G),
        dim (A.map π) ≤ 2 → dim (B.map π) ≤ 2 → dim (C.map π) ≤ 2 →
        A.map π ⊔ B.map π = ⊤ → A.map π ⊔ C.map π = ⊤ → B.map π ⊔ C.map π = ⊤ →
        (B ⊓ C).map π ⊔ A.map π = ⊤ → dim (A.map π) = 2 := by
      intro A B C hA hB hC hAB hAC hBC hBCA
      by_contra hne2
      have hA1 : dim (A.map π) ≤ 1 := by omega
      have hB2 : dim (B.map π) = 2 := by
        have := hdim_add (A.map π) (B.map π); rw [(hdim_eq3_iff _).mpr hAB] at this; omega
      have hC2 : dim (C.map π) = 2 := by
        have := hdim_add (A.map π) (C.map π); rw [(hdim_eq3_iff _).mpr hAC] at this; omega
      have hBC_inf : dim (B.map π ⊓ C.map π) = 1 := by
        have := hdim_add (B.map π) (C.map π); rw [(hdim_eq3_iff _).mpr hBC] at this; omega
      have hle1 : dim ((B ⊓ C).map π) ≤ 1 :=
        (hdim_mono _ _ (Subgroup.map_inf_le B C π)).trans hBC_inf.le
      have hsum := hdim_add ((B ⊓ C).map π) (A.map π)
      rw [(hdim_eq3_iff _).mpr hBCA] at hsum; omega
    exact ⟨haux G₁ G₂ G₃ hdU1_le2 hdU2_le2 hdU3_le2 hU12_top hU13_top hU23_top
              (hmap_sup_top (G₂ ⊓ G₃) G₁ hlm1.2.2.2.2.2.2.1),
            haux G₂ G₁ G₃ hdU2_le2 hdU1_le2 hdU3_le2 (sup_comm U₁ U₂ ▸ hU12_top) hU23_top hU13_top
              (hmap_sup_top (G₁ ⊓ G₃) G₂ hlm1.2.2.1),
            haux G₃ G₁ G₂ hdU3_le2 hdU1_le2 hdU2_le2 (sup_comm U₁ U₃ ▸ hU13_top) (sup_comm U₂ U₃ ▸ hU23_top) hU12_top
              (hmap_sup_top (G₁ ⊓ G₂) G₃ hlm1.1),
            haux G₄ G₁ G₂ hdU4_le2 hdU1_le2 hdU2_le2 (sup_comm U₁ U₄ ▸ hU14_top) (sup_comm U₂ U₄ ▸ hU24_top) hU12_top
              (hmap_sup_top (G₁ ⊓ G₂) G₄ hlm1.2.1)⟩
  -- Distinct planes (since `Uᵢ ⊔ Uⱼ = ⊤` has dim 3 while `Uᵢ` has dim 2):
  have hU_ne : U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₁ ≠ U₄ ∧ U₂ ≠ U₃ ∧ U₂ ≠ U₄ ∧ U₃ ≠ U₄ := by
    have hne : ∀ X Y : Subgroup (G ⧸ frattini G), dim X = 2 → X ⊔ Y = ⊤ → X ≠ Y := fun X Y hX hXY heq => by
      subst heq; rw [sup_idem] at hXY; have := (hdim_eq3_iff X).mpr hXY; omega
    exact ⟨hne U₁ U₂ hdim_eq2.1 hU12_top, hne U₁ U₃ hdim_eq2.1 hU13_top,
           hne U₁ U₄ hdim_eq2.1 hU14_top, hne U₂ U₃ hdim_eq2.2.1 hU23_top,
           hne U₂ U₄ hdim_eq2.2.1 hU24_top, hne U₃ U₄ hdim_eq2.2.2.1 hU34_top⟩
  -- For every active pair `{i, j}` and `k ∉ {i, j}`, `(Gᵢ ⊓ Gⱼ).map π = Uᵢ ⊓ Uⱼ` (dim 1) and `Uᵢ ⊓ Uⱼ ⊓ Uₖ = ⊥`!
  have hact_pair : ∀ (A B C : Subgroup G),
      dim (A.map π) = 2 → dim (B.map π) = 2 → dim (C.map π) = 2 →
      A.map π ⊔ B.map π = ⊤ → (A ⊓ B).map π ⊔ C.map π = ⊤ →
      (A ⊓ B).map π = A.map π ⊓ B.map π ∧ A.map π ⊓ B.map π ⊓ C.map π = ⊥ := by
    intro A B C hA hB hC hAB hABC
    have hinf1 : dim (A.map π ⊓ B.map π) = 1 := by
      have := hdim_add (A.map π) (B.map π); rw [(hdim_eq3_iff _).mpr hAB] at this; omega
    have hle1 : dim ((A ⊓ B).map π) ≤ 1 :=
      (hdim_mono _ _ (Subgroup.map_inf_le A B π)).trans hinf1.le
    have hge1 : 1 ≤ dim ((A ⊓ B).map π) := by
      have := hdim_add ((A ⊓ B).map π) (C.map π); rw [(hdim_eq3_iff _).mpr hABC] at this; omega
    have hmap_eq : (A ⊓ B).map π = A.map π ⊓ B.map π := by
      have hle := Subgroup.map_inf_le A B π
      have hcard_eq : Nat.card ↥((A ⊓ B).map π) = Nat.card ↥(A.map π ⊓ B.map π) := by
        rw [hcard_dim, hcard_dim, hinf1]; congr 1; omega
      exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
    have htri0 : dim (A.map π ⊓ B.map π ⊓ C.map π) = 0 := by
      have := hdim_add (A.map π ⊓ B.map π) (C.map π)
      rw [← hmap_eq, (hdim_eq3_iff _).mpr hABC, hmap_eq, hinf1, hC] at this; omega
    exact ⟨hmap_eq, (hdim_eq0_iff _).mp htri0⟩
  have hp12_3 := hact_pair G₁ G₂ G₃ hdim_eq2.1 hdim_eq2.2.1 hdim_eq2.2.2.1 hU12_top (hmap_sup_top _ _ hlm1.1)
  have hp12_4 := hact_pair G₁ G₂ G₄ hdim_eq2.1 hdim_eq2.2.1 hdim_eq2.2.2.2 hU12_top (hmap_sup_top _ _ hlm1.2.1)
  have hp13_4 := hact_pair G₁ G₃ G₄ hdim_eq2.1 hdim_eq2.2.2.1 hdim_eq2.2.2.2 hU13_top (hmap_sup_top _ _ hlm1.2.2.2.1)
  have hp23_4 := hact_pair G₂ G₃ G₄ hdim_eq2.2.1 hdim_eq2.2.2.1 hdim_eq2.2.2.2 hU23_top (hmap_sup_top _ _ hlm1.2.2.2.2.2.2.2.1)
  have hp14_2 := hact_pair G₁ G₄ G₂ hdim_eq2.1 hdim_eq2.2.2.2 hdim_eq2.2.1 hU14_top (hmap_sup_top _ _ hlm1.2.2.2.2.1)
  have hp24_1 := hact_pair G₂ G₄ G₁ hdim_eq2.2.1 hdim_eq2.2.2.2 hdim_eq2.1 hU24_top (hmap_sup_top _ _ hlm1.2.2.2.2.2.2.2.2.1)
  -- Exact cardinality decomposition `|X| = |X ⊓ Φ(G)| * |X.map π|` for every subgroup `X ≤ G`!
  have hcard_ext : ∀ X : Subgroup G, Nat.card ↥X = Nat.card ↥(X ⊓ frattini G) * Nat.card ↥(X.map π) := by
    intro X
    let φ : X →* G ⧸ frattini G := π.comp X.subtype
    have hker : Nat.card ↥φ.ker = Nat.card ↥(X ⊓ frattini G) :=
      Nat.card_congr
        ⟨fun x => ⟨x.1.1, x.1.2, (QuotientGroup.eq_one_iff x.1.1).mp x.2⟩,
         fun x => ⟨⟨x.1, x.2.1⟩, (QuotientGroup.eq_one_iff x.1).mpr x.2.2⟩,
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have hrange : Nat.card ↥φ.range = Nat.card ↥(X.map π) :=
      Nat.card_congr
        ⟨fun x => ⟨x.1, by rcases x.2 with ⟨⟨h, hh⟩, hx⟩; exact ⟨h, hh, hx⟩⟩,
         fun x => ⟨x.1, by rcases x.2 with ⟨h, hh, hx⟩; exact ⟨⟨h, hh⟩, hx⟩⟩,
         fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card (↥X ⧸ φ.ker) = Nat.card ↥φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [h2, hker, hrange, mul_comm] at h1
    exact h1
  -- Compute `|X.map π|` for all 10 subgroups in `ingletonRatio`:
  have hm1 : Nat.card ↥(G₁.map π) = p ^ 2 := by rw [hcard_dim, hdim_eq2.1]
  have hm2 : Nat.card ↥(G₂.map π) = p ^ 2 := by rw [hcard_dim, hdim_eq2.2.1]
  have hm3 : Nat.card ↥(G₃.map π) = p ^ 2 := by rw [hcard_dim, hdim_eq2.2.2.1]
  have hm4 : Nat.card ↥(G₄.map π) = p ^ 2 := by rw [hcard_dim, hdim_eq2.2.2.2]
  have hm_pair : ∀ A B : Subgroup G, (A ⊓ B).map π = A.map π ⊓ B.map π →
      dim (A.map π) = 2 → dim (B.map π) = 2 → A.map π ⊔ B.map π = ⊤ →
      Nat.card ↥((A ⊓ B).map π) = p := fun A B hmap hA hB hAB => by
    rw [hmap, hcard_dim]
    have h1 := hdim_add (A.map π) (B.map π)
    rw [(hdim_eq3_iff _).mpr hAB, hA, hB] at h1
    have : dim (A.map π ⊓ B.map π) = 1 := by omega
    rw [this, pow_one]
  have hm12 := hm_pair G₁ G₂ hp12_3.1 hdim_eq2.1 hdim_eq2.2.1 hU12_top
  have hm13 := hm_pair G₁ G₃ hp13_4.1 hdim_eq2.1 hdim_eq2.2.2.1 hU13_top
  have hm14 := hm_pair G₁ G₄ hp14_2.1 hdim_eq2.1 hdim_eq2.2.2.2 hU14_top
  have hm23 := hm_pair G₂ G₃ hp23_4.1 hdim_eq2.2.1 hdim_eq2.2.2.1 hU23_top
  have hm24 := hm_pair G₂ G₄ hp24_1.1 hdim_eq2.2.1 hdim_eq2.2.2.2 hU24_top
  have hm123 : Nat.card ↥((G₁ ⊓ G₂ ⊓ G₃).map π) = 1 := by
    have hle : (G₁ ⊓ G₂ ⊓ G₃).map π ≤ U₁ ⊓ U₂ ⊓ U₃ :=
      (Subgroup.map_inf_le (G₁ ⊓ G₂) G₃ π).trans (inf_le_inf_right U₃ (Subgroup.map_inf_le G₁ G₂ π))
    rw [hp12_3.2, le_bot_iff] at hle
    rw [hle, Subgroup.card_bot]
  have hm124 : Nat.card ↥((G₁ ⊓ G₂ ⊓ G₄).map π) = 1 := by
    have hle : (G₁ ⊓ G₂ ⊓ G₄).map π ≤ U₁ ⊓ U₂ ⊓ U₄ :=
      (Subgroup.map_inf_le (G₁ ⊓ G₂) G₄ π).trans (inf_le_inf_right U₄ (Subgroup.map_inf_le G₁ G₂ π))
    rw [hp12_4.2, le_bot_iff] at hle
    rw [hle, Subgroup.card_bot]
  set e := dim ((G₃ ⊓ G₄).map π)
  have he_le1 : e ≤ 1 := by
    have h1 := hdim_add U₃ U₄; rw [(hdim_eq3_iff _).mpr hU34_top, hdim_eq2.2.2.1, hdim_eq2.2.2.2] at h1
    have hinf1 : dim (U₃ ⊓ U₄) = 1 := by omega
    exact (hdim_mono _ _ (Subgroup.map_inf_le G₃ G₄ π)).trans hinf1.le
  -- Relate `R(G₁, G₂, G₃, G₄)` and `R(G₁ ⊓ Φ, G₂ ⊓ Φ, G₃ ⊓ Φ, G₄ ⊓ Φ)`:
  let Φ := frattini G
  have hinf_Φ : ∀ X Y : Subgroup G, (X ⊓ Φ) ⊓ (Y ⊓ Φ) = (X ⊓ Y) ⊓ Φ := by
    intro X Y; ext x; simp [and_assoc, and_comm, and_left_comm]
  have hinf3_Φ : ∀ X Y Z : Subgroup G, (X ⊓ Φ) ⊓ (Y ⊓ Φ) ⊓ (Z ⊓ Φ) = (X ⊓ Y ⊓ Z) ⊓ Φ := by
    intro X Y Z; ext x; simp [and_assoc, and_comm, and_left_comm]
  have hratio_rel : ingletonRatio G₁ G₂ G₃ G₄ * (p ^ e : ℚ) =
      (p : ℚ) * ingletonRatio (G₁ ⊓ Φ) (G₂ ⊓ Φ) (G₃ ⊓ Φ) (G₄ ⊓ Φ) := by
    unfold ingletonRatio
    simp only [hinf_Φ, hinf3_Φ]
    rw [hcard_ext G₁, hcard_ext G₂, hcard_ext (G₁ ⊓ G₂), hcard_ext (G₁ ⊓ G₃), hcard_ext (G₁ ⊓ G₄),
      hcard_ext (G₂ ⊓ G₃), hcard_ext (G₂ ⊓ G₄), hcard_ext (G₃ ⊓ G₄),
      hcard_ext (G₁ ⊓ G₂ ⊓ G₃), hcard_ext (G₁ ⊓ G₂ ⊓ G₄)]
    rw [hm1, hm2, hm12, hm13, hm14, hm23, hm24, hm123, hm124, hcard_dim ((G₃ ⊓ G₄).map π)]
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [hp_ne]
    ring
  -- Since `Φ < ⊤` (`|G ⧸ Φ| = p^3 > 1`), subgroup-minimality gives `R(Gᵢ ⊓ Φ) ≤ 1`!
  have hΦ_lt : Φ < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have h1 : Nat.card (G ⧸ Φ) = 1 := by
      have : Φ.index = 1 := Subgroup.index_eq_one.mpr htop; exact this
    rw [hd3] at h1
    have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    omega
  have hRΦ_le1 : ingletonRatio (G₁ ⊓ Φ) (G₂ ⊓ Φ) (G₃ ⊓ Φ) (G₄ ⊓ Φ) ≤ 1 := by
    have hsat : SatisfiesGroupIngleton (G₁.subgroupOf Φ) (G₂.subgroupOf Φ) (G₃.subgroupOf Φ) (G₄.subgroupOf Φ) := by
      by_contra hviol
      exact hmin.2 Φ hΦ_lt ⟨G₁.subgroupOf Φ, G₂.subgroupOf Φ, G₃.subgroupOf Φ, G₄.subgroupOf Φ, hviol⟩
    have hsat_r : ingletonRatio (G₁.subgroupOf Φ) (G₂.subgroupOf Φ) (G₃.subgroupOf Φ) (G₄.subgroupOf Φ) ≤ 1 :=
      (ingletonRatio_le_one_iff _ _ _ _).mpr hsat
    have hcard_of : ∀ X : Subgroup G, Nat.card ↥(X.subgroupOf Φ) = Nat.card ↥(X ⊓ Φ) := fun X =>
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩,
        fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have heq : ingletonRatio (G₁.subgroupOf Φ) (G₂.subgroupOf Φ) (G₃.subgroupOf Φ) (G₄.subgroupOf Φ) =
        ingletonRatio (G₁ ⊓ Φ) (G₂ ⊓ Φ) (G₃ ⊓ Φ) (G₄ ⊓ Φ) := by
      unfold ingletonRatio
      simp only [hinf_Φ, hinf3_Φ]
      change (((Nat.card ↥((G₁ ⊓ G₂).subgroupOf Φ) * Nat.card ↥((G₁ ⊓ G₃).subgroupOf Φ) *
        Nat.card ↥((G₁ ⊓ G₄).subgroupOf Φ) * Nat.card ↥((G₂ ⊓ G₃).subgroupOf Φ) *
        Nat.card ↥((G₂ ⊓ G₄).subgroupOf Φ) : ℕ) : ℚ) /
        ((Nat.card ↥(G₁.subgroupOf Φ) * Nat.card ↥(G₂.subgroupOf Φ) *
        Nat.card ↥((G₃ ⊓ G₄).subgroupOf Φ) * Nat.card ↥((G₁ ⊓ G₂ ⊓ G₃).subgroupOf Φ) *
        Nat.card ↥((G₁ ⊓ G₂ ⊓ G₄).subgroupOf Φ) : ℕ) : ℚ)) = _
      simp only [hcard_of]
    rwa [← heq]
  have hoff_gt1 : 1 < ingletonRatio G₁ G₂ G₃ G₄ :=
    lt_of_not_ge (fun h => hoff ((ingletonRatio_le_one_iff G₁ G₂ G₃ G₄).mp h))
  have he0 : e = 0 := by
    by_contra hne0
    have he1 : e = 1 := by omega
    rw [he1, pow_one] at hratio_rel
    have hR_eq : ingletonRatio G₁ G₂ G₃ G₄ = ingletonRatio (G₁ ⊓ Φ) (G₂ ⊓ Φ) (G₃ ⊓ Φ) (G₄ ⊓ Φ) := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      exact mul_right_cancel₀ hp_ne (by linarith)
    linarith [hoff_gt1, hRΦ_le1]
  have h34_le : G₃ ⊓ G₄ ≤ Φ := by
    have hbot : (G₃ ⊓ G₄).map π = ⊥ := (hdim_eq0_iff _).mp he0
    intro x hx
    have h1 : π x ∈ (⊥ : Subgroup (G ⧸ frattini G)) := hbot ▸ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mp h1
  rw [he0, pow_zero, mul_one] at hratio_rel
  -- Both `ingletonNum` and `ingletonDen` of `(Gᵢ ⊓ Φ)` are powers of `p`!
  have hpow_card : ∀ X : Subgroup G, ∃ k : ℕ, Nat.card ↥X = p ^ k := fun X =>
    (hpg.to_subgroup X).exists_card_eq
  obtain ⟨k12, hk12⟩ := hpow_card (G₁ ⊓ G₂ ⊓ Φ)
  obtain ⟨k13, hk13⟩ := hpow_card (G₁ ⊓ G₃ ⊓ Φ)
  obtain ⟨k14, hk14⟩ := hpow_card (G₁ ⊓ G₄ ⊓ Φ)
  obtain ⟨k23, hk23⟩ := hpow_card (G₂ ⊓ G₃ ⊓ Φ)
  obtain ⟨k24, hk24⟩ := hpow_card (G₂ ⊓ G₄ ⊓ Φ)
  obtain ⟨k1, hk1⟩ := hpow_card (G₁ ⊓ Φ)
  obtain ⟨k2, hk2⟩ := hpow_card (G₂ ⊓ Φ)
  obtain ⟨k34, hk34⟩ := hpow_card (G₃ ⊓ G₄ ⊓ Φ)
  obtain ⟨k123, hk123⟩ := hpow_card (G₁ ⊓ G₂ ⊓ G₃ ⊓ Φ)
  obtain ⟨k124, hk124⟩ := hpow_card (G₁ ⊓ G₂ ⊓ G₄ ⊓ Φ)
  have hRΦ_pow : ingletonRatio (G₁ ⊓ Φ) (G₂ ⊓ Φ) (G₃ ⊓ Φ) (G₄ ⊓ Φ) =
      ((p ^ (k12 + k13 + k14 + k23 + k24) : ℕ) : ℚ) /
      ((p ^ (k1 + k2 + k34 + k123 + k124) : ℕ) : ℚ) := by
    unfold ingletonRatio
    simp only [hinf_Φ, hinf3_Φ, hk12, hk13, hk14, hk23, hk24, hk1, hk2, hk34, hk123, hk124, pow_add]
  have hexp_eq : k12 + k13 + k14 + k23 + k24 = k1 + k2 + k34 + k123 + k124 := by
    have hgt1 : 1 < (p : ℚ) * ingletonRatio (G₁ ⊓ Φ) (G₂ ⊓ Φ) (G₃ ⊓ Φ) (G₄ ⊓ Φ) := hratio_rel ▸ hoff_gt1
    rw [hRΦ_pow] at hgt1 hRΦ_le1
    have hden_pos : (0 : ℚ) < ((p ^ (k1 + k2 + k34 + k123 + k124) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (Nat.pow_pos hp.pos)
    have hle_nat : p ^ (k12 + k13 + k14 + k23 + k24) ≤ p ^ (k1 + k2 + k34 + k123 + k124) := by
      have := (div_le_one hden_pos).mp hRΦ_le1; exact_mod_cast this
    have hlt_nat : p ^ (k1 + k2 + k34 + k123 + k124) < p ^ (k12 + k13 + k14 + k23 + k24 + 1) := by
      rw [← mul_div_assoc, one_lt_div hden_pos] at hgt1
      have : ((p ^ (k1 + k2 + k34 + k123 + k124) : ℕ) : ℚ) <
          ((p ^ (k12 + k13 + k14 + k23 + k24 + 1) : ℕ) : ℚ) := by
        simpa [pow_succ, mul_comm] using hgt1
      exact_mod_cast this
    have h1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_nat
    have h2 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_nat
    omega
  have hRΦ_eq1 : ingletonRatio (G₁ ⊓ Φ) (G₂ ⊓ Φ) (G₃ ⊓ Φ) (G₄ ⊓ Φ) = 1 := by
    rw [hRΦ_pow, hexp_eq, div_self (Nat.cast_ne_zero.mpr (Nat.pow_pos hp.pos).ne')]
  have hR_eq_p : ingletonRatio G₁ G₂ G₃ G₄ = (p : ℚ) := by
    rw [hratio_rel, hRΦ_eq1, mul_one]
  exact ⟨⟨hm1, hm2, hm3, hm4⟩, hU_ne, ⟨hp12_3.2, hp12_4.2, hp13_4.2, hp23_4.2⟩,
    ⟨hp12_3.1, hp13_4.1, hp14_2.1, hp23_4.1, hp24_1.1⟩, h34_le, hRΦ_eq1, hR_eq_p⟩

end Lemma6

/-! ### Theorem 7 (`thm:commutator-cover`): Commutator-cover obstruction and `p^{p+2}` bound -/

section Theorem7

/-- Helper: in any group `G` with `N ⊴ G` containing `γ₃(G)`, commutators modulo `N` are
    bimultiplicative (`⁅x * y, z⁆ ≡ ⁅x, z⁆ * ⁅y, z⁆` and `⁅x, y * z⁆ ≡ ⁅x, y⁆ * ⁅x, z⁆`). -/
private lemma comm_mul_left_mod {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hγ3 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ N) (x y z : G) :
    QuotientGroup.mk' N ⁅x * y, z⁆ = QuotientGroup.mk' N ⁅x, z⁆ * QuotientGroup.mk' N ⁅y, z⁆ := by
  have h1 : ⁅x * y, z⁆ = ⁅x, ⁅y, z⁆⁆ * ⁅y, z⁆ * ⁅x, z⁆ := by
    simp only [commutatorElement_def]; group
  have hc : ⁅x, ⁅y, z⁆⁆ ∈ N := by
    apply hγ3
    change ⁅x, ⁅y, z⁆⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G)⁆
    have hinv : ⁅⁅y, z⁆, x⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G)⁆ := by
      apply Subgroup.commutator_mem_commutator _ (Subgroup.mem_top x)
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top z)
    have heq : ⁅x, ⁅y, z⁆⁆ = ⁅⁅y, z⁆, x⁆⁻¹ := by simp only [commutatorElement_def]; group
    rw [heq]; exact Subgroup.inv_mem _ hinv
  have hcomm_yz_xz : ⁅⁅y, z⁆, ⁅x, z⁆⁆ ∈ N := by
    apply hγ3
    change ⁅⁅y, z⁆, ⁅x, z⁆⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G)⁆
    apply Subgroup.commutator_mem_commutator _ (Subgroup.mem_top _)
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top z)
  have h2 : QuotientGroup.mk' N ⁅x, ⁅y, z⁆⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hc
  have h3 : QuotientGroup.mk' N ⁅⁅y, z⁆, ⁅x, z⁆⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm_yz_xz
  have hswap : QuotientGroup.mk' N ⁅y, z⁆ * QuotientGroup.mk' N ⁅x, z⁆ =
      QuotientGroup.mk' N ⁅x, z⁆ * QuotientGroup.mk' N ⁅y, z⁆ := by
    set u := QuotientGroup.mk' N ⁅y, z⁆
    set v := QuotientGroup.mk' N ⁅x, z⁆
    have h3' : u * v * u⁻¹ * v⁻¹ = 1 := by
      simpa [u, v, commutatorElement_def, map_mul, map_inv] using h3
    calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      _ = 1 * (v * u) := by rw [h3']
      _ = v * u := one_mul _
  rw [h1, map_mul, map_mul, h2, one_mul, hswap]

private lemma comm_mul_right_mod {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hγ3 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ N) (x y z : G) :
    QuotientGroup.mk' N ⁅x, y * z⁆ = QuotientGroup.mk' N ⁅x, y⁆ * QuotientGroup.mk' N ⁅x, z⁆ := by
  have hinv : ∀ a b : G, ⁅a, b⁆ = ⁅b, a⁆⁻¹ := fun a b => by simp only [commutatorElement_def]; group
  have hcomm_xy_xz : QuotientGroup.mk' N ⁅x, y⁆ * QuotientGroup.mk' N ⁅x, z⁆ =
      QuotientGroup.mk' N ⁅x, z⁆ * QuotientGroup.mk' N ⁅x, y⁆ := by
    have hmem : ⁅⁅x, y⁆, ⁅x, z⁆⁆ ∈ N := by
      apply hγ3
      change ⁅⁅x, y⁆, ⁅x, z⁆⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G)⁆
      apply Subgroup.commutator_mem_commutator _ (Subgroup.mem_top _)
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have h3 : QuotientGroup.mk' N ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    set u := QuotientGroup.mk' N ⁅x, y⁆
    set v := QuotientGroup.mk' N ⁅x, z⁆
    have h3' : u * v * u⁻¹ * v⁻¹ = 1 := by
      simpa [u, v, commutatorElement_def, map_mul, map_inv] using h3
    calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      _ = 1 * (v * u) := by rw [h3']
      _ = v * u := one_mul _
  rw [hinv x (y * z), map_inv, comm_mul_left_mod hγ3 y z x, mul_inv_rev, ← map_inv, ← map_inv,
    ← hinv x z, ← hinv x y, hcomm_xy_xz]

private lemma comm_pow_left_mod {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hγ3 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ N) (x y : G) (n : ℕ) :
    QuotientGroup.mk' N ⁅x ^ n, y⁆ = (QuotientGroup.mk' N ⁅x, y⁆) ^ n := by
  induction n with
  | zero => simp [commutatorElement_def]
  | succ k ih =>
    rw [pow_succ, comm_mul_left_mod hγ3 (x ^ k) x y, ih, pow_succ]

/-- **Theorem 7(a) (Alternating commutator bilinear map and non-spanning obstruction).**
    For a finite `p`-group `G`, the commutator map descends to a well-defined alternating
    `𝔽_p`-bilinear map `β : V →ₗ[𝔽_p] V →ₗ[𝔽_p] W` (`V = G/Φ(G)`, `W = G'/N(G)`) whose image
    spans `W`. For every offender `(G₁, G₂, G₃, G₄)` in `G` and every `i ∈ {1, 2, 3, 4}`,
    `β(Uᵢ, Uᵢ)` does not span `W`. -/
theorem thm_commutator_cover_a {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpg : IsPGroup p G) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
    haveI : ((commCoverKernel G p).subgroupOf (commutator G)).Normal := Subgroup.normal_subgroupOf
    let hV := quot_frattini_comm_and_exp hp hpg
    let hW := quot_commCoverKernel_comm_and_exp (G := G) p
    letI : CommGroup (G ⧸ frattini G) := { (inferInstance : Group _) with mul_comm := hV.1 }
    letI : CommGroup (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
      { (inferInstance : Group _) with mul_comm := hW.1 }
    letI : Module (ZMod p) (Additive (G ⧸ frattini G)) := elemAbModule hp hV.2
    letI : Module (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) :=
      elemAbModule hp hW.2
    ∃ β : Additive (G ⧸ frattini G) →ₗ[ZMod p]
          Additive (G ⧸ frattini G) →ₗ[ZMod p]
          Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)),
      (∀ x y : G,
        β (Additive.ofMul (QuotientGroup.mk' (frattini G) x))
          (Additive.ofMul (QuotientGroup.mk' (frattini G) y)) =
        Additive.ofMul (QuotientGroup.mk' ((commCoverKernel G p).subgroupOf (commutator G))
          ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩)) ∧
      (∀ v, β v v = 0) ∧
      Submodule.span (ZMod p) {w | ∃ u v, β u v = w} = ⊤ ∧
      (∀ {G₁ G₂ G₃ G₄ : Subgroup G}, IsIngletonOffender G₁ G₂ G₃ G₄ →
        let π := QuotientGroup.mk' (frattini G)
        let U₁ := subgroupToSubmodule hp hV.2 (G₁.map π)
        let U₂ := subgroupToSubmodule hp hV.2 (G₂.map π)
        let U₃ := subgroupToSubmodule hp hV.2 (G₃.map π)
        let U₄ := subgroupToSubmodule hp hV.2 (G₄.map π)
        Submodule.span (ZMod p) {w | ∃ u ∈ U₁, ∃ v ∈ U₁, β u v = w} ≠ ⊤ ∧
        Submodule.span (ZMod p) {w | ∃ u ∈ U₂, ∃ v ∈ U₂, β u v = w} ≠ ⊤ ∧
        Submodule.span (ZMod p) {w | ∃ u ∈ U₃, ∃ v ∈ U₃, β u v = w} ≠ ⊤ ∧
        Submodule.span (ZMod p) {w | ∃ u ∈ U₄, ∃ v ∈ U₄, β u v = w} ≠ ⊤) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
  haveI : ((commCoverKernel G p).subgroupOf (commutator G)).Normal := Subgroup.normal_subgroupOf
  let hV := quot_frattini_comm_and_exp hp hpg
  let hW := quot_commCoverKernel_comm_and_exp (G := G) p
  letI : CommGroup (G ⧸ frattini G) := { (inferInstance : Group _) with mul_comm := hV.1 }
  letI : CommGroup (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
    { (inferInstance : Group _) with mul_comm := hW.1 }
  letI : Module (ZMod p) (Additive (G ⧸ frattini G)) := elemAbModule hp hV.2
  letI : Module (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) :=
    elemAbModule hp hW.2
  let N := commCoverKernel G p
  let N' := N.subgroupOf (commutator G)
  let πV := QuotientGroup.mk' (frattini G)
  let πW := QuotientGroup.mk' N'
  let πN := QuotientGroup.mk' N
  have hγ3 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ N := le_sup_left
  -- Helper: inject `W` into `G ⧸ N` via `ι : W →* G ⧸ N` to transfer commutator identities cleanly!
  let ι : (↥(commutator G) ⧸ N') →* (G ⧸ N) :=
    QuotientGroup.lift N' (πN.comp (commutator G).subtype)
      (fun x hx => (QuotientGroup.eq_one_iff x.1).mpr hx)
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N' q
    exact (QuotientGroup.eq_one_iff x).mpr ((QuotientGroup.eq_one_iff x.1).mp hq)
  -- Commutator in `W` for any `x, y : G`:
  let cW : G → G → (↥(commutator G) ⧸ N') := fun x y =>
    πW ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
  have hcW_mul_left : ∀ x y z : G, cW (x * y) z = cW x z * cW y z := fun x y z =>
    hι_inj (by change πN ⁅x * y, z⁆ = πN ⁅x, z⁆ * πN ⁅y, z⁆; exact comm_mul_left_mod hγ3 x y z)
  have hcW_mul_right : ∀ x y z : G, cW x (y * z) = cW x y * cW x z := fun x y z =>
    hι_inj (by change πN ⁅x, y * z⁆ = πN ⁅x, y⁆ * πN ⁅x, z⁆; exact comm_mul_right_mod hγ3 x y z)
  have hcW_frat_left : ∀ x ∈ frattini G, ∀ y : G, cW x y = 1 := by
    intro x hx y
    rw [frattini_eq_commutator_sup_pow hp hpg] at hx
    have hker : ∀ z : G, (z ∈ commutator G ⊔ powSubgroup (⊤ : Subgroup G) p) → cW z y = 1 := by
      intro z hz
      let H : Subgroup G :=
        { carrier := {g : G | cW g y = 1}
          one_mem' := hι_inj (by change πN ⁅(1 : G), y⁆ = 1; simp [commutatorElement_def])
          mul_mem' := fun {a b} ha hb => by change cW (a * b) y = 1; rw [hcW_mul_left, ha, hb, mul_one]
          inv_mem' := fun {a} ha => by
            change cW a⁻¹ y = 1
            have h1 : cW (a⁻¹ * a) y = 1 := by rw [inv_mul_cancel]; exact hι_inj (by change πN ⁅(1 : G), y⁆ = 1; simp [commutatorElement_def])
            rw [hcW_mul_left, ha, mul_one] at h1; exact h1 }
      have hle : commutator G ⊔ powSubgroup (⊤ : Subgroup G) p ≤ H := by
        refine sup_le ?_ ?_
        · intro g hg
          apply hι_inj
          change πN ⁅g, y⁆ = 1
          apply (QuotientGroup.eq_one_iff _).mpr
          apply hγ3
          change ⁅g, y⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, (⊤ : Subgroup G)⁆
          rw [Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.commutator_mem_commutator hg (Subgroup.mem_top y)
        · rw [powSubgroup, Subgroup.closure_le]
          rintro _ ⟨g, _, rfl⟩
          apply hι_inj
          change πN ⁅g ^ p, y⁆ = 1
          rw [comm_pow_left_mod hγ3 g y p, ← map_pow]
          apply (QuotientGroup.eq_one_iff _).mpr
          exact Subgroup.mem_sup_right (Subgroup.subset_closure
            ⟨⁅g, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top y), rfl⟩)
      exact hle hz
    exact hker x hx
  have hcW_frat_right : ∀ x : G, ∀ y ∈ frattini G, cW x y = 1 := by
    intro x y hy
    have hinv : cW x y = (cW y x)⁻¹ := hι_inj (by
      change πN ⁅x, y⁆ = (πN ⁅y, x⁆)⁻¹
      rw [← map_inv]; congr 1; simp only [commutatorElement_def]; group)
    rw [hinv, hcW_frat_left y hy x, inv_one]
  -- Descend `cW` to a `ZMod p`-bilinear map `β`!
  -- First, for fixed `x : G`, `y ↦ cW x y` descends to `G ⧸ Φ →* W`:
  let φ_right : G → (G ⧸ frattini G →* ↥(commutator G) ⧸ N') := fun x =>
    QuotientGroup.lift (frattini G)
      { toFun := fun y => cW x y
        map_one' := hcW_frat_right x 1 (frattini G).one_mem
        map_mul' := fun y z => hcW_mul_right x y z }
      (fun y hy => hcW_frat_right x y hy)
  -- Convert any `f : G ⧸ Φ →* W` to a `ZMod p`-linear map `Additive (G ⧸ Φ) →ₗ[ZMod p] Additive W`!
  let toLin : (G ⧸ frattini G →* ↥(commutator G) ⧸ N') →
      (Additive (G ⧸ frattini G) →ₗ[ZMod p] Additive (↥(commutator G) ⧸ N')) := fun f =>
    { toFun := fun v => Additive.ofMul (f (Additive.toMul v))
      map_add' := fun u v => by
        change Additive.ofMul (f (Additive.toMul u * Additive.toMul v)) =
          Additive.ofMul (f (Additive.toMul u) * f (Additive.toMul v))
        rw [map_mul]
      map_smul' := fun r v => by
        change Additive.ofMul (f ((Additive.toMul v) ^ r.val)) =
          Additive.ofMul ((f (Additive.toMul v)) ^ r.val)
        rw [map_pow] }
  -- Now `x ↦ toLin (φ_right x)` is a group hom from `G` to `Additive (V →ₗ W)` (or just descend via `QuotientGroup.lift` on `G`!):
  let φ_left : (G ⧸ frattini G) → (Additive (G ⧸ frattini G) →ₗ[ZMod p] Additive (↥(commutator G) ⧸ N')) :=
    Quotient.lift (fun x => toLin (φ_right x)) (fun x₁ x₂ hrel => by
      have hdiff : x₁⁻¹ * x₂ ∈ frattini G := QuotientGroup.leftRel_apply.mp hrel
      ext v
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul v)
      change Additive.ofMul (φ_right x₁ (Additive.toMul v)) = Additive.ofMul (φ_right x₂ (Additive.toMul v))
      rw [← hy]
      change Additive.ofMul (cW x₁ y) = Additive.ofMul (cW x₂ y)
      congr 1
      have hx2 : x₂ = x₁ * (x₁⁻¹ * x₂) := by group
      rw [hx2, hcW_mul_left, hcW_frat_left _ hdiff, mul_one])
  let β : Additive (G ⧸ frattini G) →ₗ[ZMod p]
      Additive (G ⧸ frattini G) →ₗ[ZMod p]
      Additive (↥(commutator G) ⧸ N') :=
    { toFun := fun u => φ_left (Additive.toMul u)
      map_add' := fun u₁ u₂ => by
        ext v
        obtain ⟨x₁, hx₁⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul u₁)
        obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul u₂)
        obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul v)
        have hu : Additive.toMul (u₁ + u₂) = πV (x₁ * x₂) := by
          change Additive.toMul u₁ * Additive.toMul u₂ = πV x₁ * πV x₂; rw [hx₁, hx₂]
        change φ_left (Additive.toMul (u₁ + u₂)) v = φ_left (Additive.toMul u₁) v + φ_left (Additive.toMul u₂) v
        rw [hu, ← hx₁, ← hx₂]
        change Additive.ofMul (φ_right (x₁ * x₂) (Additive.toMul v)) =
          Additive.ofMul (φ_right x₁ (Additive.toMul v) * φ_right x₂ (Additive.toMul v))
        rw [← hy]
        change Additive.ofMul (cW (x₁ * x₂) y) = Additive.ofMul (cW x₁ y * cW x₂ y)
        rw [hcW_mul_left]
      map_smul' := fun r u => by
        ext v
        obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul u)
        obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul v)
        have hu : Additive.toMul (r • u) = πV (x ^ r.val) := by
          change (Additive.toMul u) ^ r.val = πV (x ^ r.val); rw [← hx, map_pow]
        change φ_left (Additive.toMul (r • u)) v = r • (φ_left (Additive.toMul u) v)
        rw [hu, ← hx]
        change Additive.ofMul (φ_right (x ^ r.val) (Additive.toMul v)) =
          Additive.ofMul ((φ_right x (Additive.toMul v)) ^ r.val)
        rw [← hy]
        change Additive.ofMul (cW (x ^ r.val) y) = Additive.ofMul ((cW x y) ^ r.val)
        congr 1
        exact hι_inj (by
          change πN ⁅x ^ r.val, y⁆ = ι ((cW x y) ^ r.val)
          rw [map_pow]; exact comm_pow_left_mod hγ3 x y r.val) }
  have hβ_eq : ∀ x y : G,
      β (Additive.ofMul (πV x)) (Additive.ofMul (πV y)) = Additive.ofMul (cW x y) :=
    fun _ _ => rfl
  have hβ_alt : ∀ v, β v v = 0 := by
    intro v
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul v)
    have hv : v = Additive.ofMul (πV x) := by rw [hx]; rfl
    rw [hv, hβ_eq]
    change Additive.ofMul (cW x x) = Additive.ofMul (1 : ↥(commutator G) ⧸ N')
    congr 1
    exact hι_inj (by change πN ⁅x, x⁆ = 1; simp [commutatorElement_def])
  have hβ_span : Submodule.span (ZMod p) {w | ∃ u v, β u v = w} = ⊤ := by
    rw [eq_top_iff]; intro w _
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N' (Additive.toMul w)
    have hw : w = Additive.ofMul (πW g) := by rw [hg]; rfl
    rw [hw]
    -- Show `{g : commutator G | Additive.ofMul (πW g) ∈ span}` is all of `commutator G`!
    let S := Submodule.span (ZMod p) {w | ∃ u v, β u v = w}
    have hmem : ∀ z : G, z ∈ commutator G →
        ∀ hz : z ∈ commutator G, Additive.ofMul (πW ⟨z, hz⟩) ∈ S := by
      intro z hz
      let H : Subgroup G :=
        { carrier := {g : G | ∃ hg : g ∈ commutator G, Additive.ofMul (πW ⟨g, hg⟩) ∈ S}
          one_mem' := ⟨(commutator G).one_mem, by
            change Additive.ofMul (1 : ↥(commutator G) ⧸ N') ∈ S; exact S.zero_mem⟩
          mul_mem' := fun {a b} ⟨ha, haS⟩ ⟨hb, hbS⟩ => ⟨(commutator G).mul_mem ha hb, by
            have : Additive.ofMul (πW ⟨a * b, (commutator G).mul_mem ha hb⟩) =
                Additive.ofMul (πW ⟨a, ha⟩) + Additive.ofMul (πW ⟨b, hb⟩) := by
              change Additive.ofMul (πW (⟨a, ha⟩ * ⟨b, hb⟩)) =
                Additive.ofMul (πW ⟨a, ha⟩ * πW ⟨b, hb⟩)
              rw [map_mul]
            rw [this]; exact S.add_mem haS hbS⟩
          inv_mem' := fun {a} ⟨ha, haS⟩ => ⟨(commutator G).inv_mem ha, by
            have : Additive.ofMul (πW ⟨a⁻¹, (commutator G).inv_mem ha⟩) =
                -(Additive.ofMul (πW ⟨a, ha⟩)) := by
              change Additive.ofMul (πW (⟨a, ha⟩⁻¹)) = Additive.ofMul ((πW ⟨a, ha⟩)⁻¹)
              rw [map_inv]
            rw [this]; exact S.neg_mem haS⟩ }
      have hle : commutator G ≤ H := Subgroup.commutator_le.mpr (fun x _ y _ =>
        ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y),
          Submodule.subset_span ⟨Additive.ofMul (πV x), Additive.ofMul (πV y), rfl⟩⟩)
      intro hz'
      obtain ⟨_, hS⟩ := hle hz
      exact hS
    exact hmem g.1 g.2 g.2
  refine ⟨β, hβ_eq, hβ_alt, hβ_span, ?_⟩
  -- Non-spanning for each `Gᵢ` in an offender:
  intro G₁ G₂ G₃ G₄ hoff
  have hnot_span : ∀ (K : Subgroup G), ¬ (commutator G ≤ K) →
      let U := subgroupToSubmodule hp hV.2 (K.map πV)
      Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ≠ ⊤ := by
    intro K hnotK U hspan
    apply hnotK
    apply lem_cover hp hpg
    -- Show `commutator G ≤ (commutator K).map K.subtype ⊔ N`!
    intro g hg
    have hw : Additive.ofMul (πW ⟨g, hg⟩) ∈ Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} :=
      hspan ▸ Submodule.mem_top
    -- Every element of `span {β u v | u, v ∈ U}` lies in `{Additive.ofMul (πW z) | z.1 ∈ [K, K] ⊔ N}`!
    let M : Submodule (ZMod p) (Additive (↥(commutator G) ⧸ N')) :=
      subgroupToSubmodule hp hW.2 ((((commutator K).map K.subtype).subgroupOf (commutator G)).map πW)
    have hle_M : Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ≤ M := by
      rw [Submodule.span_le]
      rintro _ ⟨u, hu, v, hv, rfl⟩
      rcases hu with ⟨x, hxK, hx⟩
      rcases hv with ⟨y, hyK, hy⟩
      have hu' : u = Additive.ofMul (πV x) := by rw [hx]; rfl
      have hv' : v = Additive.ofMul (πV y) := by rw [hy]; rfl
      rw [hu', hv', hβ_eq]
      exact ⟨⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩,
        ⟨⁅(⟨x, hxK⟩ : K), (⟨y, hyK⟩ : K)⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩, rfl⟩
    have hgM : πW ⟨g, hg⟩ ∈ (((commutator K).map K.subtype).subgroupOf (commutator G)).map πW :=
      hle_M hw
    rcases hgM with ⟨z, hzK, hzW⟩
    have hdiff : z.1⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff (z⁻¹ * ⟨g, hg⟩)).mp (by
      change πW (z⁻¹ * ⟨g, hg⟩) = 1; rw [map_mul, map_inv, hzW, inv_mul_cancel])
    have hg_eq : g = z.1 * (z.1⁻¹ * g) := by group
    rw [hg_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hzK) (Subgroup.mem_sup_right hdiff)
  have hnc := lem_quotient_commutator_not_le hoff
  exact ⟨hnot_span G₁ (fun h => hnc (Or.inl h)),
    hnot_span G₂ (fun h => hnc (Or.inr (Or.inl h))),
    hnot_span G₃ (fun h => hnc (Or.inr (Or.inr (Or.inl h)))),
    hnot_span G₄ (fun h => hnc (Or.inr (Or.inr (Or.inr h))))⟩

/-- Helper: in a finite-dimensional vector space `V` over a field `F` with a nondegenerate
    alternating bilinear form `B : V →ₗ[F] V →ₗ[F] F`, every totally isotropic subspace `U ≤ V`
    satisfies `2 * finrank F U ≤ finrank F V`. -/
private lemma two_mul_finrank_le_of_isotropic {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : V →ₗ[F] V →ₗ[F] F)
    (hnd : ∀ v : V, (∀ w : V, B v w = 0) → v = 0)
    (U : Submodule F V) (hiso : ∀ u ∈ U, ∀ v ∈ U, B u v = 0) :
    2 * Module.finrank F U ≤ Module.finrank F V := by
  -- Map `ψ : V →ₗ[F] (U →ₗ[F] F)` sending `v ↦ (u ↦ B v u)`.
  let ψ : V →ₗ[F] (U →ₗ[F] F) :=
    { toFun := fun v => (B v).comp U.subtype
      map_add' := fun v₁ v₂ => by ext u; simp
      map_smul' := fun r v => by ext u; simp }
  -- `U ≤ ker ψ` since `U` is totally isotropic!
  have hU_le : U ≤ LinearMap.ker ψ := fun u hu => by
    rw [LinearMap.mem_ker]; ext v; exact hiso u hu v.1 v.2
  -- `B : V →ₗ[F] (V →ₗ[F] F)` is injective (by `hnd`), hence surjective (equal finite dimensions)!
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hnd v (fun w => congrFun (congrArg DFunLike.coe hv) w)
  have hB_surj : Function.Surjective B := by
    have hdim : Module.finrank F V = Module.finrank F (V →ₗ[F] F) :=
      (Subspace.dual_finrank_eq (K := F) (V := V)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hB_inj
  -- `ψ` is surjective: every `f : U →ₗ[F] F` extends to `g : V →ₗ[F] F` (via complement of `U`),
  -- and `g = B v` for some `v : V`!
  have hψ_surj : Function.Surjective ψ := by
    intro f
    obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
    let g : V →ₗ[F] F := f.comp (U.projectionOnto W hUW)
    obtain ⟨v, hv⟩ := hB_surj g
    refine ⟨v, ?_⟩
    ext u
    change B v u.1 = f u
    rw [hv]
    change f (U.projectionOnto W hUW u.1) = f u
    rw [Submodule.projectionOnto_apply_left hUW u]
  have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hψ_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, finrank_top, Subspace.dual_finrank_eq] at hrk
  have hle : Module.finrank F U ≤ Module.finrank F (LinearMap.ker ψ) := Submodule.finrank_mono hU_le
  omega

/-- Helper: lower bound `p ^ (d + w + c - 2) ≤ |G|` for any nonabelian finite `p`-group `G`
    (assuming `w(G) ≥ 1`, which holds whenever `G` is nonabelian). -/
lemma pgroup_card_ge_pow_rank_width_class {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpg : IsPGroup p G) (hnonab : commutator G ≠ ⊥) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Group.IsNilpotent G := hpg.isNilpotent
    p ^ (genRank G p + commWidth G p + Group.nilpotencyClass G - 2) ≤ Nat.card G := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Group.IsNilpotent G := hpg.isNilpotent
  haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
  haveI : ((commCoverKernel G p).subgroupOf (commutator G)).Normal := Subgroup.normal_subgroupOf
  set c := Group.nilpotencyClass G
  have hc_ge2 : 2 ≤ c := by
    by_contra hlt; push Not at hlt
    have hc_le1 : c ≤ 1 := by omega
    have hbot : (⊤ : Subgroup G).lowerCentralSeries 1 = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc_le1
    rw [Subgroup.top_lowerCentralSeries_one] at hbot
    exact hnonab hbot
  -- Step 1: `p ^ d ≤ [G : G']` (since `G' ≤ Φ(G)`).
  have hd_eq : (frattini G).index = p ^ genRank G p := by
    have hpgQ : IsPGroup p (G ⧸ frattini G) :=
      hpg.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    obtain ⟨k, hk⟩ := hpgQ.exists_card_eq
    have hidx : (frattini G).index = p ^ k := hk
    rw [genRank, hidx, Nat.log_pow hp.one_lt]
  have hd_le : p ^ genRank G p ≤ (commutator G).index := by
    rw [← hd_eq]
    have hle : commutator G ≤ frattini G :=
      le_sup_left.trans (commutator_sup_pow_le_frattini hp hpg)
    exact Nat.le_of_dvd (Subgroup.index_pos (H := commutator G)) (Subgroup.index_dvd_of_le hle)
  -- Step 2: `p ^ w ≤ [G' : γ₃]` (since `γ₃ ≤ N(G) ≤ G'`).
  have hw_eq : (commCoverKernel G p).relIndex (commutator G) = p ^ commWidth G p := by
    have hpgW : IsPGroup p (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
      (hpg.to_subgroup (commutator G)).of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    obtain ⟨k, hk⟩ := hpgW.exists_card_eq
    have hrel : (commCoverKernel G p).relIndex (commutator G) = p ^ k := hk
    rw [commWidth, hrel, Nat.log_pow hp.one_lt]
  have hw_le : p ^ commWidth G p ≤ ((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) := by
    rw [← hw_eq]
    have hle : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ commCoverKernel G p := le_sup_left
    have hsub : ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G) ≤
        (commCoverKernel G p).subgroupOf (commutator G) :=
      Subgroup.subgroupOf_mono (commutator G) hle
    exact Nat.le_of_dvd (Subgroup.index_pos (H := ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G)))
      (Subgroup.index_dvd_of_le hsub)
  -- Step 3: `|γ₃| ≥ p ^ (c - 2)` because `γ₃ > γ₄ > ... > γ_c > ⊥` is a strictly descending chain of `c - 2` steps!
  have hγ3_ge : p ^ (c - 2) ≤ Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) := by
    -- Prove by induction on `k ≤ c - 2`: `p ^ k ≤ |lowerCentralSeries ⊤ (c - k)|`!
    have hind : ∀ k : ℕ, k ≤ c → p ^ k ≤ Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (c - k)) := by
      intro k hk
      induction k with
      | zero => simp; exact Nat.card_pos
      | succ m ih =>
        have hm_le : m ≤ c := by omega
        have hlt : (⊤ : Subgroup G).lowerCentralSeries (c - m) <
            (⊤ : Subgroup G).lowerCentralSeries (c - (m + 1)) := by
          have hle : (⊤ : Subgroup G).lowerCentralSeries (c - m) ≤
              (⊤ : Subgroup G).lowerCentralSeries (c - (m + 1)) :=
            Subgroup.lowerCentralSeries_antitone _ (by omega)
          refine lt_of_le_of_ne hle (fun heq => ?_)
          -- If `L(c - m) = L(c - m - 1)`, then by induction `L(j) = L(c - m - 1)` for all `j ≥ c - m - 1`,
          -- so `L(c - m - 1) = L(c) = ⊥`, contradicting `c = nilpotencyClass G`!
          have hstep : c - m = c - (m + 1) + 1 := by omega
          have hconst : ∀ t : ℕ, (⊤ : Subgroup G).lowerCentralSeries (c - (m + 1) + t) =
              (⊤ : Subgroup G).lowerCentralSeries (c - (m + 1)) := by
            intro t
            induction t with
            | zero => simp
            | succ r ihr =>
              change ⁅(⊤ : Subgroup G).lowerCentralSeries (c - (m + 1) + r), ⊤⁆ = _
              rw [ihr]
              have : ⁅(⊤ : Subgroup G).lowerCentralSeries (c - (m + 1)), (⊤ : Subgroup G)⁆ =
                  (⊤ : Subgroup G).lowerCentralSeries (c - m) := by rw [hstep]; rfl
              rw [this, heq]
          have hbot_c : (⊤ : Subgroup G).lowerCentralSeries c = ⊥ :=
            Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr le_rfl
          have hbot_prev : (⊤ : Subgroup G).lowerCentralSeries (c - (m + 1)) = ⊥ := by
            have := hconst (m + 1)
            rw [Nat.sub_add_cancel hk, hbot_c] at this
            exact this.symm
          have hle_c : c ≤ c - (m + 1) :=
            Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot_prev
          omega
        -- Since `L(c - m) < L(c - m - 1)` are finite `p`-groups, `|L(c - m)| * p ≤ |L(c - m - 1)|`!
        have hdvd : Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (c - m)) ∣
            Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (c - (m + 1))) :=
          Subgroup.card_dvd_of_le hlt.le
        obtain ⟨q, hq⟩ := hdvd
        have hq_gt1 : 1 < q := by
          by_contra hle1; push Not at hle1
          have hq1 : q = 1 := by
            have hpos : 0 < Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (c - (m + 1))) := Nat.card_pos
            by_contra h0; have : q = 0 := by omega
            rw [this, mul_zero] at hq; omega
          rw [hq1, mul_one] at hq
          exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hq.le)
        -- `q` divides `|L(c - m - 1)|`, which is a power of `p`, so `p ≤ q`!
        obtain ⟨e, he⟩ := (hpg.to_subgroup _).exists_card_eq
        have hq_dvd_pe : q ∣ p ^ e := by rw [← he, hq]; exact dvd_mul_left _ _
        obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hq_dvd_pe
        have hr_pos : 1 ≤ r := by
          by_contra h0; push Not at h0
          have : r = 0 := by omega
          rw [this, pow_zero] at hr; omega
        have hp_le_q : p ≤ q := by
          rw [hr]; calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr_pos
        calc p ^ (m + 1) = p ^ m * p := pow_succ p m
          _ ≤ Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (c - m)) * q :=
              Nat.mul_le_mul (ih hm_le) hp_le_q
          _ = Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (c - (m + 1))) := hq.symm
    have := hind (c - 2) (by omega)
    rwa [Nat.sub_sub_self hc_ge2] at this
  -- Combine Steps 1, 2, 3: `|G| = [G : G'] * [G' : γ₃] * |γ₃|`!
  have hcard_fac : Nat.card G = (commutator G).index *
      (((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) *
        Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2)) := by
    have h1 := Subgroup.index_mul_card (commutator G)
    have hγ3_le_G' : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ commutator G := by
      rw [← Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.lowerCentralSeries_antitone _ (by omega : 1 ≤ 2)
    have h2 : ((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) *
        Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) = Nat.card ↥(commutator G) := by
      have h3 := Subgroup.index_mul_card (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G))
      have hcard_sub : Nat.card ↥(((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G)) =
          Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) :=
        Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hγ3_le_G' x.2⟩, x.2⟩,
          fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      rw [hcard_sub] at h3
      exact h3
    rw [h2, h1]
  have hexp : genRank G p + commWidth G p + c - 2 = genRank G p + (commWidth G p + (c - 2)) := by omega
  rw [hexp, pow_add, pow_add, hcard_fac]
  exact Nat.mul_le_mul hd_le (Nat.mul_le_mul hw_le hγ3_ge)

/-- Helper: for any finite `p`-group `G`, `w(G) ≥ 2` implies `d(G) ≥ 3`. -/
private lemma three_le_genRank_of_two_le_commWidth {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpg : IsPGroup p G) (hw2 : 2 ≤ commWidth G p) :
    3 ≤ genRank G p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
  haveI : ((commCoverKernel G p).subgroupOf (commutator G)).Normal := Subgroup.normal_subgroupOf
  let hV := quot_frattini_comm_and_exp hp hpg
  let hW := quot_commCoverKernel_comm_and_exp (G := G) p
  letI : CommGroup (G ⧸ frattini G) := { (inferInstance : Group _) with mul_comm := hV.1 }
  letI : CommGroup (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
    { (inferInstance : Group _) with mul_comm := hW.1 }
  letI : Module (ZMod p) (Additive (G ⧸ frattini G)) := elemAbModule hp hV.2
  letI : Module (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) :=
    elemAbModule hp hW.2
  obtain ⟨β, _, hβ_alt, hβ_span, _⟩ := thm_commutator_cover_a hp hpg
  have hV_finrank : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) = genRank G p := by
    have hcardV := card_eq_pow_finrank_elemAb hp hV.2
    have hidx : Nat.card (G ⧸ frattini G) = (frattini G).index := rfl
    rw [genRank, ← hidx, hcardV, Nat.log_pow hp.one_lt]
  have hW_finrank : Module.finrank (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) =
      commWidth G p := by
    have hcardW := card_eq_pow_finrank_elemAb hp hW.2
    have hrel : Nat.card (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) =
        (commCoverKernel G p).relIndex (commutator G) := rfl
    rw [commWidth, ← hrel, hcardW, Nat.log_pow hp.one_lt]
  by_contra hlt; push Not at hlt
  have hV_le2 : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) ≤ 2 := by omega
  have hW_le1 : Module.finrank (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) ≤ 1 := by
    by_cases h2 : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) = 2
    · let e := Module.finBasisOfFinrankEq (ZMod p) (Additive (G ⧸ frattini G)) h2
      let w₀ := β (e 0) (e 1)
      have htop_le : (⊤ : Submodule (ZMod p) _) ≤ Submodule.span (ZMod p) {w₀} := by
        rw [← hβ_span, Submodule.span_le]
        rintro _ ⟨u, v, rfl⟩
        have hu : u = e.repr u 0 • e 0 + e.repr u 1 • e 1 := by
          have := (e.sum_repr u).symm; rwa [Fin.sum_univ_two] at this
        have hv : v = e.repr v 0 • e 0 + e.repr v 1 • e 1 := by
          have := (e.sum_repr v).symm; rwa [Fin.sum_univ_two] at this
        have hskew : ∀ a b, β a b = -β b a := fun a b => by
          have h0 : β (a + b) (a + b) = 0 := hβ_alt (a + b)
          simp only [map_add, LinearMap.add_apply, hβ_alt, zero_add, add_zero] at h0
          exact eq_neg_of_add_eq_zero_right h0
        rw [hu, hv]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hβ_alt,
          smul_zero, zero_add, add_zero]
        rw [hskew (e 1) (e 0)]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span rfl))))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      have hspan_le1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({w₀} : Set _)) ≤ 1 := by
        simpa using finrank_span_le_card (R := ZMod p) ({w₀} : Set _)
      have htop_eq : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)))) =
          Module.finrank (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) :=
        finrank_top (ZMod p) _
      rw [← htop_eq]
      exact (Submodule.finrank_mono htop_le).trans hspan_le1
    · have hβ0 : ∀ u v, β u v = 0 := by
        intro u v
        by_cases h0 : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) = 0
        · haveI : Subsingleton (Additive (G ⧸ frattini G)) := Module.finrank_zero_iff.mp h0
          rw [Subsingleton.elim u v]; exact hβ_alt v
        · have h1 : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) = 1 := by omega
          let e := Module.finBasisOfFinrankEq (ZMod p) (Additive (G ⧸ frattini G)) h1
          have hu : u = e.repr u 0 • e 0 := by have := (e.sum_repr u).symm; rwa [Fin.sum_univ_one] at this
          have hv : v = e.repr v 0 • e 0 := by have := (e.sum_repr v).symm; rwa [Fin.sum_univ_one] at this
          rw [hu, hv, map_smul, map_smul, LinearMap.smul_apply, hβ_alt, smul_zero, smul_zero]
      have hspan0 : Submodule.span (ZMod p) {w | ∃ u v, β u v = w} = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]
        rintro _ ⟨u, v, rfl⟩; rw [hβ0]; exact Submodule.zero_mem _
      rw [hβ_span] at hspan0
      have : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)))) = 0 := by
        rw [hspan0, finrank_bot]
      rw [finrank_top] at this; omega
  rw [hW_finrank] at hW_le1; omega

/-- **Theorem 7(b) (Commutator-cover obstruction for subgroup-minimal `p`-group violators).**
    If `G` is a subgroup-minimal finite `p`-group violator, then `w(G) ≥ 2`, `d(G) ≥ 3`,
    `c(G) ≥ p` (assuming `PaajanenInput`), and `|G| ≥ p^{d(G) + w(G) + c(G) - 2} ≥ p^{p + 3}`. -/
theorem thm_commutator_cover_b (paajanen : PaajanenInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p G)
    (hmin : IsSubgroupMinimalViolator G) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Group.IsNilpotent G := hpg.isNilpotent
    2 ≤ commWidth G p ∧ 3 ≤ genRank G p ∧ p ≤ Group.nilpotencyClass G ∧
    p ^ (genRank G p + commWidth G p + Group.nilpotencyClass G - 2) ≤ Nat.card G ∧
    p ^ (p + 3) ≤ Nat.card G := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Group.IsNilpotent G := hpg.isNilpotent
  haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
  haveI : ((commCoverKernel G p).subgroupOf (commutator G)).Normal := Subgroup.normal_subgroupOf
  obtain ⟨G₁, G₂, G₃, G₄, hoff⟩ := hmin.1
  -- `G` is nonabelian (`G' ≠ ⊥`) since it has an offender!
  have hnonab : commutator G ≠ ⊥ := by
    intro hbot
    exact lem_quotient_commutator_not_le hoff (Or.inl (hbot ▸ bot_le))
  -- Setup `V` and `W` and the alternating bilinear map `β` from Theorem 7(a):
  let hV := quot_frattini_comm_and_exp hp hpg
  let hW := quot_commCoverKernel_comm_and_exp (G := G) p
  letI : CommGroup (G ⧸ frattini G) := { (inferInstance : Group _) with mul_comm := hV.1 }
  letI : CommGroup (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
    { (inferInstance : Group _) with mul_comm := hW.1 }
  letI : Module (ZMod p) (Additive (G ⧸ frattini G)) := elemAbModule hp hV.2
  letI : Module (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) :=
    elemAbModule hp hW.2
  obtain ⟨β, _, hβ_alt, hβ_span, hβ_off⟩ := thm_commutator_cover_a hp hpg
  have hW_finrank : Module.finrank (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) =
      commWidth G p := by
    have hcard := card_eq_pow_finrank_elemAb hp hW.2
    have hrel : Nat.card (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) =
        (commCoverKernel G p).relIndex (commutator G) := rfl
    rw [commWidth, ← hrel, hcard, Nat.log_pow hp.one_lt]
  have hV_finrank : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) = genRank G p := by
    have hcard := card_eq_pow_finrank_elemAb hp hV.2
    have hidx : Nat.card (G ⧸ frattini G) = (frattini G).index := rfl
    rw [genRank, ← hidx, hcard, Nat.log_pow hp.one_lt]
  -- Step 1: `w(G) ≥ 1` (if `w = 0`, then `G' ≤ N(G)`, so `lem_cover` with `K = ⊥` gives `G' ≤ ⊥`).
  have hw_ge1 : 1 ≤ commWidth G p := by
    by_contra h0; push Not at h0
    have hw0 : commWidth G p = 0 := by omega
    have hcard1 : Nat.card (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) = 1 := by
      rw [card_eq_pow_finrank_elemAb hp hW.2, hW_finrank, hw0, pow_zero]
    have hG'_le_N : commutator G ≤ commCoverKernel G p := by
      haveI : Subsingleton (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
        Finite.card_le_one_iff_subsingleton.mp (by omega)
      intro g hg
      have h1 : QuotientGroup.mk' ((commCoverKernel G p).subgroupOf (commutator G)) ⟨g, hg⟩ = 1 :=
        Subsingleton.elim _ _
      exact (QuotientGroup.eq_one_iff (⟨g, hg⟩ : commutator G)).mp h1
    have hbot : commutator G ≤ (⊥ : Subgroup G) :=
      lem_cover hp hpg (⊥ : Subgroup G) (hG'_le_N.trans le_sup_right)
    exact hnonab (le_bot_iff.mp hbot)
  -- Step 2: `w(G) ≥ 2` via the symplectic Lagrangian obstruction!
  have hw_ge2 : 2 ≤ commWidth G p := by
    by_contra hlt; push Not at hlt
    have hw1 : commWidth G p = 1 := by omega
    have hW1 : Module.finrank (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) = 1 :=
      hW_finrank.trans hw1
    -- Pick a linear equivalence `eW : Additive W ≃ₗ[ZMod p] ZMod p`:
    let eW : Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) ≃ₗ[ZMod p] ZMod p :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hW1, Module.finrank_self])
    -- Alternating bilinear form `B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p`:
    let B : Additive (G ⧸ frattini G) →ₗ[ZMod p] Additive (G ⧸ frattini G) →ₗ[ZMod p] ZMod p :=
      { toFun := fun u => eW.toLinearMap.comp (β u)
        map_add' := fun u₁ u₂ => by ext v; simp
        map_smul' := fun r u => by ext v; simp }
    have hB_alt : ∀ v, B v v = 0 := fun v => by
      change eW (β v v) = 0; rw [hβ_alt v, map_zero]
    have hB_skew : ∀ u v, B u v = -B v u := fun u v => by
      have h0 : B (u + v) (u + v) = 0 := hB_alt (u + v)
      simp only [map_add, LinearMap.add_apply, hB_alt, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    -- `B ≠ 0` since `β` spans `W` of dim 1:
    have hB_ne0 : ∃ u v, B u v ≠ 0 := by
      by_contra hall; push Not at hall
      have hβ0 : ∀ u v, β u v = 0 := fun u v => eW.injective (by rw [map_zero]; exact hall u v)
      have hspan0 : Submodule.span (ZMod p) {w | ∃ u v, β u v = w} = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]
        rintro _ ⟨u, v, rfl⟩; rw [hβ0]; exact Submodule.zero_mem _
      rw [hβ_span] at hspan0
      have : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)))) = 0 := by
        rw [hspan0, finrank_bot]
      rw [finrank_top, hW1] at this; omega
    -- Each `Uᵢ` is totally isotropic for `B` (since `span(β(Uᵢ, Uᵢ)) ≠ ⊤` in a 1-dim space ⇒ `= ⊥`)!
    have hnot := hβ_off hoff
    let π := QuotientGroup.mk' (frattini G)
    let U₁ := subgroupToSubmodule hp hV.2 (G₁.map π)
    let U₂ := subgroupToSubmodule hp hV.2 (G₂.map π)
    let U₃ := subgroupToSubmodule hp hV.2 (G₃.map π)
    have hiso_of : ∀ (U : Submodule (ZMod p) (Additive (G ⧸ frattini G))),
        Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ≠ ⊤ →
        ∀ u ∈ U, ∀ v ∈ U, B u v = 0 := by
      intro U hne u hu v hv
      by_contra hnz
      have hβnz : β u v ≠ 0 := fun h0 => hnz (by change eW (β u v) = 0; rw [h0, map_zero])
      have hS_ge1 : 1 ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w}) := by
        have hmem : β u v ∈ Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} :=
          Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
        haveI : Nontrivial (Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w}) :=
          ⟨⟨⟨β u v, hmem⟩, 0, fun h => hβnz (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      have hS_top : Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [hW1]; exact hS_ge1))
      exact hne hS_top
    have hiso1 := hiso_of U₁ hnot.1
    have hiso2 := hiso_of U₂ hnot.2.1
    have hiso3 := hiso_of U₃ hnot.2.2.1
    -- Quotient by `rad := LinearMap.ker B`:
    let rad := LinearMap.ker B
    let qR := rad.mkQ
    let Vbar := Additive (G ⧸ frattini G) ⧸ rad
    -- Descend `B` to `Bbar : Vbar →ₗ[ZMod p] Vbar →ₗ[ZMod p] ZMod p`:
    have hB_rad_right : ∀ u v, v ∈ rad → B u v = 0 := fun u v hv => by
      rw [hB_skew u v, LinearMap.mem_ker.mp hv, LinearMap.zero_apply, neg_zero]
    let Bbar_left : Additive (G ⧸ frattini G) →ₗ[ZMod p] (Vbar →ₗ[ZMod p] ZMod p) :=
      { toFun := fun u => rad.liftQ (B u) (fun v hv => hB_rad_right u v hv)
        map_add' := fun u₁ u₂ => by
          apply LinearMap.ext; intro x; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective rad x
          change B (u₁ + u₂) v = B u₁ v + B u₂ v; simp
        map_smul' := fun r u => by
          apply LinearMap.ext; intro x; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective rad x
          change B (r • u) v = r • B u v; simp }
    let Bbar : Vbar →ₗ[ZMod p] (Vbar →ₗ[ZMod p] ZMod p) :=
      rad.liftQ Bbar_left (fun u hu => by
        apply LinearMap.ext; intro x; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective rad x
        change B u v = 0; rw [LinearMap.mem_ker.mp hu]; rfl)
    have hBbar_nd : ∀ x : Vbar, (∀ y : Vbar, Bbar x y = 0) → x = 0 := by
      intro x hx
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective rad x
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [LinearMap.mem_ker]; ext v
      exact hx (qR v)
    have hVbar_pos : 0 < Module.finrank (ZMod p) Vbar := by
      obtain ⟨u, v, huv⟩ := hB_ne0
      haveI : Nontrivial Vbar := ⟨⟨qR u, 0, fun h => huv (by
        have hu : u ∈ rad := (Submodule.Quotient.mk_eq_zero rad).mp h
        rw [LinearMap.mem_ker.mp hu]; rfl)⟩⟩
      exact Module.finrank_pos
    -- Images `Ubar₁, Ubar₂, Ubar₃` in `Vbar` are totally isotropic, so `2 * dim Ubarᵢ ≤ dim Vbar`:
    have hiso_bar : ∀ (U : Submodule (ZMod p) (Additive (G ⧸ frattini G))),
        (∀ u ∈ U, ∀ v ∈ U, B u v = 0) →
        ∀ x ∈ U.map qR, ∀ y ∈ U.map qR, Bbar x y = 0 := by
      rintro U hiso _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact hiso u hu v hv
    have h2dim1 := two_mul_finrank_le_of_isotropic Bbar hBbar_nd (U₁.map qR) (hiso_bar U₁ hiso1)
    have h2dim2 := two_mul_finrank_le_of_isotropic Bbar hBbar_nd (U₂.map qR) (hiso_bar U₂ hiso2)
    have h2dim3 := two_mul_finrank_le_of_isotropic Bbar hBbar_nd (U₃.map qR) (hiso_bar U₃ hiso3)
    -- By Lemma 3(1), `G₁ ⊔ G₂ = ⊤` and `G₃ ⊔ (G₁ ⊓ G₂) = ⊤`!
    have hlm1 := lem_minimal_1 hmin hoff
    have hU12_sup : U₁.map qR ⊔ U₂.map qR = ⊤ := by
      have hsup : U₁ ⊔ U₂ = ⊤ := by
        rw [eq_top_iff]; intro v _
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul v)
        have hmem : g ∈ G₁ ⊔ G₂ := hlm1.2.1 ▸ Subgroup.mem_top g
        have hmap : π g ∈ (G₁ ⊔ G₂).map π := ⟨g, hmem, rfl⟩
        rw [Subgroup.map_sup] at hmap
        have : v ∈ subgroupToSubmodule hp hV.2 (G₁.map π ⊔ G₂.map π) := by
          change Additive.toMul v ∈ G₁.map π ⊔ G₂.map π; rwa [← hg]
        -- `subgroupToSubmodule (A ⊔ B) = subgroupToSubmodule A ⊔ subgroupToSubmodule B`:
        have hle_sup : subgroupToSubmodule hp hV.2 (G₁.map π ⊔ G₂.map π) ≤ U₁ ⊔ U₂ := by
          intro x hx
          rcases (mem_sup_iff_mul_of_normal_left (N := G₁.map π) (B := G₂.map π) (Additive.toMul x)).mp hx with
            ⟨a, ha, b, hb, hab⟩
          have hx_eq : x = Additive.ofMul a + Additive.ofMul b := by
            change Additive.ofMul (Additive.toMul x) = Additive.ofMul (a * b); rw [hab]
          rw [hx_eq]
          exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
        exact hle_sup this
      rw [← Submodule.map_sup, hsup, Submodule.map_top, Submodule.range_mkQ]
    -- `Ubar₁ ⊓ Ubar₂ = ⊥` from `dim(Ubar₁) + dim(Ubar₂) ≤ dim Vbar` and `Ubar₁ ⊔ Ubar₂ = ⊤`:
    have hU12_inf : U₁.map qR ⊓ U₂.map qR = ⊥ := by
      have hdim : Module.finrank (ZMod p) Vbar + Module.finrank (ZMod p) ↥(U₁.map qR ⊓ U₂.map qR) =
          Module.finrank (ZMod p) ↥(U₁.map qR) + Module.finrank (ZMod p) ↥(U₂.map qR) := by
        rw [← finrank_top (ZMod p) Vbar, ← hU12_sup]
        exact Submodule.finrank_sup_add_finrank_inf_eq (U₁.map qR) (U₂.map qR)
      have h1 : 2 * Module.finrank (ZMod p) ↥(U₁.map qR) ≤ Module.finrank (ZMod p) Vbar := h2dim1
      have h2 : 2 * Module.finrank (ZMod p) ↥(U₂.map qR) ≤ Module.finrank (ZMod p) Vbar := h2dim2
      exact Submodule.finrank_eq_zero.mp (by omega)
    -- Now `G₃ ⊔ (G₁ ⊓ G₂) = ⊤` projects to `Ubar₃ ⊔ (image of G₁ ⊓ G₂) = ⊤`,
    -- and `image of (G₁ ⊓ G₂) ≤ Ubar₁ ⊓ Ubar₂ = ⊥`, so `Ubar₃ = ⊤`!
    have hU3_top : U₃.map qR = ⊤ := by
      let U₁₂ := subgroupToSubmodule hp hV.2 ((G₁ ⊓ G₂).map π)
      have hU12_le : U₁₂ ≤ U₁ ⊓ U₂ := fun x hx =>
        ⟨Subgroup.map_mono (f := π) inf_le_left hx, Subgroup.map_mono (f := π) inf_le_right hx⟩
      have hU12_bar_bot : U₁₂.map qR = ⊥ := by
        rw [eq_bot_iff, ← hU12_inf]
        exact le_inf (Submodule.map_mono (hU12_le.trans inf_le_left))
          (Submodule.map_mono (hU12_le.trans inf_le_right))
      have hsup3 : U₃ ⊔ U₁₂ = ⊤ := by
        rw [eq_top_iff]; intro v _
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (frattini G) (Additive.toMul v)
        have hmem : g ∈ G₃ ⊔ (G₁ ⊓ G₂) := (sup_comm (G₁ ⊓ G₂) G₃ ▸ hlm1.1.1) ▸ Subgroup.mem_top g
        have hmap : π g ∈ (G₃ ⊔ (G₁ ⊓ G₂)).map π := ⟨g, hmem, rfl⟩
        rw [Subgroup.map_sup] at hmap
        rcases (mem_sup_iff_mul_of_normal_left (N := G₃.map π) (B := (G₁ ⊓ G₂).map π) (π g)).mp hmap with
          ⟨a, ha, b, hb, hab⟩
        have hv_eq : v = Additive.ofMul a + Additive.ofMul b := by
          have : Additive.toMul v = a * b := hg.symm.trans hab.symm
          change Additive.ofMul (Additive.toMul v) = Additive.ofMul (a * b); rw [this]
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
      calc U₃.map qR = U₃.map qR ⊔ ⊥ := (sup_bot_eq _).symm
        _ = U₃.map qR ⊔ U₁₂.map qR := by rw [hU12_bar_bot]
        _ = (U₃ ⊔ U₁₂).map qR := (Submodule.map_sup _ _ _).symm
        _ = (⊤ : Submodule _ _).map qR := by rw [hsup3]
        _ = ⊤ := by rw [Submodule.map_top, Submodule.range_mkQ]
    rw [hU3_top, finrank_top] at h2dim3
    omega
  -- Step 3: `d(G) ≥ 3`!
  have hd_ge3 : 3 ≤ genRank G p := three_le_genRank_of_two_le_commWidth hp hpg hw_ge2
  -- Step 4: `c(G) ≥ p` by Paajanen's theorem!
  have hc_ge_p : p ≤ Group.nilpotencyClass G := by
    by_contra hlt; push Not at hlt
    exact hoff (paajanen.ingleton_of_class_lt_prime hpg hlt G₁ G₂ G₃ G₄)
  -- Step 5: Order lower bounds!
  have hord := pgroup_card_ge_pow_rank_width_class hp hpg hnonab
  have hord2 : p ^ (p + 3) ≤ Nat.card G :=
    (Nat.pow_le_pow_right hp.pos (by omega : p + 3 ≤ genRank G p + commWidth G p + Group.nilpotencyClass G - 2)).trans hord
  exact ⟨hw_ge2, hd_ge3, hc_ge_p, hord, hord2⟩

/-- **Theorem 7(b) (Equivalent criterion):** a finite `p`-group `G` satisfies the group Ingleton
    inequality if every subgroup `H ≤ G` with `c(H) ≥ p` has `w(H) ≤ 1`. -/
theorem thm_commutator_cover_b_equiv (paajanen : PaajanenInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p G)
    (hcrit : ∀ H : Subgroup G, haveI : Fact p.Prime := ⟨hp⟩
      haveI : Group.IsNilpotent H := (hpg.to_subgroup H).isNilpotent
      p ≤ Group.nilpotencyClass H → commWidth H p ≤ 1) :
    GroupSatisfiesIngleton G := by
  by_contra hviol
  -- By strong induction on `|H|`, find a subgroup-minimal violator `H ≤ G`:
  have hex_min : ∀ n : ℕ, ∀ H : Subgroup G, Nat.card ↥H = n → IsIngletonViolator H →
      ∃ K : Subgroup G, K ≤ H ∧ IsSubgroupMinimalViolator K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hcard hH
      by_cases hmin : ∀ L : Subgroup H, L < ⊤ → ¬ IsIngletonViolator L
      · exact ⟨H, le_rfl, hH, hmin⟩
      · push Not at hmin
        obtain ⟨L, hL_lt, hL_viol⟩ := hmin
        let K : Subgroup G := L.map H.subtype
        have hK_le : K ≤ H := Subgroup.map_le_iff_le_comap.mpr (fun x _ => x.2)
        let fKL : L →* K :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        let eKL : L ≃* K := MulEquiv.ofBijective fKL
          ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : K => z.1) h)),
           fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
        have hK_viol : IsIngletonViolator K := (isIngletonViolator_of_mulEquiv eKL).mp hL_viol
        have hK_card : Nat.card ↥K < n := by
          have hidx_gt1 : 1 < L.index := by
            have h1 : L.index ≠ 1 := fun h => hL_lt.ne (Subgroup.index_eq_one.mp h)
            have hpos : 0 < L.index := Subgroup.index_pos (H := L)
            omega
          have hmul := Subgroup.index_mul_card L
          rw [hcard] at hmul
          have hcardL : Nat.card ↥L = Nat.card ↥K := Nat.card_congr eKL.toEquiv
          rw [hcardL] at hmul
          nlinarith [Nat.card_pos (α := K)]
        obtain ⟨M, hMK, hMmin⟩ := ih (Nat.card ↥K) hK_card K rfl hK_viol
        exact ⟨M, hMK.trans hK_le, hMmin⟩
  have htop_viol : IsIngletonViolator (⊤ : Subgroup G) := by
    rw [isIngletonViolator_of_mulEquiv Subgroup.topEquiv]
    unfold GroupSatisfiesIngleton at hviol; push Not at hviol
    exact hviol
  obtain ⟨K, _, hKmin⟩ := hex_min (Nat.card ↥(⊤ : Subgroup G)) ⊤ rfl htop_viol
  have ⟨hw2, _, hc_p, _, _⟩ := thm_commutator_cover_b paajanen hp (hpg.to_subgroup K) hKmin
  have hw1 := hcrit K hc_p
  omega

/-- **Theorem 7(c) (Order `p^{p+2}` bound for finite `p`-groups).**
    Every finite `p`-group of order at most `p^{p+2}` satisfies the group Ingleton inequality. -/
theorem thm_commutator_cover_c (paajanen : PaajanenInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p G)
    (hcard : Nat.card G ≤ p ^ (p + 2)) :
    GroupSatisfiesIngleton G := by
  refine thm_commutator_cover_b_equiv paajanen hp hpg (fun H hc => ?_)
  by_contra hw2; push Not at hw2
  -- Actually, if `H` is a subgroup with `c(H) ≥ p` and `w(H) ≥ 2`, then `d(H) ≥ 3` (since `w ≥ 2` forces `d ≥ 3`!),
  -- so `|H| ≥ p^(3 + 2 + p - 2) = p^(p + 3) > p^(p + 2) ≥ |G| ≥ |H|`, contradiction!
  -- Wait: we can prove `|G| ≤ p^(p+2) → GroupSatisfiesIngleton G` even MORE directly from `thm_commutator_cover_b`!
  -- Wait: let's just prove `GroupSatisfiesIngleton G` directly without `hcrit`!
  exfalso
  -- Actually let's use the exact same `hex_min` or prove `d(H) ≥ 3` from `w(H) ≥ 2`!
  -- Even better: `p^(d + w + c - 2) ≤ |H| ≤ |G| ≤ p^(p + 2)`, so we just need `3 ≤ genRank H p` from `2 ≤ commWidth H p`!
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Group.IsNilpotent H := (hpg.to_subgroup H).isNilpotent
  have hHpg := hpg.to_subgroup H
  have hnonab : commutator H ≠ ⊥ := by
    intro hbot
    have hc1 : Group.nilpotencyClass H ≤ 1 :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (by rwa [Subgroup.top_lowerCentralSeries_one])
    have := hp.two_le; omega
  have hH_le : Nat.card ↥H ≤ p ^ (p + 2) := (Subgroup.card_le_card_group H).trans hcard
  have hord := pgroup_card_ge_pow_rank_width_class hp hHpg hnonab
  have hd3 : 3 ≤ genRank H p := three_le_genRank_of_two_le_commWidth hp hHpg hw2
  have hpow_le : p ^ (p + 3) ≤ p ^ (p + 2) :=
    (Nat.pow_le_pow_right hp.pos (by omega : p + 3 ≤ genRank H p + commWidth H p + Group.nilpotencyClass H - 2)).trans
      (hord.trans hH_le)
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  omega

/-- **Theorem 7(c) (Nilpotent Sylow corollary):** every finite nilpotent group whose Sylow
    `p`-subgroups each have order at most `p^{p+2}` satisfies the group Ingleton inequality. -/
theorem thm_commutator_cover_c_nilpotent (paajanen : PaajanenInput)
    {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (hSyl : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), Nat.card ↥P ≤ p ^ (p + 2)) :
    GroupSatisfiesIngleton G :=
  groupSatisfiesIngleton_of_nilpotent_sylow (fun p _ P =>
    thm_commutator_cover_c paajanen (Fact.out : p.Prime) P.isPGroup (hSyl p P))

/-- **Theorem 7(c) (`M × A` corollary):** for every finite `p`-group `M` of order at most
    `p^{p+2}` and every finite abelian group `A`, the direct product `M × A` satisfies the
    group Ingleton inequality. -/
theorem thm_commutator_cover_c_prod_abelian (paajanen : PaajanenInput)
    {M A : Type} [Group M] [Finite M] [CommGroup A] [Finite A] {p : ℕ}
    (hp : p.Prime) (hMpg : IsPGroup p M) (hMcard : Nat.card M ≤ p ^ (p + 2)) :
    GroupSatisfiesIngleton (M × A) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Group.IsNilpotent M := hMpg.isNilpotent
  haveI : Group.IsNilpotent A := inferInstance
  haveI : Group.IsNilpotent (M × A) := inferInstance
  -- By Sylow factorization, check every Sylow `q`-subgroup `Q` of `M × A`!
  refine groupSatisfiesIngleton_of_nilpotent_sylow (fun q _ Q => ?_)
  by_cases hqp : q = p
  · subst q
    -- `Q` is a `p`-group inside `M × A`. Apply `thm_commutator_cover_b_equiv` to `Q`!
    refine thm_commutator_cover_b_equiv paajanen hp Q.isPGroup (fun H hc => ?_)
    -- Project `H` to `M` via `pr : H →* M` (`(m, a) ↦ m`), with image `H_M ≤ M`!
    let pr : H →* M := (MonoidHom.fst M A).comp (Q.toSubgroup.subtype.comp H.subtype)
    let H_M : Subgroup M := pr.range
    -- Commutator identity: since `A` is abelian, for any `x, y ∈ H`, `⁅x, y⁆.1.2 = 1`!
    -- Even better: `pr` induces a surjective hom `H →* H_M` whose kernel is central in `H` (`ker pr ≤ center H`)!
    have hker_cent : pr.ker ≤ Subgroup.center H := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · have hx1 : x.1.1.1 = 1 := hx
        change y.1.1.1 * x.1.1.1 = x.1.1.1 * y.1.1.1
        rw [hx1, mul_one, one_mul]
      · exact mul_comm _ _
    -- Therefore, for every `k ≥ 1`, `pr` maps `lowerCentralSeries ⊤ k` isomorphically onto `lowerCentralSeries ⊤ k` of `H_M`!
    let pr' : H →* H_M := pr.rangeRestrict
    have hpr'_surj : Function.Surjective pr' := pr.rangeRestrict_surjective
    have hmap_lcs : ∀ k : ℕ, ((⊤ : Subgroup H).lowerCentralSeries k).map pr' =
        (⊤ : Subgroup H_M).lowerCentralSeries k := by
      intro k
      induction k with
      | zero =>
        change (⊤ : Subgroup H).map pr' = ⊤
        rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr hpr'_surj]
      | succ m ih =>
        change Subgroup.map pr' ⁅(⊤ : Subgroup H).lowerCentralSeries m, ⊤⁆ =
          ⁅(⊤ : Subgroup H_M).lowerCentralSeries m, ⊤⁆
        apply le_antisymm
        · rw [Subgroup.map_le_iff_le_comap]
          exact Subgroup.commutator_le.mpr (fun a ha b _ => by
            change pr' ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup H_M).lowerCentralSeries m, (⊤ : Subgroup H_M)⁆
            have : pr' ⁅a, b⁆ = ⁅pr' a, pr' b⁆ := by simp [commutatorElement_def]
            rw [this]
            exact Subgroup.commutator_mem_commutator (ih ▸ ⟨a, ha, rfl⟩) (Subgroup.mem_top _))
        · exact Subgroup.commutator_le.mpr (fun a ha b _ => by
            obtain ⟨x, hx, rfl⟩ := ih ▸ ha
            obtain ⟨y, rfl⟩ := hpr'_surj b
            exact ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y),
              by simp [commutatorElement_def]⟩)
    -- `pr'` is INJECTIVE on `commutator H` (since any `z ∈ commutator H` has second coordinate `1` in `A`)!
    have hcomm_snd : ∀ z : H, z ∈ commutator H → z.1.1.2 = 1 := by
      intro z hz
      let K2 : Subgroup H :=
        { carrier := {x : H | x.1.1.2 = 1}
          one_mem' := rfl
          mul_mem' := fun {a b} ha hb => by change a.1.1.2 * b.1.1.2 = 1; rw [ha, hb, mul_one]
          inv_mem' := fun {a} ha => by change a.1.1.2⁻¹ = 1; rw [ha, inv_one] }
      have hle : commutator H ≤ K2 := Subgroup.commutator_le.mpr (fun a _ b _ => by
        change a.1.1.2 * b.1.1.2 * a.1.1.2⁻¹ * b.1.1.2⁻¹ = 1
        rw [mul_comm a.1.1.2 b.1.1.2]; group)
      exact hle hz
    have hpr'_inj_comm : ∀ x ∈ commutator H, ∀ y ∈ commutator H, pr' x = pr' y → x = y := by
      intro x hx y hy hxy
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact congrArg Subtype.val hxy
      · rw [hcomm_snd x hx, hcomm_snd y hy]
    -- Hence `c(H_M) = c(H)` (for `c(H) ≥ 2`) and `w(H_M) = w(H)`!
    haveI : Group.IsNilpotent H := (Q.isPGroup.to_subgroup H).isNilpotent
    haveI : Group.IsNilpotent H_M := (hMpg.to_subgroup H_M).isNilpotent
    have hc_eq : Group.nilpotencyClass H_M = Group.nilpotencyClass H := by
      apply le_antisymm
      · apply Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
        rw [← hmap_lcs, Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr le_rfl,
          Subgroup.map_bot]
      · apply Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
        have hbot_HM : (⊤ : Subgroup H_M).lowerCentralSeries (Group.nilpotencyClass H_M) = ⊥ :=
          Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr le_rfl
        rw [← hmap_lcs] at hbot_HM
        -- If `c(H_M) = 0`, `H_M = ⊥` so `H` is abelian and `c(H) ≤ 1 < p`, contradicting `hc`!
        have hcM_pos : 1 ≤ Group.nilpotencyClass H_M := by
          by_contra h0; push Not at h0
          have hcM0 : Group.nilpotencyClass H_M = 0 := by omega
          have hHM_bot : (⊤ : Subgroup H_M) = ⊥ := by
            have := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcM0.le
            exact this
          have hcomm_bot : commutator H = ⊥ := by
            rw [eq_bot_iff]; intro x hx
            exact hpr'_inj_comm x hx 1 (commutator H).one_mem (by
              have : pr' x ∈ (⊥ : Subgroup H_M) := hHM_bot ▸ Subgroup.mem_top _
              exact Subgroup.mem_bot.mp this)
          have hc1 : Group.nilpotencyClass H ≤ 1 :=
            Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
              (by rwa [Subgroup.top_lowerCentralSeries_one])
          have := hp.two_le; omega
        rw [eq_bot_iff]; intro x hx
        have hx_comm : x ∈ commutator H := by
          rw [← Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.lowerCentralSeries_antitone _ hcM_pos hx
        have hprx : pr' x = 1 := Subgroup.mem_bot.mp (hbot_HM ▸ ⟨x, hx, rfl⟩)
        exact hpr'_inj_comm x hx_comm 1 (commutator H).one_mem (by rw [hprx, map_one])
    have hw_eq : commWidth H p = commWidth H_M p := by
      -- `pr'` restricts to an isomorphism `commutator H ≃* commutator H_M` mapping `commCoverKernel H p` onto `commCoverKernel H_M p`!
      have hcomm_map : (commutator H).map pr' = commutator H_M := by
        have := hmap_lcs 1
        rwa [Subgroup.top_lowerCentralSeries_one, Subgroup.top_lowerCentralSeries_one] at this
      have hcov_map : (commCoverKernel H p).map pr' = commCoverKernel H_M p := by
        rw [commCoverKernel, commCoverKernel, Subgroup.map_sup, hmap_lcs 2]
        congr 1
        rw [powSubgroup, powSubgroup, MonoidHom.map_closure]
        apply le_antisymm
        · rw [Subgroup.closure_le]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact Subgroup.subset_closure ⟨pr' x, hcomm_map ▸ ⟨x, hx, rfl⟩, map_pow pr' x p⟩
        · rw [Subgroup.closure_le]; rintro _ ⟨y, hy, rfl⟩
          obtain ⟨x, hx, rfl⟩ := hcomm_map ▸ hy
          exact Subgroup.subset_closure ⟨x ^ p, ⟨x, hx, rfl⟩, map_pow pr' x p⟩
      -- Since `pr'` is injective on `commutator H`, `|commutator H| = |commutator H_M|` and `|N(H)| = |N(H_M)|`,
      -- so their relative indices are equal!
      have hcard_comm : Nat.card ↥(commutator H) = Nat.card ↥(commutator H_M) :=
        Nat.card_congr (Equiv.ofBijective (fun x : commutator H => ⟨pr' x.1, hcomm_map ▸ ⟨x.1, x.2, rfl⟩⟩)
          ⟨fun a b h => Subtype.ext (hpr'_inj_comm a.1 a.2 b.1 b.2 (congrArg Subtype.val h)),
           fun ⟨y, hy⟩ => by obtain ⟨x, hx, rfl⟩ := hcomm_map ▸ hy; exact ⟨⟨x, hx⟩, rfl⟩⟩)
      have hcard_N : Nat.card ↥(commCoverKernel H p) = Nat.card ↥(commCoverKernel H_M p) :=
        Nat.card_congr (Equiv.ofBijective
          (fun x : commCoverKernel H p => ⟨pr' x.1, hcov_map ▸ ⟨x.1, x.2, rfl⟩⟩)
          ⟨fun a b h => Subtype.ext (hpr'_inj_comm a.1 (commCoverKernel_le_commutator p a.2)
              b.1 (commCoverKernel_le_commutator p b.2) (congrArg Subtype.val h)),
           fun ⟨y, hy⟩ => by obtain ⟨x, hx, rfl⟩ := hcov_map ▸ hy; exact ⟨⟨x, hx⟩, rfl⟩⟩)
      have hrel_eq : (commCoverKernel H p).relIndex (commutator H) =
          (commCoverKernel H_M p).relIndex (commutator H_M) := by
        have h1 := Subgroup.index_mul_card ((commCoverKernel H p).subgroupOf (commutator H))
        have h2 := Subgroup.index_mul_card ((commCoverKernel H_M p).subgroupOf (commutator H_M))
        have hc1 : Nat.card ↥((commCoverKernel H p).subgroupOf (commutator H)) = Nat.card ↥(commCoverKernel H p) :=
          Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, commCoverKernel_le_commutator p x.2⟩, x.2⟩,
            fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        have hc2 : Nat.card ↥((commCoverKernel H_M p).subgroupOf (commutator H_M)) = Nat.card ↥(commCoverKernel H_M p) :=
          Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, commCoverKernel_le_commutator p x.2⟩, x.2⟩,
            fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        rw [hc1] at h1; rw [hc2, ← hcard_N, ← hcard_comm] at h2
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
      rw [commWidth, commWidth, hrel_eq]
    -- Now `H_M ≤ M` has `|H_M| ≤ p^(p+2)` and `c(H_M) = c(H) ≥ p`, so `w(H_M) ≤ 1`!
    rw [hw_eq]
    by_contra hw2; push Not at hw2
    have hHM_card : Nat.card ↥H_M ≤ p ^ (p + 2) := (Subgroup.card_le_card_group H_M).trans hMcard
    have hHM_pg := hMpg.to_subgroup H_M
    have hHM_nonab : commutator H_M ≠ ⊥ := by
      intro hbot
      have hc1 : Group.nilpotencyClass H_M ≤ 1 :=
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (by rwa [Subgroup.top_lowerCentralSeries_one])
      have := hp.two_le; omega
    have hord := pgroup_card_ge_pow_rank_width_class hp hHM_pg hHM_nonab
    have hd3 : 3 ≤ genRank H_M p := three_le_genRank_of_two_le_commWidth hp hHM_pg hw2
    have hpow_le : p ^ (p + 3) ≤ p ^ (p + 2) :=
      (Nat.pow_le_pow_right hp.pos (by omega : p + 3 ≤ genRank H_M p + commWidth H_M p + Group.nilpotencyClass H_M - 2)).trans
        (hord.trans hHM_card)
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
    omega
  · -- `q ≠ p`: every element of `Q` has first coordinate `1` in `M` (coprime orders!), so `Q` is abelian!
    have hQ_ab : ∀ x y : Q, x * y = y * x := by
      intro x y
      have hx1 : x.1.1 = 1 := by
        obtain ⟨k, hk⟩ := hMpg x.1.1
        obtain ⟨m, hm⟩ := Q.isPGroup x
        have h1 : orderOf x.1.1 ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
        have h2 : orderOf x.1.1 ∣ q ^ m := orderOf_dvd_of_pow_eq_one (congrArg (fun z : Q => z.1.1) hm)
        have hcop : Nat.Coprime (p ^ k) (q ^ m) :=
          ((Nat.coprime_primes hp (Fact.out : q.Prime)).mpr (Ne.symm hqp)).pow k m
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
      have hy1 : y.1.1 = 1 := by
        obtain ⟨k, hk⟩ := hMpg y.1.1
        obtain ⟨m, hm⟩ := Q.isPGroup y
        have h1 : orderOf y.1.1 ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
        have h2 : orderOf y.1.1 ∣ q ^ m := orderOf_dvd_of_pow_eq_one (congrArg (fun z : Q => z.1.1) hm)
        have hcop : Nat.Coprime (p ^ k) (q ^ m) :=
          ((Nat.coprime_primes hp (Fact.out : q.Prime)).mpr (Ne.symm hqp)).pow k m
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
      apply Subtype.ext; apply Prod.ext
      · change x.1.1 * y.1.1 = y.1.1 * x.1.1; rw [hx1, hy1]
      · exact mul_comm _ _
    intro G₁ G₂ G₃ G₄
    haveI : G₂.Normal := ⟨fun x hx g => by rw [hQ_ab g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
    exact satisfiesGroupIngleton_of_normal_right G₁ G₂ G₃ G₄

/-- Helper: in any group of nilpotency class `≤ 2` (i.e., `γ₃(G) = ⊥`),
    `(x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n.choose 2)`. -/
private lemma mul_pow_class2 {G : Type*} [Group G]
    (hγ3 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n.choose 2) := by
  have hcent : ∀ a b c : G, ⁅a, b⁆ * c = c * ⁅a, b⁆ := by
    intro a b c
    have hmem : ⁅⁅a, b⁆, c⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
      change ⁅⁅a, b⁆, c⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
        (Subgroup.mem_top c)
    rw [hγ3, Subgroup.mem_bot, commutatorElement_def] at hmem
    calc ⁅a, b⁆ * c = (⁅a, b⁆ * c * ⁅a, b⁆⁻¹ * c⁻¹) * (c * ⁅a, b⁆) := by group
      _ = 1 * (c * ⁅a, b⁆) := by rw [hmem]
      _ = c * ⁅a, b⁆ := one_mul _
  have hpow_cent : ∀ (m : ℕ) (c : G), ⁅y, x⁆ ^ m * c = c * ⁅y, x⁆ ^ m := by
    intro m c
    induction m with
    | zero => simp
    | succ r ihr => rw [pow_succ, mul_assoc, hcent y x c, ← mul_assoc, ihr, mul_assoc]
  have hswap : ∀ k : ℕ, y ^ k * x = x * y ^ k * ⁅y, x⁆ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 : y * x = x * y * ⁅y, x⁆ := by
        have h2 : y * x = ⁅y, x⁆ * (x * y) := by simp [commutatorElement_def]
        rw [h2, hcent y x (x * y)]
      calc y ^ (m + 1) * x = y ^ m * (y * x) := by rw [pow_succ, mul_assoc]
        _ = y ^ m * (x * y * ⁅y, x⁆) := by rw [h1]
        _ = (y ^ m * x) * y * ⁅y, x⁆ := by group
        _ = (x * y ^ m * ⁅y, x⁆ ^ m) * y * ⁅y, x⁆ := by rw [ih]
        _ = x * y ^ m * (⁅y, x⁆ ^ m * y) * ⁅y, x⁆ := by group
        _ = x * y ^ m * (y * ⁅y, x⁆ ^ m) * ⁅y, x⁆ := by rw [hpow_cent m y]
        _ = x * y ^ (m + 1) * ⁅y, x⁆ ^ (m + 1) := by rw [pow_succ, pow_succ]; group
  induction n with
  | zero => simp
  | succ k ih =>
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc (x * y) ^ (k + 1) = (x * y) ^ k * (x * y) := pow_succ _ _
      _ = x ^ k * y ^ k * ⁅y, x⁆ ^ (k.choose 2) * (x * y) := by rw [ih]
      _ = x ^ k * y ^ k * ((x * y) * ⁅y, x⁆ ^ (k.choose 2)) := by
          rw [mul_assoc (x ^ k * y ^ k), hpow_cent (k.choose 2) (x * y)]
      _ = x ^ k * (y ^ k * x) * y * ⁅y, x⁆ ^ (k.choose 2) := by group
      _ = x ^ k * (x * y ^ k * ⁅y, x⁆ ^ k) * y * ⁅y, x⁆ ^ (k.choose 2) := by rw [hswap k]
      _ = x ^ (k + 1) * y ^ k * (⁅y, x⁆ ^ k * y) * ⁅y, x⁆ ^ (k.choose 2) := by rw [pow_succ]; group
      _ = x ^ (k + 1) * y ^ k * (y * ⁅y, x⁆ ^ k) * ⁅y, x⁆ ^ (k.choose 2) := by rw [hpow_cent k y]
      _ = x ^ (k + 1) * y ^ (k + 1) * ⁅y, x⁆ ^ ((k + 1).choose 2) := by
          rw [hch, pow_add, pow_succ y k]; group

set_option maxHeartbeats 800000 in

/-- **Theorem 7(d) (First open order `p^{p+3}` for odd `p`).**
    If `p` is odd and `G` is a finite `p`-group of order `p^{p+3}` containing an offender, then:
    - `G` is a minimal violator with `d(G) = 3`, `w(G) = 2`, `c(G) = p`, `Φ(G) = G'`,
      `|G ⧸ G'| = p^3`, `|G' ⧸ γ₃(G)| = p^2`, `(G')^p ≤ γ₃(G)`, and
      `[γ_{j+1}(G) : γ_{j+2}(G)] = p` for `2 ≤ j < p` (i.e., `3 ≤ k ≤ p` in 1-indexed notation);
    - For every offender `(G₁, G₂, G₃, G₄)`, `R = p`, `G₃₄ ≤ Φ(G)`, the four images `Uᵢ` in
      `V = G/Φ(G)` are distinct planes with zero triple intersections;
    - Letting `P : V →ₗ[𝔽_p] W` be the linear `p`-power map `xΦ(G) ↦ x^p γ₃(G)`, at least three
      of the four planes `Uᵢ` satisfy `finrank (span(β(Uᵢ, Uᵢ)) ⊔ Uᵢ.map P) ≤ 1`. -/
theorem thm_commutator_cover_d (paajanen : PaajanenInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hpg : IsPGroup p G) (hcard : Nat.card G = p ^ (p + 3)) (hviol : IsIngletonViolator G) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Group.IsNilpotent G := hpg.isNilpotent
    haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
    haveI : ((commCoverKernel G p).subgroupOf (commutator G)).Normal := Subgroup.normal_subgroupOf
    let hV := quot_frattini_comm_and_exp hp hpg
    let hW := quot_commCoverKernel_comm_and_exp (G := G) p
    letI : CommGroup (G ⧸ frattini G) := { (inferInstance : Group _) with mul_comm := hV.1 }
    letI : CommGroup (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
      { (inferInstance : Group _) with mul_comm := hW.1 }
    letI : Module (ZMod p) (Additive (G ⧸ frattini G)) := elemAbModule hp hV.2
    letI : Module (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) :=
      elemAbModule hp hW.2
    IsMinimalViolator G ∧
    genRank G p = 3 ∧ commWidth G p = 2 ∧ Group.nilpotencyClass G = p ∧
    frattini G = commutator G ∧
    Nat.card (G ⧸ commutator G) = p ^ 3 ∧
    ((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) = p ^ 2 ∧
    powSubgroup (commutator G) p ≤ (⊤ : Subgroup G).lowerCentralSeries 2 ∧
    (∀ j : ℕ, 2 ≤ j → j < p →
      ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) = p) ∧
    ∃ (β : Additive (G ⧸ frattini G) →ₗ[ZMod p]
           Additive (G ⧸ frattini G) →ₗ[ZMod p]
           Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)))
      (P : Additive (G ⧸ frattini G) →ₗ[ZMod p]
           Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))),
      (∀ x y : G,
        β (Additive.ofMul (QuotientGroup.mk' (frattini G) x))
          (Additive.ofMul (QuotientGroup.mk' (frattini G) y)) =
        Additive.ofMul (QuotientGroup.mk' ((commCoverKernel G p).subgroupOf (commutator G))
          ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩)) ∧
      (∀ (x : G) (hxp : x ^ p ∈ commutator G),
        P (Additive.ofMul (QuotientGroup.mk' (frattini G) x)) =
        Additive.ofMul (QuotientGroup.mk' ((commCoverKernel G p).subgroupOf (commutator G))
          ⟨x ^ p, hxp⟩)) ∧
      (∀ {G₁ G₂ G₃ G₄ : Subgroup G}, IsIngletonOffender G₁ G₂ G₃ G₄ →
        let π := QuotientGroup.mk' (frattini G)
        let U₁ := subgroupToSubmodule hp hV.2 (G₁.map π)
        let U₂ := subgroupToSubmodule hp hV.2 (G₂.map π)
        let U₃ := subgroupToSubmodule hp hV.2 (G₃.map π)
        let U₄ := subgroupToSubmodule hp hV.2 (G₄.map π)
        let cond := fun U : Submodule (ZMod p) (Additive (G ⧸ frattini G)) =>
          Module.finrank (ZMod p)
            ↥(Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ⊔ U.map P) ≤ 1
        ingletonRatio G₁ G₂ G₃ G₄ = (p : ℚ) ∧
        G₃ ⊓ G₄ ≤ frattini G ∧
        (Module.finrank (ZMod p) U₁ = 2 ∧ Module.finrank (ZMod p) U₂ = 2 ∧
         Module.finrank (ZMod p) U₃ = 2 ∧ Module.finrank (ZMod p) U₄ = 2) ∧
        (U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₁ ≠ U₄ ∧ U₂ ≠ U₃ ∧ U₂ ≠ U₄ ∧ U₃ ≠ U₄) ∧
        (U₁ ⊓ U₂ ⊓ U₃ = ⊥ ∧ U₁ ⊓ U₂ ⊓ U₄ = ⊥ ∧ U₁ ⊓ U₃ ⊓ U₄ = ⊥ ∧ U₂ ⊓ U₃ ⊓ U₄ = ⊥) ∧
        ((cond U₁ ∧ cond U₂ ∧ cond U₃) ∨ (cond U₁ ∧ cond U₂ ∧ cond U₄) ∨
         (cond U₁ ∧ cond U₃ ∧ cond U₄) ∨ (cond U₂ ∧ cond U₃ ∧ cond U₄))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Group.IsNilpotent G := hpg.isNilpotent
  haveI : (commCoverKernel G p).Normal := commCoverKernel_normal p
  haveI : ((commCoverKernel G p).subgroupOf (commutator G)).Normal := Subgroup.normal_subgroupOf
  let hV := quot_frattini_comm_and_exp hp hpg
  let hW := quot_commCoverKernel_comm_and_exp (G := G) p
  letI : CommGroup (G ⧸ frattini G) := { (inferInstance : Group _) with mul_comm := hV.1 }
  letI : CommGroup (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
    { (inferInstance : Group _) with mul_comm := hW.1 }
  letI : Module (ZMod p) (Additive (G ⧸ frattini G)) := elemAbModule hp hV.2
  letI : Module (ZMod p) (Additive (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G))) :=
    elemAbModule hp hW.2
  -- Step 1: `G` is a minimal violator (`IsMinimalViolator G`), because every proper subgroup and
  -- proper quotient is a finite `p`-group of order `≤ p^{p+2}`!
  have hmin : IsMinimalViolator G := by
    refine ⟨⟨hviol, ?_⟩, ?_⟩
    · intro H hH_lt hH_viol
      have hH_card : Nat.card ↥H ≤ p ^ (p + 2) := by
        obtain ⟨k, hk⟩ := (hpg.to_subgroup H).exists_card_eq
        have hlt : Nat.card ↥H < p ^ (p + 3) := by
          have hidx_gt1 : 1 < H.index := by
            have h1 : H.index ≠ 1 := fun h => hH_lt.ne (Subgroup.index_eq_one.mp h)
            have hpos : 0 < H.index := Subgroup.index_pos (H := H)
            omega
          have hmul := Subgroup.index_mul_card H
          rw [hcard] at hmul; nlinarith [Nat.card_pos (α := H)]
        rw [hk] at hlt ⊢
        have hk_lt : k < p + 3 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
        exact Nat.pow_le_pow_right hp.pos (by omega)
      rcases hH_viol with ⟨H₁, H₂, H₃, H₄, hH⟩
      exact hH (thm_commutator_cover_c paajanen hp (hpg.to_subgroup H) hH_card H₁ H₂ H₃ H₄)
    · intro N _ hN_ne hN_viol
      have hQpg : IsPGroup p (G ⧸ N) :=
        hpg.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      have hQ_card : Nat.card (G ⧸ N) ≤ p ^ (p + 2) := by
        obtain ⟨k, hk⟩ := hQpg.exists_card_eq
        have hN_gt1 : 1 < Nat.card ↥N := by
          by_contra hle; push Not at hle
          haveI : Subsingleton ↥N := Finite.card_le_one_iff_subsingleton.mp hle
          apply hN_ne; rw [eq_bot_iff]; intro x hx
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1)
        have hlt : Nat.card (G ⧸ N) < p ^ (p + 3) := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          rw [hcard] at hmul; nlinarith [Nat.card_pos (α := G ⧸ N)]
        rw [hk] at hlt ⊢
        have hk_lt : k < p + 3 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
        exact Nat.pow_le_pow_right hp.pos (by omega)
      rcases hN_viol with ⟨H₁, H₂, H₃, H₄, hH⟩
      exact hH (thm_commutator_cover_c paajanen hp hQpg hQ_card H₁ H₂ H₃ H₄)
  -- Step 2: Tightness in Theorem 7(b) gives `d = 3`, `w = 2`, `c = p`, `Φ = G'`, `(G')^p ≤ γ₃`, and `[γ_j : γ_{j+1}] = p`!
  have ⟨hw2, hd3, hcp, hord, _⟩ := thm_commutator_cover_b paajanen hp hpg hmin.1
  rw [hcard] at hord
  have hsum_le : genRank G p + commWidth G p + Group.nilpotencyClass G - 2 ≤ p + 3 :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp hord
  have hd_eq : genRank G p = 3 := by omega
  have hw_eq : commWidth G p = 2 := by omega
  have hc_eq : Group.nilpotencyClass G = p := by omega
  -- Exact factor sizes: `[G : Φ] = p^3 ≤ [G : G']`, `[G' : N] = p^2 ≤ [G' : γ₃]`, `|γ₃| ≥ p^(p-2)`,
  -- and their product is `|G| = p^(p+3)`, forcing EVERY inequality to be an EQUALITY!
  have hΦ_idx : (frattini G).index = p ^ 3 := by
    have hpgQ : IsPGroup p (G ⧸ frattini G) :=
      hpg.of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    obtain ⟨k, hk⟩ := hpgQ.exists_card_eq
    have hidx : (frattini G).index = p ^ k := hk
    have hk3 : k = 3 := by rw [← hd_eq, genRank, hidx, Nat.log_pow hp.one_lt]
    rw [hidx, hk3]
  have hN_rel : (commCoverKernel G p).relIndex (commutator G) = p ^ 2 := by
    have hpgW : IsPGroup p (↥(commutator G) ⧸ (commCoverKernel G p).subgroupOf (commutator G)) :=
      (hpg.to_subgroup (commutator G)).of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    obtain ⟨k, hk⟩ := hpgW.exists_card_eq
    have hrel : (commCoverKernel G p).relIndex (commutator G) = p ^ k := hk
    have hk2 : k = 2 := by rw [← hw_eq, commWidth, hrel, Nat.log_pow hp.one_lt]
    rw [hrel, hk2]
  have hG'_le_Φ : commutator G ≤ frattini G :=
    le_sup_left.trans (commutator_sup_pow_le_frattini hp hpg)
  have hG'_idx_ge : p ^ 3 ≤ (commutator G).index := by
    rw [← hΦ_idx]
    exact Nat.le_of_dvd (Subgroup.index_pos (H := commutator G)) (Subgroup.index_dvd_of_le hG'_le_Φ)
  have hγ3_le_N : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ commCoverKernel G p := le_sup_left
  have hγ3_rel_ge : p ^ 2 ≤ ((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) := by
    rw [← hN_rel]
    have hsub : ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G) ≤
        (commCoverKernel G p).subgroupOf (commutator G) :=
      Subgroup.subgroupOf_mono (commutator G) hγ3_le_N
    exact Nat.le_of_dvd (Subgroup.index_pos (H := ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G)))
      (Subgroup.index_dvd_of_le hsub)
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le; by_contra hlt; have : p = 2 := by omega
    rw [this] at hp_odd; exact absurd hp_odd (by decide)
  -- Each step `2 ≤ j < p` has `[L(j) : L(j+1)] ≥ p`, and `∏_{j=2}^{p-1} [L(j) : L(j+1)] = |L(2)|`!
  have hstep_ge_p : ∀ j : ℕ, j < p →
      p ≤ ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) := by
    intro j hj
    have hlt : (⊤ : Subgroup G).lowerCentralSeries (j + 1) < (⊤ : Subgroup G).lowerCentralSeries j := by
      refine lt_of_le_of_ne (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ j)) (fun heq => ?_)
      have hconst : ∀ t : ℕ, (⊤ : Subgroup G).lowerCentralSeries (j + t) =
          (⊤ : Subgroup G).lowerCentralSeries j := by
        intro t
        induction t with
        | zero => simp
        | succ r ihr =>
          change ⁅(⊤ : Subgroup G).lowerCentralSeries (j + r), ⊤⁆ = _
          rw [ihr]; exact heq
      have hbot_p : (⊤ : Subgroup G).lowerCentralSeries p = ⊥ :=
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc_eq.le
      have hbot_j : (⊤ : Subgroup G).lowerCentralSeries j = ⊥ := by
        have := hconst (p - j)
        rw [Nat.add_sub_cancel' hj.le, hbot_p] at this
        exact this.symm
      have hle_c : p ≤ j := hc_eq ▸ Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot_j
      omega
    have hidx_gt1 : 1 < ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) := by
      have hne1 : ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) ≠ 1 := by
        intro h1
        have htop := Subgroup.index_eq_one.mp h1
        apply hlt.ne; apply le_antisymm hlt.le
        intro x hx
        have : (⟨x, hx⟩ : (⊤ : Subgroup G).lowerCentralSeries j) ∈
            ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries j) :=
          htop ▸ Subgroup.mem_top _
        exact this
      have hpos : 0 < ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) :=
        Subgroup.index_pos (H := ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries j))
      omega
    have hdvd : ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) ∣
        Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries j) :=
      Subgroup.index_dvd_card _
    obtain ⟨e, he⟩ := (hpg.to_subgroup _).exists_card_eq
    rw [he] at hdvd
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hr_pos : 1 ≤ r := by
      by_contra h0; push Not at h0; have : r = 0 := by omega
      rw [this, pow_zero] at hr; omega
    rw [hr]; calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr_pos
  have hrel_mul : ∀ j : ℕ,
      ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) *
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (j + 1)) =
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries j) := by
    intro j
    have hle := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_succ j)
    have h1 := Subgroup.index_mul_card (((⊤ : Subgroup G).lowerCentralSeries (j + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries j))
    have hc : Nat.card ↥(((⊤ : Subgroup G).lowerCentralSeries (j + 1)).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries j)) =
        Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (j + 1)) :=
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩,
        fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rwa [hc] at h1
  have hγ_ge : ∀ k : ℕ, k ≤ p → p ^ (p - k) ≤ Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries k) := by
    intro k hk
    have hind : ∀ m : ℕ, m ≤ p → p ^ m ≤ Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (p - m)) := by
      intro m hm
      induction m with
      | zero => simp; exact Nat.card_pos
      | succ r ih =>
        have hstep := hstep_ge_p (p - (r + 1)) (by omega)
        have hmul := hrel_mul (p - (r + 1))
        have hsub : p - (r + 1) + 1 = p - r := by omega
        rw [hsub] at hstep hmul
        calc p ^ (r + 1) = p * p ^ r := by rw [pow_succ, mul_comm]
          _ ≤ ((⊤ : Subgroup G).lowerCentralSeries (p - r)).relIndex ((⊤ : Subgroup G).lowerCentralSeries (p - (r + 1))) *
              Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (p - r)) := Nat.mul_le_mul hstep (ih (by omega))
          _ = Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (p - (r + 1))) := hmul
    have := hind (p - k) (by omega)
    rwa [Nat.sub_sub_self hk] at this
  have hγ3_ge : p ^ (p - 2) ≤ Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) := hγ_ge 2 (by omega)
  -- Product `|G| = [G : G'] * [G' : γ₃] * |γ₃| = p^(p+3)`!
  have hcard_fac : Nat.card G = (commutator G).index *
      (((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) *
        Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2)) := by
    have h1 := Subgroup.index_mul_card (commutator G)
    have h2 := hrel_mul 1
    rw [Subgroup.top_lowerCentralSeries_one] at h2
    rw [h2, h1]
  have hpow_eq : p ^ 3 * (p ^ 2 * p ^ (p - 2)) = p ^ (p + 3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hG'_idx_eq : (commutator G).index = p ^ 3 := by
    by_contra hne
    have hgt : p ^ 3 < (commutator G).index := lt_of_le_of_ne hG'_idx_ge (Ne.symm hne)
    have hprod_gt : p ^ 3 * (p ^ 2 * p ^ (p - 2)) < Nat.card G := by
      rw [hcard_fac]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hgt (mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hγ3_rel_ge hγ3_ge))
    rw [hpow_eq, hcard] at hprod_gt; omega
  have hγ3_rel_eq : ((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) = p ^ 2 := by
    by_contra hne
    have hgt : p ^ 2 < ((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) :=
      lt_of_le_of_ne hγ3_rel_ge (Ne.symm hne)
    have hprod_gt : p ^ 3 * (p ^ 2 * p ^ (p - 2)) < Nat.card G := by
      rw [hcard_fac, hG'_idx_eq]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hgt (Nat.pow_pos hp.pos))
          (Nat.mul_le_mul_left _ hγ3_ge)) (Nat.pow_pos hp.pos)
    rw [hpow_eq, hcard] at hprod_gt; omega
  have hγ3_card_eq : Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) = p ^ (p - 2) := by
    rw [hcard, hG'_idx_eq, hγ3_rel_eq, ← hpow_eq] at hcard_fac
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos)
      (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hcard_fac)).symm
  -- Hence `Φ(G) = G'` and `γ₃(G) = N(G)` (so `(G')^p ≤ γ₃(G)`)!
  have hΦ_eq_G' : frattini G = commutator G := by
    apply le_antisymm _ hG'_le_Φ
    have hcard_eq : Nat.card ↥(frattini G) = Nat.card ↥(commutator G) := by
      have h1 := Subgroup.index_mul_card (frattini G)
      have h2 := Subgroup.index_mul_card (commutator G)
      rw [hΦ_idx] at h1; rw [hG'_idx_eq] at h2
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (h1.trans h2.symm)
    exact (Subgroup.eq_of_le_of_card_ge hG'_le_Φ hcard_eq.le).symm.le
  have hγ3_eq_N : (⊤ : Subgroup G).lowerCentralSeries 2 = commCoverKernel G p := by
    apply le_antisymm hγ3_le_N
    have hcard_eq : Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) = Nat.card ↥(commCoverKernel G p) := by
      have h1 := Subgroup.index_mul_card (((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G))
      have h2 := Subgroup.index_mul_card ((commCoverKernel G p).subgroupOf (commutator G))
      have hγ3_le_G' : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ commutator G := by
        rw [← Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.lowerCentralSeries_antitone _ (by omega : 1 ≤ 2)
      have hc1 : Nat.card ↥(((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf (commutator G)) =
          Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) :=
        Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hγ3_le_G' x.2⟩, x.2⟩,
          fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      have hc2 : Nat.card ↥((commCoverKernel G p).subgroupOf (commutator G)) =
          Nat.card ↥(commCoverKernel G p) :=
        Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, commCoverKernel_le_commutator p x.2⟩, x.2⟩,
          fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      rw [hc1] at h1; rw [hc2] at h2
      change ((⊤ : Subgroup G).lowerCentralSeries 2).relIndex (commutator G) * _ = _ at h1
      change (commCoverKernel G p).relIndex (commutator G) * _ = _ at h2
      rw [hγ3_rel_eq] at h1; rw [hN_rel] at h2
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) (h1.trans h2.symm)
    exact (Subgroup.eq_of_le_of_card_ge hγ3_le_N hcard_eq.ge).symm.le
  have hpow_le_γ3 : powSubgroup (commutator G) p ≤ (⊤ : Subgroup G).lowerCentralSeries 2 :=
    hγ3_eq_N ▸ le_sup_right
  -- Each `[L(j) : L(j+1)] = p` for `2 ≤ j < p`!
  have hstep_eq_p : ∀ j : ℕ, 2 ≤ j → j < p →
      ((⊤ : Subgroup G).lowerCentralSeries (j + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries j) = p := by
    -- First show `|L(k)| = p^(p - k)` for all `2 ≤ k ≤ p`!
    have hγ_eq : ∀ k : ℕ, 2 ≤ k → k ≤ p → Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries k) = p ^ (p - k) := by
      intro k hk2 hkp
      -- Induction on `k - 2` using `|L(j)| = [L(j) : L(j+1)] * |L(j+1)| ≥ p * p^(p - j - 1) = p^(p - j)`!
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2
      induction m with
      | zero => simpa using hγ3_card_eq
      | succ r ih =>
        have hprev := ih (by omega) (by omega)
        have hmul := hrel_mul (2 + r)
        have hstep := hstep_ge_p (2 + r) (by omega)
        have hnext := hγ_ge (2 + r + 1) (by omega)
        have hpow : p * p ^ (p - (2 + r + 1)) = p ^ (p - (2 + r)) := by
          rw [← pow_succ', show p - (2 + r + 1) + 1 = p - (2 + r) from by omega]
        rw [hprev] at hmul
        by_contra hne
        have hgt : p ^ (p - (2 + r + 1)) < Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (2 + r + 1)) :=
          lt_of_le_of_ne hnext (Ne.symm hne)
        have hlt : p ^ (p - (2 + r)) < p ^ (p - (2 + r)) := by
          calc p ^ (p - (2 + r)) = p * p ^ (p - (2 + r + 1)) := hpow.symm
            _ < p * Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (2 + r + 1)) :=
                Nat.mul_lt_mul_of_pos_left hgt hp.pos
            _ ≤ ((⊤ : Subgroup G).lowerCentralSeries (2 + r + 1)).relIndex ((⊤ : Subgroup G).lowerCentralSeries (2 + r)) *
                Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries (2 + r + 1)) := Nat.mul_le_mul_right _ hstep
            _ = p ^ (p - (2 + r)) := hmul
        exact lt_irrefl _ hlt
    intro j hj2 hjp
    have hmul := hrel_mul j
    rw [hγ_eq j hj2 hjp.le, hγ_eq (j + 1) (by omega) hjp] at hmul
    have hpow : p * p ^ (p - (j + 1)) = p ^ (p - j) := by
      rw [← pow_succ', show p - (j + 1) + 1 = p - j from by omega]
    rw [← hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  -- Step 3: Construct `β` (from Theorem 7(a)) and the linear `p`-power map `P : V →ₗ[𝔽_p] W`!
  obtain ⟨β, hβ_eq, hβ_alt, hβ_span, hβ_off⟩ := thm_commutator_cover_a hp hpg
  let N := commCoverKernel G p
  let N' := N.subgroupOf (commutator G)
  let πV := QuotientGroup.mk' (frattini G)
  let πW := QuotientGroup.mk' N'
  let πN := QuotientGroup.mk' N
  have hxp_mem : ∀ x : G, x ^ p ∈ commutator G := fun x => by
    rw [← hΦ_eq_G', frattini_eq_commutator_sup_pow hp hpg]
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x, Subgroup.mem_top x, rfl⟩)
  -- Since `G ⧸ N` has `γ₃(G ⧸ N) = ⊥` and `(G' ⧸ N)^p = ⊥` and `p ∣ p.choose 2` (as `p` is odd!),
  -- `(x * y)^p ≡ x^p * y^p (mod N)`!
  have hQ_γ3 : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 2 = ⊥ := by
    rw [eq_bot_iff]
    change ⁅(⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 1, ⊤⁆ ≤ ⊥
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_le.mpr (fun a ha b _ => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
      -- Show `a` lifts to an element of `commutator G`:
      have ha' : a ∈ (commutator G).map πN := by
        have hmap_comm : (commutator G).map πN = commutator (G ⧸ N) := by
          apply le_antisymm
          · rw [Subgroup.map_le_iff_le_comap]
            exact Subgroup.commutator_le.mpr (fun u _ v _ => by
              change πN ⁅u, v⁆ ∈ commutator (G ⧸ N)
              have : πN ⁅u, v⁆ = ⁅πN u, πN v⁆ := by simp [commutatorElement_def]
              rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
          · exact Subgroup.commutator_le.mpr (fun u _ v _ => by
              obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective N u
              obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective N v
              exact ⟨⁅x₁, x₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
                by change πN ⁅x₁, x₂⁆ = ⁅πN x₁, πN x₂⁆; simp [commutatorElement_def]⟩)
        exact hmap_comm.symm ▸ ha
      rcases ha' with ⟨x, hx, rfl⟩
      have hcomm_mem : ⁅x, y⁆ ∈ N := hγ3_le_N (by
        change ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆
        rw [Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y))
      have : ⁅πN x, πN y⁆ = πN ⁅x, y⁆ := by simp [commutatorElement_def]
      rw [this]; exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr hcomm_mem))
  have hp_dvd_ch : p ∣ p.choose 2 := by
    have h2 : 2 * p.choose 2 = p * (p - 1) := by
      have := Nat.choose_two_right p
      rw [this, Nat.mul_div_cancel']
      rcases hp_odd with ⟨k, rfl⟩
      exact ⟨k * (2 * k + 1), by rw [Nat.add_sub_cancel]; ring⟩
    have hcop : Nat.Coprime p 2 :=
      (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    exact hcop.dvd_of_dvd_mul_left ⟨p - 1, h2⟩
  have hpow_mul_mod : ∀ x y : G, πN ((x * y) ^ p) = πN (x ^ p) * πN (y ^ p) := by
    intro x y
    rw [map_pow, map_mul, mul_pow_class2 hQ_γ3 (πN x) (πN y) p, ← map_pow, ← map_pow]
    have hcomm_p : ⁅πN y, πN x⁆ ^ (p.choose 2) = 1 := by
      rcases hp_dvd_ch with ⟨k, hk⟩
      have h1 : ⁅πN y, πN x⁆ ^ p = 1 := by
        have : ⁅πN y, πN x⁆ ^ p = πN (⁅y, x⁆ ^ p) := by simp [commutatorElement_def, map_pow]
        rw [this]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right
          (Subgroup.subset_closure ⟨⁅y, x⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩))
      rw [hk, pow_mul, h1, one_pow]
    rw [hcomm_p, mul_one]
  -- Define `P_hom : G →* ↥(commutator G) ⧸ N'` sending `x ↦ πW ⟨x^p, hxp_mem x⟩`:
  let ι : (↥(commutator G) ⧸ N') →* (G ⧸ N) :=
    QuotientGroup.lift N' (πN.comp (commutator G).subtype)
      (fun x hx => (QuotientGroup.eq_one_iff x.1).mpr hx)
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N' q
    exact (QuotientGroup.eq_one_iff x).mpr ((QuotientGroup.eq_one_iff x.1).mp hq)
  let P_hom : G →* (↥(commutator G) ⧸ N') :=
    { toFun := fun x => πW ⟨x ^ p, hxp_mem x⟩
      map_one' := hι_inj (by change πN (1 ^ p) = 1; simp)
      map_mul' := fun x y => hι_inj (by
        change πN ((x * y) ^ p) = πN (x ^ p) * πN (y ^ p)
        exact hpow_mul_mod x y) }
  have hP_ker : frattini G ≤ P_hom.ker := by
    intro x hx
    rw [hΦ_eq_G'] at hx
    exact hι_inj (by
      change πN (x ^ p) = 1
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x, hx, rfl⟩)))
  let P_quot : (G ⧸ frattini G) →* (↥(commutator G) ⧸ N') :=
    QuotientGroup.lift (frattini G) P_hom hP_ker
  let P : Additive (G ⧸ frattini G) →ₗ[ZMod p] Additive (↥(commutator G) ⧸ N') :=
    { toFun := fun v => Additive.ofMul (P_quot (Additive.toMul v))
      map_add' := fun u v => by
        change Additive.ofMul (P_quot (Additive.toMul u * Additive.toMul v)) =
          Additive.ofMul (P_quot (Additive.toMul u) * P_quot (Additive.toMul v))
        rw [map_mul]
      map_smul' := fun r v => by
        change Additive.ofMul (P_quot ((Additive.toMul v) ^ r.val)) =
          Additive.ofMul ((P_quot (Additive.toMul v)) ^ r.val)
        rw [map_pow] }
  have hP_eq : ∀ (x : G) (hxp : x ^ p ∈ commutator G),
      P (Additive.ofMul (πV x)) = Additive.ofMul (πW ⟨x ^ p, hxp⟩) := fun _ _ => rfl
  refine ⟨hmin, hd_eq, hw_eq, hc_eq, hΦ_eq_G', hG'_idx_eq, hγ3_rel_eq, hpow_le_γ3, hstep_eq_p,
    β, P, hβ_eq, hP_eq, ?_⟩
  -- Step 4: For any offender `(G₁, G₂, G₃, G₄)`, combine Lemma 6 with the `τ`-subspace bound!
  intro G₁ G₂ G₃ G₄ hoff
  have h3g := lem_3gen hp hpg hmin.1 hΦ_idx hoff
  rcases h3g with ⟨hcard_U, hne_Ug, htriv_Ug, _, h34_le, _, hR_eq_p⟩
  let π := QuotientGroup.mk' (frattini G)
  let U₁ := subgroupToSubmodule hp hV.2 (G₁.map π)
  let U₂ := subgroupToSubmodule hp hV.2 (G₂.map π)
  let U₃ := subgroupToSubmodule hp hV.2 (G₃.map π)
  let U₄ := subgroupToSubmodule hp hV.2 (G₄.map π)
  have hdim_of_card : ∀ H : Subgroup (G ⧸ frattini G), Nat.card ↥H = p ^ 2 →
      Module.finrank (ZMod p) ↥(subgroupToSubmodule hp hV.2 H) = 2 := fun H hH => by
    have h1 := card_subgroup_eq_pow_finrank_elemAb hp hV.2 H
    rw [hH] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  have hdim_U : Module.finrank (ZMod p) U₁ = 2 ∧ Module.finrank (ZMod p) U₂ = 2 ∧
      Module.finrank (ZMod p) U₃ = 2 ∧ Module.finrank (ZMod p) U₄ = 2 :=
    ⟨hdim_of_card _ hcard_U.1, hdim_of_card _ hcard_U.2.1,
     hdim_of_card _ hcard_U.2.2.1, hdim_of_card _ hcard_U.2.2.2⟩
  have hne_of : ∀ A B : Subgroup (G ⧸ frattini G), A ≠ B →
      subgroupToSubmodule hp hV.2 A ≠ subgroupToSubmodule hp hV.2 B := fun A B hAB heq =>
    hAB (by ext x; exact SetLike.ext_iff.mp heq (Additive.ofMul x))
  have hne_U : U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₁ ≠ U₄ ∧ U₂ ≠ U₃ ∧ U₂ ≠ U₄ ∧ U₃ ≠ U₄ :=
    ⟨hne_of _ _ hne_Ug.1, hne_of _ _ hne_Ug.2.1, hne_of _ _ hne_Ug.2.2.1,
     hne_of _ _ hne_Ug.2.2.2.1, hne_of _ _ hne_Ug.2.2.2.2.1, hne_of _ _ hne_Ug.2.2.2.2.2⟩
  have htriv_of : ∀ A B C : Subgroup (G ⧸ frattini G), A ⊓ B ⊓ C = ⊥ →
      subgroupToSubmodule hp hV.2 A ⊓ subgroupToSubmodule hp hV.2 B ⊓ subgroupToSubmodule hp hV.2 C = ⊥ :=
    fun A B C hbot => by
      rw [eq_bot_iff]; intro x ⟨⟨hxA, hxB⟩, hxC⟩
      have h1 : Additive.toMul x ∈ (⊥ : Subgroup (G ⧸ frattini G)) := hbot ▸ ⟨⟨hxA, hxB⟩, hxC⟩
      exact (Submodule.mem_bot (ZMod p)).mpr h1
  have htriv_U : U₁ ⊓ U₂ ⊓ U₃ = ⊥ ∧ U₁ ⊓ U₂ ⊓ U₄ = ⊥ ∧ U₁ ⊓ U₃ ⊓ U₄ = ⊥ ∧ U₂ ⊓ U₃ ⊓ U₄ = ⊥ :=
    ⟨htriv_of _ _ _ htriv_Ug.1, htriv_of _ _ _ htriv_Ug.2.1,
     htriv_of _ _ _ htriv_Ug.2.2.1, htriv_of _ _ _ htriv_Ug.2.2.2⟩
  refine ⟨hR_eq_p, h34_le, hdim_U, hne_U, htriv_U, ?_⟩
  -- Construct the proper subspace `V_τ := {v ∈ V | [G', lift(v)] ≤ γ₄}` of `V`!
  let L3 := (⊤ : Subgroup G).lowerCentralSeries 2
  let L4 := (⊤ : Subgroup G).lowerCentralSeries 3
  haveI : L4.Normal := Subgroup.lowerCentralSeries_normal ⊤ 3
  have hG'_le_Vτ : ∀ g ∈ commutator G, ∀ x ∈ commutator G, ⁅x, g⁆ ∈ L4 := by
    -- Elementary proof of `[G', G'] ≤ γ₄(G)` in `G ⧸ L4`:
    -- In `G ⧸ L4`, `L3 ⧸ L4` is central, so for any `c ∈ G'` and `a ∈ G`, `a * c * a⁻¹ = ⁅a, c⁆ * c`
    -- with `⁅a, c⁆` central; hence conjugation by `⁅a, b⁆` fixes `c`!
    let π4 := QuotientGroup.mk' L4
    have hL3_cent : ∀ z ∈ L3, ∀ y : G, π4 z * π4 y = π4 y * π4 z := by
      intro z hz y
      have hmem : ⁅z, y⁆ ∈ L4 := Subgroup.commutator_mem_commutator hz (Subgroup.mem_top y)
      have h1 : π4 ⁅z, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      set u := π4 z; set v := π4 y
      have h1' : u * v * u⁻¹ * v⁻¹ = 1 := by simpa [u, v, commutatorElement_def, map_mul, map_inv] using h1
      calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
        _ = 1 * (v * u) := by rw [h1']
        _ = v * u := one_mul _
    intro g hg x hx
    -- Show `{y : G | π4 y * π4 g = π4 g * π4 y}` is a subgroup containing `commutator G`!
    let Cg : Subgroup G :=
      { carrier := {y : G | π4 y * π4 g = π4 g * π4 y}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change π4 (a * b) * π4 g = π4 g * π4 (a * b)
          rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
        inv_mem' := fun {a} ha => by
          change π4 a⁻¹ * π4 g = π4 g * π4 a⁻¹
          rw [map_inv]
          calc (π4 a)⁻¹ * π4 g = (π4 a)⁻¹ * (π4 g * π4 a) * (π4 a)⁻¹ := by group
            _ = (π4 a)⁻¹ * (π4 a * π4 g) * (π4 a)⁻¹ := by rw [← ha]
            _ = π4 g * (π4 a)⁻¹ := by group }
    have hle_Cg : commutator G ≤ Cg := Subgroup.commutator_le.mpr (fun a _ b _ => by
      have ha_mem : ⁅a, g⁆ ∈ L3 := by
        change ⁅a, g⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆
        rw [Subgroup.top_lowerCentralSeries_one]
        have hinv : ⁅g, a⁆ ∈ ⁅commutator G, (⊤ : Subgroup G)⁆ :=
          Subgroup.commutator_mem_commutator hg (Subgroup.mem_top a)
        have : ⁅a, g⁆ = ⁅g, a⁆⁻¹ := by simp only [commutatorElement_def]; group
        rw [this]; exact Subgroup.inv_mem _ hinv
      have hb_mem : ⁅b, g⁆ ∈ L3 := by
        change ⁅b, g⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆
        rw [Subgroup.top_lowerCentralSeries_one]
        have hinv : ⁅g, b⁆ ∈ ⁅commutator G, (⊤ : Subgroup G)⁆ :=
          Subgroup.commutator_mem_commutator hg (Subgroup.mem_top b)
        have : ⁅b, g⁆ = ⁅g, b⁆⁻¹ := by simp only [commutatorElement_def]; group
        rw [this]; exact Subgroup.inv_mem _ hinv
      have hza_c : ∀ u : G, π4 ⁅a, g⁆ * π4 u = π4 u * π4 ⁅a, g⁆ := hL3_cent _ ha_mem
      have hzb_c : ∀ u : G, π4 ⁅b, g⁆ * π4 u = π4 u * π4 ⁅b, g⁆ := hL3_cent _ hb_mem
      have hza_inv_c : ∀ u : G, (π4 ⁅a, g⁆)⁻¹ * π4 u = π4 u * (π4 ⁅a, g⁆)⁻¹ := fun u => by
        calc (π4 ⁅a, g⁆)⁻¹ * π4 u = (π4 ⁅a, g⁆)⁻¹ * (π4 u * π4 ⁅a, g⁆) * (π4 ⁅a, g⁆)⁻¹ := by group
          _ = (π4 ⁅a, g⁆)⁻¹ * (π4 ⁅a, g⁆ * π4 u) * (π4 ⁅a, g⁆)⁻¹ := by rw [← hza_c u]
          _ = π4 u * (π4 ⁅a, g⁆)⁻¹ := by group
      have hzb_inv_c : ∀ u : G, (π4 ⁅b, g⁆)⁻¹ * π4 u = π4 u * (π4 ⁅b, g⁆)⁻¹ := fun u => by
        calc (π4 ⁅b, g⁆)⁻¹ * π4 u = (π4 ⁅b, g⁆)⁻¹ * (π4 u * π4 ⁅b, g⁆) * (π4 ⁅b, g⁆)⁻¹ := by group
          _ = (π4 ⁅b, g⁆)⁻¹ * (π4 ⁅b, g⁆ * π4 u) * (π4 ⁅b, g⁆)⁻¹ := by rw [← hzb_c u]
          _ = π4 u * (π4 ⁅b, g⁆)⁻¹ := by group
      have ha_conj : π4 a * π4 g = π4 ⁅a, g⁆ * π4 g * π4 a := by
        simp only [commutatorElement_def, map_mul, map_inv]; group
      have hb_conj : π4 b * π4 g = π4 ⁅b, g⁆ * π4 g * π4 b := by
        simp only [commutatorElement_def, map_mul, map_inv]; group
      have ha_inv_conj : (π4 a)⁻¹ * π4 g = (π4 ⁅a, g⁆)⁻¹ * π4 g * (π4 a)⁻¹ := by
        calc (π4 a)⁻¹ * π4 g = (π4 a)⁻¹ * (π4 ⁅a, g⁆)⁻¹ * (π4 ⁅a, g⁆ * π4 g * π4 a) * (π4 a)⁻¹ := by group
          _ = (π4 a)⁻¹ * (π4 ⁅a, g⁆)⁻¹ * (π4 a * π4 g) * (π4 a)⁻¹ := by rw [← ha_conj]
          _ = (π4 a)⁻¹ * ((π4 ⁅a, g⁆)⁻¹ * π4 a) * π4 g * (π4 a)⁻¹ := by group
          _ = (π4 a)⁻¹ * (π4 a * (π4 ⁅a, g⁆)⁻¹) * π4 g * (π4 a)⁻¹ := by rw [hza_inv_c a]
          _ = (π4 ⁅a, g⁆)⁻¹ * π4 g * (π4 a)⁻¹ := by group
      have hb_inv_conj : (π4 b)⁻¹ * π4 g = (π4 ⁅b, g⁆)⁻¹ * π4 g * (π4 b)⁻¹ := by
        calc (π4 b)⁻¹ * π4 g = (π4 b)⁻¹ * (π4 ⁅b, g⁆)⁻¹ * (π4 ⁅b, g⁆ * π4 g * π4 b) * (π4 b)⁻¹ := by group
          _ = (π4 b)⁻¹ * (π4 ⁅b, g⁆)⁻¹ * (π4 b * π4 g) * (π4 b)⁻¹ := by rw [← hb_conj]
          _ = (π4 b)⁻¹ * ((π4 ⁅b, g⁆)⁻¹ * π4 b) * π4 g * (π4 b)⁻¹ := by group
          _ = (π4 b)⁻¹ * (π4 b * (π4 ⁅b, g⁆)⁻¹) * π4 g * (π4 b)⁻¹ := by rw [hzb_inv_c b]
          _ = (π4 ⁅b, g⁆)⁻¹ * π4 g * (π4 b)⁻¹ := by group
      change π4 ⁅a, b⁆ * π4 g = π4 g * π4 ⁅a, b⁆
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      calc π4 a * π4 b * (π4 a)⁻¹ * (π4 b)⁻¹ * π4 g
          = π4 a * π4 b * (π4 a)⁻¹ * ((π4 b)⁻¹ * π4 g) := by group
        _ = π4 a * π4 b * (π4 a)⁻¹ * ((π4 ⁅b, g⁆)⁻¹ * π4 g * (π4 b)⁻¹) := by rw [hb_inv_conj]
        _ = π4 a * π4 b * ((π4 a)⁻¹ * (π4 ⁅b, g⁆)⁻¹) * π4 g * (π4 b)⁻¹ := by group
        _ = π4 a * π4 b * ((π4 ⁅b, g⁆)⁻¹ * (π4 a)⁻¹) * π4 g * (π4 b)⁻¹ := by
            have : (π4 ⁅b, g⁆)⁻¹ * (π4 a)⁻¹ = (π4 a)⁻¹ * (π4 ⁅b, g⁆)⁻¹ := by
              simpa [map_inv] using hzb_inv_c a⁻¹
            rw [this]
        _ = π4 a * (π4 b * (π4 ⁅b, g⁆)⁻¹) * ((π4 a)⁻¹ * π4 g) * (π4 b)⁻¹ := by group
        _ = π4 a * ((π4 ⁅b, g⁆)⁻¹ * π4 b) * ((π4 ⁅a, g⁆)⁻¹ * π4 g * (π4 a)⁻¹) * (π4 b)⁻¹ := by
            rw [← hzb_inv_c b, ha_inv_conj]
        _ = (π4 a * (π4 ⁅b, g⁆)⁻¹) * (π4 b * (π4 ⁅a, g⁆)⁻¹) * π4 g * (π4 a)⁻¹ * (π4 b)⁻¹ := by group
        _ = ((π4 ⁅b, g⁆)⁻¹ * π4 a) * ((π4 ⁅a, g⁆)⁻¹ * π4 b) * π4 g * (π4 a)⁻¹ * (π4 b)⁻¹ := by
            rw [← hzb_inv_c a, ← hza_inv_c b]
        _ = (π4 ⁅b, g⁆)⁻¹ * (π4 a * (π4 ⁅a, g⁆)⁻¹) * (π4 b * π4 g) * (π4 a)⁻¹ * (π4 b)⁻¹ := by group
        _ = (π4 ⁅b, g⁆)⁻¹ * ((π4 ⁅a, g⁆)⁻¹ * π4 a) * (π4 ⁅b, g⁆ * π4 g * π4 b) * (π4 a)⁻¹ * (π4 b)⁻¹ := by
            rw [← hza_inv_c a, hb_conj]
        _ = (π4 ⁅b, g⁆)⁻¹ * (π4 ⁅a, g⁆)⁻¹ * (π4 a * π4 ⁅b, g⁆) * π4 g * π4 b * (π4 a)⁻¹ * (π4 b)⁻¹ := by group
        _ = (π4 ⁅b, g⁆)⁻¹ * (π4 ⁅a, g⁆)⁻¹ * (π4 ⁅b, g⁆ * π4 a) * π4 g * π4 b * (π4 a)⁻¹ * (π4 b)⁻¹ := by
            rw [← hzb_c a]
        _ = (π4 ⁅b, g⁆)⁻¹ * ((π4 ⁅a, g⁆)⁻¹ * π4 ⁅b, g⁆) * (π4 a * π4 g) * π4 b * (π4 a)⁻¹ * (π4 b)⁻¹ := by group
        _ = (π4 ⁅b, g⁆)⁻¹ * (π4 ⁅b, g⁆ * (π4 ⁅a, g⁆)⁻¹) * (π4 ⁅a, g⁆ * π4 g * π4 a) * π4 b * (π4 a)⁻¹ * (π4 b)⁻¹ := by
            rw [hza_inv_c ⁅b, g⁆, ha_conj]
        _ = π4 g * (π4 a * π4 b * (π4 a)⁻¹ * (π4 b)⁻¹) := by group)
    have hcomm_xg : π4 x * π4 g = π4 g * π4 x := hle_Cg hx
    exact (QuotientGroup.eq_one_iff _).mp (by
      change π4 ⁅x, g⁆ = 1
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm_xg]; group)
  -- Define `K_τ := {g : G | ∀ x ∈ commutator G, ⁅x, g⁆ ∈ L4}` (a subgroup of `G` containing `Φ(G) = G'`)!
  let K_τ : Subgroup G :=
    { carrier := {g : G | ∀ x ∈ commutator G, ⁅x, g⁆ ∈ L4}
      one_mem' := fun x _ => by simp [commutatorElement_def]
      mul_mem' := fun {a b} ha hb x hx => by
        have h1 : ⁅x, a * b⁆ = ⁅x, a⁆ * (a * ⁅x, b⁆ * a⁻¹) := by simp [commutatorElement_def]; group
        rw [h1]
        exact L4.mul_mem (ha x hx) ((inferInstance : L4.Normal).conj_mem _ (hb x hx) a)
      inv_mem' := fun {a} ha x hx => by
        have h1 : ⁅x, a⁻¹⁆ = a⁻¹ * ⁅x, a⁆⁻¹ * a := by simp [commutatorElement_def]; group
        rw [h1]
        have h2 : a⁻¹ * ⁅x, a⁆⁻¹ * a = a⁻¹ * ⁅x, a⁆⁻¹ * (a⁻¹)⁻¹ := by group
        rw [h2]
        exact (inferInstance : L4.Normal).conj_mem _ (L4.inv_mem (ha x hx)) a⁻¹ }
  have hKτ_lt : K_τ < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    -- If `K_τ = ⊤`, then `[G', G] ≤ L4`, i.e., `L3 ≤ L4`, contradicting `[L3 : L4] = p > 1`!
    have hL3_le_L4 : L3 ≤ L4 := by
      change ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆ ≤ L4
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_le.mpr (fun x hx y _ => (htop ▸ Subgroup.mem_top y) x hx)
    have hstep := hstep_eq_p 2 le_rfl (by omega)
    have h1 : L4.relIndex L3 = 1 := by
      apply Subgroup.index_eq_one.mpr
      rw [eq_top_iff]; intro x _; exact hL3_le_L4 x.2
    rw [h1] at hstep; have := hp.one_lt; omega
  let V_τ : Submodule (ZMod p) (Additive (G ⧸ frattini G)) :=
    subgroupToSubmodule hp hV.2 (K_τ.map πV)
  have hVτ_le2 : Module.finrank (ZMod p) V_τ ≤ 2 := by
    have hVτ_ne : V_τ ≠ ⊤ := by
      intro htop
      apply hKτ_lt.ne
      rw [eq_top_iff]; intro g _
      have hgV : Additive.ofMul (πV g) ∈ V_τ := htop ▸ Submodule.mem_top
      rcases hgV with ⟨k, hk, hkg⟩
      simp only [toMul_ofMul] at hkg
      have hdiff : k⁻¹ * g ∈ frattini G := (QuotientGroup.eq_one_iff _).mp (by
        change πV (k⁻¹ * g) = 1; rw [map_mul, map_inv, hkg, inv_mul_cancel])
      have hdiff_K : k⁻¹ * g ∈ K_τ := hG'_le_Vτ _ (hΦ_eq_G' ▸ hdiff)
      have hg_eq : g = k * (k⁻¹ * g) := by group
      rw [hg_eq]; exact K_τ.mul_mem hk hdiff_K
    have hV_dim3 : Module.finrank (ZMod p) (Additive (G ⧸ frattini G)) = 3 := by
      have hcardV := card_eq_pow_finrank_elemAb hp hV.2
      have hidx : Nat.card (G ⧸ frattini G) = (frattini G).index := rfl
      rw [← hidx, hcardV] at hΦ_idx
      exact Nat.pow_right_injective hp.two_le hΦ_idx
    have hlt : Module.finrank (ZMod p) V_τ < 3 := by
      rw [← hV_dim3, ← finrank_top (ZMod p) (Additive (G ⧸ frattini G))]
      exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hVτ_ne)
    omega
  -- Key claim: for any `K ∈ {G₁, G₂, G₃, G₄}`, if `U = subgroupToSubmodule (K.map πV)` is NOT `≤ V_τ`,
  -- then `finrank (span(β(U, U)) ⊔ U.map P) ≤ 1`!
  have hcond_of_not_le : ∀ K : Subgroup G, (K = G₁ ∨ K = G₂ ∨ K = G₃ ∨ K = G₄) →
      let U := subgroupToSubmodule hp hV.2 (K.map πV)
      ¬ (U ≤ V_τ) →
      Module.finrank (ZMod p)
        ↥(Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ⊔ U.map P) ≤ 1 := by
    intro K hK U hnot_le
    -- Since `U ≰ V_τ`, there is `k ∈ K` and `x ∈ G'` with `⁅x, k⁆ ∉ L4`!
    have hex : ∃ k ∈ K, ∃ x ∈ commutator G, ⁅x, k⁆ ∉ L4 := by
      by_contra hall; push Not at hall
      apply hnot_le
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, hall k hk, rfl⟩
    obtain ⟨k₀, hk₀, x₀, hx₀, hcomm_not⟩ := hex
    -- Let `M := K ⊔ G'`. Since `G' ≤ M`, `M ⊴ G`, and `D := [M, M] ⊴ G`!
    let M : Subgroup G := K ⊔ commutator G
    haveI hMnorm : M.Normal := ⟨fun m hm g => by
      have h1 : g * m * g⁻¹ = ⁅g, m⁆ * m := by simp [commutatorElement_def]
      rw [h1]
      exact M.mul_mem (Subgroup.mem_sup_right
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top m))) hm⟩
    let D : Subgroup G := (commutator M).map M.subtype
    haveI hDnorm : D.Normal := ⟨fun d hd g => by
      rcases hd with ⟨z, hz, rfl⟩
      let c : M →* M :=
        { toFun := fun m => ⟨g * m.1 * g⁻¹, hMnorm.conj_mem m.1 m.2 g⟩
          map_one' := Subtype.ext (by change g * 1 * g⁻¹ = 1; group)
          map_mul' := fun a b => Subtype.ext (by
            change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
      have hle : (commutator M).map c ≤ commutator M := by
        rw [Subgroup.map_le_iff_le_comap]
        exact Subgroup.commutator_le.mpr (fun a _ b _ => by
          change c ⁅a, b⁆ ∈ commutator M
          have : c ⁅a, b⁆ = ⁅c a, c b⁆ := by simp [commutatorElement_def]
          rw [this]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      exact ⟨c z, hle ⟨z, hz, rfl⟩, rfl⟩⟩
    -- Notice `⁅x₀, k₀⁆ ∈ D ⊓ L3`, and `⁅x₀, k₀⁆ ∉ L4`, while `[L3 : L4] = p` (prime!), so `(D ⊓ L3) ⊔ L4 = L3`!
    have hcomm_in_D : ⁅x₀, k₀⁆ ∈ D :=
      ⟨⁅(⟨x₀, Subgroup.mem_sup_right hx₀⟩ : M), (⟨k₀, Subgroup.mem_sup_left hk₀⟩ : M)⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
    have hcomm_in_L3 : ⁅x₀, k₀⁆ ∈ L3 := by
      change ⁅x₀, k₀⁆ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator hx₀ (Subgroup.mem_top k₀)
    have hL3_eq_DL4 : (D ⊓ L3) ⊔ L4 = L3 := by
      have hle : (D ⊓ L3) ⊔ L4 ≤ L3 :=
        sup_le inf_le_right (Subgroup.lowerCentralSeries_antitone _ (by omega : 2 ≤ 3))
      -- Inside `L3`, `L4 < (D ⊓ L3) ⊔ L4 ≤ L3` and `[L3 : L4] = p` (prime), forcing equality!
      have hL4_lt : L4.subgroupOf L3 < ((D ⊓ L3) ⊔ L4).subgroupOf L3 := by
        refine lt_of_le_of_ne (Subgroup.subgroupOf_mono L3 le_sup_right) (fun heq => hcomm_not ?_)
        have hmem : (⟨⁅x₀, k₀⁆, hcomm_in_L3⟩ : L3) ∈ ((D ⊓ L3) ⊔ L4).subgroupOf L3 :=
          Subgroup.mem_sup_left ⟨hcomm_in_D, hcomm_in_L3⟩
        have hmem' : (⟨⁅x₀, k₀⁆, hcomm_in_L3⟩ : L3) ∈ L4.subgroupOf L3 := heq ▸ hmem
        exact hmem'
      have hidx_p : (L4.subgroupOf L3).index = p := hstep_eq_p 2 le_rfl (by omega)
      have hidx_dvd : (((D ⊓ L3) ⊔ L4).subgroupOf L3).index ∣ p :=
        hidx_p ▸ Subgroup.index_dvd_of_le hL4_lt.le
      have hidx_lt : (((D ⊓ L3) ⊔ L4).subgroupOf L3).index < p := by
        have h1 := Subgroup.index_mul_card (L4.subgroupOf L3)
        have h2 := Subgroup.index_mul_card (((D ⊓ L3) ⊔ L4).subgroupOf L3)
        have hcard_lt : Nat.card ↥(L4.subgroupOf L3) < Nat.card ↥(((D ⊓ L3) ⊔ L4).subgroupOf L3) := by
          have hdvd := Subgroup.card_dvd_of_le hL4_lt.le
          have hne : Nat.card ↥(L4.subgroupOf L3) ≠ Nat.card ↥(((D ⊓ L3) ⊔ L4).subgroupOf L3) := fun heq =>
            hL4_lt.ne (Subgroup.eq_of_le_of_card_ge hL4_lt.le heq.ge)
          exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd) hne
        rw [hidx_p] at h1
        nlinarith [Nat.card_pos (α := L4.subgroupOf L3)]
      have hidx1 : (((D ⊓ L3) ⊔ L4).subgroupOf L3).index = 1 :=
        (hp.eq_one_or_self_of_dvd _ hidx_dvd).resolve_right (by omega)
      have htop := Subgroup.index_eq_one.mp hidx1
      apply le_antisymm hle
      intro x hx
      have : (⟨x, hx⟩ : L3) ∈ ((D ⊓ L3) ⊔ L4).subgroupOf L3 := htop ▸ Subgroup.mem_top _
      exact this
    -- Pass to `G ⧸ D`: `L3(G ⧸ D) = L4(G ⧸ D)`, so nilpotency forces `L3(G ⧸ D) = ⊥`, i.e., `L3 ≤ D`!
    have hL3_le_D : L3 ≤ D := by
      let πD := QuotientGroup.mk' D
      have hmap_lcs : ∀ k : ℕ, ((⊤ : Subgroup G).lowerCentralSeries k).map πD =
          (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries k := by
        intro k
        induction k with
        | zero =>
          change (⊤ : Subgroup G).map πD = ⊤
          rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective D)]
        | succ m ih =>
          change Subgroup.map πD ⁅(⊤ : Subgroup G).lowerCentralSeries m, ⊤⁆ =
            ⁅(⊤ : Subgroup (G ⧸ D)).lowerCentralSeries m, ⊤⁆
          apply le_antisymm
          · rw [Subgroup.map_le_iff_le_comap]
            exact Subgroup.commutator_le.mpr (fun a ha b _ => by
              change πD ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup (G ⧸ D)).lowerCentralSeries m, (⊤ : Subgroup (G ⧸ D))⁆
              have : πD ⁅a, b⁆ = ⁅πD a, πD b⁆ := by simp [commutatorElement_def]
              rw [this]; exact Subgroup.commutator_mem_commutator (ih ▸ ⟨a, ha, rfl⟩) (Subgroup.mem_top _))
          · exact Subgroup.commutator_le.mpr (fun a ha b _ => by
              obtain ⟨x, hx, rfl⟩ := ih ▸ ha
              obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective D b
              exact ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y),
                by change πD ⁅x, y⁆ = ⁅πD x, πD y⁆; simp [commutatorElement_def]⟩)
      have hL3_eq_L4_D : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 =
          (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 3 := by
        rw [← hmap_lcs 2, ← hmap_lcs 3]
        change L3.map πD = L4.map πD
        rw [← hL3_eq_DL4, Subgroup.map_sup]
        have hbot : (D ⊓ L3).map πD = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨x, ⟨hxD, _⟩, rfl⟩
          exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hxD)
        rw [hbot, bot_sup_eq]
      have hconst : ∀ t : ℕ, (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (2 + t) =
          (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 := by
        intro t
        induction t with
        | zero => simp
        | succ r ihr =>
          change ⁅(⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (2 + r), ⊤⁆ = _
          rw [ihr]; exact hL3_eq_L4_D.symm
      haveI : Group.IsNilpotent (G ⧸ D) := (hpg.of_surjective πD (QuotientGroup.mk'_surjective D)).isNilpotent
      have hbot_D : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries 2 = ⊥ := by
        have h1 : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (Group.nilpotencyClass (G ⧸ D)) = ⊥ :=
          Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr le_rfl
        have hle : (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (2 + Group.nilpotencyClass (G ⧸ D)) ≤
            (⊤ : Subgroup (G ⧸ D)).lowerCentralSeries (Group.nilpotencyClass (G ⧸ D)) :=
          Subgroup.lowerCentralSeries_antitone _ (by omega)
        rw [hconst (Group.nilpotencyClass (G ⧸ D)), h1] at hle
        exact le_bot_iff.mp hle
      intro x hx
      have h1 : πD x ∈ (⊥ : Subgroup (G ⧸ D)) := hbot_D ▸ (hmap_lcs 2 ▸ ⟨x, hx, rfl⟩)
      exact (QuotientGroup.eq_one_iff x).mp h1
    -- Now `N = L3 ≤ D ≤ Φ(M).map M.subtype`!
    -- If `span(β(U, U)) ⊔ U.map P = ⊤` (i.e. dim = 2), then `G' ≤ Φ(M).map M.subtype`, so `M = K ⊔ G' = K ⊔ Φ(M)`
    -- forces `K = M ⊴ G`, contradicting `lem_quotient_core_free` (since `M ≠ ⊥` as `G' ≠ ⊥`)!
    have hW_dim2 : Module.finrank (ZMod p) (Additive (↥(commutator G) ⧸ N')) = 2 := by
      have hcardW := card_eq_pow_finrank_elemAb hp hW.2
      have hrel : Nat.card (↥(commutator G) ⧸ N') = N.relIndex (commutator G) := rfl
      rw [← hrel, hcardW] at hN_rel
      exact Nat.pow_right_injective hp.two_le hN_rel
    by_contra hgt1; push Not at hgt1
    have htop_W : Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ⊔ U.map P = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      exact le_antisymm (Submodule.finrank_le _) (by rw [hW_dim2]; omega)
    -- Show `G' ≤ (frattini M).map M.subtype`!
    let ΦM : Subgroup G := (frattini M).map M.subtype
    have hD_le_ΦM : D ≤ ΦM :=
      Subgroup.map_mono (le_sup_left.trans (commutator_sup_pow_le_frattini hp (hpg.to_subgroup M)))
    have hN_le_ΦM : N ≤ ΦM := by
      change commCoverKernel G p ≤ ΦM
      rw [← hγ3_eq_N]; exact hL3_le_D.trans hD_le_ΦM
    have hG'_le_ΦM : commutator G ≤ ΦM := by
      intro g hg
      have hw : Additive.ofMul (πW ⟨g, hg⟩) ∈
          Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ⊔ U.map P :=
        htop_W ▸ Submodule.mem_top
      let S_ΦM : Submodule (ZMod p) (Additive (↥(commutator G) ⧸ N')) :=
        subgroupToSubmodule hp hW.2 ((ΦM.subgroupOf (commutator G)).map πW)
      have hle_S : Submodule.span (ZMod p) {w | ∃ u ∈ U, ∃ v ∈ U, β u v = w} ⊔ U.map P ≤ S_ΦM := by
        refine sup_le ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨u, hu, v, hv, rfl⟩
          rcases hu with ⟨x, hxK, hx⟩
          rcases hv with ⟨y, hyK, hy⟩
          have hu' : u = Additive.ofMul (πV x) := by rw [hx]; rfl
          have hv' : v = Additive.ofMul (πV y) := by rw [hy]; rfl
          rw [hu', hv', hβ_eq]
          refine ⟨⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩, ?_, rfl⟩
          exact hD_le_ΦM ⟨⁅(⟨x, Subgroup.mem_sup_left hxK⟩ : M), (⟨y, Subgroup.mem_sup_left hyK⟩ : M)⁆,
            Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
        · rintro _ ⟨u, hu, rfl⟩
          rcases hu with ⟨x, hxK, hx⟩
          have hu' : u = Additive.ofMul (πV x) := by rw [hx]; rfl
          rw [hu', hP_eq x (hxp_mem x)]
          refine ⟨⟨x ^ p, hxp_mem x⟩, ?_, rfl⟩
          have hxM : (⟨x, Subgroup.mem_sup_left hxK⟩ : M) ^ p ∈ frattini M :=
            (commutator_sup_pow_le_frattini hp (hpg.to_subgroup M))
              (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨⟨x, Subgroup.mem_sup_left hxK⟩, Subgroup.mem_top _, rfl⟩))
          exact ⟨(⟨x, Subgroup.mem_sup_left hxK⟩ : M) ^ p, hxM, rfl⟩
      rcases hle_S hw with ⟨z, hzΦ, hzW⟩
      simp only [toMul_ofMul] at hzW
      have hdiff : z.1⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff (z⁻¹ * ⟨g, hg⟩)).mp (by
        change πW (z⁻¹ * ⟨g, hg⟩) = 1; rw [map_mul, map_inv, hzW, inv_mul_cancel])
      have hg_eq : g = z.1 * (z.1⁻¹ * g) := by group
      rw [hg_eq]; exact ΦM.mul_mem hzΦ (hN_le_ΦM hdiff)
    -- Inside `M`, `K.subgroupOf M ⊔ frattini M = ⊤`, so `K.subgroupOf M = ⊤`, i.e., `M = K`!
    have hK_eq_M : K.subgroupOf M ⊔ frattini M = ⊤ := by
      rw [eq_top_iff]; intro m _
      have hm : m.1 ∈ K ⊔ commutator G := m.2
      rcases (mem_sup_iff_mul_of_normal_left (N := commutator G) (B := K) m.1).mp (sup_comm K (commutator G) ▸ hm) with
        ⟨c, hc, k, hk, hmk⟩
      rcases hG'_le_ΦM hc with ⟨f, hf, hfc⟩
      have hm_eq : m = f * ⟨k, Subgroup.mem_sup_left hk⟩ := Subtype.ext (by
        change f.1 = c at hfc; change m.1 = f.1 * k; rw [hfc, ← hmk])
      rw [hm_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hf) (Subgroup.mem_sup_left hk)
    have hK_top_M := eq_top_of_sup_frattini_eq_top hK_eq_M
    have hG'_le_K : commutator G ≤ K := fun g hg =>
      have : (⟨g, Subgroup.mem_sup_right hg⟩ : M) ∈ K.subgroupOf M := hK_top_M ▸ Subgroup.mem_top _
      this
    have hnc := lem_quotient_commutator_not_le hoff
    rcases hK with rfl | rfl | rfl | rfl
    · exact hnc (Or.inl hG'_le_K)
    · exact hnc (Or.inr (Or.inl hG'_le_K))
    · exact hnc (Or.inr (Or.inr (Or.inl hG'_le_K)))
    · exact hnc (Or.inr (Or.inr (Or.inr hG'_le_K)))
  -- Finally, at most ONE of the 4 pairwise distinct planes `U₁, U₂, U₃, U₄` can be `≤ V_τ` (since `finrank V_τ ≤ 2`)!
  have huniq : ∀ U U' : Submodule (ZMod p) (Additive (G ⧸ frattini G)),
      Module.finrank (ZMod p) U = 2 → Module.finrank (ZMod p) U' = 2 →
      U ≤ V_τ → U' ≤ V_τ → U = U' := by
    intro U U' hU hU' hle hle'
    have h1 : U = V_τ := Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)
    have h2 : U' = V_τ := Submodule.eq_of_le_of_finrank_eq hle' (by have := Submodule.finrank_mono hle'; omega)
    exact h1.trans h2.symm
  by_cases h1 : U₁ ≤ V_τ
  · right; right; right
    refine ⟨hcond_of_not_le G₂ (Or.inr (Or.inl rfl)) (fun h2 => hne_U.1 (huniq U₁ U₂ hdim_U.1 hdim_U.2.1 h1 h2)),
      hcond_of_not_le G₃ (Or.inr (Or.inr (Or.inl rfl))) (fun h3 => hne_U.2.1 (huniq U₁ U₃ hdim_U.1 hdim_U.2.2.1 h1 h3)),
      hcond_of_not_le G₄ (Or.inr (Or.inr (Or.inr rfl))) (fun h4 => hne_U.2.2.1 (huniq U₁ U₄ hdim_U.1 hdim_U.2.2.2 h1 h4))⟩
  · by_cases h2 : U₂ ≤ V_τ
    · right; right; left
      refine ⟨hcond_of_not_le G₁ (Or.inl rfl) h1,
        hcond_of_not_le G₃ (Or.inr (Or.inr (Or.inl rfl))) (fun h3 => hne_U.2.2.2.1 (huniq U₂ U₃ hdim_U.2.1 hdim_U.2.2.1 h2 h3)),
        hcond_of_not_le G₄ (Or.inr (Or.inr (Or.inr rfl))) (fun h4 => hne_U.2.2.2.2.1 (huniq U₂ U₄ hdim_U.2.1 hdim_U.2.2.2 h2 h4))⟩
    · by_cases h3 : U₃ ≤ V_τ
      · right; left
        refine ⟨hcond_of_not_le G₁ (Or.inl rfl) h1,
          hcond_of_not_le G₂ (Or.inr (Or.inl rfl)) h2,
          hcond_of_not_le G₄ (Or.inr (Or.inr (Or.inr rfl))) (fun h4 => hne_U.2.2.2.2.2 (huniq U₃ U₄ hdim_U.2.2.1 hdim_U.2.2.2 h3 h4))⟩
      · left
        exact ⟨hcond_of_not_le G₁ (Or.inl rfl) h1,
          hcond_of_not_le G₂ (Or.inr (Or.inl rfl)) h2,
          hcond_of_not_le G₃ (Or.inr (Or.inr (Or.inl rfl))) h3⟩

end Theorem7

end InfoTheory.PaperProofs.IngletonOddOrderGroups
