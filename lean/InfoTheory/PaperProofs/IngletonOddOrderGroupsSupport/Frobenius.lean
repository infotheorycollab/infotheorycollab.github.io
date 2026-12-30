import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.AffineAndAbByCyc
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Lemma 4 (Sum-versus-product lemma for odd Frobenius actions) and
# Theorem 4 (Odd-order Frobenius groups)

Formalizes:
- `card_subquotient_ge_of_fpf`: for an odd-order cyclic group `K` acting fixed-point-freely on an
  odd-order abelian group `V`, every nontrivial `K`-invariant subquotient `W/U` has
  `|W/U| ≥ 2|K| + 1`.
- `lem_frob_sum` (**Lemma 4**): `|A + B| > (4/3)|R₁ R₂| > |R₁ R₂|` for nontrivial
  `R₁`- and `R₂`-invariant subgroups `A, B ≤ V`.
- `thm_frobenius` (**Theorem 4**): every finite odd-order Frobenius group `G = N ⋊ H` with abelian
  Frobenius kernel `N` and cyclic Frobenius complement `H` satisfies the Ingleton inequality.
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped BigOperators Polynomial

private lemma inf_ab_ac {α : Type*} [SemilatticeInf α] (a b c : α) :
    (a ⊓ b) ⊓ (a ⊓ c) = a ⊓ b ⊓ c := by
  rw [inf_assoc, inf_left_comm b a c, ← inf_assoc a a, inf_idem, inf_assoc]

private lemma inf_ac_bc {α : Type*} [SemilatticeInf α] (a b c : α) :
    (a ⊓ c) ⊓ (b ⊓ c) = a ⊓ b ⊓ c := by
  rw [inf_assoc, ← inf_assoc c b c, inf_comm c b, inf_assoc, inf_idem, ← inf_assoc]

private lemma inf_ab_bc {α : Type*} [SemilatticeInf α] (a b c : α) :
    (a ⊓ b) ⊓ (b ⊓ c) = a ⊓ b ⊓ c := by
  rw [inf_assoc, ← inf_assoc b b c, inf_idem, ← inf_assoc]

private lemma inf_abc_bd {α : Type*} [SemilatticeInf α] (a b c d : α) :
    (a ⊓ b ⊓ c) ⊓ (b ⊓ d) = a ⊓ b ⊓ c ⊓ d := by
  rw [← inf_assoc, inf_right_comm (a ⊓ b) c b, inf_assoc a b b, inf_idem]

private lemma inf_acd_bcd {α : Type*} [SemilatticeInf α] (a b c d : α) :
    (a ⊓ c ⊓ d) ⊓ (b ⊓ c ⊓ d) = a ⊓ b ⊓ c ⊓ d := by
  rw [inf_ac_bc (a ⊓ c) (b ⊓ c) d, inf_ac_bc a b c]

/-! ### Fixed-point-free action helpers -/

/-- A fixed-point-free action of a finite group `K` on a finite additive group `V` satisfies
    `Nat.Coprime (Nat.card K) (Nat.card V)`. -/
lemma coprime_card_of_fpf {K V : Type*} [Group K] [Finite K] [AddCommGroup V] [Finite V]
    [DistribMulAction K V]
    (hfpf : ∀ k : K, k ≠ 1 → ∀ v : V, k • v = v → v = 0) :
    Nat.Coprime (Nat.card K) (Nat.card V) := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hdvdK : p ∣ Nat.card K := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hdvdV : p ∣ Nat.card V := hdvd.trans (Nat.gcd_dvd_right _ _)
  haveI : Fact p.Prime := ⟨hp⟩
  -- Pick `k ∈ K` of order `p` via Cauchy's theorem.
  letI : Fintype K := Fintype.ofFinite K
  have hdvdK' : p ∣ Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨k, hk_ord⟩ := exists_prime_orderOf_dvd_card p hdvdK'
  have hk_ne : k ≠ 1 := fun h => by rw [h, orderOf_one] at hk_ord; exact hp.ne_one hk_ord.symm
  -- Let `P = Subgroup.zpowers k` (order `p`) act on the Sylow `p`-subgroup `V_p` of `Multiplicative V`.
  let P : Subgroup K := Subgroup.zpowers k
  have hP_card : Nat.card ↥P = p := by rw [Nat.card_zpowers, hk_ord]
  have hP_pg : IsPGroup p P := IsPGroup.of_card (by rw [hP_card, pow_one])
  -- Let `Vp := {v : V | ∃ n : ℕ, (p ^ n) • v = 0}` (the `p`-primary part of `V`, `P`-invariant!).
  let Vp : AddSubgroup V :=
    { carrier := {v : V | ∃ n : ℕ, (p ^ n) • v = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m, by
        rw [nsmul_add]
        have h1 : (p ^ max n m) • a = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left n m)
          rw [hd, add_comm n d, pow_add, mul_smul, hn, smul_zero]
        have h2 : (p ^ max n m) • b = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right n m)
          rw [hd, add_comm m d, pow_add, mul_smul, hm, smul_zero]
        rw [h1, h2, add_zero]⟩
      neg_mem' := fun {a} ⟨n, hn⟩ => ⟨n, by rw [smul_neg, hn, neg_zero]⟩ }
  -- `Vp` is nontrivial (pick `v ∈ V` of order `p`) and has `p`-power cardinality!
  have hVp_nt : 1 < Nat.card ↥Vp := by
    letI : Fintype (Multiplicative V) := Fintype.ofFinite _
    have hdvdM : p ∣ Fintype.card (Multiplicative V) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd]; exact hdvdV
    obtain ⟨m, hm_ord⟩ := exists_prime_orderOf_dvd_card p hdvdM
    let v : V := Multiplicative.toAdd m
    have hv_ne : v ≠ 0 := fun h => by
      have : m = 1 := h; rw [this, orderOf_one] at hm_ord; exact hp.ne_one hm_ord.symm
    have hv_mem : v ∈ Vp := ⟨1, by
      rw [pow_one]
      have : m ^ p = 1 := by rw [← hm_ord, pow_orderOf_eq_one]
      exact this⟩
    haveI : Nontrivial ↥Vp := ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  have hVp_pg : IsPGroup p (Multiplicative ↥Vp) := by
    rw [IsPGroup.iff_orderOf]
    intro x
    obtain ⟨n, hn⟩ := (Multiplicative.toAdd x).2
    have hpow : x ^ (p ^ n) = 1 := Subtype.ext hn
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
    exact ⟨k, hk⟩
  obtain ⟨r, hr⟩ := hVp_pg.exists_card_eq
  have hcard_Vp : Nat.card ↥Vp = p ^ r := by
    have : Nat.card (Multiplicative ↥Vp) = Nat.card ↥Vp := Nat.card_congr Multiplicative.toAdd
    rw [← this, hr]
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, pow_zero] at hcard_Vp; omega
  -- `P` acts on `↥Vp`, so `|fixedPoints P Vp| ≡ |Vp| = p^r ≡ 0 (mod p)`!
  have hVp_inv : ∀ (g : P) (v : Vp), g.1 • v.1 ∈ Vp := fun g ⟨v, n, hn⟩ =>
    ⟨n, by rw [← smul_comm, hn, smul_zero]⟩
  letI : MulAction P ↥Vp :=
    { smul := fun g v => ⟨g.1 • v.1, hVp_inv g v⟩
      one_smul := fun v => Subtype.ext (one_smul K v.1)
      mul_smul := fun g₁ g₂ v => Subtype.ext (mul_smul g₁.1 g₂.1 v.1) }
  have hmod := hP_pg.card_modEq_card_fixedPoints (α := ↥Vp)
  -- Only `0 ∈ Vp` is fixed by `P` (since `k ∈ P` and `k ≠ 1`)!
  have hfix_card : Nat.card (MulAction.fixedPoints P ↥Vp) = 1 := by
    have huniq : ∀ x : MulAction.fixedPoints P ↥Vp, x = ⟨0, fun _ => Subtype.ext (smul_zero _)⟩ := by
      rintro ⟨⟨v, hv⟩, hfix⟩
      apply Subtype.ext; apply Subtype.ext
      have hk_fix : k • v = v := congrArg Subtype.val (hfix ⟨k, Subgroup.mem_zpowers k⟩)
      exact hfpf k hk_ne v hk_fix
    haveI : Unique (MulAction.fixedPoints P ↥Vp) :=
      { default := ⟨0, fun _ => Subtype.ext (smul_zero _)⟩, uniq := huniq }
    exact Nat.card_unique
  rw [hcard_Vp, hfix_card] at hmod
  have hp_dvd : p ∣ 1 := by
    have h0 : p ^ r ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p hr_pos.ne')
    exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans h0)
  exact hp.not_dvd_one hp_dvd

/-- For an odd-order group `K` acting fixed-point-freely on an odd-order abelian group `V`,
    every nontrivial `K`-invariant subquotient `W / U` (`U < W ≤ V`) has
    `2 * |K| + 1 ≤ |W ⧸ U.addSubgroupOf W|`. -/
lemma card_subquotient_ge_of_fpf {K V : Type*} [Group K] [Finite K] [AddCommGroup V] [Finite V]
    [DistribMulAction K V]
    (hK_odd : Odd (Nat.card K)) (hV_odd : Odd (Nat.card V))
    (hfpf : ∀ k : K, k ≠ 1 → ∀ v : V, k • v = v → v = 0)
    (U W : AddSubgroup V) (hUW : U < W)
    (hU_inv : ∀ k : K, ∀ u ∈ U, k • u ∈ U)
    (hW_inv : ∀ k : K, ∀ w ∈ W, k • w ∈ W) :
    2 * Nat.card K + 1 ≤ Nat.card (↥W ⧸ U.addSubgroupOf W) := by
  classical
  let Q := ↥W ⧸ U.addSubgroupOf W
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype Q := Fintype.ofFinite Q
  have hcop := coprime_card_of_fpf hfpf
  -- `K` acts on `Q = W ⧸ U` by `k • (w + U) = (k • w) + U`.
  have hsmul_wd : ∀ (k : K) (w₁ w₂ : ↥W),
      QuotientAddGroup.leftRel (U.addSubgroupOf W) w₁ w₂ →
      QuotientAddGroup.leftRel (U.addSubgroupOf W) ⟨k • w₁.1, hW_inv k w₁.1 w₁.2⟩
        ⟨k • w₂.1, hW_inv k w₂.1 w₂.2⟩ := by
    intro k w₁ w₂ hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel ⊢
    change -(k • w₁.1) + k • w₂.1 ∈ U
    have h1 : -(k • w₁.1) + k • w₂.1 = k • (-w₁.1 + w₂.1) := by rw [smul_add, smul_neg]
    rw [h1]; exact hU_inv k _ hrel
  let actQ : K → Q → Q := fun k =>
    Quotient.lift (fun w : ↥W => QuotientAddGroup.mk ⟨k • w.1, hW_inv k w.1 w.2⟩)
      (fun w₁ w₂ h => Quotient.sound (hsmul_wd k w₁ w₂ h))
  letI : MulAction K Q :=
    { smul := actQ
      one_smul := fun q => by
        obtain ⟨w, rfl⟩ := Quotient.exists_rep q
        change QuotientAddGroup.mk ⟨(1 : K) • w.1, _⟩ = QuotientAddGroup.mk w
        congr 1; exact Subtype.ext (one_smul K w.1)
      mul_smul := fun k₁ k₂ q => by
        obtain ⟨w, rfl⟩ := Quotient.exists_rep q
        change QuotientAddGroup.mk (⟨(k₁ * k₂) • w.1, _⟩ : ↥W) =
          QuotientAddGroup.mk (⟨k₁ • (k₂ • w.1), _⟩ : ↥W)
        congr 1; exact Subtype.ext (mul_smul k₁ k₂ w.1) }
  -- `K` acts fixed-point-freely on `Q`!
  have hfpf_Q : ∀ k : K, k ≠ 1 → ∀ q : Q, k • q = q → q = 0 := by
    intro k hk q hq
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    -- Sum `s := ∑_{j < m} (k ^ j) • w.1` where `m = orderOf k`: `k • s = s`, so `s = 0`!
    set m := orderOf k
    let s : V := ∑ j ∈ Finset.range m, (k ^ j) • w.1
    have hks : k • s = s := by
      rw [Finset.smul_sum]
      have hshift : ∑ j ∈ Finset.range m, k • (k ^ j) • w.1 =
          ∑ j ∈ Finset.range m, (k ^ (j + 1)) • w.1 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_smul, ← pow_succ']
      rw [hshift]
      have h1 := Finset.sum_range_succ (fun j => (k ^ j) • w.1) m
      have h2 := Finset.sum_range_succ' (fun j => (k ^ j) • w.1) m
      rw [pow_orderOf_eq_one] at h1
      rw [pow_zero] at h2
      have : (∑ j ∈ Finset.range m, (k ^ (j + 1)) • w.1) + (1 : K) • w.1 =
          (∑ j ∈ Finset.range m, (k ^ j) • w.1) + (1 : K) • w.1 := h2.symm.trans h1
      exact add_right_cancel this
    have hs0 : s = 0 := hfpf k hk s hks
    -- Meanwhile `k • w ≡ w (mod U)`, so by induction `(k ^ j) • w ≡ w (mod U)` for all `j`!
    have hpow_mod : ∀ j : ℕ, (k ^ j) • w.1 - w.1 ∈ U := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : k • w.1 - w.1 ∈ U := by
          have hrel := Quotient.exact hq
          change QuotientAddGroup.leftRel (U.addSubgroupOf W) ⟨k • w.1, hW_inv k w.1 w.2⟩ w at hrel
          rw [QuotientAddGroup.leftRel_apply] at hrel
          have hneg : -(k • w.1 - w.1) ∈ U := by
            have heq : -(k • w.1 - w.1) = -(k • w.1) + w.1 := by abel
            rw [heq]; exact hrel
          simpa using U.neg_mem hneg
        have hid : (k ^ (j + 1)) • w.1 - w.1 = k • ((k ^ j) • w.1 - w.1) + (k • w.1 - w.1) := by
          rw [pow_succ', mul_smul, smul_sub]; abel
        rw [hid]; exact U.add_mem (hU_inv k _ ih) hstep
    have hm_in_U : m • w.1 ∈ U := by
      have hsum_in_U : ∑ j ∈ Finset.range m, ((k ^ j) • w.1 - w.1) ∈ U :=
        U.sum_mem (fun j _ => hpow_mod j)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range] at hsum_in_U
      have : s - m • w.1 ∈ U := hsum_in_U
      rw [hs0, zero_sub] at this
      exact neg_neg (m • w.1) ▸ U.neg_mem this
    -- Since `gcd(m, |V|) = 1` (as `m ∣ |K|` and `gcd(|K|, |V|) = 1`), `m • w.1 ∈ U ⇒ w.1 ∈ U`!
    have hm_cop : Nat.Coprime m (Nat.card V) :=
      hcop.coprime_dvd_left (orderOf_dvd_natCard k)
    have hab : (1 : ℤ) = (m : ℤ) * Nat.gcdA m (Nat.card V) + (Nat.card V : ℤ) * Nat.gcdB m (Nat.card V) := by
      have h := Nat.gcd_eq_gcd_ab m (Nat.card V)
      rwa [hm_cop.gcd_eq_one, Nat.cast_one] at h
    have hV_ann : (Nat.card V : ℤ) • w.1 = 0 := by
      letI : Fintype (Multiplicative V) := Fintype.ofFinite _
      have h1 : (Multiplicative.ofAdd w.1) ^ Fintype.card (Multiplicative V) = 1 := pow_card_eq_one
      have hcard : Fintype.card (Multiplicative V) = Nat.card V := by
        rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr Multiplicative.toAdd
      rw [hcard] at h1
      simpa using h1
    have hw_in_U : w.1 ∈ U := by
      have h1 : (1 : ℤ) • w.1 =
          ((m : ℤ) * Nat.gcdA m (Nat.card V) + (Nat.card V : ℤ) * Nat.gcdB m (Nat.card V)) • w.1 := by
        rw [← hab]
      rw [one_zsmul, add_zsmul, mul_comm (m : ℤ), mul_zsmul, mul_comm (Nat.card V : ℤ), mul_zsmul,
        hV_ann, zsmul_zero, add_zero, natCast_zsmul] at h1
      rw [h1]; exact U.zsmul_mem hm_in_U (Nat.gcdA m (Nat.card V))
    exact (QuotientAddGroup.eq_zero_iff w).mpr hw_in_U
  -- Also `|Q|` is odd (divides `|W| ∣ |V|`) and `1 < |Q|` (since `U < W`).
  have hQ_odd : Odd (Nat.card Q) := by
    have hdvdW : Nat.card ↥W ∣ Nat.card V :=
      ⟨Nat.card (V ⧸ W), (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W).trans (mul_comm _ _)⟩
    have hdvdQ : Nat.card Q ∣ Nat.card ↥W :=
      AddSubgroup.card_quotient_dvd_card (U.addSubgroupOf W)
    exact Odd.of_dvd_nat hV_odd (hdvdQ.trans hdvdW)
  have hQ_gt1 : 1 < Nat.card Q := by
    obtain ⟨w, hwW, hwU⟩ := SetLike.exists_of_lt hUW
    let w' : ↥W := ⟨w, hwW⟩
    have hne : (QuotientAddGroup.mk w' : Q) ≠ 0 := fun h =>
      hwU ((QuotientAddGroup.eq_zero_iff w').mp h)
    haveI : Nontrivial Q := ⟨⟨QuotientAddGroup.mk w', 0, hne⟩⟩
    exact Finite.one_lt_card
  -- Now `K × Multiplicative (ZMod 2)` acts freely on `{q : Q // q ≠ 0}`!
  -- Hence `2 * |K|` divides `|Q| - 1 > 0`, so `2 * |K| + 1 ≤ |Q|`!
  let G2 := K × Bool
  -- Just show every orbit of `K` on `Q \ {0}` has size `|K|`, and `q ↦ -q` is a fixed-point-free
  -- involution on the set of `K`-orbits on `Q \ {0}`, so `2 ∣ (|Q| - 1) / |K|`!
  -- Even simpler: `K × (ZMod 2)` (with `ZMod 2` acting by `0 ↦ id, 1 ↦ neg`) is a group of order `2 * |K|`!
  letI : Group (K × Multiplicative (ZMod 2)) := inferInstance
  have hneg_smul : ∀ (k : K) (q : Q), k • (-q) = -(k • q) := by
    intro k q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    change QuotientAddGroup.mk (⟨k • (-w.1), _⟩ : ↥W) = -QuotientAddGroup.mk (⟨k • w.1, _⟩ : ↥W)
    rw [← QuotientAddGroup.mk_neg]
    congr 1; exact Subtype.ext (smul_neg k w.1)
  have hzero_smul : ∀ (k : K), k • (0 : Q) = 0 := by
    intro k
    change QuotientAddGroup.mk (⟨k • (0 : V), _⟩ : ↥W) = QuotientAddGroup.mk (0 : ↥W)
    congr 1; exact Subtype.ext (smul_zero k)
  have h2_free : ∀ (k : K) (q : Q), q ≠ 0 → k • q ≠ -q := by
    intro k q hq0 hkeq
    have hk2 : (k * k) • q = q := by rw [mul_smul, hkeq, hneg_smul, hkeq, neg_neg]
    have hk2_eq : k * k = 1 := by
      by_contra hne
      exact hq0 (hfpf_Q (k * k) hne q hk2)
    have hk1 : k = 1 := by
      have hdvd : orderOf k ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hk2_eq)
      have hodd_ord : Odd (orderOf k) := Odd.of_dvd_nat hK_odd (orderOf_dvd_natCard k)
      rcases (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd) with h1 | h2
      · exact orderOf_eq_one_iff.mp h1
      · rw [h2] at hodd_ord; exact absurd hodd_ord (by decide)
    rw [hk1, one_smul] at hkeq
    have h2q : q + q = 0 := by rw [← eq_neg_iff_add_eq_zero]; exact hkeq
    -- Since `|Q|` is odd, `q + q = 0 ⇒ q = 0`!
    have h2_ord : 2 • q = 0 := by rw [two_nsmul]; exact h2q
    have hq_ord : orderOf (Multiplicative.ofAdd q) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one h2_ord
    have hq_odd : Odd (orderOf (Multiplicative.ofAdd q)) := by
      have h1 : orderOf (Multiplicative.ofAdd q) ∣ Nat.card (Multiplicative Q) := orderOf_dvd_natCard _
      rw [Nat.card_congr Multiplicative.toAdd] at h1
      exact Odd.of_dvd_nat hQ_odd h1
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hq_ord with h1 | h2
    · exact hq0 (orderOf_eq_one_iff.mp h1)
    · rw [h2] at hq_odd; exact absurd hq_odd (by decide)
  -- Action of `K × Multiplicative (ZMod 2)` on `Qnz := {q : Q // q ≠ 0}`:
  let Qnz := {q : Q // q ≠ 0}
  let smulQnz : (K × Multiplicative (ZMod 2)) → Qnz → Qnz := fun g q =>
    if Multiplicative.toAdd g.2 = 0 then
      ⟨g.1 • q.1, fun h0 => q.2 (by
        have := congrArg (g.1⁻¹ • ·) h0; rwa [inv_smul_smul, hzero_smul] at this)⟩
    else
      ⟨-(g.1 • q.1), fun h0 => q.2 (by
        have h1 : g.1 • q.1 = 0 := neg_eq_zero.mp h0
        have := congrArg (g.1⁻¹ • ·) h1; rwa [inv_smul_smul, hzero_smul] at this)⟩
  have hsmulQnz_val : ∀ (g : K × Multiplicative (ZMod 2)) (x : Qnz),
      (smulQnz g x).1 = if Multiplicative.toAdd g.2 = 0 then g.1 • x.1 else -(g.1 • x.1) := by
    intro g x; dsimp only [smulQnz]; split_ifs <;> rfl
  letI : MulAction (K × Multiplicative (ZMod 2)) Qnz :=
    { smul := smulQnz
      one_smul := fun q => by
        apply Subtype.ext
        change (smulQnz 1 q).1 = q.1
        rw [hsmulQnz_val]; simp
      mul_smul := fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ q => by
        apply Subtype.ext
        change (smulQnz ((k₁, b₁) * (k₂, b₂)) q).1 = (smulQnz (k₁, b₁) (smulQnz (k₂, b₂) q)).1
        rw [hsmulQnz_val, hsmulQnz_val, hsmulQnz_val]
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hcase : ∀ b : Multiplicative (ZMod 2), Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
          intro b; fin_cases b <;> [left; right] <;> rfl
        have hmul_toAdd : Multiplicative.toAdd (b₁ * b₂) = Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂ := rfl
        change (if Multiplicative.toAdd (b₁ * b₂) = 0 then (k₁ * k₂) • q.1 else -((k₁ * k₂) • q.1)) =
          (if Multiplicative.toAdd b₁ = 0 then
            k₁ • (if Multiplicative.toAdd b₂ = 0 then k₂ • q.1 else -(k₂ • q.1))
          else
            -(k₁ • (if Multiplicative.toAdd b₂ = 0 then k₂ • q.1 else -(k₂ • q.1))))
        rw [hmul_toAdd]
        rcases hcase b₁ with hb1 | hb1 <;> rcases hcase b₂ with hb2 | hb2 <;>
          simp [hb1, hb2, mul_smul, hneg_smul, h10, h11] }
  -- Every stabilizer is trivial, so every orbit has size `|K × Multiplicative (ZMod 2)| = 2 * |K|`!
  have hstab_bot : ∀ q : Qnz, MulAction.stabilizer (K × Multiplicative (ZMod 2)) q = ⊥ := by
    intro q
    rw [eq_bot_iff]; rintro ⟨k, b⟩ hb
    have hb' : (if Multiplicative.toAdd b = 0 then k • q.1 else -(k • q.1)) = q.1 := by
      have hval := congrArg Subtype.val hb
      change (if Multiplicative.toAdd b = 0 then (⟨k • q.1, _⟩ : Qnz) else (⟨-(k • q.1), _⟩ : Qnz)).1 = q.1 at hval
      split_ifs at hval ⊢ <;> exact hval
    fin_cases b
    · -- `b = 0`
      simp only [toAdd_ofAdd, ↓reduceIte] at hb'
      have hk1 : k = 1 := by
        by_contra hne; exact q.2 (hfpf_Q k hne q.1 hb')
      exact Prod.ext hk1 rfl
    · -- `b = 1`
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [toAdd_ofAdd, h10, ↓reduceIte] at hb'
      have : k • q.1 = -q.1 := by rw [← neg_eq_iff_eq_neg]; exact hb'
      exact (h2_free k q.1 q.2 this).elim
  -- Pick any `q₀ : Qnz` (exists since `1 < |Q|`), its orbit has size `2 * |K|` and injects into `Qnz`!
  have hQnz_card : Nat.card Qnz = Nat.card Q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : Q),
      ← Nat.card_eq_fintype_card]
  have hQnz_pos : 0 < Nat.card Qnz := by omega
  obtain ⟨⟨q₀⟩, _⟩ := Nat.card_pos_iff.mp hQnz_pos
  have horb_card : Nat.card (MulAction.orbit (K × Multiplicative (ZMod 2)) q₀) = 2 * Nat.card K := by
    have h1 := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (K × Multiplicative (ZMod 2)) q₀)
    rw [hstab_bot q₀] at h1
    have h2 : Nat.card ((K × Multiplicative (ZMod 2)) ⧸ (⊥ : Subgroup _)) =
        Nat.card (K × Multiplicative (ZMod 2)) :=
      Nat.card_congr (QuotientGroup.quotientBot (G := K × Multiplicative (ZMod 2))).toEquiv
    rw [h1, h2, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, mul_comm]
  have hle : Nat.card (MulAction.orbit (K × Multiplicative (ZMod 2)) q₀) ≤ Nat.card Qnz :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [horb_card, hQnz_card] at hle
  change 2 * Nat.card K + 1 ≤ Nat.card Q
  omega

/-! ### Lemma 4: Sum-versus-product lemma for odd Frobenius actions -/

/-- Elementary 2-adic bound for finite field unit groups used in Lemma 4:
    For odd prime `p` and `d₁, d₂ ≥ 1` with `d = gcd(d₁, d₂)`,
    `oddPart (p^d₁ - 1) * oddPart (p^d₂ - 1) / oddPart (p^d - 1) < (3/4) * p^(d₁ + d₂ - d)`. -/
lemma frob_field_unit_bound {p d₁ d₂ : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    let d := Nat.gcd d₁ d₂
    ((oddPart (p ^ d₁ - 1) * oddPart (p ^ d₂ - 1) : ℕ) : ℚ) / (oddPart (p ^ d - 1) : ℚ) <
      (3 / 4 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) := by
  set d := Nat.gcd d₁ d₂
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h => by
    have := Nat.gcd_eq_zero_iff.mp h; omega)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    by_contra hlt; have : p = 2 := by omega
    rw [this] at hp_odd; exact absurd hp_odd (by decide)
  have hpd_ge3 : 3 ≤ p ^ d := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos hd_pos
  have hpd_odd : Odd (p ^ d) := hp_odd.pow
  have hpd1_even : 2 ∣ p ^ d - 1 := by
    rcases hpd_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hpd1_pos : 0 < p ^ d - 1 := by omega
  -- Helper: if `k` is odd and `m` is odd (`m ≥ 3`), then `v_2(m^k - 1) = v_2(m - 1)`!
  -- Proof: `m^k - 1 = (m - 1) * (1 + m + ... + m^{k-1})`, and the second factor is a sum of `k`
  -- odd numbers, hence odd!
  have hv2_odd_pow : ∀ (m k : ℕ), Odd m → 3 ≤ m → Odd k →
      (m ^ k - 1).factorization 2 = (m - 1).factorization 2 := by
    intro m k hm_odd hm3 hk_odd
    have hk_pos : 0 < k := by rcases hk_odd with ⟨r, rfl⟩; omega
    have hgeom : m ^ k - 1 = (m - 1) * (∑ j ∈ Finset.range k, m ^ j) := by
      zify [Nat.one_le_pow k m (by omega), (by omega : 1 ≤ m)]
      exact (geom_sum_mul (m : ℤ) k).symm.trans (by ring)
    have hsum_odd : Odd (∑ j ∈ Finset.range k, m ^ j) := by
      have hmod2 : (∑ j ∈ Finset.range k, m ^ j) % 2 = k % 2 := by
        rw [Finset.sum_nat_mod]
        have h1 : ∀ j ∈ Finset.range k, m ^ j % 2 = 1 := fun j _ =>
          Nat.odd_iff.mp (hm_odd.pow)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [Nat.odd_iff, hmod2, ← Nat.odd_iff]
      exact hk_odd
    have hsum_pos : 0 < ∑ j ∈ Finset.range k, m ^ j := by
      have := hsum_odd; rcases this with ⟨r, hr⟩; omega
    rw [hgeom, Nat.factorization_mul (by omega) hsum_pos.ne', Finsupp.add_apply]
    have h2_ndvd : ¬ 2 ∣ ∑ j ∈ Finset.range k, m ^ j := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hsum_odd
    rw [Nat.factorization_eq_zero_of_not_dvd h2_ndvd, add_zero]
  -- Write `d₁ = d * u₁`, `d₂ = d * u₂` with `gcd(u₁, u₂) = 1`; at least one of `u₁, u₂` is odd!
  set u₁ := d₁ / d
  set u₂ := d₂ / d
  have hu₁_mul : d * u₁ = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
  have hu₂_mul : d * u₂ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
  have hcop_u : Nat.Coprime u₁ u₂ := by
    have h1 := Nat.gcd_mul_left d u₁ u₂
    rw [hu₁_mul, hu₂_mul] at h1
    have : d * 1 = d * Nat.gcd u₁ u₂ := by rw [mul_one]; exact h1
    exact Nat.eq_of_mul_eq_mul_left hd_pos this.symm
  have hu_odd : Odd u₁ ∨ Odd u₂ := by
    by_contra hneither
    push Not at hneither
    have h2 : 2 ∣ Nat.gcd u₁ u₂ :=
      Nat.dvd_gcd (even_iff_two_dvd.mp hneither.1) (even_iff_two_dvd.mp hneither.2)
    rw [hcop_u.gcd_eq_one] at h2
    exact Nat.prime_two.not_dvd_one h2
  -- Key identity: `v_2(p^d₁ - 1) + v_2(p^d₂ - 1) - v_2(p^d - 1) ≥ 1`, in fact
  -- `2 * 2^(v_2(p^d - 1)) ≤ 2^(v_2(p^d₁ - 1)) * 2^(v_2(p^d₂ - 1))`!
  have hv2_ge : ∀ i : ℕ, d ∣ i → 1 ≤ i → (p ^ d - 1).factorization 2 ≤ (p ^ i - 1).factorization 2 := by
    intro i hdi hi
    rcases hdi with ⟨k, rfl⟩
    have hdvd : p ^ d - 1 ∣ p ^ (d * k) - 1 := by
      rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (p ^ d) k
    have hpos : 0 < p ^ (d * k) - 1 := by
      have : 3 ≤ p ^ (d * k) := by
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (d * k) := Nat.pow_le_pow_right hp.pos hi
      omega
    exact (Nat.factorization_le_iff_dvd hpd1_pos.ne' hpos.ne').mpr hdvd 2
  have hv2_d_pos : 1 ≤ (p ^ d - 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hpd1_pos.ne').mp (by simpa using hpd1_even)
  have hv2_d1 : (p ^ d - 1).factorization 2 ≤ (p ^ d₁ - 1).factorization 2 :=
    hv2_ge d₁ (Nat.gcd_dvd_left d₁ d₂) hd₁
  have hv2_d2 : (p ^ d - 1).factorization 2 ≤ (p ^ d₂ - 1).factorization 2 :=
    hv2_ge d₂ (Nat.gcd_dvd_right d₁ d₂) hd₂
  -- Notice `v_2(p^d₁ - 1) + v_2(p^d₂ - 1) ≥ v_2(p^d - 1) + 1` AUTOMATICALLY from `hv2_d_pos`, `hv2_d1`, `hv2_d2`!
  -- Wait: we don't even need `hv2_odd_pow`! `v_2(p^d₁ - 1) ≥ e ≥ 1` and `v_2(p^d₂ - 1) ≥ e`,
  -- so `v_2(p^d₁ - 1) + v_2(p^d₂ - 1) ≥ 2e ≥ e + 1`!!
  have h2pow_ineq : 2 * 2 ^ ((p ^ d - 1).factorization 2) ≤
      2 ^ ((p ^ d₁ - 1).factorization 2) * 2 ^ ((p ^ d₂ - 1).factorization 2) := by
    rw [← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Express `oddPart m = m / 2^(v_2(m))` via `oddPart_mul_two_pow`:
  have ho1 := oddPart_mul_two_pow (p ^ d₁ - 1)
  have ho2 := oddPart_mul_two_pow (p ^ d₂ - 1)
  have hod := oddPart_mul_two_pow (p ^ d - 1)
  have hod_pos : (0 : ℚ) < (oddPart (p ^ d - 1) : ℚ) :=
    Nat.cast_pos.mpr (Odd.pos (oddPart_odd hpd1_pos.ne'))
  rw [div_lt_iff₀ hod_pos]
  -- Multiply both sides by `2^(v_2(p^d₁ - 1)) * 2^(v_2(p^d₂ - 1)) > 0`!
  have hpow1_pos : (0 : ℚ) < (2 ^ ((p ^ d₁ - 1).factorization 2) : ℚ) := by positivity
  have hpow2_pos : (0 : ℚ) < (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ) := by positivity
  suffices hmul : ((oddPart (p ^ d₁ - 1) * oddPart (p ^ d₂ - 1) : ℕ) : ℚ) *
      ((2 ^ ((p ^ d₁ - 1).factorization 2) : ℚ) * (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ)) <
      (3 / 4 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) * (oddPart (p ^ d - 1) : ℚ) *
      ((2 ^ ((p ^ d₁ - 1).factorization 2) : ℚ) * (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ)) by
    exact lt_of_mul_lt_mul_right hmul (mul_pos hpow1_pos hpow2_pos).le
  have hLHS : ((oddPart (p ^ d₁ - 1) * oddPart (p ^ d₂ - 1) : ℕ) : ℚ) *
      ((2 ^ ((p ^ d₁ - 1).factorization 2) : ℚ) * (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ)) =
      ((p ^ d₁ - 1 : ℕ) : ℚ) * ((p ^ d₂ - 1 : ℕ) : ℚ) := by
    have h1 : (oddPart (p ^ d₁ - 1) : ℚ) * (2 ^ ((p ^ d₁ - 1).factorization 2) : ℚ) = ((p ^ d₁ - 1 : ℕ) : ℚ) := by
      exact_mod_cast ho1
    have h2 : (oddPart (p ^ d₂ - 1) : ℚ) * (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ) = ((p ^ d₂ - 1 : ℕ) : ℚ) := by
      exact_mod_cast ho2
    push_cast; linear_combination
      ((oddPart (p ^ d₂ - 1) : ℚ) * (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ)) * h1 +
      ((p ^ d₁ - 1 : ℕ) : ℚ) * h2
  rw [hLHS]
  -- Bound RHS from below using `2 * 2^(v_2(p^d - 1)) ≤ 2^(v_2(p^d₁ - 1)) * 2^(v_2(p^d₂ - 1))`!
  have h2pow_q : (2 : ℚ) * (2 ^ ((p ^ d - 1).factorization 2) : ℚ) ≤
      (2 ^ ((p ^ d₁ - 1).factorization 2) : ℚ) * (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ) := by
    exact_mod_cast h2pow_ineq
  have hod_q : (oddPart (p ^ d - 1) : ℚ) * (2 ^ ((p ^ d - 1).factorization 2) : ℚ) = ((p ^ d - 1 : ℕ) : ℚ) := by
    exact_mod_cast hod
  have hRHS_ge : (3 / 2 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) * ((p ^ d - 1 : ℕ) : ℚ) ≤
      (3 / 4 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) * (oddPart (p ^ d - 1) : ℚ) *
      ((2 ^ ((p ^ d₁ - 1).factorization 2) : ℚ) * (2 ^ ((p ^ d₂ - 1).factorization 2) : ℚ)) := by
    calc (3 / 2 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) * ((p ^ d - 1 : ℕ) : ℚ)
        = (3 / 4 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) * (oddPart (p ^ d - 1) : ℚ) *
          ((2 : ℚ) * (2 ^ ((p ^ d - 1).factorization 2) : ℚ)) := by rw [← hod_q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2pow_q (by positivity)
  -- Finally, `(p^d₁ - 1)(p^d₂ - 1) < p^(d₁ + d₂) = p^(d₁ + d₂ - d) * p^d ≤ (3/2) * p^(d₁ + d₂ - d) * (p^d - 1)`
  -- since `p^d ≥ 3 ⇒ 2 * p^d ≤ 3 * (p^d - 1)`!
  have hpow_eq : p ^ (d₁ + d₂ - d) * p ^ d = p ^ d₁ * p ^ d₂ := by
    rw [← pow_add, Nat.sub_add_cancel (by
      have : d ≤ d₁ := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂); omega), pow_add]
  have hpd_ineq : (2 : ℚ) * ((p ^ d : ℕ) : ℚ) ≤ (3 : ℚ) * ((p ^ d - 1 : ℕ) : ℚ) := by
    have : 2 * p ^ d ≤ 3 * (p ^ d - 1) := by omega
    exact_mod_cast this
  have hstrict : ((p ^ d₁ - 1 : ℕ) : ℚ) * ((p ^ d₂ - 1 : ℕ) : ℚ) <
      ((p ^ d₁ : ℕ) : ℚ) * ((p ^ d₂ : ℕ) : ℚ) := by
    have h1 : (p ^ d₁ - 1 : ℕ) < p ^ d₁ := Nat.sub_lt (Nat.pow_pos hp.pos) (by omega)
    have h2 : (p ^ d₂ - 1 : ℕ) < p ^ d₂ := Nat.sub_lt (Nat.pow_pos hp.pos) (by omega)
    have h3 : (p ^ d₁ - 1) * (p ^ d₂ - 1) < p ^ d₁ * p ^ d₂ :=
      Nat.mul_lt_mul_of_lt_of_lt h1 h2
    exact_mod_cast h3
  have hmid : ((p ^ d₁ : ℕ) : ℚ) * ((p ^ d₂ : ℕ) : ℚ) ≤
      (3 / 2 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) * ((p ^ d - 1 : ℕ) : ℚ) := by
    have hpe : ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) * ((p ^ d : ℕ) : ℚ) = ((p ^ d₁ : ℕ) : ℚ) * ((p ^ d₂ : ℕ) : ℚ) := by
      exact_mod_cast hpow_eq
    rw [← hpe]
    nlinarith [show (0 : ℚ) ≤ (p ^ (d₁ + d₂ - d) : ℕ) from Nat.cast_nonneg _]
  exact lt_of_lt_of_le (lt_of_lt_of_le hstrict hmid) hRHS_ge

/-- **Lemma 4 (Sum-versus-product lemma for odd Frobenius actions).**
    Let `V` be a finite abelian group of odd order, `H` a cyclic group of odd order acting
    fixed-point-freely on `V`, `R₁, R₂ ≤ H`, and `A, B ≤ V` nontrivial `R₁`- and `R₂`-invariant
    subgroups respectively. Then `|A + B| > (4/3)|R₁ R₂| > |R₁ R₂|`. -/
theorem lem_frob_sum {H V : Type*} [CommGroup H] [Finite H] [AddCommGroup V] [Finite V]
    [DistribMulAction H V]
    (hV_odd : Odd (Nat.card V)) (hH_odd : Odd (Nat.card H)) (hH_cyc : IsCyclic H)
    (hfpf : ∀ h : H, h ≠ 1 → ∀ v : V, h • v = v → v = 0)
    (R₁ R₂ : Subgroup H) (A B : AddSubgroup V) (hA_ne : A ≠ ⊥) (hB_ne : B ≠ ⊥)
    (hA_inv : ∀ r ∈ R₁, ∀ a ∈ A, r • a ∈ A)
    (hB_inv : ∀ r ∈ R₂, ∀ b ∈ B, r • b ∈ B) :
    (4 / 3 : ℚ) * (Nat.card ↥(R₁ ⊔ R₂) : ℚ) < (Nat.card ↥(A ⊔ B) : ℚ) ∧
    Nat.card ↥(R₁ ⊔ R₂) < Nat.card ↥(A ⊔ B) := by
  classical
  -- Second inequality follows immediately from the first.
  suffices hmain : (4 / 3 : ℚ) * (Nat.card ↥(R₁ ⊔ R₂) : ℚ) < (Nat.card ↥(A ⊔ B) : ℚ) by
    refine ⟨hmain, ?_⟩
    have h1 : (Nat.card ↥(R₁ ⊔ R₂) : ℚ) < (Nat.card ↥(A ⊔ B) : ℚ) := by
      have hpos : (0 : ℚ) < (Nat.card ↥(R₁ ⊔ R₂) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
      linarith
    exact Nat.cast_lt.mp h1
  -- Helper: any nontrivial `K`-invariant subgroup `W ≤ V` has `2 * |K| + 1 ≤ |W|`.
  have hinv_ge : ∀ (K : Subgroup H) (W : AddSubgroup V), W ≠ ⊥ →
      (∀ k ∈ K, ∀ w ∈ W, k • w ∈ W) → 2 * Nat.card ↥K + 1 ≤ Nat.card ↥W := by
    intro K W hW hinv
    have hK_odd : Odd (Nat.card ↥K) := Odd.of_dvd_nat hH_odd (Subgroup.card_subgroup_dvd_card K)
    have hge := card_subquotient_ge_of_fpf (K := ↥K) (V := V) hK_odd hV_odd
      (fun k hk v hv => hfpf k.1 (fun h1 => hk (Subtype.ext h1)) v hv)
      ⊥ W (bot_lt_iff_ne_bot.mpr hW)
      (fun k u hu => by rw [AddSubgroup.mem_bot.mp hu, smul_zero]; exact (⊥ : AddSubgroup V).zero_mem)
      (fun k w hw => hinv k.1 k.2 w hw)
    have hq_eq : Nat.card (↥W ⧸ (⊥ : AddSubgroup V).addSubgroupOf W) = Nat.card ↥W := by
      have hbot : (⊥ : AddSubgroup V).addSubgroupOf W = ⊥ := by
        ext ⟨w, _⟩; simp
      rw [hbot]
      exact Nat.card_congr (QuotientAddGroup.quotientBot (G := ↥W)).toEquiv
    rwa [hq_eq] at hge
  -- Case 1: `R₁ = ⊥` or `R₂ = ⊥`.
  by_cases hR1 : R₁ = ⊥
  · rw [hR1, bot_sup_eq]
    have hB_ge : 2 * Nat.card ↥R₂ + 1 ≤ Nat.card ↥B := hinv_ge R₂ B hB_ne hB_inv
    have hB_le : Nat.card ↥B ≤ Nat.card ↥(A ⊔ B) :=
      Nat.card_le_card_of_injective (fun x : ↥B => (⟨x.1, AddSubgroup.mem_sup_right x.2⟩ : ↥(A ⊔ B)))
        (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(A ⊔ B) => z.1) h))
    have h1 : (2 * Nat.card ↥R₂ + 1 : ℚ) ≤ (Nat.card ↥(A ⊔ B) : ℚ) := by exact_mod_cast (hB_ge.trans hB_le)
    have hpos : (0 : ℚ) < (Nat.card ↥R₂ : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    linarith
  by_cases hR2 : R₂ = ⊥
  · rw [hR2, sup_bot_eq]
    have hA_ge : 2 * Nat.card ↥R₁ + 1 ≤ Nat.card ↥A := hinv_ge R₁ A hA_ne hA_inv
    have hA_le : Nat.card ↥A ≤ Nat.card ↥(A ⊔ B) :=
      Nat.card_le_card_of_injective (fun x : ↥A => (⟨x.1, AddSubgroup.mem_sup_left x.2⟩ : ↥(A ⊔ B)))
        (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(A ⊔ B) => z.1) h))
    have h1 : (2 * Nat.card ↥R₁ + 1 : ℚ) ≤ (Nat.card ↥(A ⊔ B) : ℚ) := by exact_mod_cast (hA_ge.trans hA_le)
    have hpos : (0 : ℚ) < (Nat.card ↥R₁ : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    linarith
  -- Case 2: `A ⊓ B = ⊥`.
  by_cases hAB : A ⊓ B = ⊥
  · have hA_ge := hinv_ge R₁ A hA_ne hA_inv
    have hB_ge := hinv_ge R₂ B hB_ne hB_inv
    have hAB_card : Nat.card ↥(A ⊔ B) = Nat.card ↥A * Nat.card ↥B := by
      have h := card_sup_mul_card_inf_addCommGroup A B
      rw [hAB, AddSubgroup.card_bot, mul_one] at h; exact h
    have hR_le : Nat.card ↥(R₁ ⊔ R₂) ≤ Nat.card ↥R₁ * Nat.card ↥R₂ := by
      have h := card_sup_mul_card_inf_of_comm R₁ R₂
      have hpos : 1 ≤ Nat.card ↥(R₁ ⊓ R₂) := Nat.card_pos
      nlinarith
    have hmul : 4 * Nat.card ↥(R₁ ⊔ R₂) < Nat.card ↥(A ⊔ B) := by
      rw [hAB_card]; nlinarith
    have hmul_q : (4 : ℚ) * (Nat.card ↥(R₁ ⊔ R₂) : ℚ) < (Nat.card ↥(A ⊔ B) : ℚ) := by
      exact_mod_cast hmul
    have hpos : (0 : ℚ) < (Nat.card ↥(R₁ ⊔ R₂) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    linarith
  -- Case 3: `A ⊓ B ≠ ⊥`! Pick an odd prime `p ∣ |A ⊓ B|` and `0 ≠ v ∈ A ⊓ B` with `p • v = 0`.
  have hAB_gt1 : 1 < Nat.card ↥(A ⊓ B) := by
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ A ⊓ B, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hAB (eq_bot_iff.mpr fun x hx => hall x hx)
    haveI : Nontrivial ↥(A ⊓ B) := ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  obtain ⟨p, hp, hdvd_AB⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card ↥(A ⊓ B) ≠ 1)
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := by
    have hdvdV : p ∣ Nat.card V := hdvd_AB.trans ⟨Nat.card (V ⧸ (A ⊓ B)),
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (A ⊓ B)).trans (mul_comm _ _)⟩
    exact Odd.of_dvd_nat hV_odd hdvdV
  -- Pick `0 ≠ v ∈ A ⊓ B` with `p • v = 0`.
  letI : Fintype (Multiplicative ↥(A ⊓ B)) := Fintype.ofFinite _
  have hdvd_M : p ∣ Fintype.card (Multiplicative ↥(A ⊓ B)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd]; exact hdvd_AB
  obtain ⟨m, hm_ord⟩ := exists_prime_orderOf_dvd_card p hdvd_M
  let v : V := (Multiplicative.toAdd m).1
  have hvA : v ∈ A := (Multiplicative.toAdd m).2.1
  have hvB : v ∈ B := (Multiplicative.toAdd m).2.2
  have hv_ne : v ≠ 0 := fun h => by
    have hm1 : m = 1 := Subtype.ext h
    rw [hm1, orderOf_one] at hm_ord; exact hp.ne_one hm_ord.symm
  have hpv : p • v = 0 := by
    have h1 : m ^ p = 1 := by rw [← hm_ord, pow_orderOf_eq_one]
    exact congrArg Subtype.val h1
  -- Let `R := R₁ ⊔ R₂` (cyclic subgroup of `H`), pick a generator `g` of `R`.
  let R : Subgroup H := R₁ ⊔ R₂
  haveI hR_cyc : IsCyclic ↥R := inferInstance
  obtain ⟨g, hg_gen⟩ := hR_cyc.exists_generator
  -- Define `U := {x : V | p • x = 0}`, a `ZMod p`-vector space with `R`-action `T_g : U →ₗ[ZMod p] U`!
  let U : AddSubgroup V :=
    { carrier := {x : V | p • x = 0}
      zero_mem' := nsmul_zero p
      add_mem' := fun {a b} ha hb => by change p • (a + b) = 0; rw [nsmul_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha => by
        change p • (-a) = 0
        have h := nsmul_add a (-a) p
        rw [add_neg_cancel, nsmul_zero, ha, zero_add] at h
        exact h.symm }
  have hU_inv : ∀ (r : R) (x : U), r.1 • x.1 ∈ U := fun r x => by
    change p • (r.1 • x.1) = 0; rw [← smul_comm, x.2, smul_zero]
  -- Equip `U` with a `Module (ZMod p) U` structure via `c • x = c.val • x`.
  have hU_smul_add : ∀ (c₁ c₂ : ZMod p) (x : U), ((c₁ + c₂).val • x.1 : V) = c₁.val • x.1 + c₂.val • x.1 := by
    intro c₁ c₂ x
    rw [ZMod.val_add]
    have hq := Nat.div_add_mod (c₁.val + c₂.val) p
    calc ((c₁.val + c₂.val) % p) • x.1
        = (p * ((c₁.val + c₂.val) / p) + (c₁.val + c₂.val) % p) • x.1 := by
          rw [add_smul, mul_comm p, mul_smul, x.2, smul_zero, zero_add]
      _ = (c₁.val + c₂.val) • x.1 := by rw [hq]
      _ = c₁.val • x.1 + c₂.val • x.1 := add_smul _ _ _
  have hU_smul_mul : ∀ (c₁ c₂ : ZMod p) (x : U), ((c₁ * c₂).val • x.1 : V) = c₁.val • (c₂.val • x.1) := by
    intro c₁ c₂ x
    rw [ZMod.val_mul]
    have hq := Nat.div_add_mod (c₁.val * c₂.val) p
    calc ((c₁.val * c₂.val) % p) • x.1
        = (p * ((c₁.val * c₂.val) / p) + (c₁.val * c₂.val) % p) • x.1 := by
          rw [add_smul, mul_comm p, mul_smul, x.2, smul_zero, zero_add]
      _ = (c₁.val * c₂.val) • x.1 := by rw [hq]
      _ = c₁.val • (c₂.val • x.1) := mul_smul _ _ _
  letI : Module (ZMod p) ↥U :=
    { smul := fun c x => ⟨c.val • x.1, by
        change p • (c.val • x.1) = 0; rw [← mul_smul, mul_comm, mul_smul, x.2, smul_zero]⟩
      one_smul := fun x => Subtype.ext (by change (1 : ZMod p).val • x.1 = x.1; rw [ZMod.val_one, one_smul])
      mul_smul := fun c₁ c₂ x => Subtype.ext (hU_smul_mul c₁ c₂ x)
      smul_zero := fun c => Subtype.ext (smul_zero c.val)
      smul_add := fun c x y => Subtype.ext (smul_add c.val x.1 y.1)
      add_smul := fun c₁ c₂ x => Subtype.ext (hU_smul_add c₁ c₂ x)
      zero_smul := fun x => Subtype.ext (by change (0 : ZMod p).val • x.1 = 0; simp) }
  -- `g` acts as a `ZMod p`-linear endomorphism `Tg : Module.End (ZMod p) ↥U`!
  let Tg : Module.End (ZMod p) ↥U :=
    { toFun := fun x => ⟨g.1 • x.1, hU_inv g x⟩
      map_add' := fun x y => Subtype.ext (smul_add g.1 x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        change g.1 • (c.val • x.1) = c.val • (g.1 • x.1)
        let f : V →+ V := { toFun := (g.1 • ·), map_zero' := smul_zero g.1, map_add' := smul_add g.1 }
        exact map_nsmul f c.val x.1) }
  -- Evaluate polynomials `P ∈ (ZMod p)[X]` on `Tg` via `Polynomial.aeval Tg : (ZMod p)[X] →ₐ[ZMod p] Module.End (ZMod p) ↥U`.
  let ev : (ZMod p)[X] →ₐ[ZMod p] Module.End (ZMod p) ↥U := Polynomial.aeval Tg
  let vU : ↥U := ⟨v, hpv⟩
  -- The annihilator ideal `I_v = {P : (ZMod p)[X] | ev P vU = 0}` is a nonzero proper ideal in the PID `(ZMod p)[X]`!
  let Iv : Ideal (ZMod p)[X] :=
    { carrier := {P | ev P vU = 0}
      add_mem' := fun {P Q} hP hQ => by change (ev (P + Q)) vU = 0; rw [map_add, LinearMap.add_apply, hP, hQ, add_zero]
      zero_mem' := by change (ev 0) vU = 0; simp
      smul_mem' := fun P {Q} hQ => by change (ev (P * Q)) vU = 0; rw [map_mul, Module.End.mul_apply, hQ, map_zero] }
  have hIv_ne_bot : Iv ≠ ⊥ := by
    -- `X ^ |R| - 1 ∈ Iv`!
    intro hbot
    have hmem : Polynomial.X ^ Nat.card ↥R - 1 ∈ Iv := by
      change (ev (Polynomial.X ^ Nat.card ↥R - 1)) vU = 0
      rw [map_sub, map_pow, map_one, Polynomial.aeval_X, LinearMap.sub_apply, Module.End.one_apply]
      have hpow : (Tg ^ Nat.card ↥R) vU = vU := by
        have hstep : ∀ k : ℕ, (Tg ^ k) vU = ⟨(g ^ k).1 • v, hU_inv (g ^ k) vU⟩ := by
          intro k; induction k with
          | zero =>
            apply Subtype.ext
            change ((Tg ^ 0) vU).1 = (g ^ 0).1 • v
            rw [pow_zero, pow_zero, Module.End.one_apply, Subgroup.coe_one, one_smul]
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply, ih]
            apply Subtype.ext; change g.1 • ((g ^ k).1 • v) = (g ^ (k + 1)).1 • v
            rw [← mul_smul]; congr 1
            have : g ^ (k + 1) = g * g ^ k := pow_succ' g k
            exact congrArg Subtype.val this.symm
        letI : Fintype ↥R := Fintype.ofFinite _
        rw [hstep, Nat.card_eq_fintype_card, pow_card_eq_one]
        apply Subtype.ext; change (1 : H) • v = v; exact one_smul H v
      rw [hpow, sub_self]
    have h0 : Polynomial.X ^ Nat.card ↥R - 1 = (0 : (ZMod p)[X]) := by
      rw [hbot] at hmem; exact Ideal.mem_bot.mp hmem
    have hdeg : (Polynomial.X ^ Nat.card ↥R - 1 : (ZMod p)[X]).natDegree = Nat.card ↥R := by
      rw [← Polynomial.C_1]
      exact Polynomial.natDegree_X_pow_sub_C (1 : ZMod p)
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact Nat.card_pos.ne' hdeg.symm
  have hIv_ne_top : Iv ≠ ⊤ := by
    intro htop
    have h1 : (1 : (ZMod p)[X]) ∈ Iv := htop ▸ Submodule.mem_top
    change (ev 1) vU = 0 at h1
    simp only [map_one, Module.End.one_apply] at h1
    exact hv_ne (congrArg Subtype.val h1)
  -- Since `(ZMod p)[X]` is a PID, `Iv = Ideal.span {m}` for a nonzero nonunit `m`, which has an irreducible factor `f`!
  let m : (ZMod p)[X] := Submodule.IsPrincipal.generator Iv
  have hm_span : Iv = Ideal.span {m} := (Submodule.IsPrincipal.span_singleton_generator Iv).symm
  have hm_ne0 : m ≠ 0 := fun h => hIv_ne_bot (by rw [hm_span, h, Ideal.span_singleton_eq_bot])
  have hm_nu : ¬ IsUnit m := fun h => hIv_ne_top (by rw [hm_span, Ideal.span_singleton_eq_top]; exact h)
  obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hm_nu hm_ne0
  rcases hf_dvd with ⟨q, hmq⟩
  -- `q ∉ Iv` (since `f` is nonunit, `m ∤ q`), so `v' := ev q vU ≠ 0`!
  let v' : ↥U := ev q vU
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hq_mem : q ∈ Iv := h0
    rw [hm_span, Ideal.mem_span_singleton] at hq_mem
    rcases hq_mem with ⟨r, hr⟩
    have h1 : q * 1 = q * (f * r) := by
      calc q * 1 = q := mul_one q
        _ = m * r := hr
        _ = f * q * r := by rw [hmq]
        _ = q * (f * r) := by ring
    have hq_ne0 : q ≠ 0 := fun h => hm_ne0 (by rw [hmq, h, mul_zero])
    have hfr : f * r = 1 := (mul_left_cancel₀ hq_ne0 h1).symm
    exact hf_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, hfr⟩)
  -- Moreover `ev f v' = ev (f * q) vU = ev m vU = 0`!
  have hf_ann : ev f v' = 0 := by
    change ev f (ev q vU) = 0
    rw [← Module.End.mul_apply, ← map_mul, ← hmq]
    have hm_in : m ∈ Iv := by rw [hm_span]; exact Ideal.subset_span (Set.mem_singleton m)
    exact hm_in
  -- Define the finite field `F := (ZMod p)[X] ⧸ Ideal.span {f}`!
  haveI hmax_f : (Ideal.span ({f} : Set (ZMod p)[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hf_irr
  let F := (ZMod p)[X] ⧸ Ideal.span ({f} : Set (ZMod p)[X])
  letI : Field F := Ideal.Quotient.field _
  -- `F` is finite (since `F` embeds into `↥U` via `P̄ ↦ ev P v'`!)
  let ψ_lin : (ZMod p)[X] →+ ↥U :=
    { toFun := fun P => ev P v'
      map_zero' := by simp
      map_add' := fun P Q => by rw [map_add, LinearMap.add_apply] }
  let ψ : F →+ ↥U :=
    QuotientAddGroup.lift (Ideal.span ({f} : Set (ZMod p)[X])).toAddSubgroup ψ_lin (fun P hP => by
      rcases Ideal.mem_span_singleton.mp hP with ⟨r, rfl⟩
      change ev (f * r) v' = 0
      rw [mul_comm, map_mul, Module.End.mul_apply, hf_ann, map_zero])
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({f} : Set (ZMod p)[X])) x
    -- `ev P v' = 0 ⇒ ev (P * q) vU = 0 ⇒ m ∣ P * q ⇒ f * q ∣ P * q ⇒ f ∣ P`!
    have hPq : P * q ∈ Iv := by
      change ev (P * q) vU = 0; rw [map_mul, Module.End.mul_apply]; exact hx
    rw [hm_span, Ideal.mem_span_singleton] at hPq
    rcases hPq with ⟨r, hr⟩
    have hq_ne0 : q ≠ 0 := fun h => hm_ne0 (by rw [hmq, h, mul_zero])
    have hP_eq : P = f * r := by
      apply mul_right_cancel₀ hq_ne0
      calc P * q = m * r := hr
        _ = f * q * r := by rw [hmq]
        _ = f * r * q := by ring
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, hP_eq⟩)
  haveI : Finite F := Finite.of_injective ψ hψ_inj
  -- Group hom `α : R →* Fˣ` sending `g^k ↦ (X̄)^k`!
  -- First show `X̄ ∈ Fˣ` (since `ev X v' = Tg v' = g • v' ≠ 0`, so `X̄ ≠ 0`)!
  let xF : F := Ideal.Quotient.mk _ Polynomial.X
  have hxF_ne : xF ≠ 0 := fun h0 => by
    have h1 : ψ xF = 0 := by rw [h0, map_zero]
    have h2 : g.1 • v'.1 = 0 := by
      have h1' : Tg v' = 0 := by
        change ev Polynomial.X v' = 0 at h1
        rwa [Polynomial.aeval_X] at h1
      exact congrArg Subtype.val h1'
    have h3 : v'.1 = 0 := by
      have := congrArg (g.1⁻¹ • ·) h2; rwa [inv_smul_smul, smul_zero] at this
    exact hv'_ne (Subtype.ext h3)
  let xU : Fˣ := Units.mk0 xF hxF_ne
  -- Note `ψ (xF ^ k) = (g ^ k) • v'` for all `k : ℕ`!
  have hψ_pow : ∀ k : ℕ, (ψ (xF ^ k)).1 = (g ^ k).1 • v'.1 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      change (ev 1 v').1 = (1 : H) • v'.1; simp
    | succ k ih =>
      have h1 : ψ (xF ^ (k + 1)) = Tg (ψ (xF ^ k)) := by
        change ev (Polynomial.X ^ (k + 1)) v' = Tg (ev (Polynomial.X ^ k) v')
        rw [pow_succ', map_mul, Polynomial.aeval_X, Module.End.mul_apply]
      rw [h1]
      change g.1 • (ψ (xF ^ k)).1 = (g ^ (k + 1)).1 • v'.1
      rw [ih, ← mul_smul]; congr 1
      have : g ^ (k + 1) = g * g ^ k := pow_succ' g k
      exact congrArg Subtype.val this.symm
  -- Since `g` generates `R` and `R` acts fixed-point-freely on `V`, `orderOf xU = orderOf g = |R|`!
  have hord_xU : orderOf xU = orderOf g := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      apply Units.ext; apply hψ_inj
      have h1 : (ψ (xF ^ orderOf g)).1 = (ψ 1).1 := by
        rw [hψ_pow, pow_orderOf_eq_one]; change (1 : H) • v'.1 = (ev 1 v').1; simp
      exact Subtype.ext h1
    · apply orderOf_dvd_of_pow_eq_one
      by_contra hne
      have h1 : (g ^ orderOf xU).1 • v'.1 = v'.1 := by
        rw [← hψ_pow]
        have h2 : xF ^ orderOf xU = 1 := congrArg Units.val (pow_orderOf_eq_one (x := xU))
        rw [h2]; change (ev 1 v').1 = v'.1; simp
      have hgne : (g ^ orderOf xU).1 ≠ 1 := fun h => hne (Subtype.ext h)
      exact hv'_ne (Subtype.ext (hfpf _ hgne v'.1 h1))
  -- Build the injective hom `α : R →* Fˣ` sending `g^k ↦ xU^k`!
  have hα_ex : ∃ α : ↥R →* Fˣ, Function.Injective α ∧
      ∀ r : ↥R, (ψ (α r : F)).1 = r.1 • v'.1 := by
    have hpow_eq : ∀ k₁ k₂ : ℕ, g ^ k₁ = g ^ k₂ → xU ^ k₁ = xU ^ k₂ := by
      intro k₁ k₂ h
      rw [pow_eq_pow_iff_modEq] at h ⊢
      rwa [hord_xU]
    -- Every `r : R` is `g ^ k` for some `k : ℕ` (since `R` is finite and `g` generates `R`).
    have hgen_nat : ∀ r : ↥R, ∃ k : ℕ, g ^ k = r := by
      intro r
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen r)
      have hord_pos : 0 < orderOf g := orderOf_pos g
      let k := (z % (orderOf g : ℤ)).toNat
      refine ⟨k, ?_⟩
      rw [← hz]
      have hk : (k : ℤ) = z % (orderOf g : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne'))
      rw [← zpow_natCast, hk, zpow_mod_orderOf]
    choose kOf hkOf using hgen_nat
    let α : ↥R →* Fˣ :=
      { toFun := fun r => xU ^ kOf r
        map_one' := by
          rw [← pow_zero xU]
          exact hpow_eq (kOf 1) 0 (by rw [hkOf 1, pow_zero])
        map_mul' := fun r₁ r₂ => by
          rw [← pow_add]
          exact hpow_eq (kOf (r₁ * r₂)) (kOf r₁ + kOf r₂) (by rw [hkOf, pow_add, hkOf, hkOf]) }
    refine ⟨α, ?_, ?_⟩
    · intro r₁ r₂ h
      have hmod := pow_eq_pow_iff_modEq.mp h
      rw [hord_xU] at hmod
      rw [← hkOf r₁, ← hkOf r₂]
      exact pow_eq_pow_iff_modEq.mpr hmod
    · intro r
      change (ψ (xF ^ kOf r)).1 = r.1 • v'.1
      rw [hψ_pow, hkOf r]
  obtain ⟨α, hα_inj, hα_act⟩ := hα_ex
  -- Let `K := Subfield.closure (α '' R₁')` and `L := Subfield.closure (α '' R₂')` inside `F`!
  let R₁' : Subgroup ↥R := R₁.subgroupOf R
  let R₂' : Subgroup ↥R := R₂.subgroupOf R
  let K : Subfield F := Subfield.closure ((fun r : ↥R => (α r : F)) '' (R₁' : Set ↥R))
  let L : Subfield F := Subfield.closure ((fun r : ↥R => (α r : F)) '' (R₂' : Set ↥R))
  -- Key: `K` is the `𝔽_p`-span of `{α r | r ∈ R₁'}` (since `R₁'` is a finite subgroup of `Fˣ`,
  -- the `𝔽_p`-subalgebra generated by a finite subgroup of `Fˣ` is a finite integral domain, hence a field!),
  -- so `ψ '' K ⊆ ev q '' (A ∩ U) ⊆ A`! Wait: `ev q` maps `A ∩ U` into `U`, NOT necessarily into `A`
  -- (since `q(g)` is in `𝔽_p[R]`, not `𝔽_p[R₁]`)!
  -- Rather, `ev q` maps `(A ∩ U) + (B ∩ U)` into `U`, and `|A + B| ≥ |(A ∩ U) + (B ∩ U)| ≥ |ev q ((A ∩ U) + (B ∩ U))|`!
  -- And `ev q (A ∩ U)` contains `ψ '' K` (since for `r ∈ R₁'`, `r • v ∈ A ∩ U`, so `ev q (r • v) = r • (ev q v) = ψ (α r)`!),
  -- and `ev q (B ∩ U)` contains `ψ '' L`!
  have hK_le : ∀ x ∈ K, ψ x ∈ (ev q) '' {u : ↥U | u.1 ∈ A} := by
    -- Show `{x : F | ψ x ∈ ev q '' {u : U | u.1 ∈ A}}` is a subfield of `F` containing `α(R₁')`!
    -- Even simpler: let `S_K` be the `AddSubgroup F` generated by `α '' R₁'`.
    -- Since `R₁'` is closed under multiplication, `S_K` is a subring of `F`, hence a finite domain,
    -- hence a `Subfield` of `F` containing `α '' R₁'`, so `K ≤ S_K`!
    let SK_subring : Subring F :=
      { carrier := AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₁' : Set ↥R))
        zero_mem' := AddSubgroup.zero_mem _
        add_mem' := AddSubgroup.add_mem _
        neg_mem' := AddSubgroup.neg_mem _
        one_mem' := AddSubgroup.subset_closure ⟨1, R₁'.one_mem, by simp⟩
        mul_mem' := fun {a b} ha hb => by
          refine AddSubgroup.closure_induction
            (p := fun a _ => a * b ∈ AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₁' : Set ↥R)))
            (fun a ha => ?_)
            (by simpa using AddSubgroup.zero_mem _)
            (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact AddSubgroup.add_mem _ h1 h2)
            (fun _ _ h1 => by rw [neg_mul]; exact AddSubgroup.neg_mem _ h1)
            ha
          rcases ha with ⟨r₁, hr₁, rfl⟩
          refine AddSubgroup.closure_induction
            (p := fun b _ => (α r₁ : F) * b ∈ AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₁' : Set ↥R)))
            (fun b hb => by
              rcases hb with ⟨r₂, hr₂, rfl⟩
              exact AddSubgroup.subset_closure ⟨r₁ * r₂, R₁'.mul_mem hr₁ hr₂, by simp⟩)
            (by simpa using AddSubgroup.zero_mem _)
            (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact AddSubgroup.add_mem _ h1 h2)
            (fun _ _ h1 => by rw [mul_neg]; exact AddSubgroup.neg_mem _ h1)
            hb }
    -- Every nonzero element of `SK_subring` has its inverse in `SK_subring` (finite integral domain)!
    have hSK_inv : ∀ x ∈ SK_subring, x⁻¹ ∈ SK_subring := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero]; exact SK_subring.zero_mem
      · letI : Fintype ↥SK_subring := Fintype.ofFinite _
        have hx_ne : (⟨x, hx⟩ : SK_subring) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
        have hmul_inj : Function.Injective (fun y : SK_subring => (⟨x, hx⟩ : SK_subring) * y) := by
          intro y₁ y₂ h; apply Subtype.ext
          exact mul_left_cancel₀ hx0 (congrArg Subtype.val h)
        obtain ⟨y, hy⟩ := Finite.surjective_of_injective hmul_inj 1
        have hy_eq : y.1 = x⁻¹ := by
          have : x * y.1 = 1 := congrArg Subtype.val hy
          exact eq_inv_of_mul_eq_one_right this
        rw [← hy_eq]; exact y.2
    let SK_field : Subfield F := { SK_subring with inv_mem' := hSK_inv }
    have hK_sub : K ≤ SK_field := by
      rw [Subfield.closure_le]; intro x hx; exact AddSubgroup.subset_closure hx
    -- Now show every element of `SK_field` (i.e. `AddSubgroup.closure (α '' R₁')`) maps under `ψ` into `ev q '' (A ∩ U)`!
    intro x hx
    have hx' : x ∈ AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₁' : Set ↥R)) := hK_sub hx
    refine AddSubgroup.closure_induction
      (p := fun x _ => ψ x ∈ (ev q) '' {u : ↥U | u.1 ∈ A})
      (fun y hy => ?_)
      ⟨0, A.zero_mem, by simp⟩
      (fun _ _ _ _ ⟨u₁, hu₁, h1⟩ ⟨u₂, hu₂, h2⟩ => ⟨u₁ + u₂, A.add_mem hu₁ hu₂, by rw [map_add, map_add, h1, h2]⟩)
      (fun _ _ ⟨u, hu, h1⟩ => ⟨-u, A.neg_mem hu, by rw [map_neg, map_neg, h1]⟩)
      hx'
    rcases hy with ⟨r, hr, rfl⟩
    refine ⟨⟨r.1 • v, hU_inv r vU⟩, hA_inv r.1 hr v hvA, ?_⟩
    -- Need `ev q ⟨r • v, _⟩ = ψ (α r)`!
    -- Since `Tg` commutes with `ev q`, for every `k : ℕ`, `ev q ((g^k) • vU) = (g^k) • (ev q vU)`!
    have hcomm : ∀ (r' : ↥R), ev q ⟨r'.1 • v, hU_inv r' vU⟩ = ⟨r'.1 • v'.1, hU_inv r' v'⟩ := by
      intro r'
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen r')
      have hord_pos : 0 < orderOf g := orderOf_pos g
      let k := (z % (orderOf g : ℤ)).toNat
      have hk : g ^ k = r' := by
        rw [← hz]
        have hk' : (k : ℤ) = z % (orderOf g : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne'))
        rw [← zpow_natCast, hk', zpow_mod_orderOf]
      rw [← hk]
      have hstep : ∀ n : ℕ, ev q ⟨(g ^ n).1 • v, hU_inv (g ^ n) vU⟩ = ⟨(g ^ n).1 • v'.1, hU_inv (g ^ n) v'⟩ := by
        intro n
        have h1 : (⟨(g ^ n).1 • v, hU_inv (g ^ n) vU⟩ : ↥U) = (Tg ^ n) vU := by
          induction n with
          | zero => apply Subtype.ext; simp [vU]
          | succ n ih =>
            have hrhs : (Tg ^ (n + 1)) vU = Tg ((Tg ^ n) vU) := by rw [pow_succ', Module.End.mul_apply]
            rw [hrhs, ← ih]
            apply Subtype.ext; change (g ^ (n + 1)).1 • v = g.1 • ((g ^ n).1 • v)
            rw [← mul_smul]; congr 1
            rw [pow_succ', Subgroup.coe_mul]
        have h2 : (⟨(g ^ n).1 • v'.1, hU_inv (g ^ n) v'⟩ : ↥U) = (Tg ^ n) v' := by
          clear h1
          induction n with
          | zero => apply Subtype.ext; simp
          | succ n ih =>
            have hrhs : (Tg ^ (n + 1)) v' = Tg ((Tg ^ n) v') := by rw [pow_succ', Module.End.mul_apply]
            rw [hrhs, ← ih]
            apply Subtype.ext; change (g ^ (n + 1)).1 • v'.1 = g.1 • ((g ^ n).1 • v'.1)
            rw [← mul_smul]; congr 1
            rw [pow_succ', Subgroup.coe_mul]
        rw [h1, h2]
        have hcomm_alg : ev q * Tg ^ n = Tg ^ n * ev q := by
          have hXn : Tg ^ n = ev (Polynomial.X ^ n) := by
            change Tg ^ n = Polynomial.aeval Tg (Polynomial.X ^ n : (ZMod p)[X])
            rw [map_pow, Polynomial.aeval_X]
          rw [hXn, ← map_mul, ← map_mul, mul_comm]
        change (ev q * Tg ^ n) vU = (Tg ^ n * ev q) vU
        rw [hcomm_alg]
      exact hstep k
    rw [hcomm r]
    exact Subtype.ext (hα_act r).symm
  -- Identical proof for `L` and `B`:
  have hL_le : ∀ x ∈ L, ψ x ∈ (ev q) '' {u : ↥U | u.1 ∈ B} := by
    let SL_subring : Subring F :=
      { carrier := AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₂' : Set ↥R))
        zero_mem' := AddSubgroup.zero_mem _
        add_mem' := AddSubgroup.add_mem _
        neg_mem' := AddSubgroup.neg_mem _
        one_mem' := AddSubgroup.subset_closure ⟨1, R₂'.one_mem, by simp⟩
        mul_mem' := fun {a b} ha hb => by
          refine AddSubgroup.closure_induction
            (p := fun a _ => a * b ∈ AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₂' : Set ↥R)))
            (fun a ha => ?_)
            (by simpa using AddSubgroup.zero_mem _)
            (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact AddSubgroup.add_mem _ h1 h2)
            (fun _ _ h1 => by rw [neg_mul]; exact AddSubgroup.neg_mem _ h1)
            ha
          rcases ha with ⟨r₁, hr₁, rfl⟩
          refine AddSubgroup.closure_induction
            (p := fun b _ => (α r₁ : F) * b ∈ AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₂' : Set ↥R)))
            (fun b hb => by
              rcases hb with ⟨r₂, hr₂, rfl⟩
              exact AddSubgroup.subset_closure ⟨r₁ * r₂, R₂'.mul_mem hr₁ hr₂, by simp⟩)
            (by simpa using AddSubgroup.zero_mem _)
            (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact AddSubgroup.add_mem _ h1 h2)
            (fun _ _ h1 => by rw [mul_neg]; exact AddSubgroup.neg_mem _ h1)
            hb }
    have hSL_inv : ∀ x ∈ SL_subring, x⁻¹ ∈ SL_subring := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero]; exact SL_subring.zero_mem
      · letI : Fintype ↥SL_subring := Fintype.ofFinite _
        have hmul_inj : Function.Injective (fun y : SL_subring => (⟨x, hx⟩ : SL_subring) * y) := by
          intro y₁ y₂ h; apply Subtype.ext
          exact mul_left_cancel₀ hx0 (congrArg Subtype.val h)
        obtain ⟨y, hy⟩ := Finite.surjective_of_injective hmul_inj 1
        have hy_eq : y.1 = x⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
        rw [← hy_eq]; exact y.2
    let SL_field : Subfield F := { SL_subring with inv_mem' := hSL_inv }
    have hL_sub : L ≤ SL_field := by
      rw [Subfield.closure_le]; intro x hx; exact AddSubgroup.subset_closure hx
    intro x hx
    have hx' : x ∈ AddSubgroup.closure ((fun r : ↥R => (α r : F)) '' (R₂' : Set ↥R)) := hL_sub hx
    refine AddSubgroup.closure_induction
      (p := fun x _ => ψ x ∈ (ev q) '' {u : ↥U | u.1 ∈ B})
      (fun y hy => ?_)
      ⟨0, B.zero_mem, by simp⟩
      (fun _ _ _ _ ⟨u₁, hu₁, h1⟩ ⟨u₂, hu₂, h2⟩ => ⟨u₁ + u₂, B.add_mem hu₁ hu₂, by rw [map_add, map_add, h1, h2]⟩)
      (fun _ _ ⟨u, hu, h1⟩ => ⟨-u, B.neg_mem hu, by rw [map_neg, map_neg, h1]⟩)
      hx'
    rcases hy with ⟨r, hr, rfl⟩
    refine ⟨⟨r.1 • v, hU_inv r vU⟩, hB_inv r.1 hr v hvB, ?_⟩
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen r)
    have hord_pos : 0 < orderOf g := orderOf_pos g
    let k := (z % (orderOf g : ℤ)).toNat
    have hk : g ^ k = r := by
      rw [← hz]
      have hk' : (k : ℤ) = z % (orderOf g : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne'))
      rw [← zpow_natCast, hk', zpow_mod_orderOf]
    rw [← hk]
    have h1 : (⟨(g ^ k).1 • v, hU_inv (g ^ k) vU⟩ : ↥U) = (Tg ^ k) vU := by
      induction k with
      | zero => apply Subtype.ext; simp [vU]
      | succ n ih =>
        have hrhs : (Tg ^ (n + 1)) vU = Tg ((Tg ^ n) vU) := by rw [pow_succ', Module.End.mul_apply]
        rw [hrhs, ← ih]
        apply Subtype.ext; change (g ^ (n + 1)).1 • v = g.1 • ((g ^ n).1 • v)
        rw [← mul_smul]; congr 1
        rw [pow_succ', Subgroup.coe_mul]
    have h2 : (⟨(g ^ k).1 • v'.1, hU_inv (g ^ k) v'⟩ : ↥U) = (Tg ^ k) v' := by
      induction k with
      | zero => apply Subtype.ext; simp
      | succ n ih =>
        have hrhs : (Tg ^ (n + 1)) v' = Tg ((Tg ^ n) v') := by rw [pow_succ', Module.End.mul_apply]
        rw [hrhs, ← ih]
        apply Subtype.ext; change (g ^ (n + 1)).1 • v'.1 = g.1 • ((g ^ n).1 • v'.1)
        rw [← mul_smul]; congr 1
        rw [pow_succ', Subgroup.coe_mul]
    have hcomm_alg : ev q * Tg ^ k = Tg ^ k * ev q := by
      have hXk : Tg ^ k = ev (Polynomial.X ^ k) := by
        change Tg ^ k = Polynomial.aeval Tg (Polynomial.X ^ k : (ZMod p)[X])
        rw [map_pow, Polynomial.aeval_X]
      rw [hXk, ← map_mul, ← map_mul, mul_comm]
    have hstep_eq : ev q ((Tg ^ k) vU) = (Tg ^ k) v' := by
      change (ev q * Tg ^ k) vU = (Tg ^ k * ev q) vU
      rw [hcomm_alg]
    rw [h1, hstep_eq, ← h2]
    exact Subtype.ext (hα_act (g ^ k)).symm
  -- Therefore `|K.toAddSubgroup ⊔ L.toAddSubgroup| ≤ |A ⊔ B|`!
  have hKL_le_AB : Nat.card ↥(K.toAddSubgroup ⊔ L.toAddSubgroup) ≤ Nat.card ↥(A ⊔ B) := by
    -- Map `x ∈ K + L` to `ψ x ∈ ev q '' ((A ∩ U) + (B ∩ U))`, which has cardinality ≤ `|A ⊔ B|`!
    have hmem : ∀ x ∈ K.toAddSubgroup ⊔ L.toAddSubgroup,
        ψ x ∈ (ev q) '' {u : ↥U | u.1 ∈ A ⊔ B} := by
      intro x hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨u₁, hu₁, h1⟩ := hK_le a ha
      obtain ⟨u₂, hu₂, h2⟩ := hL_le b hb
      exact ⟨u₁ + u₂, (A ⊔ B).add_mem (AddSubgroup.mem_sup_left hu₁) (AddSubgroup.mem_sup_right hu₂),
        by rw [map_add, map_add, h1, h2]⟩
    -- Choose a preimage in `{u : U | u.1 ∈ A ⊔ B}` for each `x ∈ K + L`; this is injective since `ev q` recovers `ψ x` and `ψ` is injective!
    choose pre hpre_mem hpre_eq using hmem
    refine Nat.card_le_card_of_injective
      (fun x : ↥(K.toAddSubgroup ⊔ L.toAddSubgroup) => ⟨(pre x.1 x.2).1, hpre_mem x.1 x.2⟩) ?_
    intro x y hxy
    apply Subtype.ext; apply hψ_inj
    rw [← hpre_eq x.1 x.2, ← hpre_eq y.1 y.2]
    exact congrArg (ev q) (Subtype.ext (congrArg (fun z : ↥(A ⊔ B) => z.1) hxy))
  -- Now compute `|K| = p^d₁`, `|L| = p^d₂`, `|K ⊓ L| = p^d` with `d = gcd(d₁, d₂)`!
  -- Every subfield `E` of `F` has `|E| = p ^ finrank_{ZMod p} E`!
  have hchar_of_p0 : ∀ {R : Type} [Ring R] [Nontrivial R], (p : R) = 0 → CharP R p := by
    intro R _ _ hp0
    constructor; intro n
    constructor
    · intro hn
      by_contra hndvd
      have hcop : Nat.Coprime p n := (hp.coprime_iff_not_dvd).mpr hndvd
      have hab : (1 : ℤ) = (p : ℤ) * Nat.gcdA p n + (n : ℤ) * Nat.gcdB p n := by
        have h := Nat.gcd_eq_gcd_ab p n; rwa [hcop.gcd_eq_one, Nat.cast_one] at h
      have h10 : (1 : R) = 0 := by
        have hcast := congrArg (Int.cast (R := R)) hab
        simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, hp0, hn, zero_mul, add_zero] at hcast
        exact hcast
      exact one_ne_zero h10
    · rintro ⟨k, rfl⟩; simp [hp0]
  haveI hchar_F : CharP F p := by
    have hp0 : (p : F) = 0 := by
      change Ideal.Quotient.mk _ (p : (ZMod p)[X]) = 0
      simp
    exact hchar_of_p0 hp0
  -- Cardinality of any finite subfield `E` of `F` is `p ^ d` for some `d ≥ 1`!
  have hcard_subfield : ∀ E : Subfield F, ∃ d : ℕ, 1 ≤ d ∧ Nat.card ↥E = p ^ d := by
    intro E
    haveI : CharP ↥E p := hchar_of_p0 (Subtype.ext (CharP.cast_eq_zero F p))
    haveI : Fintype ↥E := Fintype.ofFinite _
    obtain ⟨n, _, hcard⟩ := FiniteField.card ↥E p
    exact ⟨(n : ℕ), n.2, by rw [Nat.card_eq_fintype_card, hcard]⟩
  obtain ⟨d₁, hd₁_pos, hcard_K⟩ := hcard_subfield K
  obtain ⟨d₂, hd₂_pos, hcard_L⟩ := hcard_subfield L
  obtain ⟨d, hd_pos, hcard_KL⟩ := hcard_subfield (K ⊓ L)
  -- Moreover, `d ∣ d₁` and `d ∣ d₂`, and in fact `d = Nat.gcd d₁ d₂` (because in a finite field,
  -- for every `k ∣ d₁, d₂`, `{x ∈ F | x^(p^k) = x}` lies in `K ⊓ L` and has size `p^k`)!
  have hd_eq_gcd : d = Nat.gcd d₁ d₂ := by
    -- First `d ∣ d₁` and `d ∣ d₂` since `K ⊓ L` is a subfield of `K` and of `L`!
    have hd_dvd : ∀ (E : Subfield F) (k : ℕ), K ⊓ L ≤ E → Nat.card ↥E = p ^ k → d ∣ k := by
      intro E k hle hk
      let ι : ↥(K ⊓ L) →+* ↥E := Subfield.inclusion hle
      letI : Algebra ↥(K ⊓ L) ↥E := RingHom.toAlgebra ι
      letI : Fintype ↥(K ⊓ L) := Fintype.ofFinite _
      letI : Fintype ↥E := Fintype.ofFinite _
      have hcard_alg := Module.card_eq_pow_finrank (K := ↥(K ⊓ L)) (V := ↥E)
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk, hcard_KL, ← pow_mul] at hcard_alg
      have heq := Nat.pow_right_injective hp.two_le hcard_alg
      exact ⟨Module.finrank ↥(K ⊓ L) ↥E, heq⟩
    have hd_dvd1 : d ∣ d₁ := hd_dvd K d₁ inf_le_left hcard_K
    have hd_dvd2 : d ∣ d₂ := hd_dvd L d₂ inf_le_right hcard_L
    have hd_le : d ≤ Nat.gcd d₁ d₂ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d₂ hd₁_pos) (Nat.dvd_gcd hd_dvd1 hd_dvd2)
    -- Conversely, `g₀ := gcd d₁ d₂` satisfies `p^g₀ - 1 ∣ p^d₁ - 1` and `∣ p^d₂ - 1`, so
    -- `{u : Fˣ | u ^ (p^g₀ - 1) = 1}` has size `p^g₀ - 1` and lies in `Kˣ ∩ Lˣ = (K ⊓ L)ˣ`!
    set g₀ := Nat.gcd d₁ d₂
    have hcard_u : ∀ (E : Subfield F), Nat.card (↥E)ˣ = Nat.card ↥E - 1 := fun E => by
      letI : Fintype ↥E := Fintype.ofFinite _
      have e : (↥E)ˣ ≃ {x : ↥E // x ≠ 0} :=
        ⟨fun u => ⟨u.1, u.ne_zero⟩, fun x => Units.mk0 x.1 x.2, fun u => Units.ext rfl, fun ⟨_, _⟩ => rfl⟩
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq (0 : ↥E), ← Nat.card_eq_fintype_card]
    have hsub_u : ∀ (E : Subfield F) (k : ℕ), Nat.card ↥E = p ^ k → g₀ ∣ k →
        ∀ u : Fˣ, u ^ (p ^ g₀ - 1) = 1 → (u : F) ∈ E := by
      intro E k hk hgk u hu
      -- `Eˣ` has `p^k - 1` elements, and `p^g₀ - 1 ∣ p^k - 1`, so `{w : Eˣ | w^(p^g₀-1) = 1}` has
      -- `p^g₀ - 1` elements, which is ALL solutions of `u^(p^g₀ - 1) = 1` in `Fˣ` (since `Fˣ` is cyclic)!
      letI : Fintype Fˣ := Fintype.ofFinite _
      letI : Fintype (↥E)ˣ := Fintype.ofFinite _
      have hdvd_k : p ^ g₀ - 1 ∣ Nat.card (↥E)ˣ := by
        rw [hcard_u E, hk]
        rcases hgk with ⟨m, rfl⟩
        rw [pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (p ^ g₀) m
      have hcard_E_sol : (Finset.univ.filter (fun w : (↥E)ˣ => w ^ (p ^ g₀ - 1) = 1)).card = p ^ g₀ - 1 :=
        card_pow_eq_one_of_isCyclic hdvd_k
      have hdvd_F : p ^ g₀ - 1 ∣ Nat.card Fˣ := by
        have h1 : Nat.card (↥E)ˣ ∣ Nat.card Fˣ := by
          let φ : (↥E)ˣ →* Fˣ := Units.map E.subtype.toMonoidHom
          have hφ_inj : Function.Injective φ := fun a b hab =>
            Units.ext (Subtype.ext (congrArg Units.val hab))
          have hcr : Nat.card (↥E)ˣ = Nat.card ↥φ.range :=
            Nat.card_congr (Equiv.ofBijective (fun w => ⟨φ w, w, rfl⟩)
              ⟨fun _ _ h => hφ_inj (Subtype.ext_iff.mp h), fun ⟨_, w, h⟩ => ⟨w, Subtype.ext h⟩⟩)
          rw [hcr]; exact Subgroup.card_subgroup_dvd_card φ.range
        exact hdvd_k.trans h1
      have hcard_F_sol : (Finset.univ.filter (fun w : Fˣ => w ^ (p ^ g₀ - 1) = 1)).card = p ^ g₀ - 1 :=
        card_pow_eq_one_of_isCyclic hdvd_F
      let S_E := (Finset.univ.filter (fun w : (↥E)ˣ => w ^ (p ^ g₀ - 1) = 1)).image (Units.map E.subtype.toMonoidHom)
      let S_F := Finset.univ.filter (fun w : Fˣ => w ^ (p ^ g₀ - 1) = 1)
      have hsub_fin : S_E ⊆ S_F := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
        rw [Finset.mem_filter] at hw' ⊢
        exact ⟨Finset.mem_univ _, by rw [← map_pow, hw'.2, map_one]⟩
      have hcard_SE : S_E.card = p ^ g₀ - 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => Units.ext (Subtype.ext (congrArg Units.val hab))),
          hcard_E_sol]
      have hEq_fin : S_E = S_F := Finset.eq_of_subset_of_card_le hsub_fin (by rw [hcard_F_sol, hcard_SE])
      have hu_in : u ∈ S_E := hEq_fin ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rcases Finset.mem_image.mp hu_in with ⟨w', _, rfl⟩
      exact w'.1.2
    -- Hence every root of `u^(p^g₀ - 1) = 1` in `Fˣ` lies in `K ⊓ L`, so `p^g₀ - 1 ≤ |K ⊓ L| - 1 = p^d - 1`!
    have hcard_F_sol : p ^ g₀ - 1 ≤ p ^ d - 1 := by
      letI : Fintype Fˣ := Fintype.ofFinite _
      have hdvd_d1 : p ^ g₀ - 1 ∣ p ^ d₁ - 1 := by
        rcases Nat.gcd_dvd_left d₁ d₂ with ⟨m, hm⟩
        rw [hm, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (p ^ g₀) m
      have hdvd_F : p ^ g₀ - 1 ∣ Nat.card Fˣ := by
        have h1 : Nat.card (↥K)ˣ ∣ Nat.card Fˣ := by
          let φ : (↥K)ˣ →* Fˣ := Units.map K.subtype.toMonoidHom
          have hφ_inj : Function.Injective φ := fun a b hab =>
            Units.ext (Subtype.ext (congrArg Units.val hab))
          have hcr : Nat.card (↥K)ˣ = Nat.card ↥φ.range :=
            Nat.card_congr (Equiv.ofBijective (fun w => ⟨φ w, w, rfl⟩)
              ⟨fun _ _ h => hφ_inj (Subtype.ext_iff.mp h), fun ⟨_, w, h⟩ => ⟨w, Subtype.ext h⟩⟩)
          rw [hcr]; exact Subgroup.card_subgroup_dvd_card φ.range
        rw [hcard_u K, hcard_K] at h1
        exact hdvd_d1.trans h1
      have hsol := card_pow_eq_one_of_isCyclic hdvd_F
      rw [← hsol, ← hcard_KL, ← hcard_u (K ⊓ L)]
      have h1 : (Finset.univ.filter (fun y : Fˣ => y ^ (p ^ g₀ - 1) = 1)).card =
          Nat.card {u : Fˣ // u ^ (p ^ g₀ - 1) = 1} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [h1]
      refine Nat.card_le_card_of_injective (fun u =>
        Units.mk0 ⟨(u.1 : F), hsub_u K d₁ hcard_K (Nat.gcd_dvd_left d₁ d₂) u.1 u.2,
          hsub_u L d₂ hcard_L (Nat.gcd_dvd_right d₁ d₂) u.1 u.2⟩
          (fun h0 => u.1.ne_zero (congrArg Subtype.val h0))) ?_
      intro u₁ u₂ h
      exact Subtype.ext (Units.ext (congrArg (fun w : (↥(K ⊓ L))ˣ => (w.1.1 : F)) h))
    have hg₀_le : g₀ ≤ d := by
      by_contra hlt; push Not at hlt
      have : p ^ d < p ^ g₀ := Nat.pow_lt_pow_right hp.one_lt hlt
      have : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
      omega
    exact le_antisymm hd_le hg₀_le
  -- Compute `|K + L| = p^(d₁ + d₂ - d)`!
  have hcard_KsupL : Nat.card ↥(K.toAddSubgroup ⊔ L.toAddSubgroup) = p ^ (d₁ + d₂ - d) := by
    have h := card_sup_mul_card_inf_addCommGroup K.toAddSubgroup L.toAddSubgroup
    have hinf_eq : K.toAddSubgroup ⊓ L.toAddSubgroup = (K ⊓ L).toAddSubgroup := rfl
    rw [hinf_eq] at h
    have hK' : Nat.card ↥K.toAddSubgroup = p ^ d₁ := hcard_K
    have hL' : Nat.card ↥L.toAddSubgroup = p ^ d₂ := hcard_L
    have hKL' : Nat.card ↥(K ⊓ L).toAddSubgroup = p ^ d := hcard_KL
    rw [hK', hL', hKL'] at h
    have hpow : p ^ (d₁ + d₂ - d) * p ^ d = p ^ d₁ * p ^ d₂ := by
      rw [← pow_add, Nat.sub_add_cancel (by
        have : d ≤ d₁ := Nat.le_of_dvd (by omega) (hd_eq_gcd ▸ Nat.gcd_dvd_left d₁ d₂); omega), pow_add]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) (h.trans hpow.symm)
  -- Bound `|R| = |R₁ ⊔ R₂| ≤ |Kˣ_odd ⊔ Lˣ_odd| = oddPart(p^d₁ - 1) * oddPart(p^d₂ - 1) / oddPart(p^d - 1)`!
  let K_odd : Subgroup Fˣ :=
    { carrier := {u : Fˣ | (u : F) ∈ K ∧ Odd (orderOf u)}
      one_mem' := ⟨K.one_mem, by simp⟩
      mul_mem' := fun {u v} hu hv => ⟨K.mul_mem hu.1 hv.1, by
        have hpow : (u * v) ^ (orderOf u * orderOf v) = 1 := by
          rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, mul_comm (orderOf u),
            pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
        exact Odd.of_dvd_nat (hu.2.mul hv.2) (orderOf_dvd_of_pow_eq_one hpow)⟩
      inv_mem' := fun {u} hu => ⟨by rw [Units.val_inv_eq_inv_val]; exact K.inv_mem hu.1, by rw [orderOf_inv]; exact hu.2⟩ }
  let L_odd : Subgroup Fˣ :=
    { carrier := {u : Fˣ | (u : F) ∈ L ∧ Odd (orderOf u)}
      one_mem' := ⟨L.one_mem, by simp⟩
      mul_mem' := fun {u v} hu hv => ⟨L.mul_mem hu.1 hv.1, by
        have hpow : (u * v) ^ (orderOf u * orderOf v) = 1 := by
          rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, mul_comm (orderOf u),
            pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
        exact Odd.of_dvd_nat (hu.2.mul hv.2) (orderOf_dvd_of_pow_eq_one hpow)⟩
      inv_mem' := fun {u} hu => ⟨by rw [Units.val_inv_eq_inv_val]; exact L.inv_mem hu.1, by rw [orderOf_inv]; exact hu.2⟩ }
  -- `α '' R ≤ K_odd ⊔ L_odd`!
  have hαR_le : α.range ≤ K_odd ⊔ L_odd := by
    rintro _ ⟨r, rfl⟩
    have hr_sup : r.1 ∈ R₁ ⊔ R₂ := r.2
    haveI : R₁.Normal := ⟨fun x hx g => by rw [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
    obtain ⟨r₁, hr₁, r₂, hr₂, hr_eq⟩ := (mem_sup_iff_mul_of_normal_left (N := R₁) (B := R₂) r.1).mp hr_sup
    have hr_prod : r = ⟨r₁, Subgroup.mem_sup_left hr₁⟩ * ⟨r₂, Subgroup.mem_sup_right hr₂⟩ :=
      Subtype.ext hr_eq.symm
    rw [hr_prod, map_mul]
    have hodd_ord : ∀ x : ↥R, Odd (orderOf (α x)) := fun x => by
      have hdvd : orderOf (α x) ∣ Nat.card ↥R := by
        rw [orderOf_injective α hα_inj x]; exact orderOf_dvd_natCard x
      exact Odd.of_dvd_nat (Odd.of_dvd_nat hH_odd (Subgroup.card_subgroup_dvd_card R)) hdvd
    exact (K_odd ⊔ L_odd).mul_mem
      (Subgroup.mem_sup_left ⟨Subfield.subset_closure ⟨⟨r₁, Subgroup.mem_sup_left hr₁⟩, hr₁, rfl⟩, hodd_ord _⟩)
      (Subgroup.mem_sup_right ⟨Subfield.subset_closure ⟨⟨r₂, Subgroup.mem_sup_right hr₂⟩, hr₂, rfl⟩, hodd_ord _⟩)
  -- Helper: for any subfield `E` of `F` with `|E| = p^k`, `#{u : Fˣ | u ∈ E ∧ Odd (orderOf u)} = oddPart (p^k - 1)`.
  have hcard_odd_sub : ∀ (E : Subfield F) (k : ℕ), 1 ≤ k → Nat.card ↥E = p ^ k →
      Nat.card {u : Fˣ // (u : F) ∈ E ∧ Odd (orderOf u)} = oddPart (p ^ k - 1) := by
    intro E k hk hE
    letI : Fintype (↥E)ˣ := Fintype.ofFinite _
    have hcard_Eu : Nat.card (↥E)ˣ = p ^ k - 1 := by
      letI : Fintype ↥E := Fintype.ofFinite _
      have e : (↥E)ˣ ≃ {x : ↥E // x ≠ 0} :=
        ⟨fun u => ⟨u.1, u.ne_zero⟩, fun x => Units.mk0 x.1 x.2, fun u => Units.ext rfl, fun ⟨_, _⟩ => rfl⟩
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq (0 : ↥E), ← Nat.card_eq_fintype_card, hE]
    have hbij : Nat.card {u : Fˣ // (u : F) ∈ E ∧ Odd (orderOf u)} =
        (Finset.univ.filter (fun v : (↥E)ˣ => v ^ oddPart (p ^ k - 1) = 1)).card := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have hiff : ∀ v : (↥E)ˣ, Odd (orderOf v) ↔ v ^ oddPart (p ^ k - 1) = 1 := by
        intro v
        rw [← orderOf_dvd_iff_pow_eq_one]
        constructor
        · intro hv
          have hdvd : orderOf v ∣ p ^ k - 1 := hcard_Eu ▸ orderOf_dvd_natCard v
          rw [← oddPart_mul_two_pow (p ^ k - 1)] at hdvd
          have hcop : Nat.Coprime (orderOf v) (2 ^ ((p ^ k - 1).factorization 2)) :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (fun h2 =>
              Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2) hv)).symm.pow_right _
          exact hcop.dvd_of_dvd_mul_right hdvd
        · intro hdvd
          have hpos : 0 < p ^ k - 1 := by
            have hp3 : 3 ≤ p := by rcases hp_odd with ⟨r, hr⟩; have := hp.two_le; omega
            have : 3 ≤ p ^ k := by
              calc 3 ≤ p := hp3
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
            omega
          exact Odd.of_dvd_nat (oddPart_odd hpos.ne') hdvd
      refine Nat.card_congr
        ⟨fun ⟨u, huE, hodd⟩ => ⟨Units.mk0 ⟨(u : F), huE⟩ (fun h0 => u.ne_zero (congrArg Subtype.val h0)), by
            rw [← hiff]
            have hord_eq : orderOf (Units.mk0 ⟨(u : F), huE⟩ (fun h0 => u.ne_zero (congrArg Subtype.val h0))) = orderOf u := by
              let φ : (↥E)ˣ →* Fˣ := Units.map E.subtype.toMonoidHom
              have hφ_inj : Function.Injective φ := fun a b hab => Units.ext (Subtype.ext (congrArg Units.val hab))
              rw [← orderOf_injective φ hφ_inj]
              exact congrArg orderOf (Units.ext rfl)
            rwa [hord_eq]⟩,
         fun ⟨v, hv⟩ => ⟨Units.map E.subtype.toMonoidHom v, v.1.2, by
            let φ : (↥E)ˣ →* Fˣ := Units.map E.subtype.toMonoidHom
            have hφ_inj : Function.Injective φ := fun a b hab => Units.ext (Subtype.ext (congrArg Units.val hab))
            rw [orderOf_injective φ hφ_inj v]
            exact (hiff v).mpr hv⟩,
         fun ⟨u, _, _⟩ => Subtype.ext (Units.ext rfl),
         fun ⟨v, _⟩ => Subtype.ext (Units.ext (Subtype.ext rfl))⟩
    rw [hbij]
    have hdvd_odd : oddPart (p ^ k - 1) ∣ Nat.card (↥E)ˣ := by
      rw [hcard_Eu]; exact ⟨2 ^ ((p ^ k - 1).factorization 2), (oddPart_mul_two_pow (p ^ k - 1)).symm⟩
    exact card_pow_eq_one_of_isCyclic hdvd_odd
  have hK_odd_card : Nat.card ↥K_odd = oddPart (p ^ d₁ - 1) := hcard_odd_sub K d₁ hd₁_pos hcard_K
  have hL_odd_card : Nat.card ↥L_odd = oddPart (p ^ d₂ - 1) := hcard_odd_sub L d₂ hd₂_pos hcard_L
  have hKL_odd_card : Nat.card ↥(K_odd ⊓ L_odd) = oddPart (p ^ d - 1) := by
    have heq : Nat.card ↥(K_odd ⊓ L_odd) = Nat.card {u : Fˣ // (u : F) ∈ (K ⊓ L) ∧ Odd (orderOf u)} :=
      Nat.card_congr
        ⟨fun ⟨u, ⟨huK, ho⟩, ⟨huL, _⟩⟩ => ⟨u, ⟨huK, huL⟩, ho⟩,
         fun ⟨u, ⟨huK, huL⟩, ho⟩ => ⟨u, ⟨huK, ho⟩, ⟨huL, ho⟩⟩,
         fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
    rw [heq]; exact hcard_odd_sub (K ⊓ L) d hd_pos hcard_KL
  have hR_le_KL : Nat.card ↥R ≤ Nat.card ↥(K_odd ⊔ L_odd) := by
    have h1 : Nat.card ↥R = Nat.card ↥α.range :=
      Nat.card_congr (Equiv.ofBijective (fun r => ⟨α r, r, rfl⟩)
        ⟨fun _ _ h => hα_inj (Subtype.ext_iff.mp h), fun ⟨_, r, h⟩ => ⟨r, Subtype.ext h⟩⟩)
    rw [h1]
    exact Subgroup.card_le_of_le hαR_le
  have hKL_sup_eq : (Nat.card ↥(K_odd ⊔ L_odd) : ℚ) =
      ((oddPart (p ^ d₁ - 1) * oddPart (p ^ d₂ - 1) : ℕ) : ℚ) / (oddPart (p ^ d - 1) : ℚ) := by
    have hprod := card_sup_mul_card_inf_of_comm K_odd L_odd
    rw [hK_odd_card, hL_odd_card, hKL_odd_card] at hprod
    have hpos : (0 : ℚ) < (oddPart (p ^ d - 1) : ℚ) := by
      have hpd_pos : 0 < p ^ d - 1 := by
        have : 3 ≤ p ^ d := by
          have hp3 : 3 ≤ p := by rcases hp_odd with ⟨r, hr⟩; have := hp.two_le; omega
          calc 3 ≤ p := hp3
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos hd_pos
        omega
      exact Nat.cast_pos.mpr (Odd.pos (oddPart_odd hpd_pos.ne'))
    rw [eq_div_iff hpos.ne']
    exact_mod_cast hprod
  -- Combine with `frob_field_unit_bound`!
  have hbound := frob_field_unit_bound hp hp_odd hd₁_pos hd₂_pos
  rw [← hd_eq_gcd] at hbound
  have hR_q : (Nat.card ↥(R₁ ⊔ R₂) : ℚ) ≤ (Nat.card ↥(K_odd ⊔ L_odd) : ℚ) := by
    exact_mod_cast hR_le_KL
  have hAB_q : ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) ≤ (Nat.card ↥(A ⊔ B) : ℚ) := by
    rw [← hcard_KsupL]; exact_mod_cast hKL_le_AB
  calc (4 / 3 : ℚ) * (Nat.card ↥(R₁ ⊔ R₂) : ℚ)
      ≤ (4 / 3 : ℚ) * (Nat.card ↥(K_odd ⊔ L_odd) : ℚ) := mul_le_mul_of_nonneg_left hR_q (by norm_num)
    _ = (4 / 3 : ℚ) * (((oddPart (p ^ d₁ - 1) * oddPart (p ^ d₂ - 1) : ℕ) : ℚ) / (oddPart (p ^ d - 1) : ℚ)) := by
        rw [hKL_sup_eq]
    _ < (4 / 3 : ℚ) * ((3 / 4 : ℚ) * ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ)) :=
        mul_lt_mul_of_pos_left hbound (by norm_num)
    _ = ((p ^ (d₁ + d₂ - d) : ℕ) : ℚ) := by ring
    _ ≤ (Nat.card ↥(A ⊔ B) : ℚ) := hAB_q

/-! ### Theorem 4 (`thm:frobenius`): Odd-order Frobenius groups -/

section Theorem4

/-- Helper: in a finite cyclic group `H`, `(A ⊔ B) ⊓ C = (A ⊓ C) ⊔ (B ⊓ C)` (distributivity
    of the cyclic subgroup lattice). -/
private lemma cyclic_sup_inf_distrib {H : Type*} [CommGroup H] [Finite H] [IsCyclic H]
    (A B C : Subgroup H) : (A ⊔ B) ⊓ C = (A ⊓ C) ⊔ (B ⊓ C) := by
  apply le_antisymm _ (sup_le (inf_le_inf_right C le_sup_left) (inf_le_inf_right C le_sup_right))
  -- Compare cardinalities via `Nat.gcd` and `Nat.lcm` (or prime factorizations)!
  have hle : (A ⊓ C) ⊔ (B ⊓ C) ≤ (A ⊔ B) ⊓ C :=
    sup_le (inf_le_inf_right C le_sup_left) (inf_le_inf_right C le_sup_right)
  suffices hcard : Nat.card ↥((A ⊔ B) ⊓ C) ≤ Nat.card ↥((A ⊓ C) ⊔ (B ⊓ C)) by
    exact (Subgroup.eq_of_le_of_card_ge hle hcard).symm.le
  -- For any `X, Y ≤ H`, `|X ⊓ Y| = gcd(|X|, |Y|)` and `|X ⊔ Y| = lcm(|X|, |Y|)`!
  have hlcm : ∀ X Y : Subgroup H, Nat.card ↥(X ⊔ Y) = Nat.lcm (Nat.card ↥X) (Nat.card ↥Y) := by
    intro X Y
    have hprod := card_sup_mul_card_inf_of_comm X Y
    rw [card_inf_eq_gcd_of_isCyclic] at hprod
    have hgl := Nat.gcd_mul_lcm (Nat.card ↥X) (Nat.card ↥Y)
    have hgcd_pos : 0 < Nat.gcd (Nat.card ↥X) (Nat.card ↥Y) := Nat.gcd_pos_of_pos_left _ Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hgcd_pos (hprod.trans (by rw [mul_comm _ (Nat.gcd _ _)]; exact hgl.symm))
  rw [card_inf_eq_gcd_of_isCyclic, hlcm A B, hlcm (A ⊓ C) (B ⊓ C),
    card_inf_eq_gcd_of_isCyclic, card_inf_eq_gcd_of_isCyclic]
  -- Prove `gcd (lcm a b) c ≤ lcm (gcd a c) (gcd b c)` by prime factorizations!
  set a := Nat.card ↥A; set b := Nat.card ↥B; set c := Nat.card ↥C
  have ha : a ≠ 0 := Nat.card_pos.ne'
  have hb : b ≠ 0 := Nat.card_pos.ne'
  have hc : c ≠ 0 := Nat.card_pos.ne'
  have h1 : (Nat.lcm a b).gcd c ≠ 0 := (Nat.gcd_pos_of_pos_right _ Nat.card_pos).ne'
  have h2 : Nat.lcm (a.gcd c) (b.gcd c) ≠ 0 :=
    (Nat.lcm_pos (Nat.gcd_pos_of_pos_left _ Nat.card_pos) (Nat.gcd_pos_of_pos_left _ Nat.card_pos)).ne'
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero h2) ?_
  rw [← Nat.factorization_le_iff_dvd h1 h2]
  intro p
  rw [Nat.factorization_gcd (Nat.lcm_pos Nat.card_pos Nat.card_pos).ne' hc,
    Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (Nat.gcd_pos_of_pos_left _ Nat.card_pos).ne' (Nat.gcd_pos_of_pos_left _ Nat.card_pos).ne',
    Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

/-- Helper: in a finite cyclic group `H`, for any four subgroups `Q₁, Q₂, Q₃, Q₄`,
    `(|Q₁₂| |Q₁₃| |Q₁₄| |Q₂₃| |Q₂₄|) / (|Q₁| |Q₂| |Q₃₄| |Q₁₂₃| |Q₁₂₄|) ≤ 1`. -/
private lemma cyclic_ingleton_ratio_le_one {H : Type*} [CommGroup H] [Finite H]
    (Q₁ Q₂ Q₃ Q₄ : Subgroup H) :
    ingletonRatio Q₁ Q₂ Q₃ Q₄ ≤ 1 := by
  haveI : Q₂.Normal := ⟨fun x hx g => by rw [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
  exact (ingletonRatio_le_one_iff Q₁ Q₂ Q₃ Q₄).mpr (satisfiesGroupIngleton_of_normal_right Q₁ Q₂ Q₃ Q₄)

/-- Induced `DistribMulAction` of `K` on `V ⧸ U` for a `K`-invariant `U ≤ V`. -/
private def quotDistribMulAction {K V : Type*} [Group K] [AddCommGroup V]
    [DistribMulAction K V] (U : AddSubgroup V) (hU_inv : ∀ k : K, ∀ u ∈ U, k • u ∈ U) :
    DistribMulAction K (V ⧸ U) where
  smul := fun k => QuotientAddGroup.lift U
    ((QuotientAddGroup.mk' U).comp { toFun := (k • ·), map_zero' := smul_zero k, map_add' := smul_add k })
    (fun u hu => (QuotientAddGroup.eq_zero_iff _).mpr (hU_inv k u hu))
  one_smul := fun q => by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective U q
    change QuotientAddGroup.mk' U ((1 : K) • v) = _; simp
  mul_smul := fun k₁ k₂ q => by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective U q
    change QuotientAddGroup.mk' U ((k₁ * k₂) • v) = QuotientAddGroup.mk' U (k₁ • (k₂ • v))
    rw [mul_smul]
  smul_zero := fun k => by
    change QuotientAddGroup.mk' U (k • (0 : V)) = 0; simp
  smul_add := fun k q₁ q₂ => by
    obtain ⟨v₁, rfl⟩ := QuotientAddGroup.mk'_surjective U q₁
    obtain ⟨v₂, rfl⟩ := QuotientAddGroup.mk'_surjective U q₂
    change QuotientAddGroup.mk' U (k • (v₁ + v₂)) = QuotientAddGroup.mk' U (k • v₁) + QuotientAddGroup.mk' U (k • v₂)
    rw [smul_add, map_add]

/-- Helper: if `K` acts fixed-point-freely on an additive group `V` and `U ≤ V` is `K`-invariant,
    then `K` acts fixed-point-freely on `V ⧸ U`. -/
private lemma fpf_quotient_of_fpf {K V : Type*} [Group K] [Finite K] [AddCommGroup V] [Finite V]
    [DistribMulAction K V]
    (hfpf : ∀ k : K, k ≠ 1 → ∀ v : V, k • v = v → v = 0)
    (U : AddSubgroup V) (hU_inv : ∀ k : K, ∀ u ∈ U, k • u ∈ U) :
    letI := quotDistribMulAction U hU_inv
    ∀ k : K, k ≠ 1 → ∀ q : V ⧸ U, k • q = q → q = 0 := by
  letI := quotDistribMulAction U hU_inv
  intro k hk q hkq
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective U q
  -- Let `m = orderOf k > 1`; then `∑_{j=0}^{m-1} k^j • v = 0` (fixed by `k`!)
  set m := orderOf k
  have hm_pos : 0 < m := orderOf_pos k
  have hsum0 : ∑ j ∈ Finset.range m, (k ^ j) • v = 0 := by
    apply hfpf k hk
    rw [Finset.smul_sum]
    have hshift : ∑ j ∈ Finset.range m, k • (k ^ j • v) = ∑ j ∈ Finset.range m, (k ^ (j + 1)) • v :=
      Finset.sum_congr rfl (fun j _ => by rw [← mul_smul, pow_succ'])
    rw [hshift]
    have h1 := Finset.sum_range_succ (fun j => (k ^ j) • v) m
    have h2 := Finset.sum_range_succ' (fun j => (k ^ j) • v) m
    rw [pow_orderOf_eq_one] at h1
    rw [pow_zero] at h2
    exact add_right_cancel (h2.symm.trans h1)
  -- Modulo `U`, `k^j • v ≡ v`, so `m • (mk v) = mk (∑ k^j • v) = 0`!
  have hmv0 : m • (QuotientAddGroup.mk' U v) = 0 := by
    have hpow_fix : ∀ j : ℕ, (k ^ j) • (QuotientAddGroup.mk' U v) = QuotientAddGroup.mk' U v := by
      intro j; induction j with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_smul, ih, hkq]
    have hsum_q : ∑ j ∈ Finset.range m, (k ^ j) • (QuotientAddGroup.mk' U v) =
        QuotientAddGroup.mk' U (∑ j ∈ Finset.range m, (k ^ j) • v) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hsum0, map_zero] at hsum_q
    rw [Finset.sum_congr rfl (fun j _ => hpow_fix j), Finset.sum_const, Finset.card_range] at hsum_q
    exact hsum_q
  -- Since `gcd(m, |V/U|) = 1` (as `m ∣ |K|` and `gcd(|K|, |V|) = 1`), `m • q = 0 ⇒ q = 0`!
  have hcop_KV : Nat.Coprime (Nat.card K) (Nat.card V) := coprime_card_of_fpf hfpf
  have hdvd_m : m ∣ Nat.card K := orderOf_dvd_natCard k
  have hdvd_Q : Nat.card (V ⧸ U) ∣ Nat.card V :=
    ⟨Nat.card ↥U, (Subgroup.card_eq_card_quotient_mul_card_subgroup (AddSubgroup.toSubgroup U)).trans
      (by rfl) |> fun _ => by
        have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup U
        exact h1⟩
  have hcop_mQ : Nat.Coprime m (Nat.card (V ⧸ U)) :=
    (hcop_KV.coprime_dvd_left hdvd_m).coprime_dvd_right hdvd_Q
  -- `orderOf (Multiplicative.ofAdd (mk v))` divides both `m` and `|V ⧸ U|`, hence `= 1`!
  have h1 : orderOf (Multiplicative.ofAdd (QuotientAddGroup.mk' U v)) ∣ m :=
    orderOf_dvd_of_pow_eq_one hmv0
  have h2 : orderOf (Multiplicative.ofAdd (QuotientAddGroup.mk' U v)) ∣ Nat.card (V ⧸ U) := by
    have := orderOf_dvd_natCard (Multiplicative.ofAdd (QuotientAddGroup.mk' U v))
    rwa [Nat.card_congr Multiplicative.toAdd] at this
  have h3 : orderOf (Multiplicative.ofAdd (QuotientAddGroup.mk' U v)) = 1 :=
    Nat.dvd_one.mp (hcop_mQ.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  exact orderOf_eq_one_iff.mp h3

set_option maxHeartbeats 2000000 in
/-- **Theorem 4 (Odd-order Frobenius groups with abelian kernel and cyclic complement).**
    Let `G` be a finite odd-order Frobenius group with abelian normal Frobenius kernel `N` and
    cyclic Frobenius complement `H` (`N ⊓ H = ⊥`, `N ⊔ H = ⊤`, and `H` acts fixed-point-freely
    on `N \ {1}` by conjugation). Then `G` satisfies the group Ingleton inequality. -/
theorem thm_frobenius {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (N : Subgroup G) [N.Normal] (hN_ab : IsAbelianSubgroup N)
    (H : Subgroup G) (hH_cyc : IsCyclic H)
    (hNH_inf : N ⊓ H = ⊥) (hNH_sup : N ⊔ H = ⊤)
    (hfpf : ∀ h ∈ H, h ≠ 1 → ∀ n ∈ N, h * n * h⁻¹ = n → n = 1) :
    GroupSatisfiesIngleton G := by
  classical
  -- Equip `N` and `H` with `CommGroup` instances, and define the additive kernel `V := Additive N`.
  letI : CommGroup N := { (inferInstance : Group N) with mul_comm := fun a b => Subtype.ext (hN_ab a.1 a.2 b.1 b.2) }
  have hH_comm : ∀ x y : H, x * y = y * x := IsCyclic.commGroup.mul_comm
  letI : CommGroup H := { (inferInstance : Group H) with mul_comm := hH_comm }
  let V := Additive N
  have hN_odd : Odd (Nat.card V) := by
    have : Nat.card V = Nat.card ↥N := Nat.card_congr Additive.toMul
    rw [this]; exact Odd.of_dvd_nat hodd (Subgroup.card_subgroup_dvd_card N)
  have hH_odd : Odd (Nat.card H) := Odd.of_dvd_nat hodd (Subgroup.card_subgroup_dvd_card H)
  -- Conjugation action of `H` on `V = Additive N`:
  have hconj_N : ∀ (h : H) (n : N), h.1 * n.1 * h.1⁻¹ ∈ N := fun h n =>
    (inferInstance : N.Normal).conj_mem n.1 n.2 h.1
  letI : DistribMulAction H V :=
    { smul := fun h v => Additive.ofMul (⟨h.1 * (Additive.toMul v).1 * h.1⁻¹, hconj_N h _⟩ : N)
      one_smul := fun v => by
        change Additive.ofMul (⟨1 * (Additive.toMul v).1 * 1⁻¹, _⟩ : N) = v
        simp
      mul_smul := fun h₁ h₂ v => by
        change Additive.ofMul (⟨(h₁.1 * h₂.1) * (Additive.toMul v).1 * (h₁.1 * h₂.1)⁻¹, _⟩ : N) =
          Additive.ofMul (⟨h₁.1 * (h₂.1 * (Additive.toMul v).1 * h₂.1⁻¹) * h₁.1⁻¹, _⟩ : N)
        congr 1; apply Subtype.ext
        change (h₁.1 * h₂.1) * (Additive.toMul v).1 * (h₁.1 * h₂.1)⁻¹ =
          h₁.1 * (h₂.1 * (Additive.toMul v).1 * h₂.1⁻¹) * h₁.1⁻¹
        group
      smul_zero := fun h => by
        change Additive.ofMul (⟨h.1 * 1 * h.1⁻¹, _⟩ : N) = Additive.ofMul (1 : N)
        congr 1; apply Subtype.ext; change h.1 * 1 * h.1⁻¹ = 1; group
      smul_add := fun h v₁ v₂ => by
        change Additive.ofMul (⟨h.1 * ((Additive.toMul v₁).1 * (Additive.toMul v₂).1) * h.1⁻¹, _⟩ : N) =
          Additive.ofMul ((⟨h.1 * (Additive.toMul v₁).1 * h.1⁻¹, _⟩ : N) *
            (⟨h.1 * (Additive.toMul v₂).1 * h.1⁻¹, _⟩ : N))
        congr 1; apply Subtype.ext
        change h.1 * ((Additive.toMul v₁).1 * (Additive.toMul v₂).1) * h.1⁻¹ =
          (h.1 * (Additive.toMul v₁).1 * h.1⁻¹) * (h.1 * (Additive.toMul v₂).1 * h.1⁻¹)
        group }
  have hfpf_V : ∀ h : H, h ≠ 1 → ∀ v : V, h • v = v → v = 0 := by
    intro h hh v hv
    have hv' : h.1 * (Additive.toMul v).1 * h.1⁻¹ = (Additive.toMul v).1 :=
      congrArg (fun x : V => (Additive.toMul x).1) hv
    have h1 : (Additive.toMul v).1 = 1 :=
      hfpf h.1 h.2 (fun h1 => hh (Subtype.ext h1)) (Additive.toMul v).1 (Additive.toMul v).2 hv'
    change Additive.ofMul (Additive.toMul v) = Additive.ofMul (1 : N)
    congr 1; exact Subtype.ext h1
  -- Semidirect decomposition: projection `pH : G →* H` with `ker pH = N` and `pH(h) = h` for `h ∈ H`!
  let π := QuotientGroup.mk' N
  have hφ_bij : Function.Bijective (π.comp H.subtype) := by
    refine ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro h hh
      have hN : h.1 ∈ N := (QuotientGroup.eq_one_iff h.1).mp hh
      have hbot : h.1 ∈ (⊥ : Subgroup G) := hNH_inf ▸ ⟨hN, h.2⟩
      exact Subtype.ext hbot
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨n, hn, h, hh, rfl⟩ := (mem_sup_iff_mul_of_normal_left (N := N) (B := H) g).mp (hNH_sup ▸ Subgroup.mem_top g)
      refine ⟨⟨h, hh⟩, ?_⟩
      change π h = π (n * h)
      rw [map_mul]
      have hn1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [hn1, one_mul]
  let eH : H ≃* G ⧸ N := MulEquiv.ofBijective (π.comp H.subtype) hφ_bij
  let pH : G →* H := eH.symm.toMonoidHom.comp π
  have hpH_ker : ∀ g : G, pH g = 1 ↔ g ∈ N := fun g => by
    change eH.symm (π g) = 1 ↔ g ∈ N
    rw [map_eq_one_iff _ eH.symm.injective]
    exact QuotientGroup.eq_one_iff g
  have hpH_H : ∀ h : H, pH h.1 = h := fun h => eH.symm_apply_apply h
  have hdecomp : ∀ g : G, g * (pH g).1⁻¹ ∈ N := fun g => by
    rw [← hpH_ker, map_mul, map_inv, hpH_H, mul_inv_cancel]
  -- Key fixed-point-free solver: for `1 ≠ h ∈ H`, `x ↦ x - h • x` is a bijection on `V`!
  have hsolve : ∀ h : H, h ≠ 1 → ∀ y : V, ∃! x : V, x - h • x = y := by
    intro h hh
    let φ : V →+ V :=
      { toFun := fun x => x - h • x
        map_zero' := by simp
        map_add' := fun a b => by rw [smul_add]; abel }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have heq : h • x = x := (sub_eq_zero.mp hx).symm
      exact hfpf_V h hh x heq
    have hbij : Function.Bijective φ := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    intro y
    obtain ⟨x, hx⟩ := hbij.2 y
    exact ⟨x, hx, fun x' hx' => hbij.1 (hx'.trans hx.symm)⟩
  -- For any `x : V` and `h : H`, conjugation formula: `(toMul x).1 * h.1 * (toMul x).1⁻¹ = (toMul (x - h • x)).1 * h.1`!
  have hconj_form : ∀ (x : V) (h : H),
      (Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹ = (Additive.toMul (x - h • x)).1 * h.1 := by
    intro x h
    have h1 : (Additive.toMul (x - h • x)).1 = (Additive.toMul x).1 * (h.1 * (Additive.toMul x).1 * h.1⁻¹)⁻¹ := by
      rw [toMul_sub, div_eq_mul_inv]; rfl
    rw [h1]; group
  -- Now fix four subgroups `G₁, G₂, G₃, G₄ ≤ G` and prove `ingletonRatio G₁ G₂ G₃ G₄ ≤ 1`!
  intro G₁ G₂ G₃ G₄
  rw [← ingletonRatio_le_one_iff]
  -- For any `K ≤ G`, define `Nof K : AddSubgroup V`, `Qof K : Subgroup H`, and `Cof K : Set V`:
  let Nof : Subgroup G → AddSubgroup V := fun K =>
    { carrier := {x : V | (Additive.toMul x).1 ∈ K}
      zero_mem' := K.one_mem
      add_mem' := fun ha hb => K.mul_mem ha hb
      neg_mem' := fun ha => K.inv_mem ha }
  let Qof : Subgroup G → Subgroup H := fun K => K.map pH
  -- `|K| = |Nof K| * |Qof K|`!
  have hcard_K : ∀ K : Subgroup G, Nat.card ↥K = Nat.card ↥(Nof K) * Nat.card ↥(Qof K) := by
    intro K
    let ψ : K →* H := pH.comp K.subtype
    have hker : Nat.card ↥ψ.ker = Nat.card ↥(Nof K) :=
      Nat.card_congr
        ⟨fun x => ⟨Additive.ofMul ⟨x.1.1, (hpH_ker x.1.1).mp x.2⟩, x.1.2⟩,
         fun x => ⟨⟨(Additive.toMul x.1).1, x.2⟩, (hpH_ker _).mpr (Additive.toMul x.1).2⟩,
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have hrange : Nat.card ↥ψ.range = Nat.card ↥(Qof K) :=
      Nat.card_congr
        ⟨fun x => ⟨x.1, by rcases x.2 with ⟨⟨g, hg⟩, h⟩; exact ⟨g, hg, h⟩⟩,
         fun x => ⟨x.1, by rcases x.2 with ⟨g, hg, h⟩; exact ⟨⟨g, hg⟩, h⟩⟩,
         fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have h2 : Nat.card (↥K ⧸ ψ.ker) = Nat.card ↥ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [h2, hrange, hker, mul_comm] at h1
    exact h1
  -- `Nof K` is `Qof K`-invariant!
  have hNof_inv : ∀ (K : Subgroup G), ∀ h ∈ Qof K, ∀ x ∈ Nof K, h • x ∈ Nof K := by
    intro K h hh x hx
    rcases hh with ⟨g, hgK, rfl⟩
    -- Write `g = n * (pH g).1` with `n ∈ N`; since `N` is abelian, `pH g` conjugates `x` the same as `g`!
    have hn : g * (pH g).1⁻¹ ∈ N := hdecomp g
    have hconj_eq : (pH g).1 * (Additive.toMul x).1 * (pH g).1⁻¹ = g * (Additive.toMul x).1 * g⁻¹ := by
      have hg_eq : g = (g * (pH g).1⁻¹) * (pH g).1 := by group
      have hcomm : (g * (pH g).1⁻¹) * ((pH g).1 * (Additive.toMul x).1 * (pH g).1⁻¹) =
          ((pH g).1 * (Additive.toMul x).1 * (pH g).1⁻¹) * (g * (pH g).1⁻¹) :=
        hN_ab _ hn _ (hconj_N (pH g) (Additive.toMul x))
      calc (pH g).1 * (Additive.toMul x).1 * (pH g).1⁻¹
          = (g * (pH g).1⁻¹) * ((pH g).1 * (Additive.toMul x).1 * (pH g).1⁻¹) * (g * (pH g).1⁻¹)⁻¹ := by
              rw [hcomm]; group
        _ = g * (Additive.toMul x).1 * g⁻¹ := by group
    change (pH g).1 * (Additive.toMul x).1 * (pH g).1⁻¹ ∈ K
    rw [hconj_eq]
    exact K.mul_mem (K.mul_mem hgK hx) (K.inv_mem hgK)
  -- Coset characterization for any `K ≤ G` with `Qof K ≠ ⊥`:
  let Cof : Subgroup G → Set V := fun K =>
    {x : V | ∀ h ∈ Qof K, (Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹ ∈ K}
  have hCof_nonempty : ∀ K : Subgroup G, Qof K ≠ ⊥ → (Cof K).Nonempty := by
    intro K hne
    haveI : IsCyclic (Qof K) := isCyclic_of_injective (Qof K).subtype Subtype.val_injective
    obtain ⟨⟨h₀, hh₀_mem⟩, hh₀_gen⟩ := IsCyclic.exists_generator (α := Qof K)
    have hh₀_ne : h₀ ≠ 1 := by
      intro h1; apply hne; rw [eq_bot_iff]; intro h hh
      obtain ⟨k, hk⟩ := hh₀_gen ⟨h, hh⟩
      have h01 : (⟨h₀, hh₀_mem⟩ : Qof K) = 1 := Subtype.ext h1
      have : (⟨h, hh⟩ : Qof K) = 1 := by
        calc (⟨h, hh⟩ : Qof K) = (⟨h₀, hh₀_mem⟩ : Qof K) ^ k := hk.symm
          _ = 1 ^ k := by rw [h01]
          _ = 1 := one_zpow k
      exact congrArg Subtype.val this
    rcases hh₀_mem with ⟨g₀, hg₀K, hg₀_eq⟩
    have hn₀ : g₀ * h₀.1⁻¹ ∈ N := hg₀_eq ▸ hdecomp g₀
    obtain ⟨x₀, hx₀, _⟩ := hsolve h₀ hh₀_ne (Additive.ofMul ⟨g₀ * h₀.1⁻¹, hn₀⟩)
    have hconj₀ : (Additive.toMul x₀).1 * h₀.1 * (Additive.toMul x₀).1⁻¹ = g₀ := by
      rw [hconj_form x₀ h₀, hx₀]; change (g₀ * h₀.1⁻¹) * h₀.1 = g₀; group
    refine ⟨x₀, fun h hh => ?_⟩
    obtain ⟨k, hk⟩ := hh₀_gen ⟨h, hh⟩
    have hh_eq : h.1 = h₀.1 ^ k := by
      have := congrArg (fun z : Qof K => z.1.1) hk
      simpa using this.symm
    have hpow : (Additive.toMul x₀).1 * (h₀.1 ^ k) * (Additive.toMul x₀).1⁻¹ = g₀ ^ k := by
      rw [← hconj₀, conj_zpow]
    rw [hh_eq, hpow]
    exact K.zpow_mem hg₀K k
  -- If `x₀ ∈ Cof K` and `1 ≠ h ∈ Qof K` has `(toMul x).1 * h.1 * (toMul x).1⁻¹ ∈ K`, then `x - x₀ ∈ Nof K`!
  have hCof_diff_of_one : ∀ (K : Subgroup G) (x₀ : V), x₀ ∈ Cof K →
      ∀ (x : V) (h : H), h ∈ Qof K → h ≠ 1 →
      (Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹ ∈ K → x - x₀ ∈ Nof K := by
    intro K x₀ hx₀ x h hh hne hmem
    have hmem0 : (Additive.toMul x₀).1 * h.1 * (Additive.toMul x₀).1⁻¹ ∈ K := hx₀ h hh
    have hquot : ((Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹) *
        ((Additive.toMul x₀).1 * h.1 * (Additive.toMul x₀).1⁻¹)⁻¹ ∈ K :=
      K.mul_mem hmem (K.inv_mem hmem0)
    rw [hconj_form x h, hconj_form x₀ h] at hquot
    have hdiff_in : (x - x₀) - h • (x - x₀) ∈ Nof K := by
      have heq : (Additive.toMul ((x - x₀) - h • (x - x₀))).1 =
          ((Additive.toMul (x - h • x)).1 * h.1) * ((Additive.toMul (x₀ - h • x₀)).1 * h.1)⁻¹ := by
        have hsub : (x - x₀) - h • (x - x₀) = (x - h • x) - (x₀ - h • x₀) := by rw [smul_sub]; abel
        rw [hsub, toMul_sub, div_eq_mul_inv]
        change (Additive.toMul (x - h • x)).1 * (Additive.toMul (x₀ - h • x₀)).1⁻¹ = _
        group
      change (Additive.toMul ((x - x₀) - h • (x - x₀))).1 ∈ K
      rw [heq]; exact hquot
    -- `h` acts fixed-point-freely on `V ⧸ Nof K` (by `fpf_quotient_of_fpf` applied to `Qof K`)!
    letI : DistribMulAction (Qof K) V := DistribMulAction.compHom V (Qof K).subtype
    have hfpf_QK : ∀ k : Qof K, k ≠ 1 → ∀ v : V, k • v = v → v = 0 := fun k hk v hv =>
      hfpf_V k.1 (fun h1 => hk (Subtype.ext h1)) v hv
    letI : DistribMulAction (Qof K) (V ⧸ Nof K) :=
      quotDistribMulAction (Nof K) (fun k u hu => hNof_inv K k.1 k.2 u hu)
    have hfpf_q := fpf_quotient_of_fpf hfpf_QK (Nof K) (fun k u hu => hNof_inv K k.1 k.2 u hu)
    have hfix : (⟨h, hh⟩ : Qof K) • QuotientAddGroup.mk' (Nof K) (x - x₀) =
        QuotientAddGroup.mk' (Nof K) (x - x₀) := by
      change QuotientAddGroup.mk' (Nof K) (h • (x - x₀)) = QuotientAddGroup.mk' (Nof K) (x - x₀)
      symm; rw [← sub_eq_zero, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hdiff_in
    have h0 := hfpf_q ⟨h, hh⟩ (fun h1 => hne (congrArg Subtype.val h1)) _ hfix
    exact (QuotientAddGroup.eq_zero_iff _).mp h0
  -- Hence `Cof K = {x | x - x₀ ∈ Nof K}` whenever `x₀ ∈ Cof K`!
  have hCof_eq_coset : ∀ (K : Subgroup G) (x₀ : V), x₀ ∈ Cof K → Qof K ≠ ⊥ →
      ∀ x : V, x ∈ Cof K ↔ x - x₀ ∈ Nof K := by
    intro K x₀ hx₀ hne x
    constructor
    · intro hx
      obtain ⟨h, hh, hne1⟩ : ∃ h ∈ Qof K, h ≠ 1 := by
        by_contra hall; push Not at hall
        exact hne (eq_bot_iff.mpr hall)
      exact hCof_diff_of_one K x₀ hx₀ x h hh hne1 (hx h hh)
    · intro hdiff h hh
      have hx_eq : (Additive.toMul x).1 = (Additive.toMul (x - x₀)).1 * (Additive.toMul x₀).1 := by
        have : x = (x - x₀) + x₀ := by abel
        conv_lhs => rw [this]
        rw [toMul_add]; rfl
      rw [hx_eq]
      have hconj : ((Additive.toMul (x - x₀)).1 * (Additive.toMul x₀).1) * h.1 *
          ((Additive.toMul (x - x₀)).1 * (Additive.toMul x₀).1)⁻¹ =
          (Additive.toMul (x - x₀)).1 * ((Additive.toMul x₀).1 * h.1 * (Additive.toMul x₀).1⁻¹) *
            (Additive.toMul (x - x₀)).1⁻¹ := by group
      rw [hconj]
      exact K.mul_mem (K.mul_mem hdiff (hx₀ h hh)) (K.inv_mem hdiff)
  -- Now set up the 4 subgroups' data: `Nᵢ, Qᵢ, Cᵢ`!
  let N₁ := Nof G₁; let N₂ := Nof G₂; let N₃ := Nof G₃; let N₄ := Nof G₄
  let Q₁ := Qof G₁; let Q₂ := Qof G₂; let Q₃ := Qof G₃; let Q₄ := Qof G₄
  let C₁ := Cof G₁; let C₂ := Cof G₂; let C₃ := Cof G₃; let C₄ := Cof G₄
  -- Notice `Nof (A ⊓ B) = Nof A ⊓ Nof B`!
  have hNof_inf : ∀ A B : Subgroup G, Nof (A ⊓ B) = Nof A ⊓ Nof B := fun _ _ => rfl
  -- Exact characterization of `Qof (Gᵢ ⊓ Gⱼ)` and `Qof (G₁ ⊓ G₂ ⊓ Gₖ)`:
  have hQ_pair : ∀ A B : Subgroup G, Qof A ≠ ⊥ → Qof B ≠ ⊥ →
      ((Cof A ∩ Cof B).Nonempty → Qof (A ⊓ B) = Qof A ⊓ Qof B) ∧
      (¬ (Cof A ∩ Cof B).Nonempty → Qof (A ⊓ B) = ⊥) := by
    intro A B hA hB
    constructor
    · rintro ⟨x, hxA, hxB⟩
      apply le_antisymm (Subgroup.map_inf_le A B pH)
      intro h ⟨hhA, hhB⟩
      have hmem : (Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹ ∈ A ⊓ B := ⟨hxA h hhA, hxB h hhB⟩
      refine ⟨(Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹, hmem, ?_⟩
      rw [hconj_form x h, map_mul, (hpH_ker _).mpr (Additive.toMul (x - h • x)).2, one_mul, hpH_H]
    · intro hempty
      rw [eq_bot_iff]; intro h hh
      by_contra hne
      rcases hh with ⟨g, ⟨hgA, hgB⟩, hge⟩
      have hn : g * h.1⁻¹ ∈ N := hge ▸ hdecomp g
      obtain ⟨x, hx, _⟩ := hsolve h hne (Additive.ofMul ⟨g * h.1⁻¹, hn⟩)
      have hconj : (Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹ = g := by
        rw [hconj_form x h, hx]; change (g * h.1⁻¹) * h.1 = g; group
      obtain ⟨xA, hxA⟩ := hCof_nonempty A hA
      obtain ⟨xB, hxB⟩ := hCof_nonempty B hB
      have hhA : h ∈ Qof A := ⟨g, hgA, hge⟩
      have hhB : h ∈ Qof B := ⟨g, hgB, hge⟩
      have hx_in_A : x ∈ Cof A := (hCof_eq_coset A xA hxA hA x).mpr
        (hCof_diff_of_one A xA hxA x h hhA hne (hconj.symm ▸ hgA))
      have hx_in_B : x ∈ Cof B := (hCof_eq_coset B xB hxB hB x).mpr
        (hCof_diff_of_one B xB hxB x h hhB hne (hconj.symm ▸ hgB))
      exact hempty ⟨x, hx_in_A, hx_in_B⟩
  have hQ_triple : ∀ A B C : Subgroup G, Qof A ≠ ⊥ → Qof B ≠ ⊥ → Qof C ≠ ⊥ →
      ((Cof A ∩ Cof B ∩ Cof C).Nonempty → Qof (A ⊓ B ⊓ C) = Qof A ⊓ Qof B ⊓ Qof C) ∧
      (¬ (Cof A ∩ Cof B ∩ Cof C).Nonempty → Qof (A ⊓ B ⊓ C) = ⊥) := by
    intro A B C hA hB hC
    constructor
    · rintro ⟨x, ⟨hxA, hxB⟩, hxC⟩
      apply le_antisymm ((Subgroup.map_inf_le (A ⊓ B) C pH).trans (inf_le_inf_right _ (Subgroup.map_inf_le A B pH)))
      intro h ⟨⟨hhA, hhB⟩, hhC⟩
      have hmem : (Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹ ∈ A ⊓ B ⊓ C :=
        ⟨⟨hxA h hhA, hxB h hhB⟩, hxC h hhC⟩
      refine ⟨(Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹, hmem, ?_⟩
      rw [hconj_form x h, map_mul, (hpH_ker _).mpr (Additive.toMul (x - h • x)).2, one_mul, hpH_H]
    · intro hempty
      rw [eq_bot_iff]; intro h hh
      by_contra hne
      rcases hh with ⟨g, ⟨⟨hgA, hgB⟩, hgC⟩, hge⟩
      have hn : g * h.1⁻¹ ∈ N := hge ▸ hdecomp g
      obtain ⟨x, hx, _⟩ := hsolve h hne (Additive.ofMul ⟨g * h.1⁻¹, hn⟩)
      have hconj : (Additive.toMul x).1 * h.1 * (Additive.toMul x).1⁻¹ = g := by
        rw [hconj_form x h, hx]; change (g * h.1⁻¹) * h.1 = g; group
      obtain ⟨xA, hxA⟩ := hCof_nonempty A hA
      obtain ⟨xB, hxB⟩ := hCof_nonempty B hB
      obtain ⟨xC, hxC⟩ := hCof_nonempty C hC
      have hx_in_A : x ∈ Cof A := (hCof_eq_coset A xA hxA hA x).mpr
        (hCof_diff_of_one A xA hxA x h ⟨g, hgA, hge⟩ hne (hconj.symm ▸ hgA))
      have hx_in_B : x ∈ Cof B := (hCof_eq_coset B xB hxB hB x).mpr
        (hCof_diff_of_one B xB hxB x h ⟨g, hgB, hge⟩ hne (hconj.symm ▸ hgB))
      have hx_in_C : x ∈ Cof C := (hCof_eq_coset C xC hxC hC x).mpr
        (hCof_diff_of_one C xC hxC x h ⟨g, hgC, hge⟩ hne (hconj.symm ▸ hgC))
      exact hempty ⟨x, ⟨hx_in_A, hx_in_B⟩, hx_in_C⟩
  -- Define `M := N₁ ⊔ N₂` and the four positive integer indices `I₁, I₂, I₃, I₄`!
  let M : AddSubgroup V := N₁ ⊔ N₂
  let I₁ : ℕ := ((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)).relIndex (M ⊓ N₃)
  let I₂ : ℕ := ((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)).relIndex (M ⊓ N₄)
  let I₃ : ℕ := ((M ⊓ N₃) ⊔ (M ⊓ N₄)).relIndex M
  let I₄ : ℕ := (M ⊓ (N₃ ⊓ N₄)).relIndex (N₃ ⊓ N₄)
  -- Positive integer helper for relIndex of `A ≤ B`:
  have hrel_mul_add : ∀ A B : AddSubgroup V, A ≤ B → A.relIndex B * Nat.card ↥A = Nat.card ↥B := by
    intro A B hAB
    have h1 := AddSubgroup.index_mul_card (A.addSubgroupOf B)
    have hc : Nat.card ↥(A.addSubgroupOf B) = Nat.card ↥A :=
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hAB x.2⟩, x.2⟩,
        fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rwa [hc] at h1
  have hI1_mul : I₁ * Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) = Nat.card ↥(M ⊓ N₃) :=
    hrel_mul_add _ _ (sup_le (inf_le_inf_right N₃ le_sup_left) (inf_le_inf_right N₃ le_sup_right))
  have hI2_mul : I₂ * Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) = Nat.card ↥(M ⊓ N₄) :=
    hrel_mul_add _ _ (sup_le (inf_le_inf_right N₄ le_sup_left) (inf_le_inf_right N₄ le_sup_right))
  have hI3_mul : I₃ * Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄)) = Nat.card ↥M :=
    hrel_mul_add _ _ (sup_le inf_le_left inf_le_left)
  have hI4_mul : I₄ * Nat.card ↥(M ⊓ (N₃ ⊓ N₄)) = Nat.card ↥(N₃ ⊓ N₄) :=
    hrel_mul_add _ _ inf_le_right
  have hI1_pos : 0 < I₁ := by
    by_contra h0; push Not at h0; have : I₁ = 0 := by omega
    rw [this, zero_mul] at hI1_mul; exact Nat.card_pos.ne' hI1_mul.symm
  have hI2_pos : 0 < I₂ := by
    by_contra h0; push Not at h0; have : I₂ = 0 := by omega
    rw [this, zero_mul] at hI2_mul; exact Nat.card_pos.ne' hI2_mul.symm
  have hI3_pos : 0 < I₃ := by
    by_contra h0; push Not at h0; have : I₃ = 0 := by omega
    rw [this, zero_mul] at hI3_mul; exact Nat.card_pos.ne' hI3_mul.symm
  have hI4_pos : 0 < I₄ := by
    by_contra h0; push Not at h0; have : I₄ = 0 := by omega
    rw [this, zero_mul] at hI4_mul; exact Nat.card_pos.ne' hI4_mul.symm
  -- Exact kernel product identity: `(|N₁₂| |N₁₃| |N₁₄| |N₂₃| |N₂₄|) * (I₁ * I₂ * I₃ * I₄) = |N₁| |N₂| |N₃₄| |N₁₂₃| |N₁₂₄|`!
  have hN_id : (Nat.card ↥(N₁ ⊓ N₂) * Nat.card ↥(N₁ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₄) *
      Nat.card ↥(N₂ ⊓ N₃) * Nat.card ↥(N₂ ⊓ N₄)) * (I₁ * I₂ * I₃ * I₄) =
      Nat.card ↥N₁ * Nat.card ↥N₂ * Nat.card ↥(N₃ ⊓ N₄) *
      Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄) := by
    have h12 := card_sup_mul_card_inf_addCommGroup N₁ N₂
    have h13_23 := card_sup_mul_card_inf_addCommGroup (N₁ ⊓ N₃) (N₂ ⊓ N₃)
    have h14_24 := card_sup_mul_card_inf_addCommGroup (N₁ ⊓ N₄) (N₂ ⊓ N₄)
    have hM34 := card_sup_mul_card_inf_addCommGroup (M ⊓ N₃) (M ⊓ N₄)
    have heq123 : (N₁ ⊓ N₃) ⊓ (N₂ ⊓ N₃) = N₁ ⊓ N₂ ⊓ N₃ := by ext x; simp only [AddSubgroup.mem_inf]; tauto
    have heq124 : (N₁ ⊓ N₄) ⊓ (N₂ ⊓ N₄) = N₁ ⊓ N₂ ⊓ N₄ := by ext x; simp only [AddSubgroup.mem_inf]; tauto
    have heqM34 : (M ⊓ N₃) ⊓ (M ⊓ N₄) = M ⊓ (N₃ ⊓ N₄) := by ext x; simp only [AddSubgroup.mem_inf]; tauto
    rw [heq123] at h13_23; rw [heq124] at h14_24; rw [heqM34] at hM34
    -- Multiply out:
    have hpos : 0 < Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) * Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) *
        Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄)) * Nat.card ↥(M ⊓ (N₃ ⊓ N₄)) :=
      mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Nat.card ↥(N₁ ⊓ N₂) * Nat.card ↥(N₁ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₄) *
            Nat.card ↥(N₂ ⊓ N₃) * Nat.card ↥(N₂ ⊓ N₄)) * (I₁ * I₂ * I₃ * I₄) *
          (Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) * Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) *
            Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄)) * Nat.card ↥(M ⊓ (N₃ ⊓ N₄)))
        = Nat.card ↥(N₁ ⊓ N₂) * (Nat.card ↥(N₁ ⊓ N₃) * Nat.card ↥(N₂ ⊓ N₃)) *
          (Nat.card ↥(N₁ ⊓ N₄) * Nat.card ↥(N₂ ⊓ N₄)) *
          (I₁ * Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃))) *
          (I₂ * Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄))) *
          (I₃ * Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄))) *
          (I₄ * Nat.card ↥(M ⊓ (N₃ ⊓ N₄))) := by ring
      _ = Nat.card ↥(N₁ ⊓ N₂) * (Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃)) *
          (Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄)) *
          Nat.card ↥(M ⊓ N₃) * Nat.card ↥(M ⊓ N₄) * Nat.card ↥M * Nat.card ↥(N₃ ⊓ N₄) := by
          rw [← h13_23, ← h14_24, hI1_mul, hI2_mul, hI3_mul, hI4_mul]
      _ = (Nat.card ↥M * Nat.card ↥(N₁ ⊓ N₂)) *
          (Nat.card ↥(M ⊓ N₃) * Nat.card ↥(M ⊓ N₄)) *
          Nat.card ↥(N₃ ⊓ N₄) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄) *
          Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) * Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) := by ring
      _ = (Nat.card ↥N₁ * Nat.card ↥N₂) *
          (Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄)) * Nat.card ↥(M ⊓ (N₃ ⊓ N₄))) *
          Nat.card ↥(N₃ ⊓ N₄) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄) *
          Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) * Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) := by
          rw [h12, ← hM34]
      _ = Nat.card ↥N₁ * Nat.card ↥N₂ * Nat.card ↥(N₃ ⊓ N₄) *
          Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄) *
          (Nat.card ↥((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) * Nat.card ↥((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) *
            Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄)) * Nat.card ↥(M ⊓ (N₃ ⊓ N₄))) := by ring
  -- Hence `ingletonRatio G₁ G₂ G₃ G₄ = R_Q / (I₁ * I₂ * I₃ * I₄)`!
  let R_Q : ℚ :=
    ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
      Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
    ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) *
      Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℕ) : ℚ)
  have hR_eq : ingletonRatio G₁ G₂ G₃ G₄ = R_Q / ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
    unfold ingletonRatio
    rw [hcard_K G₁, hcard_K G₂, hcard_K (G₁ ⊓ G₂), hcard_K (G₁ ⊓ G₃), hcard_K (G₁ ⊓ G₄),
      hcard_K (G₂ ⊓ G₃), hcard_K (G₂ ⊓ G₄), hcard_K (G₃ ⊓ G₄),
      hcard_K (G₁ ⊓ G₂ ⊓ G₃), hcard_K (G₁ ⊓ G₂ ⊓ G₄)]
    simp only [hNof_inf]
    dsimp only [R_Q, N₁, N₂, N₃, N₄, Q₁, Q₂]
    have hI_ne : ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_pos (mul_pos (mul_pos hI1_pos hI2_pos) hI3_pos) hI4_pos).ne'
    have hNden_ne : ((Nat.card ↥N₁ * Nat.card ↥N₂ * Nat.card ↥(N₃ ⊓ N₄) *
        Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_pos (mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos) Nat.card_pos).ne'
    have hQden_ne : ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) *
        Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_pos (mul_pos (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos) Nat.card_pos).ne'
    have hN_id_q : ((Nat.card ↥(N₁ ⊓ N₂) * Nat.card ↥(N₁ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₄) *
        Nat.card ↥(N₂ ⊓ N₃) * Nat.card ↥(N₂ ⊓ N₄) : ℕ) : ℚ) * ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) =
        ((Nat.card ↥N₁ * Nat.card ↥N₂ * Nat.card ↥(N₃ ⊓ N₄) *
        Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄) : ℕ) : ℚ) := by
      exact_mod_cast hN_id
    rw [div_div]
    have hden1_ne : ((Nat.card ↥N₁ * Nat.card ↥Q₁ * (Nat.card ↥N₂ * Nat.card ↥Q₂) *
        (Nat.card ↥(N₃ ⊓ N₄) * Nat.card ↥(Qof (G₃ ⊓ G₄))) *
        (Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃))) *
        (Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄) * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄))) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_ <;>
          exact (mul_pos Nat.card_pos Nat.card_pos).ne')
    rw [div_eq_div_iff (by push_cast at hden1_ne ⊢; exact hden1_ne) (mul_ne_zero hQden_ne hI_ne)]
    push_cast at hN_id_q ⊢
    calc _ = ((Nat.card ↥(N₁ ⊓ N₂) : ℚ) * Nat.card ↥(N₁ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₄) *
              Nat.card ↥(N₂ ⊓ N₃) * Nat.card ↥(N₂ ⊓ N₄) * (I₁ * I₂ * I₃ * I₄)) *
              (Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
              Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))) *
              (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) *
              Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄))) := by ring
      _ = ((Nat.card ↥N₁ : ℚ) * Nat.card ↥N₂ * Nat.card ↥(N₃ ⊓ N₄) *
              Nat.card ↥(N₁ ⊓ N₂ ⊓ N₃) * Nat.card ↥(N₁ ⊓ N₂ ⊓ N₄)) *
              (Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
              Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))) *
              (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) *
              Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄))) := by rw [hN_id_q]
      _ = _ := by ring
  -- Helper: for any `K ≤ H` and `K`-invariant `U < W ≤ V`, `|K| < U.relIndex W`!
  have hsubquot_gt : ∀ (K : Subgroup H) (U W : AddSubgroup V), U < W →
      (∀ k ∈ K, ∀ u ∈ U, k • u ∈ U) → (∀ k ∈ K, ∀ w ∈ W, k • w ∈ W) →
      Nat.card ↥K < U.relIndex W := by
    intro K U W hUW hU hW
    letI : DistribMulAction K V := DistribMulAction.compHom V K.subtype
    have hK_odd : Odd (Nat.card K) := Odd.of_dvd_nat hH_odd (Subgroup.card_subgroup_dvd_card K)
    have hfpf_K : ∀ k : K, k ≠ 1 → ∀ v : V, k • v = v → v = 0 := fun k hk v hv =>
      hfpf_V k.1 (fun h1 => hk (Subtype.ext h1)) v hv
    have hge := card_subquotient_ge_of_fpf hK_odd hN_odd hfpf_K U W hUW
      (fun k u hu => hU k.1 k.2 u hu) (fun k w hw => hW k.1 k.2 w hw)
    have hrel_eq : Nat.card (↥W ⧸ U.addSubgroupOf W) = U.relIndex W := rfl
    rw [hrel_eq] at hge
    omega
  -- Helper: `R ≤ 1` iff `R_Q ≤ I₁ * I₂ * I₃ * I₄`!
  rw [hR_eq, div_le_one (Nat.cast_pos.mpr (mul_pos (mul_pos (mul_pos hI1_pos hI2_pos) hI3_pos) hI4_pos))]
  -- Helper: `I₃ ≥ (M ⊓ (N₃ ⊔ N₄)).relIndex M`, and in fact `I₃ = I₃a * I₃b` where
  -- `I₃a = (M ⊓ (N₃ ⊔ N₄)).relIndex M` and `I₃b = ((M ⊓ N₃) ⊔ (M ⊓ N₄)).relIndex (M ⊓ (N₃ ⊔ N₄))`!
  let I₃a : ℕ := (M ⊓ (N₃ ⊔ N₄)).relIndex M
  let I₃b : ℕ := ((M ⊓ N₃) ⊔ (M ⊓ N₄)).relIndex (M ⊓ (N₃ ⊔ N₄))
  have hI3_fac : I₃ = I₃a * I₃b := by
    have hle1 : (M ⊓ N₃) ⊔ (M ⊓ N₄) ≤ M ⊓ (N₃ ⊔ N₄) :=
      sup_le (inf_le_inf_left M le_sup_left) (inf_le_inf_left M le_sup_right)
    have h1 := hrel_mul_add _ _ hle1
    have h2 := hrel_mul_add _ _ (inf_le_left : M ⊓ (N₃ ⊔ N₄) ≤ M)
    have h3 := hI3_mul
    have hmul : (I₃a * I₃b) * Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄)) = Nat.card ↥M := by
      calc (I₃a * I₃b) * Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄))
          = I₃a * (I₃b * Nat.card ↥((M ⊓ N₃) ⊔ (M ⊓ N₄))) := mul_assoc _ _ _
        _ = I₃a * Nat.card ↥(M ⊓ (N₃ ⊔ N₄)) := by rw [h1]
        _ = Nat.card ↥M := h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h3.trans hmul.symm)
  have hI3a_le : I₃a ≤ I₃ := by
    rw [hI3_fac]
    have hI3b_pos : 0 < I₃b := by
      have hpos : 0 < I₃ := hI3_pos; rw [hI3_fac] at hpos; exact Nat.pos_of_mul_pos_left hpos
    exact Nat.le_mul_of_pos_right _ hI3b_pos
  -- Helper: if `Q₂, Q₃, Q₄ ≠ ⊥`, `(C₂ ∩ C₃).Nonempty`, `(C₂ ∩ C₄).Nonempty`, `¬ (C₃ ∩ C₄).Nonempty`,
  -- then `|Q₂ ⊓ Q₃ ⊓ Q₄| < I₃a ≤ I₃` (used in Step 0 and Subcase I.B)!
  have hStep0_I3_2 : Q₂ ≠ ⊥ → Q₃ ≠ ⊥ → Q₄ ≠ ⊥ →
      (C₂ ∩ C₃).Nonempty → (C₂ ∩ C₄).Nonempty → ¬ (C₃ ∩ C₄).Nonempty →
      Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) < I₃a := by
    intro hQ2 hQ3 hQ4 ⟨u, hu2, hu3⟩ ⟨v, hv2, hv4⟩ h34
    -- `u - v ∈ N₂ ∖ (N₃ ⊔ N₄)`!
    have huv_N2 : u - v ∈ N₂ := (hCof_eq_coset G₂ v hv2 hQ2 u).mp hu2
    have huv_not : u - v ∉ N₃ ⊔ N₄ := by
      intro hmem
      rcases AddSubgroup.mem_sup.mp hmem with ⟨a₃, ha₃, a₄, ha₄, hab⟩
      -- Then `u - a₃ = v + a₄ ∈ C₃ ∩ C₄`!
      have h1 : (u - a₃) - u ∈ N₃ := by
        have heq : (u - a₃) - u = -a₃ := by abel
        rw [heq]; exact N₃.neg_mem ha₃
      have h2 : (u - a₃) - v ∈ N₄ := by
        have heq : (u - a₃) - v = a₄ := by
          calc (u - a₃) - v = (u - v) - a₃ := by abel
            _ = (a₃ + a₄) - a₃ := by rw [← hab]
            _ = a₄ := by abel
        rw [heq]; exact ha₄
      exact h34 ⟨u - a₃, (hCof_eq_coset G₃ u hu3 hQ3 _).mpr h1, (hCof_eq_coset G₄ v hv4 hQ4 _).mpr h2⟩
    -- So `M ⊓ (N₃ ⊔ N₄) < M`? Actually `N₂ ⊓ (N₃ ⊔ N₄) < N₂`, and `[N₂ : N₂ ⊓ (N₃ ⊔ N₄)] ≤ [M : M ⊓ (N₃ ⊔ N₄)] = I₃a`!
    have hlt : N₂ ⊓ (N₃ ⊔ N₄) < N₂ :=
      lt_of_le_of_ne inf_le_left (fun heq => huv_not (heq ▸ huv_N2 |>.2))
    have hgt := hsubquot_gt (Q₂ ⊓ Q₃ ⊓ Q₄) (N₂ ⊓ (N₃ ⊔ N₄)) N₂ hlt
      (fun k hk x ⟨hx2, hx34⟩ => ⟨hNof_inv G₂ k hk.1.1 x hx2, by
        rcases AddSubgroup.mem_sup.mp hx34 with ⟨a₃, ha₃, a₄, ha₄, rfl⟩
        rw [smul_add]
        exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₃ k hk.1.2 a₃ ha₃))
          (AddSubgroup.mem_sup_right (hNof_inv G₄ k hk.2 a₄ ha₄))⟩)
      (fun k hk x hx2 => hNof_inv G₂ k hk.1.1 x hx2)
    -- Show `(N₂ ⊓ (N₃ ⊔ N₄)).relIndex N₂ ≤ I₃a` via injection `N₂ / (N₂ ⊓ (N₃ ⊔ N₄)) ↪ M / (M ⊓ (N₃ ⊔ N₄))`!
    have hle_I3a : (N₂ ⊓ (N₃ ⊔ N₄)).relIndex N₂ ≤ I₃a := by
      let φ : ↥N₂ ⧸ (N₂ ⊓ (N₃ ⊔ N₄)).addSubgroupOf N₂ →+ ↥M ⧸ (M ⊓ (N₃ ⊔ N₄)).addSubgroupOf M :=
        QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion le_sup_right))
          (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr ⟨(le_sup_right : N₂ ≤ M) x.2, hx.2⟩)
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        have hx : (⟨x.1, (le_sup_right : N₂ ≤ M) x.2⟩ : M) ∈ (M ⊓ (N₃ ⊔ N₄)).addSubgroupOf M :=
          (QuotientAddGroup.eq_zero_iff _).mp hq
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x.2, hx.2⟩
      exact Nat.card_le_card_of_injective φ hinj
    exact lt_of_lt_of_le hgt hle_I3a
  -- Symmetric helper for index 1: `Q₁, Q₃, Q₄ ≠ ⊥`, `C₁∩C₃, C₁∩C₄ ≠ ∅`, `C₃∩C₄ = ∅` ⇒ `|Q₁⊓Q₃⊓Q₄| < I₃a`!
  have hStep0_I3_1 : Q₁ ≠ ⊥ → Q₃ ≠ ⊥ → Q₄ ≠ ⊥ →
      (C₁ ∩ C₃).Nonempty → (C₁ ∩ C₄).Nonempty → ¬ (C₃ ∩ C₄).Nonempty →
      Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) < I₃a := by
    intro hQ1 hQ3 hQ4 ⟨u, hu1, hu3⟩ ⟨v, hv1, hv4⟩ h34
    have huv_N1 : u - v ∈ N₁ := (hCof_eq_coset G₁ v hv1 hQ1 u).mp hu1
    have huv_not : u - v ∉ N₃ ⊔ N₄ := by
      intro hmem
      rcases AddSubgroup.mem_sup.mp hmem with ⟨a₃, ha₃, a₄, ha₄, hab⟩
      have h1 : (u - a₃) - u ∈ N₃ := by
        have heq : (u - a₃) - u = -a₃ := by abel
        rw [heq]; exact N₃.neg_mem ha₃
      have h2 : (u - a₃) - v ∈ N₄ := by
        have heq : (u - a₃) - v = a₄ := by
          calc (u - a₃) - v = (u - v) - a₃ := by abel
            _ = (a₃ + a₄) - a₃ := by rw [← hab]
            _ = a₄ := by abel
        rw [heq]; exact ha₄
      exact h34 ⟨u - a₃, (hCof_eq_coset G₃ u hu3 hQ3 _).mpr h1, (hCof_eq_coset G₄ v hv4 hQ4 _).mpr h2⟩
    have hlt : N₁ ⊓ (N₃ ⊔ N₄) < N₁ :=
      lt_of_le_of_ne inf_le_left (fun heq => huv_not (heq ▸ huv_N1 |>.2))
    have hgt := hsubquot_gt (Q₁ ⊓ Q₃ ⊓ Q₄) (N₁ ⊓ (N₃ ⊔ N₄)) N₁ hlt
      (fun k hk x ⟨hx1, hx34⟩ => ⟨hNof_inv G₁ k hk.1.1 x hx1, by
        rcases AddSubgroup.mem_sup.mp hx34 with ⟨a₃, ha₃, a₄, ha₄, rfl⟩
        rw [smul_add]
        exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₃ k hk.1.2 a₃ ha₃))
          (AddSubgroup.mem_sup_right (hNof_inv G₄ k hk.2 a₄ ha₄))⟩)
      (fun k hk x hx1 => hNof_inv G₁ k hk.1.1 x hx1)
    have hle_I3a : (N₁ ⊓ (N₃ ⊔ N₄)).relIndex N₁ ≤ I₃a := by
      let φ : ↥N₁ ⧸ (N₁ ⊓ (N₃ ⊔ N₄)).addSubgroupOf N₁ →+ ↥M ⧸ (M ⊓ (N₃ ⊔ N₄)).addSubgroupOf M :=
        QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion le_sup_left))
          (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr ⟨(le_sup_left : N₁ ≤ M) x.2, hx.2⟩)
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        have hx : (⟨x.1, (le_sup_left : N₁ ≤ M) x.2⟩ : M) ∈ (M ⊓ (N₃ ⊔ N₄)).addSubgroupOf M :=
          (QuotientAddGroup.eq_zero_iff _).mp hq
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x.2, hx.2⟩
      exact Nat.card_le_card_of_injective φ hinj
    exact lt_of_lt_of_le hgt hle_I3a
  -- Helper: Lemma 4 applied in `V ⧸ (N₃ ⊔ N₄)` when `C₁∩C₃, C₁∩C₄, C₂∩C₃, C₂∩C₄ ≠ ∅` and `C₃∩C₄ = ∅`:
  -- gives `|(Q₁⊓Q₃⊓Q₄) ⊔ (Q₂⊓Q₃⊓Q₄)| < I₃a`!
  have hFrobSum_I3a : Q₁ ≠ ⊥ → Q₂ ≠ ⊥ → Q₃ ≠ ⊥ → Q₄ ≠ ⊥ →
      (C₁ ∩ C₃).Nonempty → (C₁ ∩ C₄).Nonempty → (C₂ ∩ C₃).Nonempty → (C₂ ∩ C₄).Nonempty →
      ¬ (C₃ ∩ C₄).Nonempty →
      Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) < I₃a := by
    intro hQ1 hQ2 hQ3 hQ4 ⟨u₁, hu₁1, hu₁3⟩ ⟨v₁, hv₁1, hv₁4⟩ ⟨u₂, hu₂2, hu₂3⟩ ⟨v₂, hv₂2, hv₂4⟩ h34
    let U := N₃ ⊔ N₄
    let Q34 := Q₃ ⊓ Q₄
    letI : DistribMulAction Q34 V := DistribMulAction.compHom V Q34.subtype
    have hU_inv : ∀ k : Q34, ∀ u ∈ U, k • u ∈ U := fun k u hu => by
      rcases AddSubgroup.mem_sup.mp hu with ⟨a₃, ha₃, a₄, ha₄, rfl⟩
      rw [smul_add]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₃ k.1 k.2.1 a₃ ha₃))
        (AddSubgroup.mem_sup_right (hNof_inv G₄ k.1 k.2.2 a₄ ha₄))
    have hfpf_34 : ∀ k : Q34, k ≠ 1 → ∀ v : V, k • v = v → v = 0 := fun k hk v hv =>
      hfpf_V k.1 (fun h1 => hk (Subtype.ext h1)) v hv
    letI : DistribMulAction Q34 (V ⧸ U) := quotDistribMulAction U hU_inv
    have hfpf_q := fpf_quotient_of_fpf hfpf_34 U hU_inv
    have hVU_odd : Odd (Nat.card (V ⧸ U)) := by
      have hdvd : Nat.card (V ⧸ U) ∣ Nat.card V := ⟨Nat.card ↥U, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup U⟩
      exact Odd.of_dvd_nat hN_odd hdvd
    have hQ34_odd : Odd (Nat.card Q34) := Odd.of_dvd_nat hH_odd (Subgroup.card_subgroup_dvd_card Q34)
    have hQ34_cyc : IsCyclic Q34 := isCyclic_of_injective Q34.subtype Subtype.val_injective
    let A := N₁.map (QuotientAddGroup.mk' U)
    let B := N₂.map (QuotientAddGroup.mk' U)
    have hA_ne : A ≠ ⊥ := by
      intro hbot
      have hmem : u₁ - v₁ ∈ N₁ := (hCof_eq_coset G₁ v₁ hv₁1 hQ1 u₁).mp hu₁1
      have h0 : QuotientAddGroup.mk' U (u₁ - v₁) = 0 := by
        have hm : QuotientAddGroup.mk' U (u₁ - v₁) ∈ A := ⟨u₁ - v₁, hmem, rfl⟩
        rw [hbot] at hm; exact hm
      have hUmem : u₁ - v₁ ∈ U := (QuotientAddGroup.eq_zero_iff _).mp h0
      rcases AddSubgroup.mem_sup.mp hUmem with ⟨a₃, ha₃, a₄, ha₄, hab⟩
      have h1 : (u₁ - a₃) - u₁ ∈ N₃ := by
        have heq : (u₁ - a₃) - u₁ = -a₃ := by abel
        rw [heq]; exact N₃.neg_mem ha₃
      have h2 : (u₁ - a₃) - v₁ ∈ N₄ := by
        have heq : (u₁ - a₃) - v₁ = a₄ := by
          calc (u₁ - a₃) - v₁ = (u₁ - v₁) - a₃ := by abel
            _ = (a₃ + a₄) - a₃ := by rw [← hab]
            _ = a₄ := by abel
        rw [heq]; exact ha₄
      exact h34 ⟨u₁ - a₃, (hCof_eq_coset G₃ u₁ hu₁3 hQ3 _).mpr h1, (hCof_eq_coset G₄ v₁ hv₁4 hQ4 _).mpr h2⟩
    have hB_ne : B ≠ ⊥ := by
      intro hbot
      have hmem : u₂ - v₂ ∈ N₂ := (hCof_eq_coset G₂ v₂ hv₂2 hQ2 u₂).mp hu₂2
      have h0 : QuotientAddGroup.mk' U (u₂ - v₂) = 0 := by
        have hm : QuotientAddGroup.mk' U (u₂ - v₂) ∈ B := ⟨u₂ - v₂, hmem, rfl⟩
        rw [hbot] at hm; exact hm
      have hUmem : u₂ - v₂ ∈ U := (QuotientAddGroup.eq_zero_iff _).mp h0
      rcases AddSubgroup.mem_sup.mp hUmem with ⟨a₃, ha₃, a₄, ha₄, hab⟩
      have h1 : (u₂ - a₃) - u₂ ∈ N₃ := by
        have heq : (u₂ - a₃) - u₂ = -a₃ := by abel
        rw [heq]; exact N₃.neg_mem ha₃
      have h2 : (u₂ - a₃) - v₂ ∈ N₄ := by
        have heq : (u₂ - a₃) - v₂ = a₄ := by
          calc (u₂ - a₃) - v₂ = (u₂ - v₂) - a₃ := by abel
            _ = (a₃ + a₄) - a₃ := by rw [← hab]
            _ = a₄ := by abel
        rw [heq]; exact ha₄
      exact h34 ⟨u₂ - a₃, (hCof_eq_coset G₃ u₂ hu₂3 hQ3 _).mpr h1, (hCof_eq_coset G₄ v₂ hv₂4 hQ4 _).mpr h2⟩
    let R₁ : Subgroup Q34 := (Q₁ ⊓ Q₃ ⊓ Q₄).subgroupOf Q34
    let R₂ : Subgroup Q34 := (Q₂ ⊓ Q₃ ⊓ Q₄).subgroupOf Q34
    have hA_inv : ∀ r ∈ R₁, ∀ a ∈ A, r • a ∈ A := by
      rintro r hr _ ⟨x, hx, rfl⟩
      exact ⟨r.1 • x, hNof_inv G₁ r.1 hr.1.1 x hx, rfl⟩
    have hB_inv : ∀ r ∈ R₂, ∀ b ∈ B, r • b ∈ B := by
      rintro r hr _ ⟨x, hx, rfl⟩
      exact ⟨r.1 • x, hNof_inv G₂ r.1 hr.1.1 x hx, rfl⟩
    have hlem4 := (lem_frob_sum hVU_odd hQ34_odd hQ34_cyc hfpf_q R₁ R₂ A B hA_ne hB_ne hA_inv hB_inv).2
    -- Identify `|R₁ ⊔ R₂| = |(Q₁⊓Q₃⊓Q₄) ⊔ (Q₂⊓Q₃⊓Q₄)|` and `|A ⊔ B| = I₃a`!
    have hR_eq_card : Nat.card ↥(R₁ ⊔ R₂) = Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) := by
      have hle_Q34 : (Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄) ≤ Q34 :=
        sup_le (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      have hmap : (R₁ ⊔ R₂).map Q34.subtype = (Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄) := by
        rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
          Subgroup.map_subgroupOf_eq_of_le (le_inf (inf_le_left.trans inf_le_right) inf_le_right)]
      rw [← hmap]
      exact Nat.card_congr (Equiv.ofBijective
        (fun x : ↥(R₁ ⊔ R₂) => (⟨x.1.1, x.1, x.2, rfl⟩ : ↥((R₁ ⊔ R₂).map Q34.subtype)))
        ⟨fun a b h => Subtype.ext (Subtype.ext (show a.1.1 = b.1.1 from congrArg (fun z : ↥((R₁ ⊔ R₂).map Q34.subtype) => z.1) h)),
         fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩⟩)
    have hAB_eq_I3a : Nat.card ↥(A ⊔ B) = I₃a := by
      have hsup : A ⊔ B = M.map (QuotientAddGroup.mk' U) := (AddSubgroup.map_sup _ _ _).symm
      rw [hsup]
      let φ : ↥M ⧸ (M ⊓ U).addSubgroupOf M →+ ↥(M.map (QuotientAddGroup.mk' U)) :=
        QuotientAddGroup.lift _
          { toFun := fun x => ⟨QuotientAddGroup.mk' U x.1, x.1, x.2, rfl⟩
            map_zero' := rfl
            map_add' := fun a b => Subtype.ext (map_add _ _ _) }
          (fun x hx => Subtype.ext ((QuotientAddGroup.eq_zero_iff x.1).mpr hx.2))
      refine (Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)).symm
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
        have hx : x.1 ∈ U := (QuotientAddGroup.eq_zero_iff x.1).mp (congrArg Subtype.val hq)
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x.2, hx⟩
      · rintro ⟨_, x, hx, rfl⟩; exact ⟨QuotientAddGroup.mk' _ ⟨x, hx⟩, rfl⟩
    rw [hR_eq_card, hAB_eq_I3a] at hlem4
    exact hlem4
  -- Helper: Case I bound for index 3: if `Q₁, Q₂, Q₃ ≠ ⊥` and `(C₁ ∩ C₂).Nonempty`, then
  -- `|Qof(G₁⊓G₃)| * |Qof(G₂⊓G₃)| / |Qof(G₁⊓G₂⊓G₃)| ≤ I₁ * |Q₁⊓Q₃| * |Q₂⊓Q₃| / |Q₁⊓Q₂⊓Q₃|`!
  have hCaseI_3 : Q₁ ≠ ⊥ → Q₂ ≠ ⊥ → Q₃ ≠ ⊥ → (C₁ ∩ C₂).Nonempty →
      ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℚ) ≤
        (I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) := by
    intro hQ1 hQ2 hQ3 ⟨x₀, hx₀1, hx₀2⟩
    by_cases h123 : (C₁ ∩ C₂ ∩ C₃).Nonempty
    · rw [(hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).1 h123]
      have h13 : Nat.card ↥(Qof (G₁ ⊓ G₃)) ≤ Nat.card ↥(Q₁ ⊓ Q₃) :=
        Subgroup.card_le_of_le (Subgroup.map_inf_le G₁ G₃ pH)
      have h23 : Nat.card ↥(Qof (G₂ ⊓ G₃)) ≤ Nat.card ↥(Q₂ ⊓ Q₃) :=
        Subgroup.card_le_of_le (Subgroup.map_inf_le G₂ G₃ pH)
      have h1 : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ) ≤
          ((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul h13 h23) (Nat.cast_nonneg _)
      have hI1_ge1 : (1 : ℚ) ≤ (I₁ : ℚ) := by exact_mod_cast hI1_pos
      calc _ ≤ 1 * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) := by rw [one_mul]; exact h1
        _ ≤ _ := mul_le_mul_of_nonneg_right hI1_ge1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · rw [(hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 h123, Subgroup.card_bot, Nat.cast_one, div_one]
      by_cases h13 : (C₁ ∩ C₃).Nonempty
      · by_cases h23 : (C₂ ∩ C₃).Nonempty
        · -- Both `C₁∩C₃` and `C₂∩C₃` nonempty, `C₁∩C₂∩C₃` empty ⇒ `I₁ > |Q₁⊓Q₂⊓Q₃|`!
          rcases h13 with ⟨a, ha1, ha3⟩
          rcases h23 with ⟨b, hb2, hb3⟩
          have ha_N1 : a - x₀ ∈ N₁ := (hCof_eq_coset G₁ x₀ hx₀1 hQ1 a).mp ha1
          have hb_N2 : b - x₀ ∈ N₂ := (hCof_eq_coset G₂ x₀ hx₀2 hQ2 b).mp hb2
          have hba_M : b - a ∈ M := by
            have : b - a = -(a - x₀) + (b - x₀) := by abel
            rw [this]; exact M.add_mem (AddSubgroup.mem_sup_left (N₁.neg_mem ha_N1)) (AddSubgroup.mem_sup_right hb_N2)
          have hba_N3 : b - a ∈ N₃ := (hCof_eq_coset G₃ a ha3 hQ3 b).mp hb3
          have hba_not : b - a ∉ (N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃) := by
            intro hmem
            rcases AddSubgroup.mem_sup.mp hmem with ⟨u, ⟨hu1, hu3⟩, v, ⟨hv2, hv3⟩, huv⟩
            -- Then `a + u = b - v ∈ C₁ ∩ C₂ ∩ C₃`!
            have hz1 : (a + u) - x₀ ∈ N₁ := by
              have heq : (a + u) - x₀ = (a - x₀) + u := by abel
              rw [heq]; exact N₁.add_mem ha_N1 hu1
            have hz2 : (a + u) - x₀ ∈ N₂ := by
              have heq : (a + u) - x₀ = (b - x₀) - v := by
                have hba_eq : u + v = b - a := huv
                calc (a + u) - x₀ = (b - x₀) - ((b - a) - u) := by abel
                  _ = (b - x₀) - ((u + v) - u) := by rw [← hba_eq]
                  _ = (b - x₀) - v := by abel
              rw [heq]; exact N₂.sub_mem hb_N2 hv2
            have hz3 : (a + u) - a ∈ N₃ := by
              have heq : (a + u) - a = u := by abel
              rw [heq]; exact hu3
            exact h123 ⟨a + u, ⟨(hCof_eq_coset G₁ x₀ hx₀1 hQ1 _).mpr hz1,
              (hCof_eq_coset G₂ x₀ hx₀2 hQ2 _).mpr hz2⟩, (hCof_eq_coset G₃ a ha3 hQ3 _).mpr hz3⟩
          have hlt : (N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃) < M ⊓ N₃ :=
            lt_of_le_of_ne (sup_le (inf_le_inf_right N₃ le_sup_left) (inf_le_inf_right N₃ le_sup_right))
              (fun heq => hba_not (heq ▸ ⟨hba_M, hba_N3⟩))
          have hI1_gt : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) < I₁ :=
            hsubquot_gt (Q₁ ⊓ Q₂ ⊓ Q₃) ((N₁ ⊓ N₃) ⊔ (N₂ ⊓ N₃)) (M ⊓ N₃) hlt
              (fun k hk x hx => by
                rcases AddSubgroup.mem_sup.mp hx with ⟨u, ⟨hu1, hu3⟩, v, ⟨hv2, hv3⟩, rfl⟩
                rw [smul_add]
                exact AddSubgroup.add_mem _
                  (AddSubgroup.mem_sup_left ⟨hNof_inv G₁ k hk.1.1 u hu1, hNof_inv G₃ k hk.2 u hu3⟩)
                  (AddSubgroup.mem_sup_right ⟨hNof_inv G₂ k hk.1.2 v hv2, hNof_inv G₃ k hk.2 v hv3⟩))
              (fun k hk x ⟨hxM, hx3⟩ => ⟨by
                rcases AddSubgroup.mem_sup.mp hxM with ⟨u, hu1, v, hv2, rfl⟩
                rw [smul_add]
                exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1 u hu1))
                  (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.2 v hv2)),
                hNof_inv G₃ k hk.2 x hx3⟩)
          have h13_le : Nat.card ↥(Qof (G₁ ⊓ G₃)) ≤ Nat.card ↥(Q₁ ⊓ Q₃) :=
            Subgroup.card_le_of_le (Subgroup.map_inf_le G₁ G₃ pH)
          have h23_le : Nat.card ↥(Qof (G₂ ⊓ G₃)) ≤ Nat.card ↥(Q₂ ⊓ Q₃) :=
            Subgroup.card_le_of_le (Subgroup.map_inf_le G₂ G₃ pH)
          have hpos123 : (0 : ℚ) < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := Nat.cast_pos.mpr Nat.card_pos
          rw [mul_div_assoc', le_div_iff₀ hpos123]
          have hmul_nat : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) ≤
              I₁ * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) := by
            rw [mul_comm I₁]
            exact Nat.mul_le_mul (Nat.mul_le_mul h13_le h23_le) hI1_gt.le
          exact_mod_cast hmul_nat
        · rw [(hQ_pair G₂ G₃ hQ2 hQ3).2 h23, Subgroup.card_bot, mul_one]
          have h13_le : Nat.card ↥(Qof (G₁ ⊓ G₃)) ≤ Nat.card ↥(Q₁ ⊓ Q₃) :=
            Subgroup.card_le_of_le (Subgroup.map_inf_le G₁ G₃ pH)
          have hle_23 : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) ≤ Nat.card ↥(Q₂ ⊓ Q₃) :=
            Subgroup.card_le_of_le (inf_le_inf_right Q₃ inf_le_right)
          have hpos123 : (0 : ℚ) < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := Nat.cast_pos.mpr Nat.card_pos
          rw [mul_div_assoc', le_div_iff₀ hpos123]
          have hmul_nat : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) ≤
              I₁ * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) := by
            calc Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)
                ≤ 1 * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) := by rw [one_mul]; exact Nat.mul_le_mul h13_le hle_23
              _ ≤ I₁ * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) := Nat.mul_le_mul_right _ hI1_pos
          exact_mod_cast hmul_nat
      · rw [(hQ_pair G₁ G₃ hQ1 hQ3).2 h13, Subgroup.card_bot, one_mul]
        have h23_le : Nat.card ↥(Qof (G₂ ⊓ G₃)) ≤ Nat.card ↥(Q₂ ⊓ Q₃) :=
          Subgroup.card_le_of_le (Subgroup.map_inf_le G₂ G₃ pH)
        have hle_13 : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) ≤ Nat.card ↥(Q₁ ⊓ Q₃) :=
          Subgroup.card_le_of_le (inf_le_inf_right Q₃ inf_le_left)
        have hpos123 : (0 : ℚ) < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := Nat.cast_pos.mpr Nat.card_pos
        rw [mul_div_assoc', le_div_iff₀ hpos123]
        have hmul_nat : Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) ≤
            I₁ * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) := by
          calc Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)
              = Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) * Nat.card ↥(Qof (G₂ ⊓ G₃)) := mul_comm _ _
            _ ≤ 1 * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) := by rw [one_mul]; exact Nat.mul_le_mul hle_13 h23_le
            _ ≤ I₁ * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) := Nat.mul_le_mul_right _ hI1_pos
        exact_mod_cast hmul_nat
  -- Symmetric Case I bound for index 4:
  have hCaseI_4 : Q₁ ≠ ⊥ → Q₂ ≠ ⊥ → Q₄ ≠ ⊥ → (C₁ ∩ C₂).Nonempty →
      ((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℚ) ≤
        (I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)) := by
    intro hQ1 hQ2 hQ4 ⟨x₀, hx₀1, hx₀2⟩
    by_cases h124 : (C₁ ∩ C₂ ∩ C₄).Nonempty
    · rw [(hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).1 h124]
      have h14 : Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤ Nat.card ↥(Q₁ ⊓ Q₄) :=
        Subgroup.card_le_of_le (Subgroup.map_inf_le G₁ G₄ pH)
      have h24 : Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤ Nat.card ↥(Q₂ ⊓ Q₄) :=
        Subgroup.card_le_of_le (Subgroup.map_inf_le G₂ G₄ pH)
      have h1 : ((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ) ≤
          ((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul h14 h24) (Nat.cast_nonneg _)
      have hI2_ge1 : (1 : ℚ) ≤ (I₂ : ℚ) := by exact_mod_cast hI2_pos
      calc _ ≤ 1 * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)) := by rw [one_mul]; exact h1
        _ ≤ _ := mul_le_mul_of_nonneg_right hI2_ge1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · rw [(hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 h124, Subgroup.card_bot, Nat.cast_one, div_one]
      by_cases h14 : (C₁ ∩ C₄).Nonempty
      · by_cases h24 : (C₂ ∩ C₄).Nonempty
        · rcases h14 with ⟨a, ha1, ha4⟩
          rcases h24 with ⟨b, hb2, hb4⟩
          have ha_N1 : a - x₀ ∈ N₁ := (hCof_eq_coset G₁ x₀ hx₀1 hQ1 a).mp ha1
          have hb_N2 : b - x₀ ∈ N₂ := (hCof_eq_coset G₂ x₀ hx₀2 hQ2 b).mp hb2
          have hba_M : b - a ∈ M := by
            have : b - a = -(a - x₀) + (b - x₀) := by abel
            rw [this]; exact M.add_mem (AddSubgroup.mem_sup_left (N₁.neg_mem ha_N1)) (AddSubgroup.mem_sup_right hb_N2)
          have hba_N4 : b - a ∈ N₄ := (hCof_eq_coset G₄ a ha4 hQ4 b).mp hb4
          have hba_not : b - a ∉ (N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄) := by
            intro hmem
            rcases AddSubgroup.mem_sup.mp hmem with ⟨u, ⟨hu1, hu4⟩, v, ⟨hv2, hv4⟩, huv⟩
            have hz1 : (a + u) - x₀ ∈ N₁ := by
              have heq : (a + u) - x₀ = (a - x₀) + u := by abel
              rw [heq]; exact N₁.add_mem ha_N1 hu1
            have hz2 : (a + u) - x₀ ∈ N₂ := by
              have heq : (a + u) - x₀ = (b - x₀) - v := by
                have hba_eq : u + v = b - a := huv
                calc (a + u) - x₀ = (b - x₀) - ((b - a) - u) := by abel
                  _ = (b - x₀) - ((u + v) - u) := by rw [← hba_eq]
                  _ = (b - x₀) - v := by abel
              rw [heq]; exact N₂.sub_mem hb_N2 hv2
            have hz4 : (a + u) - a ∈ N₄ := by
              have heq : (a + u) - a = u := by abel
              rw [heq]; exact hu4
            exact h124 ⟨a + u, ⟨(hCof_eq_coset G₁ x₀ hx₀1 hQ1 _).mpr hz1,
              (hCof_eq_coset G₂ x₀ hx₀2 hQ2 _).mpr hz2⟩, (hCof_eq_coset G₄ a ha4 hQ4 _).mpr hz4⟩
          have hlt : (N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄) < M ⊓ N₄ :=
            lt_of_le_of_ne (sup_le (inf_le_inf_right N₄ le_sup_left) (inf_le_inf_right N₄ le_sup_right))
              (fun heq => hba_not (heq ▸ ⟨hba_M, hba_N4⟩))
          have hI2_gt : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) < I₂ :=
            hsubquot_gt (Q₁ ⊓ Q₂ ⊓ Q₄) ((N₁ ⊓ N₄) ⊔ (N₂ ⊓ N₄)) (M ⊓ N₄) hlt
              (fun k hk x hx => by
                rcases AddSubgroup.mem_sup.mp hx with ⟨u, ⟨hu1, hu4⟩, v, ⟨hv2, hv4⟩, rfl⟩
                rw [smul_add]
                exact AddSubgroup.add_mem _
                  (AddSubgroup.mem_sup_left ⟨hNof_inv G₁ k hk.1.1 u hu1, hNof_inv G₄ k hk.2 u hu4⟩)
                  (AddSubgroup.mem_sup_right ⟨hNof_inv G₂ k hk.1.2 v hv2, hNof_inv G₄ k hk.2 v hv4⟩))
              (fun k hk x ⟨hxM, hx4⟩ => ⟨by
                rcases AddSubgroup.mem_sup.mp hxM with ⟨u, hu1, v, hv2, rfl⟩
                rw [smul_add]
                exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1 u hu1))
                  (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.2 v hv2)),
                hNof_inv G₄ k hk.2 x hx4⟩)
          have h14_le : Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤ Nat.card ↥(Q₁ ⊓ Q₄) :=
            Subgroup.card_le_of_le (Subgroup.map_inf_le G₁ G₄ pH)
          have h24_le : Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤ Nat.card ↥(Q₂ ⊓ Q₄) :=
            Subgroup.card_le_of_le (Subgroup.map_inf_le G₂ G₄ pH)
          have hpos124 : (0 : ℚ) < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := Nat.cast_pos.mpr Nat.card_pos
          rw [mul_div_assoc', le_div_iff₀ hpos124]
          have hmul_nat : Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) ≤
              I₂ * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) := by
            rw [mul_comm I₂]
            exact Nat.mul_le_mul (Nat.mul_le_mul h14_le h24_le) hI2_gt.le
          exact_mod_cast hmul_nat
        · rw [(hQ_pair G₂ G₄ hQ2 hQ4).2 h24, Subgroup.card_bot, mul_one]
          have h14_le : Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤ Nat.card ↥(Q₁ ⊓ Q₄) :=
            Subgroup.card_le_of_le (Subgroup.map_inf_le G₁ G₄ pH)
          have hle_24 : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) ≤ Nat.card ↥(Q₂ ⊓ Q₄) :=
            Subgroup.card_le_of_le (inf_le_inf_right Q₄ inf_le_right)
          have hpos124 : (0 : ℚ) < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := Nat.cast_pos.mpr Nat.card_pos
          rw [mul_div_assoc', le_div_iff₀ hpos124]
          have hmul_nat : Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) ≤
              I₂ * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) := by
            calc Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)
                ≤ 1 * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) := by rw [one_mul]; exact Nat.mul_le_mul h14_le hle_24
              _ ≤ I₂ * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) := Nat.mul_le_mul_right _ hI2_pos
          exact_mod_cast hmul_nat
      · rw [(hQ_pair G₁ G₄ hQ1 hQ4).2 h14, Subgroup.card_bot, one_mul]
        have h24_le : Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤ Nat.card ↥(Q₂ ⊓ Q₄) :=
          Subgroup.card_le_of_le (Subgroup.map_inf_le G₂ G₄ pH)
        have hle_14 : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) ≤ Nat.card ↥(Q₁ ⊓ Q₄) :=
          Subgroup.card_le_of_le (inf_le_inf_right Q₄ inf_le_left)
        have hpos124 : (0 : ℚ) < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := Nat.cast_pos.mpr Nat.card_pos
        rw [mul_div_assoc', le_div_iff₀ hpos124]
        have hmul_nat : Nat.card ↥(Qof (G₂ ⊓ G₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) ≤
            I₂ * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) := by
          calc Nat.card ↥(Qof (G₂ ⊓ G₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)
              = Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) * Nat.card ↥(Qof (G₂ ⊓ G₄)) := mul_comm _ _
            _ ≤ 1 * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) := by rw [one_mul]; exact Nat.mul_le_mul hle_14 h24_le
            _ ≤ I₂ * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) := Nat.mul_le_mul_right _ hI2_pos
        exact_mod_cast hmul_nat
  -- Helper: Case II bound `|Q₁⊓Q₂⊓Q₃⊓Q₄| < I₃b * I₄` when `¬ (C₁ ∩ C₂).Nonempty` and `C₁∩C₃, C₁∩C₄, C₂∩C₃, C₂∩C₄ ≠ ∅`!
  have hCaseII_I3bI4 : Q₁ ≠ ⊥ → Q₂ ≠ ⊥ → Q₃ ≠ ⊥ → Q₄ ≠ ⊥ →
      ¬ (C₁ ∩ C₂).Nonempty →
      (C₁ ∩ C₃).Nonempty → (C₁ ∩ C₄).Nonempty → (C₂ ∩ C₃).Nonempty → (C₂ ∩ C₄).Nonempty →
      Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) < I₃b * I₄ := by
    intro hQ1 hQ2 hQ3 hQ4 h12 ⟨u₁₃, hu13_1, hu13_3⟩ ⟨u₁₄, hu14_1, hu14_4⟩
      ⟨u₂₃, hu23_2, hu23_3⟩ ⟨u₂₄, hu24_2, hu24_4⟩
    let a₁ := u₁₄ - u₁₃
    let a₂ := u₂₄ - u₂₃
    let a₃ := u₂₃ - u₁₃
    let a₄ := u₂₄ - u₁₄
    have ha₁ : a₁ ∈ N₁ := (hCof_eq_coset G₁ u₁₃ hu13_1 hQ1 u₁₄).mp hu14_1
    have ha₂ : a₂ ∈ N₂ := (hCof_eq_coset G₂ u₂₃ hu23_2 hQ2 u₂₄).mp hu24_2
    have ha₃ : a₃ ∈ N₃ := (hCof_eq_coset G₃ u₁₃ hu13_3 hQ3 u₂₃).mp hu23_3
    have ha₄ : a₄ ∈ N₄ := (hCof_eq_coset G₄ u₁₄ hu14_4 hQ4 u₂₄).mp hu24_4
    have ha₃_not_M : a₃ ∉ M := by
      intro hmem
      rcases AddSubgroup.mem_sup.mp hmem with ⟨x₁, hx₁, x₂, hx₂, hx12⟩
      -- Then `u₁₃ + x₁ = u₂₃ - x₂ ∈ C₁ ∩ C₂`!
      have h1 : (u₁₃ + x₁) - u₁₃ ∈ N₁ := by
        have heq : (u₁₃ + x₁) - u₁₃ = x₁ := by abel
        rw [heq]; exact hx₁
      have h2 : (u₁₃ + x₁) - u₂₃ ∈ N₂ := by
        have : (u₁₃ + x₁) - u₂₃ = -x₂ := by
          have : x₁ + x₂ = u₂₃ - u₁₃ := hx12
          calc (u₁₃ + x₁) - u₂₃ = x₁ - (u₂₃ - u₁₃) := by abel
            _ = x₁ - (x₁ + x₂) := by rw [← this]
            _ = -x₂ := by abel
        rw [this]; exact N₂.neg_mem hx₂
      exact h12 ⟨u₁₃ + x₁, (hCof_eq_coset G₁ u₁₃ hu13_1 hQ1 _).mpr h1,
        (hCof_eq_coset G₂ u₂₃ hu23_2 hQ2 _).mpr h2⟩
    let w := a₁ - a₂
    have hw_eq : w = a₃ - a₄ := by dsimp only [w, a₁, a₂, a₃, a₄]; abel
    have hw_mem : w ∈ M ⊓ (N₃ ⊔ N₄) :=
      ⟨M.sub_mem (AddSubgroup.mem_sup_left ha₁) (AddSubgroup.mem_sup_right ha₂),
       hw_eq ▸ AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_left ha₃) (AddSubgroup.mem_sup_right ha₄)⟩
    have hI3b_pos : 0 < I₃b := by
      have hpos := hI3_pos; rw [hI3_fac] at hpos; exact Nat.pos_of_mul_pos_left hpos
    by_cases hw_in : w ∈ (M ⊓ N₃) ⊔ (M ⊓ N₄)
    · -- Write `w = x₃ + x₄` (`x₃ ∈ M ⊓ N₃`, `x₄ ∈ M ⊓ N₄`), then `a₃ - x₃ = a₄ + x₄ ∈ (N₃ ⊓ N₄) ∖ M`, so `I₄ > |Q₁₂₃₄|`!
      rcases AddSubgroup.mem_sup.mp hw_in with ⟨x₃, ⟨hx3M, hx3_3⟩, x₄, ⟨hx4M, hx4_4⟩, hx34⟩
      have hz_eq : a₃ - x₃ = a₄ + x₄ := by
        have : x₃ + x₄ = a₃ - a₄ := hx34.trans hw_eq
        calc a₃ - x₃ = a₄ + ((a₃ - a₄) - x₃) := by abel
          _ = a₄ + ((x₃ + x₄) - x₃) := by rw [← this]
          _ = a₄ + x₄ := by abel
      have hz_N34 : a₃ - x₃ ∈ N₃ ⊓ N₄ := ⟨N₃.sub_mem ha₃ hx3_3, hz_eq ▸ N₄.add_mem ha₄ hx4_4⟩
      have hz_not_M : a₃ - x₃ ∉ M := fun hmem =>
        ha₃_not_M (by
          have heq : a₃ = (a₃ - x₃) + x₃ := by abel
          rw [heq]; exact M.add_mem hmem hx3M)
      have hlt : M ⊓ (N₃ ⊓ N₄) < N₃ ⊓ N₄ :=
        lt_of_le_of_ne inf_le_right (fun heq => hz_not_M (heq ▸ hz_N34 |>.1))
      have hI4_gt : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) < I₄ :=
        hsubquot_gt (Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) (M ⊓ (N₃ ⊓ N₄)) (N₃ ⊓ N₄) hlt
          (fun k hk x ⟨hxM, hx3, hx4⟩ => ⟨by
            rcases AddSubgroup.mem_sup.mp hxM with ⟨u, hu1, v, hv2, rfl⟩
            rw [smul_add]
            exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 u hu1))
              (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 v hv2)),
            hNof_inv G₃ k hk.1.2 x hx3, hNof_inv G₄ k hk.2 x hx4⟩)
          (fun k hk x ⟨hx3, hx4⟩ => ⟨hNof_inv G₃ k hk.1.2 x hx3, hNof_inv G₄ k hk.2 x hx4⟩)
      exact lt_of_lt_of_le hI4_gt (Nat.le_mul_of_pos_left _ hI3b_pos)
    · -- `w ∉ (M ⊓ N₃) ⊔ (M ⊓ N₄)`, so `I₃b > |Q₁₂₃₄|`!
      have hlt : (M ⊓ N₃) ⊔ (M ⊓ N₄) < M ⊓ (N₃ ⊔ N₄) :=
        lt_of_le_of_ne (sup_le (inf_le_inf_left M le_sup_left) (inf_le_inf_left M le_sup_right))
          (fun heq => hw_in (heq ▸ hw_mem))
      have hI3b_gt : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) < I₃b :=
        hsubquot_gt (Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) ((M ⊓ N₃) ⊔ (M ⊓ N₄)) (M ⊓ (N₃ ⊔ N₄)) hlt
          (fun k hk x hx => by
            rcases AddSubgroup.mem_sup.mp hx with ⟨u, ⟨huM, hu3⟩, v, ⟨hvM, hv4⟩, rfl⟩
            rw [smul_add]
            exact AddSubgroup.add_mem _
              (AddSubgroup.mem_sup_left ⟨by
                rcases AddSubgroup.mem_sup.mp huM with ⟨a, ha1, b, hb2, rfl⟩
                rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 a ha1))
                  (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 b hb2)),
                hNof_inv G₃ k hk.1.2 u hu3⟩)
              (AddSubgroup.mem_sup_right ⟨by
                rcases AddSubgroup.mem_sup.mp hvM with ⟨a, ha1, b, hb2, rfl⟩
                rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 a ha1))
                  (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 b hb2)),
                hNof_inv G₄ k hk.2 v hv4⟩))
          (fun k hk x ⟨hxM, hx34⟩ => ⟨by
            rcases AddSubgroup.mem_sup.mp hxM with ⟨a, ha1, b, hb2, rfl⟩
            rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 a ha1))
              (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 b hb2)),
            by
            rcases AddSubgroup.mem_sup.mp hx34 with ⟨a, ha3, b, hb4, rfl⟩
            rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₃ k hk.1.2 a ha3))
              (AddSubgroup.mem_sup_right (hNof_inv G₄ k hk.2 b hb4))⟩)
      exact lt_of_lt_of_le hI3b_gt (Nat.le_mul_of_pos_right _ hI4_pos)
  -- Helper: `|X ⊓ Y| * |X ⊔ Y| = |X| * |Y|` in `H` gives `|X| * |Y| ≤ |Z| * |X ⊓ Y|` when `X, Y ≤ Z`!
  have hcard_pair_le : ∀ X Y Z : Subgroup H, X ≤ Z → Y ≤ Z →
      Nat.card ↥X * Nat.card ↥Y ≤ Nat.card ↥Z * Nat.card ↥(X ⊓ Y) := fun X Y Z hX hY => by
    rw [← card_sup_mul_card_inf_of_comm X Y]
    exact Nat.mul_le_mul_right _ (Subgroup.card_le_of_le (sup_le hX hY))
  -- Helper: `Qof (A ⊓ B) = ⊥` whenever `Qof A = ⊥` or `Qof B = ⊥`:
  have hQ_bot_left : ∀ A B : Subgroup G, Qof A = ⊥ → Qof (A ⊓ B) = ⊥ := fun A B hA =>
    le_bot_iff.mp ((Subgroup.map_inf_le A B pH).trans (inf_le_left.trans hA.le))
  have hQ_bot_right : ∀ A B : Subgroup G, Qof B = ⊥ → Qof (A ⊓ B) = ⊥ := fun A B hB =>
    le_bot_iff.mp ((Subgroup.map_inf_le A B pH).trans (inf_le_right.trans hB.le))
  have hQ_le_inf : ∀ A B : Subgroup G, Nat.card ↥(Qof (A ⊓ B)) ≤ Nat.card ↥(Qof A ⊓ Qof B) := fun A B =>
    Subgroup.card_le_of_le (Subgroup.map_inf_le A B pH)
  -- Helper: `R_Q ≤ K` suffices if `K ≤ I₁ * I₂ * I₃ * I₄`:
  have hI_ge_I1 : (I₁ : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
    exact_mod_cast (show I₁ ≤ I₁ * I₂ * I₃ * I₄ by
      calc I₁ ≤ I₁ * I₂ := Nat.le_mul_of_pos_right _ hI2_pos
        _ ≤ I₁ * I₂ * I₃ := Nat.le_mul_of_pos_right _ hI3_pos
        _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos)
  have hI_ge_I2 : (I₂ : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
    exact_mod_cast (show I₂ ≤ I₁ * I₂ * I₃ * I₄ by
      calc I₂ ≤ I₁ * I₂ := Nat.le_mul_of_pos_left _ hI1_pos
        _ ≤ I₁ * I₂ * I₃ := Nat.le_mul_of_pos_right _ hI3_pos
        _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos)
  have hI_ge_I3 : (I₃ : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
    exact_mod_cast (show I₃ ≤ I₁ * I₂ * I₃ * I₄ by
      calc I₃ ≤ I₁ * I₂ * I₃ := Nat.le_mul_of_pos_left _ (mul_pos hI1_pos hI2_pos)
        _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos)
  have hI_ge_1 : (1 : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
    exact_mod_cast (mul_pos (mul_pos (mul_pos hI1_pos hI2_pos) hI3_pos) hI4_pos)
  -- STEP 0: Handle any `Qᵢ = ⊥`!
  by_cases hQ1 : Q₁ = ⊥
  · -- `Q₁ = ⊥`: `R_Q = |Qof(G₂⊓G₃)| * |Qof(G₂⊓G₄)| / (|Q₂| * |Qof(G₃⊓G₄)|)`!
    have hRQ_simp : R_Q = ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
        ((Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) := by
      dsimp only [R_Q]
      rw [hQ1, hQ_bot_left G₁ G₂ hQ1, hQ_bot_left G₁ G₃ hQ1, hQ_bot_left G₁ G₄ hQ1,
        hQ_bot_left (G₁ ⊓ G₂) G₃ (hQ_bot_left G₁ G₂ hQ1),
        hQ_bot_left (G₁ ⊓ G₂) G₄ (hQ_bot_left G₁ G₂ hQ1), Subgroup.card_bot]
      simp [Nat.cast_mul]
    rw [hRQ_simp]
    by_cases h234 : Q₂ ≠ ⊥ ∧ Q₃ ≠ ⊥ ∧ Q₄ ≠ ⊥ ∧ (C₂ ∩ C₃).Nonempty ∧ (C₂ ∩ C₄).Nonempty
    · rcases h234 with ⟨hQ2, hQ3, hQ4, h23, h24⟩
      by_cases h34 : (C₃ ∩ C₄).Nonempty
      · -- `R_Q ≤ |Q₂⊓Q₃|*|Q₂⊓Q₄| / (|Q₂|*|Q₃⊓Q₄|) ≤ 1 ≤ I₁*I₂*I₃*I₄`!
        rw [(hQ_pair G₃ G₄ hQ3 hQ4).1 h34]
        have hle : ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄) : ℕ) : ℚ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
          have h1 : Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
            have := hcard_pair_le (Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ inf_le_left inf_le_left
            have heq : (Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₂ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₂ Q₃ Q₄
            rwa [heq] at this
          have h2 : Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) ≤ Nat.card ↥(Q₃ ⊓ Q₄) :=
            Subgroup.card_le_of_le (inf_le_inf_right Q₄ inf_le_right)
          exact_mod_cast (Nat.mul_le_mul (hQ_le_inf G₂ G₃) (hQ_le_inf G₂ G₄)).trans
            (h1.trans (Nat.mul_le_mul_left _ h2))
        exact hle.trans hI_ge_1
      · -- `¬ (C₃ ∩ C₄).Nonempty`: `R_Q ≤ |Q₂⊓Q₃⊓Q₄| < I₃a ≤ I₃ ≤ I₁*I₂*I₃*I₄`!
        have hgt := hStep0_I3_2 hQ2 hQ3 hQ4 h23 h24 h34
        have hle : ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
          have h1 : Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
            have := hcard_pair_le (Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ inf_le_left inf_le_left
            have heq : (Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₂ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₂ Q₃ Q₄
            rwa [heq] at this
          have h34_ge1 : 1 ≤ Nat.card ↥(Qof (G₃ ⊓ G₄)) := Nat.card_pos
          have hmul : Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤
              Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by
            calc Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))
                ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) :=
                    (Nat.mul_le_mul (hQ_le_inf G₂ G₃) (hQ_le_inf G₂ G₄)).trans h1
              _ = Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₂ * 1) := by ring
              _ ≤ Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h34_ge1)
          exact_mod_cast hmul
        exact hle.trans ((by exact_mod_cast (hgt.le.trans hI3a_le) : (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ (I₃ : ℚ)).trans hI_ge_I3)
    · -- At least one of `Qof(G₂⊓G₃), Qof(G₂⊓G₄)` is `⊥`, so `R_Q ≤ 1`!
      have hor : Qof (G₂ ⊓ G₃) = ⊥ ∨ Qof (G₂ ⊓ G₄) = ⊥ := by
        by_cases hQ2 : Q₂ = ⊥
        · exact Or.inl (hQ_bot_left G₂ G₃ hQ2)
        · by_cases hQ3 : Q₃ = ⊥
          · exact Or.inl (hQ_bot_right G₂ G₃ hQ3)
          · by_cases hQ4 : Q₄ = ⊥
            · exact Or.inr (hQ_bot_right G₂ G₄ hQ4)
            · by_cases h23 : (C₂ ∩ C₃).Nonempty
              · have h24 : ¬ (C₂ ∩ C₄).Nonempty := fun h => h234 ⟨hQ2, hQ3, hQ4, h23, h⟩
                exact Or.inr ((hQ_pair G₂ G₄ hQ2 hQ4).2 h24)
              · exact Or.inl ((hQ_pair G₂ G₃ hQ2 hQ3).2 h23)
      have hle : ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
          ((Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
        rcases hor with h | h <;> rw [h, Subgroup.card_bot]
        · have h1 : Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤ Nat.card ↥Q₂ :=
            (hQ_le_inf G₂ G₄).trans (Subgroup.card_le_of_le inf_le_left)
          have h2 : 1 ≤ Nat.card ↥(Qof (G₃ ⊓ G₄)) := Nat.card_pos
          exact_mod_cast (by rw [one_mul]; exact h1.trans (Nat.le_mul_of_pos_right _ h2))
        · have h1 : Nat.card ↥(Qof (G₂ ⊓ G₃)) ≤ Nat.card ↥Q₂ :=
            (hQ_le_inf G₂ G₃).trans (Subgroup.card_le_of_le inf_le_left)
          have h2 : 1 ≤ Nat.card ↥(Qof (G₃ ⊓ G₄)) := Nat.card_pos
          exact_mod_cast (by rw [mul_one]; exact h1.trans (Nat.le_mul_of_pos_right _ h2))
      exact hle.trans hI_ge_1
  by_cases hQ2 : Q₂ = ⊥
  · -- Symmetric to `Q₁ = ⊥`!
    have hRQ_simp : R_Q = ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
        ((Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) := by
      dsimp only [R_Q]
      rw [hQ2, hQ_bot_right G₁ G₂ hQ2, hQ_bot_left G₂ G₃ hQ2, hQ_bot_left G₂ G₄ hQ2,
        hQ_bot_left (G₁ ⊓ G₂) G₃ (hQ_bot_right G₁ G₂ hQ2),
        hQ_bot_left (G₁ ⊓ G₂) G₄ (hQ_bot_right G₁ G₂ hQ2), Subgroup.card_bot]
      simp [Nat.cast_mul]
    rw [hRQ_simp]
    by_cases h134 : Q₃ ≠ ⊥ ∧ Q₄ ≠ ⊥ ∧ (C₁ ∩ C₃).Nonempty ∧ (C₁ ∩ C₄).Nonempty
    · rcases h134 with ⟨hQ3, hQ4, h13, h14⟩
      by_cases h34 : (C₃ ∩ C₄).Nonempty
      · rw [(hQ_pair G₃ G₄ hQ3 hQ4).1 h34]
        have hle : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥(Q₃ ⊓ Q₄) : ℕ) : ℚ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
          have h1 : Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
            have := hcard_pair_le (Q₁ ⊓ Q₃) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
            have heq : (Q₁ ⊓ Q₃) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₁ Q₃ Q₄
            rwa [heq] at this
          have h2 : Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) ≤ Nat.card ↥(Q₃ ⊓ Q₄) :=
            Subgroup.card_le_of_le (inf_le_inf_right Q₄ inf_le_right)
          exact_mod_cast (Nat.mul_le_mul (hQ_le_inf G₁ G₃) (hQ_le_inf G₁ G₄)).trans
            (h1.trans (Nat.mul_le_mul_left _ h2))
        exact hle.trans hI_ge_1
      · have hgt := hStep0_I3_1 hQ1 hQ3 hQ4 h13 h14 h34
        have hle : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
          have h1 : Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
            have := hcard_pair_le (Q₁ ⊓ Q₃) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
            have heq : (Q₁ ⊓ Q₃) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₁ Q₃ Q₄
            rwa [heq] at this
          have h34_ge1 : 1 ≤ Nat.card ↥(Qof (G₃ ⊓ G₄)) := Nat.card_pos
          have hmul : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤
              Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by
            calc Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄))
                ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) :=
                    (Nat.mul_le_mul (hQ_le_inf G₁ G₃) (hQ_le_inf G₁ G₄)).trans h1
              _ = Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * 1) := by ring
              _ ≤ Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h34_ge1)
          exact_mod_cast hmul
        exact hle.trans ((by exact_mod_cast (hgt.le.trans hI3a_le) : (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ (I₃ : ℚ)).trans hI_ge_I3)
    · have hor : Qof (G₁ ⊓ G₃) = ⊥ ∨ Qof (G₁ ⊓ G₄) = ⊥ := by
        by_cases hQ3 : Q₃ = ⊥
        · exact Or.inl (hQ_bot_right G₁ G₃ hQ3)
        · by_cases hQ4 : Q₄ = ⊥
          · exact Or.inr (hQ_bot_right G₁ G₄ hQ4)
          · by_cases h13 : (C₁ ∩ C₃).Nonempty
            · have h14 : ¬ (C₁ ∩ C₄).Nonempty := fun h => h134 ⟨hQ3, hQ4, h13, h⟩
              exact Or.inr ((hQ_pair G₁ G₄ hQ1 hQ4).2 h14)
            · exact Or.inl ((hQ_pair G₁ G₃ hQ1 hQ3).2 h13)
      have hle : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
          ((Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
        rcases hor with h | h <;> rw [h, Subgroup.card_bot]
        · have h1 : Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤ Nat.card ↥Q₁ :=
            (hQ_le_inf G₁ G₄).trans (Subgroup.card_le_of_le inf_le_left)
          exact_mod_cast (by rw [one_mul]; exact h1.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))
        · have h1 : Nat.card ↥(Qof (G₁ ⊓ G₃)) ≤ Nat.card ↥Q₁ :=
            (hQ_le_inf G₁ G₃).trans (Subgroup.card_le_of_le inf_le_left)
          exact_mod_cast (by rw [mul_one]; exact h1.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))
      exact hle.trans hI_ge_1
  by_cases hQ3 : Q₃ = ⊥
  · -- `Q₃ = ⊥`: `R_Q = |Qof(G₁⊓G₂)| * |Qof(G₁⊓G₄)| * |Qof(G₂⊓G₄)| / (|Q₁| * |Q₂| * |Qof(G₁⊓G₂⊓G₄)|)`!
    have hRQ_simp : R_Q = ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
        ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℕ) : ℚ) := by
      dsimp only [R_Q]
      rw [hQ_bot_right G₁ G₃ hQ3, hQ_bot_right G₂ G₃ hQ3, hQ_bot_left G₃ G₄ hQ3,
        hQ_bot_right (G₁ ⊓ G₂) G₃ hQ3, Subgroup.card_bot]
      simp [Nat.cast_mul]
    rw [hRQ_simp]
    by_cases h124_ok : Q₄ ≠ ⊥ ∧ (C₁ ∩ C₂).Nonempty
    · rcases h124_ok with ⟨hQ4, h12⟩
      have hC4 := hCaseI_4 hQ1 hQ2 hQ4 h12
      -- `R_Q ≤ I₂ * (|Q₁⊓Q₂| * |Q₁⊓Q₄| * |Q₂⊓Q₄| / (|Q₁| * |Q₂| * |Q₁⊓Q₂⊓Q₄|)) ≤ I₂ * 1 ≤ I₁*I₂*I₃*I₄`!
      have hle_I2 : ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
          ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℕ) : ℚ) ≤ (I₂ : ℚ) := by
        have hfac : ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℕ) : ℚ) =
            ((Nat.card ↥(Qof (G₁ ⊓ G₂)) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
            (((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℚ)) := by
          push_cast; ring
        rw [hfac]
        have h12_le : (Nat.card ↥(Qof (G₁ ⊓ G₂)) : ℚ) ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) := by
          exact_mod_cast hQ_le_inf G₁ G₂
        have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by
          have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
          have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₄ := inf_ab_ac Q₁ Q₂ Q₄
          rwa [heq] at this
        have h24_le : Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ := Subgroup.card_le_of_le inf_le_left
        have hfrac_le1 : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
            (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)) ≤ 1 := by
          rw [div_mul_div_comm, div_le_one (mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos))]
          have : Nat.card ↥(Q₁ ⊓ Q₂) * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) ≤
              Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by
            calc Nat.card ↥(Q₁ ⊓ Q₂) * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄))
                = (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄)) * Nat.card ↥(Q₂ ⊓ Q₄) := by ring
              _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) * Nat.card ↥Q₂ := Nat.mul_le_mul hprod1 h24_le
              _ = Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by ring
          exact_mod_cast this
        calc _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
              ((I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) :=
              mul_le_mul (div_le_div_of_nonneg_right h12_le (by positivity)) hC4
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = (I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
              (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) := by ring
          _ ≤ (I₂ : ℚ) * 1 := mul_le_mul_of_nonneg_left hfrac_le1 (Nat.cast_nonneg _)
          _ = (I₂ : ℚ) := mul_one _
      exact hle_I2.trans hI_ge_I2
    · -- Either `Q₄ = ⊥` or `¬ (C₁ ∩ C₂).Nonempty`, so `R_Q ≤ 1`!
      have hle1 : ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
          ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos))]
        by_cases hQ4 : Q₄ = ⊥
        · rw [hQ_bot_right G₁ G₄ hQ4, hQ_bot_right G₂ G₄ hQ4, Subgroup.card_bot, mul_one, mul_one]
          have h12 : Nat.card ↥(Qof (G₁ ⊓ G₂)) ≤ Nat.card ↥Q₁ := (hQ_le_inf G₁ G₂).trans (Subgroup.card_le_of_le inf_le_left)
          have hnat : Nat.card ↥(Qof (G₁ ⊓ G₂)) ≤ Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) :=
            (h12.trans (Nat.le_mul_of_pos_right _ Nat.card_pos)).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
          exact_mod_cast hnat
        · have h12 : ¬ (C₁ ∩ C₂).Nonempty := fun h => h124_ok ⟨hQ4, h⟩
          rw [(hQ_pair G₁ G₂ hQ1 hQ2).2 h12, Subgroup.card_bot, one_mul]
          have h14 : Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤ Nat.card ↥Q₁ := (hQ_le_inf G₁ G₄).trans (Subgroup.card_le_of_le inf_le_left)
          have h24 : Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤ Nat.card ↥Q₂ := (hQ_le_inf G₂ G₄).trans (Subgroup.card_le_of_le inf_le_left)
          exact_mod_cast (Nat.mul_le_mul h14 h24).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
      exact hle1.trans hI_ge_1
  by_cases hQ4 : Q₄ = ⊥
  · -- Symmetric to `Q₃ = ⊥`!
    have hRQ_simp : R_Q = ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) /
        ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℕ) : ℚ) := by
      dsimp only [R_Q]
      rw [hQ_bot_right G₁ G₄ hQ4, hQ_bot_right G₂ G₄ hQ4, hQ_bot_right G₃ G₄ hQ4,
        hQ_bot_right (G₁ ⊓ G₂) G₄ hQ4, Subgroup.card_bot]
      simp [Nat.cast_mul]
    rw [hRQ_simp]
    by_cases h12 : (C₁ ∩ C₂).Nonempty
    · have hC3 := hCaseI_3 hQ1 hQ2 hQ3 h12
      have hle_I1 : ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) /
          ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℕ) : ℚ) ≤ (I₁ : ℚ) := by
        have hfac : ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℕ) : ℚ) =
            ((Nat.card ↥(Qof (G₁ ⊓ G₂)) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
            (((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℚ)) := by
          push_cast; ring
        rw [hfac]
        have h12_le : (Nat.card ↥(Qof (G₁ ⊓ G₂)) : ℚ) ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) := by exact_mod_cast hQ_le_inf G₁ G₂
        have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by
          have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₃) Q₁ inf_le_left inf_le_left
          have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₃) = Q₁ ⊓ Q₂ ⊓ Q₃ := inf_ab_ac Q₁ Q₂ Q₃
          rwa [heq] at this
        have h23_le : Nat.card ↥(Q₂ ⊓ Q₃) ≤ Nat.card ↥Q₂ := Subgroup.card_le_of_le inf_le_left
        have hfrac_le1 : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
            (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) ≤ 1 := by
          rw [div_mul_div_comm, div_le_one (mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos))]
          have : Nat.card ↥(Q₁ ⊓ Q₂) * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) ≤
              Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by
            calc Nat.card ↥(Q₁ ⊓ Q₂) * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃))
                = (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃)) * Nat.card ↥(Q₂ ⊓ Q₃) := by ring
              _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) * Nat.card ↥Q₂ := Nat.mul_le_mul hprod1 h23_le
              _ = Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by ring
          exact_mod_cast this
        calc _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
              ((I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) :=
              mul_le_mul (div_le_div_of_nonneg_right h12_le (by positivity)) hC3
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = (I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
              (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) := by ring
          _ ≤ (I₁ : ℚ) * 1 := mul_le_mul_of_nonneg_left hfrac_le1 (Nat.cast_nonneg _)
          _ = (I₁ : ℚ) := mul_one _
      exact hle_I1.trans hI_ge_I1
    · have hle1 : ((Nat.card ↥(Qof (G₁ ⊓ G₂)) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) /
          ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos))]
        rw [(hQ_pair G₁ G₂ hQ1 hQ2).2 h12, Subgroup.card_bot, one_mul]
        have h13 : Nat.card ↥(Qof (G₁ ⊓ G₃)) ≤ Nat.card ↥Q₁ := (hQ_le_inf G₁ G₃).trans (Subgroup.card_le_of_le inf_le_left)
        have h23 : Nat.card ↥(Qof (G₂ ⊓ G₃)) ≤ Nat.card ↥Q₂ := (hQ_le_inf G₂ G₃).trans (Subgroup.card_le_of_le inf_le_left)
        exact_mod_cast (Nat.mul_le_mul h13 h23).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
      exact hle1.trans hI_ge_1
  -- Henceforth `Q₁, Q₂, Q₃, Q₄ ≠ ⊥`!
  -- Now split into Case I (`(C₁ ∩ C₂).Nonempty`) and Case II (`¬ (C₁ ∩ C₂).Nonempty`)!
  by_cases h12 : (C₁ ∩ C₂).Nonempty
  · -- CASE I: `(C₁ ∩ C₂).Nonempty`.
    have hC3 := hCaseI_3 hQ1 hQ2 hQ3 h12
    have hC4 := hCaseI_4 hQ1 hQ2 hQ4 h12
    -- Notice `R_Q = (|Q₁⊓Q₂| / (|Q₁| * |Q₂| * |Qof(G₃⊓G₄)|)) * (|Qof13|*|Qof23|/|Qof123|) * (|Qof14|*|Qof24|/|Qof124|)`!
    have hRQ_fac : R_Q = ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)))) *
        (((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℚ)) *
        (((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℚ)) := by
      dsimp only [R_Q]
      rw [(hQ_pair G₁ G₂ hQ1 hQ2).1 h12]
      push_cast; ring
    by_cases h34 : (C₃ ∩ C₄).Nonempty
    · -- SUBCASE I.A (`(C₃ ∩ C₄).Nonempty`): `R_Q ≤ I₁ * I₂ * ingletonRatio Q₁ Q₂ Q₃ Q₄ ≤ I₁ * I₂ ≤ I₁ * I₂ * I₃ * I₄`!
      have h34_eq := (hQ_pair G₃ G₄ hQ3 hQ4).1 h34
      have htilde : ingletonRatio Q₁ Q₂ Q₃ Q₄ ≤ 1 := cyclic_ingleton_ratio_le_one Q₁ Q₂ Q₃ Q₄
      have hbound : R_Q ≤ (I₁ : ℚ) * (I₂ : ℚ) * ingletonRatio Q₁ Q₂ Q₃ Q₄ := by
        rw [hRQ_fac, h34_eq]
        have hstep1 := mul_le_mul hC3 hC4 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        have hstep2 := mul_le_mul_of_nonneg_left hstep1
          (div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄)))
        calc _ = ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄))) *
              ((((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℚ)) *
               (((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℚ))) := by ring
          _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄))) *
              (((I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) *
               ((I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)))) := hstep2
          _ = (I₁ : ℚ) * (I₂ : ℚ) * ingletonRatio Q₁ Q₂ Q₃ Q₄ := by
              unfold ingletonRatio; push_cast; ring
      have hI12_le : (I₁ : ℚ) * (I₂ : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
        exact_mod_cast (show I₁ * I₂ ≤ I₁ * I₂ * I₃ * I₄ by
          calc I₁ * I₂ ≤ I₁ * I₂ * I₃ := Nat.le_mul_of_pos_right _ hI3_pos
            _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos)
      calc R_Q ≤ (I₁ : ℚ) * (I₂ : ℚ) * ingletonRatio Q₁ Q₂ Q₃ Q₄ := hbound
        _ ≤ (I₁ : ℚ) * (I₂ : ℚ) * 1 := mul_le_mul_of_nonneg_left htilde (by positivity)
        _ = (I₁ : ℚ) * (I₂ : ℚ) := mul_one _
        _ ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := hI12_le
    · -- SUBCASE I.B (`¬ (C₃ ∩ C₄).Nonempty`, so `|Qof(G₃⊓G₄)| = 1`)!
      have h34_bot : Qof (G₃ ⊓ G₄) = ⊥ := (hQ_pair G₃ G₄ hQ3 hQ4).2 h34
      -- First handle all 4 patterns where some `Cᵢ ∩ Cⱼ = ∅`, then the all-nonempty case via Lemma 4!
      by_cases h13 : (C₁ ∩ C₃).Nonempty
      · by_cases h14 : (C₁ ∩ C₄).Nonempty
        · by_cases h23 : (C₂ ∩ C₃).Nonempty
          · by_cases h24 : (C₂ ∩ C₄).Nonempty
            · -- All four `(Cᵢ ∩ Cⱼ)` nonempty: use `hC3`, `hC4`, cyclic distributivity, and Lemma 4 (`hFrobSum_I3a`)!
              have hFrob := hFrobSum_I3a hQ1 hQ2 hQ3 hQ4 h13 h14 h23 h24 h34
              let L := Q₁ ⊔ Q₂
              -- `|Q₁⊓Q₂| / (|Q₁| * |Q₂|) = 1 / |L|`, `|Q₁⊓Q₃|*|Q₂⊓Q₃|/|Q₁⊓Q₂⊓Q₃| = |L ⊓ Q₃|`,
              -- `|Q₁⊓Q₄|*|Q₂⊓Q₄|/|Q₁⊓Q₂⊓Q₄| = |L ⊓ Q₄|`, and `|L ⊓ Q₃| * |L ⊓ Q₄| / |L| ≤ |L ⊓ (Q₃ ⊓ Q₄)| = |(Q₁⊓Q₃⊓Q₄) ⊔ (Q₂⊓Q₃⊓Q₄)|`!
              have hL_prod : Nat.card ↥L * Nat.card ↥(Q₁ ⊓ Q₂) = Nat.card ↥Q₁ * Nat.card ↥Q₂ :=
                card_sup_mul_card_inf_of_comm Q₁ Q₂
              have hL3 : Nat.card ↥(L ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) = Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) := by
                rw [cyclic_sup_inf_distrib Q₁ Q₂ Q₃]
                have h := card_sup_mul_card_inf_of_comm (Q₁ ⊓ Q₃) (Q₂ ⊓ Q₃)
                have heq : (Q₁ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₃) = Q₁ ⊓ Q₂ ⊓ Q₃ := inf_ac_bc Q₁ Q₂ Q₃
                rwa [heq] at h
              have hL4 : Nat.card ↥(L ⊓ Q₄) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) = Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) := by
                rw [cyclic_sup_inf_distrib Q₁ Q₂ Q₄]
                have h := card_sup_mul_card_inf_of_comm (Q₁ ⊓ Q₄) (Q₂ ⊓ Q₄)
                have heq : (Q₁ ⊓ Q₄) ⊓ (Q₂ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₄ := inf_ac_bc Q₁ Q₂ Q₄
                rwa [heq] at h
              have hL34_le : Nat.card ↥(L ⊓ Q₃) * Nat.card ↥(L ⊓ Q₄) ≤
                  Nat.card ↥L * Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) := by
                have h1 := hcard_pair_le (L ⊓ Q₃) (L ⊓ Q₄) L inf_le_left inf_le_left
                have heq : (L ⊓ Q₃) ⊓ (L ⊓ Q₄) = (Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄) := by
                  have h2 : (L ⊓ Q₃) ⊓ (L ⊓ Q₄) = L ⊓ (Q₃ ⊓ Q₄) := by rw [inf_ab_ac, inf_assoc]
                  rw [h2, cyclic_sup_inf_distrib Q₁ Q₂ (Q₃ ⊓ Q₄)]
                  congr 1 <;> rw [inf_assoc]
                rwa [heq] at h1
              have hRQ_le : R_Q ≤ (I₁ : ℚ) * (I₂ : ℚ) * (Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) : ℚ) := by
                rw [hRQ_fac, h34_bot, Subgroup.card_bot, Nat.cast_one, mul_one]
                have hstep1 := mul_le_mul hC3 hC4 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
                have hstep2 := mul_le_mul_of_nonneg_left hstep1
                  (div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂))
                have hL3_q : ((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ) =
                    (Nat.card ↥(L ⊓ Q₃) : ℚ) := by
                  rw [div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; exact_mod_cast hL3.symm
                have hL4_q : ((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ) =
                    (Nat.card ↥(L ⊓ Q₄) : ℚ) := by
                  rw [div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; exact_mod_cast hL4.symm
                have hL_q : (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂) =
                    1 / (Nat.card ↥L : ℚ) := by
                  rw [div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
                    (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul, mul_comm]
                  exact_mod_cast hL_prod
                have hL34_q : (Nat.card ↥(L ⊓ Q₃) : ℚ) * Nat.card ↥(L ⊓ Q₄) / Nat.card ↥L ≤
                    Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) := by
                  rw [div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos), mul_comm _ (Nat.card ↥L : ℚ)]
                  exact_mod_cast hL34_le
                calc _ = ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      ((((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℚ)) *
                       (((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℚ))) := by ring
                  _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      (((I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) *
                       ((I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)))) := hstep2
                  _ = (I₁ : ℚ) * (I₂ : ℚ) * ((Nat.card ↥(L ⊓ Q₃) : ℚ) * Nat.card ↥(L ⊓ Q₄) / Nat.card ↥L) := by
                      rw [hL3_q, hL4_q, hL_q]; ring
                  _ ≤ (I₁ : ℚ) * (I₂ : ℚ) * Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                      mul_le_mul_of_nonneg_left hL34_q (by positivity)
              have hI_bound : (I₁ : ℚ) * (I₂ : ℚ) * (Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) : ℚ) ≤
                  ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
                have hnat : I₁ * I₂ * Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) ≤ I₁ * I₂ * I₃ * I₄ :=
                  (Nat.mul_le_mul_left _ (hFrob.le.trans hI3a_le)).trans (Nat.le_mul_of_pos_right _ hI4_pos)
                exact_mod_cast hnat
              exact hRQ_le.trans hI_bound
            · -- Pattern (iv) symmetric (`C₂ ∩ C₄ = ∅`, `C₁∩C₃, C₁∩C₄, C₂∩C₃ ≠ ∅`): `R_Q ≤ I₁ * |Q₁⊓Q₃⊓Q₄| < I₁ * I₃`!
              have hgt := hStep0_I3_1 hQ1 hQ3 hQ4 h13 h14 h34
              have h24_bot : Qof (G₂ ⊓ G₄) = ⊥ := (hQ_pair G₂ G₄ hQ2 hQ4).2 h24
              have h124_bot : Qof (G₁ ⊓ G₂ ⊓ G₄) = ⊥ := (hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 (fun ⟨x, ⟨_, hx2⟩, hx4⟩ => h24 ⟨x, hx2, hx4⟩)
              have hRQ_le : R_Q ≤ (I₁ : ℚ) * (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
                rw [hRQ_fac, h34_bot, h24_bot, h124_bot, Subgroup.card_bot, Nat.cast_one, mul_one, mul_one, div_one]
                have h14_le : (Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℚ) ≤ Nat.card ↥(Q₁ ⊓ Q₄) := by exact_mod_cast hQ_le_inf G₁ G₄
                have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₂ ⊓ Q₃) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by
                  have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₂ ⊓ Q₃) Q₂ inf_le_right inf_le_left
                  have heq : (Q₁ ⊓ Q₂) ⊓ (Q₂ ⊓ Q₃) = Q₁ ⊓ Q₂ ⊓ Q₃ := inf_ab_bc Q₁ Q₂ Q₃
                  rwa [heq] at this
                have hprod2 : Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
                  have := hcard_pair_le (Q₁ ⊓ Q₃) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
                  have heq : (Q₁ ⊓ Q₃) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₁ Q₃ Q₄
                  rwa [heq] at this
                have hstep := mul_le_mul_of_nonneg_left (mul_le_mul hC3 h14_le (Nat.cast_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
                  (div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂))
                have hcomb : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) * Nat.card ↥(Q₁ ⊓ Q₄)) ≤
                    Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
                  have hden_pos : (0 : ℚ) < (Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) :=
                    mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos)
                  have heq : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      ((((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) * Nat.card ↥(Q₁ ⊓ Q₄)) =
                      ((Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₂ ⊓ Q₃) * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄)) : ℕ) : ℚ) /
                      ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) := by push_cast; ring
                  rw [heq, div_le_iff₀ hden_pos]
                  have hnat : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₂ ⊓ Q₃) * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄)) ≤
                      Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) := by
                    calc _ ≤ (Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) * (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄)) :=
                          Nat.mul_le_mul hprod1 hprod2
                      _ = _ := by ring
                  exact_mod_cast hnat
                calc _ = ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      ((((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℚ)) *
                       (Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℚ)) := by ring
                  _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      (((I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) *
                       (Nat.card ↥(Q₁ ⊓ Q₄) : ℚ)) := hstep
                  _ = (I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      ((((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) * Nat.card ↥(Q₁ ⊓ Q₄))) := by ring
                  _ ≤ (I₁ : ℚ) * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
              have hI_b : (I₁ : ℚ) * (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
                have hnat : I₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) ≤ I₁ * I₂ * I₃ * I₄ := by
                  calc I₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) ≤ I₁ * I₃ := Nat.mul_le_mul_left _ (hgt.le.trans hI3a_le)
                    _ ≤ (I₁ * I₂) * I₃ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hI2_pos)
                    _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos
                exact_mod_cast hnat
              exact hRQ_le.trans hI_b
          · -- `C₂ ∩ C₃ = ∅`, `C₁∩C₃, C₁∩C₄ ≠ ∅`: by `h24`, either pattern (iv) (`C₂∩C₄ ≠ ∅`) or pattern (ii) (`C₂∩C₄ = ∅`)!
            -- Notice BOTH give `R_Q ≤ I₂ * |Q₁⊓Q₃⊓Q₄| < I₂ * I₃` (since `|Qof(G₂⊓G₃)| = 1` and `|Qof(G₁⊓G₂⊓G₃)| = 1`)!
            have hgt := hStep0_I3_1 hQ1 hQ3 hQ4 h13 h14 h34
            have h23_bot : Qof (G₂ ⊓ G₃) = ⊥ := (hQ_pair G₂ G₃ hQ2 hQ3).2 h23
            have h123_bot : Qof (G₁ ⊓ G₂ ⊓ G₃) = ⊥ := (hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 (fun ⟨x, ⟨_, hx2⟩, hx3⟩ => h23 ⟨x, hx2, hx3⟩)
            have hRQ_le : R_Q ≤ (I₂ : ℚ) * (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
              rw [hRQ_fac, h34_bot, h23_bot, h123_bot, Subgroup.card_bot, Nat.cast_one, mul_one, mul_one, div_one]
              have h13_le : (Nat.card ↥(Qof (G₁ ⊓ G₃)) : ℚ) ≤ Nat.card ↥(Q₁ ⊓ Q₃) := by exact_mod_cast hQ_le_inf G₁ G₃
              have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by
                have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₂ ⊓ Q₄) Q₂ inf_le_right inf_le_left
                have heq : (Q₁ ⊓ Q₂) ⊓ (Q₂ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₄ := inf_ab_bc Q₁ Q₂ Q₄
                rwa [heq] at this
              have hprod2 : Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
                have := hcard_pair_le (Q₁ ⊓ Q₃) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
                have heq : (Q₁ ⊓ Q₃) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₁ Q₃ Q₄
                rwa [heq] at this
              have hstep := mul_le_mul_of_nonneg_left (mul_le_mul h13_le hC4
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂))
              have hcomb : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                  ((Nat.card ↥(Q₁ ⊓ Q₃) : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) ≤
                  Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
                have hden_pos : (0 : ℚ) < (Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) :=
                  mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos)
                have heq : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Q₁ ⊓ Q₃) : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) =
                    ((Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₂ ⊓ Q₄) * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄)) : ℕ) : ℚ) /
                    ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) := by push_cast; ring
                rw [heq, div_le_iff₀ hden_pos]
                have hnat : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₂ ⊓ Q₄) * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄)) ≤
                    Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) := by
                  calc _ ≤ (Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) * (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄)) :=
                        Nat.mul_le_mul hprod1 hprod2
                    _ = _ := by ring
                exact_mod_cast hnat
              calc _ = ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Qof (G₁ ⊓ G₃)) : ℚ) *
                     (((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℚ))) := by ring
                _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Q₁ ⊓ Q₃) : ℚ) *
                     ((I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)))) := hstep
                _ = (I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Q₁ ⊓ Q₃) : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)))) := by ring
                _ ≤ (I₂ : ℚ) * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
            have hI_b : (I₂ : ℚ) * (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
              have hnat : I₂ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) ≤ I₁ * I₂ * I₃ * I₄ := by
                calc I₂ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) ≤ I₂ * I₃ := Nat.mul_le_mul_left _ (hgt.le.trans hI3a_le)
                  _ ≤ (I₁ * I₂) * I₃ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hI1_pos)
                  _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos
              exact_mod_cast hnat
            exact hRQ_le.trans hI_b
        · -- `C₁ ∩ C₄ = ∅`, `C₁ ∩ C₃ ≠ ∅`:
          by_cases h24 : (C₂ ∩ C₄).Nonempty
          · by_cases h23 : (C₂ ∩ C₃).Nonempty
            · -- `C₁∩C₃, C₂∩C₃, C₂∩C₄ ≠ ∅`, `C₁∩C₄ = ∅` ⇒ `R_Q ≤ I₁ * |Q₂⊓Q₃⊓Q₄| < I₁ * I₃`!
              have hgt := hStep0_I3_2 hQ2 hQ3 hQ4 h23 h24 h34
              have h14_bot : Qof (G₁ ⊓ G₄) = ⊥ := (hQ_pair G₁ G₄ hQ1 hQ4).2 h14
              have h124_bot : Qof (G₁ ⊓ G₂ ⊓ G₄) = ⊥ := (hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 (fun ⟨x, ⟨hx1, _⟩, hx4⟩ => h14 ⟨x, hx1, hx4⟩)
              have hRQ_le : R_Q ≤ (I₁ : ℚ) * (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
                rw [hRQ_fac, h34_bot, h14_bot, h124_bot, Subgroup.card_bot, Nat.cast_one, mul_one, one_mul, div_one]
                have h24_le : (Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℚ) ≤ Nat.card ↥(Q₂ ⊓ Q₄) := by exact_mod_cast hQ_le_inf G₂ G₄
                have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by
                  have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₃) Q₁ inf_le_left inf_le_left
                  have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₃) = Q₁ ⊓ Q₂ ⊓ Q₃ := inf_ab_ac Q₁ Q₂ Q₃
                  rwa [heq] at this
                have hprod2 : Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
                  have := hcard_pair_le (Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ inf_le_left inf_le_left
                  have heq : (Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₂ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₂ Q₃ Q₄
                  rwa [heq] at this
                have hstep := mul_le_mul_of_nonneg_left (mul_le_mul hC3 h24_le (Nat.cast_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
                  (div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂))
                have hcomb : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) * Nat.card ↥(Q₂ ⊓ Q₄)) ≤
                    Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
                  have hden_pos : (0 : ℚ) < (Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) :=
                    mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos)
                  have heq : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      ((((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) * Nat.card ↥(Q₂ ⊓ Q₄)) =
                      ((Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃) * (Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄)) : ℕ) : ℚ) /
                      ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) := by push_cast; ring
                  rw [heq, div_le_iff₀ hden_pos]
                  have hnat : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃) * (Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄)) ≤
                      Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) := by
                    calc _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) * (Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                          Nat.mul_le_mul hprod1 hprod2
                      _ = _ := by ring
                  exact_mod_cast hnat
                calc _ = ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      ((((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₃)) : ℚ)) *
                       (Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℚ)) := by ring
                  _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      (((I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) *
                       (Nat.card ↥(Q₂ ⊓ Q₄) : ℚ)) := hstep
                  _ = (I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                      ((((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) * Nat.card ↥(Q₂ ⊓ Q₄))) := by ring
                  _ ≤ (I₁ : ℚ) * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
              have hI_b : (I₁ : ℚ) * (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
                have hnat : I₁ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) ≤ I₁ * I₂ * I₃ * I₄ := by
                  calc I₁ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) ≤ I₁ * I₃ := Nat.mul_le_mul_left _ (hgt.le.trans hI3a_le)
                    _ ≤ (I₁ * I₂) * I₃ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hI2_pos)
                    _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos
                exact_mod_cast hnat
              exact hRQ_le.trans hI_b
            · -- Pattern (iii): `C₁∩C₄ = ∅`, `C₂∩C₃ = ∅`, `C₁∩C₃, C₂∩C₄ ≠ ∅`: `R_Q ≤ |Q₁⊓Q₂⊓Q₃⊓Q₄| < I₃a ≤ I₃`!
              obtain ⟨x₀, hx₀1, hx₀2⟩ := h12
              rcases h13 with ⟨u, hu1, hu3⟩
              rcases h24 with ⟨v, hv2, hv4⟩
              have hu_N1 : u - x₀ ∈ N₁ := (hCof_eq_coset G₁ x₀ hx₀1 hQ1 u).mp hu1
              have hv_N2 : v - x₀ ∈ N₂ := (hCof_eq_coset G₂ x₀ hx₀2 hQ2 v).mp hv2
              have huv_M : u - v ∈ M := by
                have : u - v = (u - x₀) - (v - x₀) := by abel
                rw [this]; exact M.sub_mem (AddSubgroup.mem_sup_left hu_N1) (AddSubgroup.mem_sup_right hv_N2)
              have huv_not : u - v ∉ N₃ ⊔ N₄ := by
                intro hmem
                rcases AddSubgroup.mem_sup.mp hmem with ⟨a₃, ha₃, a₄, ha₄, hab⟩
                have h1 : (u - a₃) - u ∈ N₃ := by
                  have heq : (u - a₃) - u = -a₃ := by abel
                  rw [heq]; exact N₃.neg_mem ha₃
                have h2 : (u - a₃) - v ∈ N₄ := by
                  have heq : (u - a₃) - v = a₄ := by
                    calc (u - a₃) - v = (u - v) - a₃ := by abel
                      _ = (a₃ + a₄) - a₃ := by rw [← hab]
                      _ = a₄ := by abel
                  rw [heq]; exact ha₄
                exact h34 ⟨u - a₃, (hCof_eq_coset G₃ u hu3 hQ3 _).mpr h1, (hCof_eq_coset G₄ v hv4 hQ4 _).mpr h2⟩
              have hlt : M ⊓ (N₃ ⊔ N₄) < M := lt_of_le_of_ne inf_le_left (fun heq => huv_not (heq ▸ huv_M |>.2))
              have hgt : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) < I₃a :=
                hsubquot_gt (Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) (M ⊓ (N₃ ⊔ N₄)) M hlt
                  (fun k hk x ⟨hxM, hx34⟩ => ⟨by
                    rcases AddSubgroup.mem_sup.mp hxM with ⟨a, ha1, b, hb2, rfl⟩
                    rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 a ha1))
                      (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 b hb2)),
                    by rcases AddSubgroup.mem_sup.mp hx34 with ⟨a, ha3, b, hb4, rfl⟩
                       rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₃ k hk.1.2 a ha3))
                         (AddSubgroup.mem_sup_right (hNof_inv G₄ k hk.2 b hb4))⟩)
                  (fun k hk x hxM => by
                    rcases AddSubgroup.mem_sup.mp hxM with ⟨a, ha1, b, hb2, rfl⟩
                    rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 a ha1))
                      (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 b hb2)))
              have h14_bot : Qof (G₁ ⊓ G₄) = ⊥ := (hQ_pair G₁ G₄ hQ1 hQ4).2 h14
              have h23_bot : Qof (G₂ ⊓ G₃) = ⊥ := (hQ_pair G₂ G₃ hQ2 hQ3).2 h23
              have h123_bot : Qof (G₁ ⊓ G₂ ⊓ G₃) = ⊥ := (hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 (fun ⟨x, ⟨_, hx2⟩, hx3⟩ => h23 ⟨x, hx2, hx3⟩)
              have h124_bot : Qof (G₁ ⊓ G₂ ⊓ G₄) = ⊥ := (hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 (fun ⟨x, ⟨hx1, _⟩, hx4⟩ => h14 ⟨x, hx1, hx4⟩)
              have hRQ_le : R_Q ≤ (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
                dsimp only [R_Q]
                rw [(hQ_pair G₁ G₂ hQ1 hQ2).1 ⟨x₀, hx₀1, hx₀2⟩, h34_bot, h14_bot, h23_bot, h123_bot, h124_bot, Subgroup.card_bot]
                simp only [mul_one, one_mul, Nat.cast_mul, Nat.cast_one]
                rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))]
                have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by
                  have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₃) Q₁ inf_le_left inf_le_left
                  have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₃) = Q₁ ⊓ Q₂ ⊓ Q₃ := inf_ab_ac Q₁ Q₂ Q₃
                  rwa [heq] at this
                have hprod2 : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) := by
                  have := hcard_pair_le (Q₁ ⊓ Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ (inf_le_left.trans inf_le_right) inf_le_left
                  have heq : (Q₁ ⊓ Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄ := inf_abc_bd Q₁ Q₂ Q₃ Q₄
                  rwa [heq] at this
                have hnat : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤
                    Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂) := by
                  have hpos123 : 0 < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := Nat.card_pos
                  apply Nat.le_of_mul_le_mul_right _ hpos123
                  calc Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)
                      = (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Qof (G₁ ⊓ G₃))) * (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) * Nat.card ↥(Qof (G₂ ⊓ G₄))) := by ring
                    _ ≤ (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃)) * (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄)) :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left _ (hQ_le_inf G₁ G₃)) (Nat.mul_le_mul_left _ (hQ_le_inf G₂ G₄))
                    _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) * (Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                        Nat.mul_le_mul hprod1 hprod2
                    _ = Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by ring
                exact_mod_cast hnat
              exact hRQ_le.trans ((by exact_mod_cast (hgt.le.trans hI3a_le) : (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ (I₃ : ℚ)).trans hI_ge_I3)
          · -- Pattern (i): `C₁∩C₄ = ∅`, `C₂∩C₄ = ∅` ⇒ `R_Q ≤ I₁ * 1 ≤ I₁*I₂*I₃*I₄`!
            have h14_bot : Qof (G₁ ⊓ G₄) = ⊥ := (hQ_pair G₁ G₄ hQ1 hQ4).2 h14
            have h24_bot : Qof (G₂ ⊓ G₄) = ⊥ := (hQ_pair G₂ G₄ hQ2 hQ4).2 h24
            have h124_bot : Qof (G₁ ⊓ G₂ ⊓ G₄) = ⊥ := (hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 (fun ⟨x, ⟨hx1, _⟩, hx4⟩ => h14 ⟨x, hx1, hx4⟩)
            have hRQ_le : R_Q ≤ (I₁ : ℚ) := by
              rw [hRQ_fac, h34_bot, h14_bot, h24_bot, h124_bot, Subgroup.card_bot]
              simp only [Nat.cast_one, mul_one, one_mul, div_one]
              have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by
                have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₃) Q₁ inf_le_left inf_le_left
                have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₃) = Q₁ ⊓ Q₂ ⊓ Q₃ := inf_ab_ac Q₁ Q₂ Q₃
                rwa [heq] at this
              have h23_le : Nat.card ↥(Q₂ ⊓ Q₃) ≤ Nat.card ↥Q₂ := Subgroup.card_le_of_le inf_le_left
              have hfrac_le1 : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                  (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ)) ≤ 1 := by
                rw [div_mul_div_comm, div_le_one (mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos))]
                have : Nat.card ↥(Q₁ ⊓ Q₂) * (Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃)) ≤
                    Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) := by
                  calc _ = (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₃)) * Nat.card ↥(Q₂ ⊓ Q₃) := by ring
                    _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃)) * Nat.card ↥Q₂ := Nat.mul_le_mul hprod1 h23_le
                    _ = _ := by ring
                exact_mod_cast this
              calc _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) :=
                    mul_le_mul_of_nonneg_left hC3 (div_nonneg (Nat.cast_nonneg _) (by positivity))
                _ = (I₁ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    (((Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₃) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃) : ℚ))) := by ring
                _ ≤ (I₁ : ℚ) * 1 := mul_le_mul_of_nonneg_left hfrac_le1 (Nat.cast_nonneg _)
                _ = (I₁ : ℚ) := mul_one _
            exact hRQ_le.trans hI_ge_I1
      · -- `C₁ ∩ C₃ = ∅`:
        by_cases h23 : (C₂ ∩ C₃).Nonempty
        · by_cases h24 : (C₂ ∩ C₄).Nonempty
          · -- `C₁∩C₃ = ∅`, `C₂∩C₃, C₂∩C₄ ≠ ∅`: covers patterns (ii) and (iv) simultaneously! `R_Q ≤ I₂ * |Q₂⊓Q₃⊓Q₄| < I₂ * I₃`!
            have hgt := hStep0_I3_2 hQ2 hQ3 hQ4 h23 h24 h34
            have h13_bot : Qof (G₁ ⊓ G₃) = ⊥ := (hQ_pair G₁ G₃ hQ1 hQ3).2 h13
            have h123_bot : Qof (G₁ ⊓ G₂ ⊓ G₃) = ⊥ := (hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 (fun ⟨x, ⟨hx1, _⟩, hx3⟩ => h13 ⟨x, hx1, hx3⟩)
            have hRQ_le : R_Q ≤ (I₂ : ℚ) * (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
              rw [hRQ_fac, h34_bot, h13_bot, h123_bot, Subgroup.card_bot, Nat.cast_one, mul_one, one_mul, div_one]
              have h23_le : (Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℚ) ≤ Nat.card ↥(Q₂ ⊓ Q₃) := by exact_mod_cast hQ_le_inf G₂ G₃
              have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by
                have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
                have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₄ := inf_ab_ac Q₁ Q₂ Q₄
                rwa [heq] at this
              have hprod2 : Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
                have := hcard_pair_le (Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ inf_le_left inf_le_left
                have heq : (Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₂ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₂ Q₃ Q₄
                rwa [heq] at this
              have hstep := mul_le_mul_of_nonneg_left (mul_le_mul h23_le hC4
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
                (div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ (Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂))
              have hcomb : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                  ((Nat.card ↥(Q₂ ⊓ Q₃) : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) ≤
                  Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
                have hden_pos : (0 : ℚ) < (Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) :=
                  mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos)
                have heq : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Q₂ ⊓ Q₃) : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) =
                    ((Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄) * (Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄)) : ℕ) : ℚ) /
                    ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) := by push_cast; ring
                rw [heq, div_le_iff₀ hden_pos]
                have hnat : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄) * (Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄)) ≤
                    Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) := by
                  calc _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) * (Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                        Nat.mul_le_mul hprod1 hprod2
                    _ = _ := by ring
                exact_mod_cast hnat
              calc _ = ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Qof (G₂ ⊓ G₃)) : ℚ) *
                     (((Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) / (Nat.card ↥(Qof (G₁ ⊓ G₂ ⊓ G₄)) : ℚ))) := by ring
                _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Q₂ ⊓ Q₃) : ℚ) *
                     ((I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)))) := hstep
                _ = (I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                    ((Nat.card ↥(Q₂ ⊓ Q₃) : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)))) := by ring
                _ ≤ (I₂ : ℚ) * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)
            have hI_b : (I₂ : ℚ) * (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ ((I₁ * I₂ * I₃ * I₄ : ℕ) : ℚ) := by
              have hnat : I₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) ≤ I₁ * I₂ * I₃ * I₄ := by
                calc I₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) ≤ I₂ * I₃ := Nat.mul_le_mul_left _ (hgt.le.trans hI3a_le)
                  _ ≤ (I₁ * I₂) * I₃ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hI1_pos)
                  _ ≤ I₁ * I₂ * I₃ * I₄ := Nat.le_mul_of_pos_right _ hI4_pos
              exact_mod_cast hnat
            exact hRQ_le.trans hI_b
          · -- `C₁∩C₃ = ∅`, `C₂∩C₄ = ∅`: either `C₁∩C₄ ≠ ∅` (pattern (iii)) or `C₁∩C₄ = ∅` (trivial `R_Q ≤ 1`)!
            by_cases h14 : (C₁ ∩ C₄).Nonempty
            · -- Pattern (iii): `C₁∩C₃ = ∅`, `C₂∩C₄ = ∅`, `C₁∩C₄, C₂∩C₃ ≠ ∅`!
              obtain ⟨x₀, hx₀1, hx₀2⟩ := h12
              rcases h14 with ⟨u, hu1, hu4⟩
              rcases h23 with ⟨v, hv2, hv3⟩
              have hu_N1 : u - x₀ ∈ N₁ := (hCof_eq_coset G₁ x₀ hx₀1 hQ1 u).mp hu1
              have hv_N2 : v - x₀ ∈ N₂ := (hCof_eq_coset G₂ x₀ hx₀2 hQ2 v).mp hv2
              have huv_M : u - v ∈ M := by
                have : u - v = (u - x₀) - (v - x₀) := by abel
                rw [this]; exact M.sub_mem (AddSubgroup.mem_sup_left hu_N1) (AddSubgroup.mem_sup_right hv_N2)
              have huv_not : u - v ∉ N₃ ⊔ N₄ := by
                intro hmem
                rcases AddSubgroup.mem_sup.mp hmem with ⟨a₃, ha₃, a₄, ha₄, hab⟩
                have h1 : (v + a₃) - v ∈ N₃ := by
                  have heq : (v + a₃) - v = a₃ := by abel
                  rw [heq]; exact ha₃
                have h2 : (v + a₃) - u ∈ N₄ := by
                  have heq : (v + a₃) - u = -a₄ := by
                    calc (v + a₃) - u = a₃ - (u - v) := by abel
                      _ = a₃ - (a₃ + a₄) := by rw [← hab]
                      _ = -a₄ := by abel
                  rw [heq]; exact N₄.neg_mem ha₄
                exact h34 ⟨v + a₃, (hCof_eq_coset G₃ v hv3 hQ3 _).mpr h1, (hCof_eq_coset G₄ u hu4 hQ4 _).mpr h2⟩
              have hlt : M ⊓ (N₃ ⊔ N₄) < M := lt_of_le_of_ne inf_le_left (fun heq => huv_not (heq ▸ huv_M |>.2))
              have hgt : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) < I₃a :=
                hsubquot_gt (Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) (M ⊓ (N₃ ⊔ N₄)) M hlt
                  (fun k hk x ⟨hxM, hx34⟩ => ⟨by
                    rcases AddSubgroup.mem_sup.mp hxM with ⟨a, ha1, b, hb2, rfl⟩
                    rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 a ha1))
                      (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 b hb2)),
                    by rcases AddSubgroup.mem_sup.mp hx34 with ⟨a, ha3, b, hb4, rfl⟩
                       rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₃ k hk.1.2 a ha3))
                         (AddSubgroup.mem_sup_right (hNof_inv G₄ k hk.2 b hb4))⟩)
                  (fun k hk x hxM => by
                    rcases AddSubgroup.mem_sup.mp hxM with ⟨a, ha1, b, hb2, rfl⟩
                    rw [smul_add]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hNof_inv G₁ k hk.1.1.1 a ha1))
                      (AddSubgroup.mem_sup_right (hNof_inv G₂ k hk.1.1.2 b hb2)))
              have h13_bot : Qof (G₁ ⊓ G₃) = ⊥ := (hQ_pair G₁ G₃ hQ1 hQ3).2 h13
              have h24_bot : Qof (G₂ ⊓ G₄) = ⊥ := (hQ_pair G₂ G₄ hQ2 hQ4).2 h24
              have h123_bot : Qof (G₁ ⊓ G₂ ⊓ G₃) = ⊥ := (hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 (fun ⟨x, ⟨hx1, _⟩, hx3⟩ => h13 ⟨x, hx1, hx3⟩)
              have h124_bot : Qof (G₁ ⊓ G₂ ⊓ G₄) = ⊥ := (hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 (fun ⟨x, ⟨_, hx2⟩, hx4⟩ => h24 ⟨x, hx2, hx4⟩)
              have hRQ_le : R_Q ≤ (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
                dsimp only [R_Q]
                rw [(hQ_pair G₁ G₂ hQ1 hQ2).1 ⟨x₀, hx₀1, hx₀2⟩, h34_bot, h13_bot, h24_bot, h123_bot, h124_bot, Subgroup.card_bot]
                simp only [mul_one, one_mul, Nat.cast_mul, Nat.cast_one]
                rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))]
                have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by
                  have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
                  have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₄ := inf_ab_ac Q₁ Q₂ Q₄
                  rwa [heq] at this
                have hprod2 : Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₃) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) := by
                  have := hcard_pair_le (Q₁ ⊓ Q₂ ⊓ Q₄) (Q₂ ⊓ Q₃) Q₂ (inf_le_left.trans inf_le_right) inf_le_left
                  have heq : (Q₁ ⊓ Q₂ ⊓ Q₄) ⊓ (Q₂ ⊓ Q₃) = Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄ := by rw [inf_abc_bd Q₁ Q₂ Q₄ Q₃, inf_right_comm]
                  rwa [heq] at this
                have hnat : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) ≤
                    Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂) := by
                  have hpos124 : 0 < Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := Nat.card_pos
                  apply Nat.le_of_mul_le_mul_right _ hpos124
                  calc Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)
                      = (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Qof (G₁ ⊓ G₄))) * (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) * Nat.card ↥(Qof (G₂ ⊓ G₃))) := by ring
                    _ ≤ (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄)) * (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₃)) :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left _ (hQ_le_inf G₁ G₄)) (Nat.mul_le_mul_left _ (hQ_le_inf G₂ G₃))
                    _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) * (Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                        Nat.mul_le_mul hprod1 hprod2
                    _ = Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by ring
                exact_mod_cast hnat
              exact hRQ_le.trans ((by exact_mod_cast (hgt.le.trans hI3a_le) : (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ (I₃ : ℚ)).trans hI_ge_I3)
            · -- `C₁∩C₃ = ∅, C₁∩C₄ = ∅, C₂∩C₄ = ∅` ⇒ `R_Q = |Q₁⊓Q₂|*|Qof23|/(|Q₁|*|Q₂|) ≤ 1`!
              have h13_bot : Qof (G₁ ⊓ G₃) = ⊥ := (hQ_pair G₁ G₃ hQ1 hQ3).2 h13
              have h14_bot : Qof (G₁ ⊓ G₄) = ⊥ := (hQ_pair G₁ G₄ hQ1 hQ4).2 h14
              have h24_bot : Qof (G₂ ⊓ G₄) = ⊥ := (hQ_pair G₂ G₄ hQ2 hQ4).2 h24
              have h123_bot : Qof (G₁ ⊓ G₂ ⊓ G₃) = ⊥ := (hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 (fun ⟨x, ⟨hx1, _⟩, hx3⟩ => h13 ⟨x, hx1, hx3⟩)
              have h124_bot : Qof (G₁ ⊓ G₂ ⊓ G₄) = ⊥ := (hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 (fun ⟨x, ⟨hx1, _⟩, hx4⟩ => h14 ⟨x, hx1, hx4⟩)
              have hle1 : R_Q ≤ 1 := by
                dsimp only [R_Q]
                rw [(hQ_pair G₁ G₂ hQ1 hQ2).1 h12, h34_bot, h13_bot, h14_bot, h24_bot, h123_bot, h124_bot, Subgroup.card_bot]
                simp only [mul_one, one_mul]
                rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
                exact_mod_cast Nat.mul_le_mul (Subgroup.card_le_of_le inf_le_left)
                  ((hQ_le_inf G₂ G₃).trans (Subgroup.card_le_of_le inf_le_left))
              exact hle1.trans hI_ge_1
        · -- Pattern (i): `C₁∩C₃ = ∅`, `C₂∩C₃ = ∅` ⇒ `R_Q ≤ I₂ * 1 ≤ I₁*I₂*I₃*I₄`!
          have h13_bot : Qof (G₁ ⊓ G₃) = ⊥ := (hQ_pair G₁ G₃ hQ1 hQ3).2 h13
          have h23_bot : Qof (G₂ ⊓ G₃) = ⊥ := (hQ_pair G₂ G₃ hQ2 hQ3).2 h23
          have h123_bot : Qof (G₁ ⊓ G₂ ⊓ G₃) = ⊥ := (hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 (fun ⟨x, ⟨hx1, _⟩, hx3⟩ => h13 ⟨x, hx1, hx3⟩)
          have hRQ_le : R_Q ≤ (I₂ : ℚ) := by
            rw [hRQ_fac, h34_bot, h13_bot, h23_bot, h123_bot, Subgroup.card_bot]
            simp only [Nat.cast_one, mul_one, one_mul, div_one]
            have hprod1 : Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by
              have := hcard_pair_le (Q₁ ⊓ Q₂) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
              have heq : (Q₁ ⊓ Q₂) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₄ := inf_ab_ac Q₁ Q₂ Q₄
              rwa [heq] at this
            have h24_le : Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ := Subgroup.card_le_of_le inf_le_left
            have hfrac_le1 : ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ)) ≤ 1 := by
              rw [div_mul_div_comm, div_le_one (mul_pos (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)) (Nat.cast_pos.mpr Nat.card_pos))]
              have : Nat.card ↥(Q₁ ⊓ Q₂) * (Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄)) ≤
                  Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) := by
                calc _ = (Nat.card ↥(Q₁ ⊓ Q₂) * Nat.card ↥(Q₁ ⊓ Q₄)) * Nat.card ↥(Q₂ ⊓ Q₄) := by ring
                  _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄)) * Nat.card ↥Q₂ := Nat.mul_le_mul hprod1 h24_le
                  _ = _ := by ring
              exact_mod_cast this
            calc _ ≤ ((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                  ((I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) :=
                  mul_le_mul_of_nonneg_left hC4 (div_nonneg (Nat.cast_nonneg _) (by positivity))
              _ = (I₂ : ℚ) * (((Nat.card ↥(Q₁ ⊓ Q₂) : ℚ) / ((Nat.card ↥Q₁ : ℚ) * Nat.card ↥Q₂)) *
                  (((Nat.card ↥(Q₁ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₄) : ℕ) : ℚ) / (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₄) : ℚ))) := by ring
              _ ≤ (I₂ : ℚ) * 1 := mul_le_mul_of_nonneg_left hfrac_le1 (Nat.cast_nonneg _)
              _ = (I₂ : ℚ) := mul_one _
          exact hRQ_le.trans hI_ge_I2
  · -- CASE II: `¬ (C₁ ∩ C₂).Nonempty`, so `|Qof(G₁⊓G₂)| = |Qof(G₁⊓G₂⊓G₃)| = |Qof(G₁⊓G₂⊓G₄)| = 1`!
    have h12_bot : Qof (G₁ ⊓ G₂) = ⊥ := (hQ_pair G₁ G₂ hQ1 hQ2).2 h12
    have h123_bot : Qof (G₁ ⊓ G₂ ⊓ G₃) = ⊥ := (hQ_triple G₁ G₂ G₃ hQ1 hQ2 hQ3).2 (fun ⟨x, ⟨hx1, hx2⟩, _⟩ => h12 ⟨x, hx1, hx2⟩)
    have h124_bot : Qof (G₁ ⊓ G₂ ⊓ G₄) = ⊥ := (hQ_triple G₁ G₂ G₄ hQ1 hQ2 hQ4).2 (fun ⟨x, ⟨hx1, hx2⟩, _⟩ => h12 ⟨x, hx1, hx2⟩)
    have hRQ_II : R_Q = ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
        Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
        ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) := by
      dsimp only [R_Q]
      rw [h12_bot, h123_bot, h124_bot, Subgroup.card_bot]
      simp [Nat.cast_mul]
    rw [hRQ_II]
    by_cases hall : (C₁ ∩ C₃).Nonempty ∧ (C₁ ∩ C₄).Nonempty ∧ (C₂ ∩ C₃).Nonempty ∧ (C₂ ∩ C₄).Nonempty
    · -- All four `(Cᵢ ∩ Cⱼ)` nonempty:
      rcases hall with ⟨h13, h14, h23, h24⟩
      have hII_I3bI4 := hCaseII_I3bI4 hQ1 hQ2 hQ3 hQ4 h12 h13 h14 h23 h24
      have hprod1 : Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
        have := hcard_pair_le (Q₁ ⊓ Q₃) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
        have heq : (Q₁ ⊓ Q₃) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₁ Q₃ Q₄
        rwa [heq] at this
      have hprod2 : Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
        have := hcard_pair_le (Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ inf_le_left inf_le_left
        have heq : (Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₂ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₂ Q₃ Q₄
        rwa [heq] at this
      by_cases h34 : (C₃ ∩ C₄).Nonempty
      · -- SUBCASE II.A: `R_Q ≤ |Q₁⊓Q₃⊓Q₄|*|Q₂⊓Q₃⊓Q₄| / |Q₃⊓Q₄| ≤ |Q₁⊓Q₂⊓Q₃⊓Q₄| < I₃b * I₄ ≤ I₃ * I₄`!
        rw [(hQ_pair G₃ G₄ hQ3 hQ4).1 h34]
        have hprod34 : Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) ≤
            Nat.card ↥(Q₃ ⊓ Q₄) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) := by
          have := hcard_pair_le (Q₁ ⊓ Q₃ ⊓ Q₄) (Q₂ ⊓ Q₃ ⊓ Q₄) (Q₃ ⊓ Q₄)
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          have heq : (Q₁ ⊓ Q₃ ⊓ Q₄) ⊓ (Q₂ ⊓ Q₃ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄ := inf_acd_bcd Q₁ Q₂ Q₃ Q₄
          rwa [heq] at this
        have hRQ_le : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
            Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄) : ℕ) : ℚ) ≤
            (Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos))]
          have hnat : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
              Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤
              Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄)) := by
            calc Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
                  Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))
                = (Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄))) *
                  (Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))) := by ring
              _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄)) * (Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                  Nat.mul_le_mul ((Nat.mul_le_mul (hQ_le_inf G₁ G₃) (hQ_le_inf G₁ G₄)).trans hprod1)
                    ((Nat.mul_le_mul (hQ_le_inf G₂ G₃) (hQ_le_inf G₂ G₄)).trans hprod2)
              _ = Nat.card ↥Q₁ * Nat.card ↥Q₂ * (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄)) := by ring
              _ ≤ Nat.card ↥Q₁ * Nat.card ↥Q₂ * (Nat.card ↥(Q₃ ⊓ Q₄) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                  Nat.mul_le_mul_left _ hprod34
              _ = Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄)) := by ring
          exact_mod_cast hnat
        have hI3bI4_le : I₃b * I₄ ≤ I₁ * I₂ * I₃ * I₄ := by
          have hI3a_pos : 0 < I₃a := by
            have hpos := hI3_pos; rw [hI3_fac] at hpos; exact Nat.pos_of_mul_pos_right hpos
          calc I₃b * I₄ ≤ (I₃a * I₃b) * I₄ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hI3a_pos)
            _ = I₃ * I₄ := by rw [← hI3_fac]
            _ ≤ (I₁ * I₂ * I₃) * I₄ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (mul_pos hI1_pos hI2_pos))
        exact hRQ_le.trans (by exact_mod_cast (hII_I3bI4.le.trans hI3bI4_le))
      · -- SUBCASE II.B: `¬ (C₃ ∩ C₄).Nonempty`: `R_Q ≤ |(Q₁⊓Q₃⊓Q₄) ⊔ (Q₂⊓Q₃⊓Q₄)| * |Q₁⊓Q₂⊓Q₃⊓Q₄| < I₃a * (I₃b * I₄) = I₃ * I₄`!
        have hFrob := hFrobSum_I3a hQ1 hQ2 hQ3 hQ4 h13 h14 h23 h24 h34
        rw [(hQ_pair G₃ G₄ hQ3 hQ4).2 h34, Subgroup.card_bot, mul_one]
        have hsup_eq : Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) =
            Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) := by
          have h := (card_sup_mul_card_inf_of_comm (Q₁ ⊓ Q₃ ⊓ Q₄) (Q₂ ⊓ Q₃ ⊓ Q₄)).symm
          have heq : (Q₁ ⊓ Q₃ ⊓ Q₄) ⊓ (Q₂ ⊓ Q₃ ⊓ Q₄) = Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄ := inf_acd_bcd Q₁ Q₂ Q₃ Q₄
          rwa [heq] at h
        have hRQ_le : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
            Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥Q₂ : ℕ) : ℚ) ≤
            ((Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) : ℕ) : ℚ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
          have hnat : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
              Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤
              Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) *
              (Nat.card ↥Q₁ * Nat.card ↥Q₂) := by
            calc Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
                  Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))
                = (Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄))) *
                  (Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))) := by ring
              _ ≤ (Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄)) * (Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄)) :=
                  Nat.mul_le_mul ((Nat.mul_le_mul (hQ_le_inf G₁ G₃) (hQ_le_inf G₁ G₄)).trans hprod1)
                    ((Nat.mul_le_mul (hQ_le_inf G₂ G₃) (hQ_le_inf G₂ G₄)).trans hprod2)
              _ = (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄)) * (Nat.card ↥Q₁ * Nat.card ↥Q₂) := by ring
              _ = Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) *
                  (Nat.card ↥Q₁ * Nat.card ↥Q₂) := by rw [hsup_eq]
          exact_mod_cast hnat
        have hI_prod : Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄) ≤
            I₁ * I₂ * I₃ * I₄ := by
          calc Nat.card ↥((Q₁ ⊓ Q₃ ⊓ Q₄) ⊔ (Q₂ ⊓ Q₃ ⊓ Q₄)) * Nat.card ↥(Q₁ ⊓ Q₂ ⊓ Q₃ ⊓ Q₄)
              ≤ I₃a * (I₃b * I₄) := Nat.mul_le_mul hFrob.le hII_I3bI4.le
            _ = (I₃a * I₃b) * I₄ := (mul_assoc _ _ _).symm
            _ = I₃ * I₄ := by rw [← hI3_fac]
            _ ≤ (I₁ * I₂ * I₃) * I₄ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (mul_pos hI1_pos hI2_pos))
        exact hRQ_le.trans (by exact_mod_cast hI_prod)
    · -- At least one of `C₁∩C₃, C₁∩C₄, C₂∩C₃, C₂∩C₄` is empty!
      -- Either `Qof(G₁⊓G₃) = ⊥ ∨ Qof(G₁⊓G₄) = ⊥` (so `|Qof13|*|Qof14| ≤ |Q₁|`, reducing to `|Qof23|*|Qof24|/(|Q₂|*|Qof34|)`)
      -- or `Qof(G₂⊓G₃) = ⊥ ∨ Qof(G₂⊓G₄) = ⊥` (so `|Qof23|*|Qof24| ≤ |Q₂|`, reducing to `|Qof13|*|Qof14|/(|Q₁|*|Qof34|)`)!
      have hor : (Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤ Nat.card ↥Q₁) ∨
          (Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤ Nat.card ↥Q₂) := by
        by_cases h13 : (C₁ ∩ C₃).Nonempty
        · by_cases h14 : (C₁ ∩ C₄).Nonempty
          · by_cases h23 : (C₂ ∩ C₃).Nonempty
            · have h24 : ¬ (C₂ ∩ C₄).Nonempty := fun h => hall ⟨h13, h14, h23, h⟩
              right; rw [(hQ_pair G₂ G₄ hQ2 hQ4).2 h24, Subgroup.card_bot, mul_one]
              exact (hQ_le_inf G₂ G₃).trans (Subgroup.card_le_of_le inf_le_left)
            · right; rw [(hQ_pair G₂ G₃ hQ2 hQ3).2 h23, Subgroup.card_bot, one_mul]
              exact (hQ_le_inf G₂ G₄).trans (Subgroup.card_le_of_le inf_le_left)
          · left; rw [(hQ_pair G₁ G₄ hQ1 hQ4).2 h14, Subgroup.card_bot, mul_one]
            exact (hQ_le_inf G₁ G₃).trans (Subgroup.card_le_of_le inf_le_left)
        · left; rw [(hQ_pair G₁ G₃ hQ1 hQ3).2 h13, Subgroup.card_bot, one_mul]
          exact (hQ_le_inf G₁ G₄).trans (Subgroup.card_le_of_le inf_le_left)
      rcases hor with hle1 | hle2
      · -- `R_Q ≤ |Qof23|*|Qof24| / (|Q₂|*|Qof34|)`: identical to Step 0 (`Q₁ = ⊥`)!
        have hstep : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
            Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤
            ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos))
            (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
          have hnat : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
              Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) *
              (Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) ≤
              Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) *
              (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by
            calc _ = (Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄))) *
                  (Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by ring
              _ ≤ Nat.card ↥Q₁ *
                  (Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) :=
                  Nat.mul_le_mul_right _ hle1
              _ = _ := by ring
          exact_mod_cast hnat
        refine hstep.trans ?_
        by_cases h234 : (C₂ ∩ C₃).Nonempty ∧ (C₂ ∩ C₄).Nonempty
        · rcases h234 with ⟨h23, h24⟩
          by_cases h34 : (C₃ ∩ C₄).Nonempty
          · rw [(hQ_pair G₃ G₄ hQ3 hQ4).1 h34]
            have hle : ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
                ((Nat.card ↥Q₂ * Nat.card ↥(Q₃ ⊓ Q₄) : ℕ) : ℚ) ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
              have h1 : Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
                have := hcard_pair_le (Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ inf_le_left inf_le_left
                have heq : (Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₂ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₂ Q₃ Q₄
                rwa [heq] at this
              exact_mod_cast (Nat.mul_le_mul (hQ_le_inf G₂ G₃) (hQ_le_inf G₂ G₄)).trans
                (h1.trans (Nat.mul_le_mul_left _ (Subgroup.card_le_of_le (inf_le_inf_right Q₄ inf_le_right))))
            exact hle.trans hI_ge_1
          · have hgt := hStep0_I3_2 hQ2 hQ3 hQ4 h23 h24 h34
            have hle : ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
                ((Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
              rw [div_le_iff₀ (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
              have h1 : Nat.card ↥(Q₂ ⊓ Q₃) * Nat.card ↥(Q₂ ⊓ Q₄) ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := by
                have := hcard_pair_le (Q₂ ⊓ Q₃) (Q₂ ⊓ Q₄) Q₂ inf_le_left inf_le_left
                have heq : (Q₂ ⊓ Q₃) ⊓ (Q₂ ⊓ Q₄) = Q₂ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₂ Q₃ Q₄
                rwa [heq] at this
              have hmul : Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) ≤
                  Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by
                calc _ ≤ Nat.card ↥Q₂ * Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) := (Nat.mul_le_mul (hQ_le_inf G₂ G₃) (hQ_le_inf G₂ G₄)).trans h1
                  _ = Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₂ * 1) := by ring
                  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Nat.card_pos)
              exact_mod_cast hmul
            exact hle.trans ((by exact_mod_cast (hgt.le.trans hI3a_le) : (Nat.card ↥(Q₂ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ (I₃ : ℚ)).trans hI_ge_I3)
        · have hle : ((Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
              ((Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
            by_cases h23 : (C₂ ∩ C₃).Nonempty
            · have h24 : ¬ (C₂ ∩ C₄).Nonempty := fun h => h234 ⟨h23, h⟩
              rw [(hQ_pair G₂ G₄ hQ2 hQ4).2 h24, Subgroup.card_bot, mul_one]
              exact_mod_cast ((hQ_le_inf G₂ G₃).trans (Subgroup.card_le_of_le inf_le_left)).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
            · rw [(hQ_pair G₂ G₃ hQ2 hQ3).2 h23, Subgroup.card_bot, one_mul]
              exact_mod_cast ((hQ_le_inf G₂ G₄).trans (Subgroup.card_le_of_le inf_le_left)).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
          exact hle.trans hI_ge_1
      · -- `R_Q ≤ |Qof13|*|Qof14| / (|Q₁|*|Qof34|)`: identical to Step 0 (`Q₂ = ⊥`)!
        have hstep : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
            Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤
            ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
            ((Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (mul_pos (mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos))
            (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
          have hnat : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
              Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄)) *
              (Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄))) ≤
              Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) *
              (Nat.card ↥Q₁ * Nat.card ↥Q₂ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by
            calc _ = (Nat.card ↥(Qof (G₂ ⊓ G₃)) * Nat.card ↥(Qof (G₂ ⊓ G₄))) *
                  (Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by ring
              _ ≤ Nat.card ↥Q₂ *
                  (Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) * Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄))) :=
                  Nat.mul_le_mul_right _ hle2
              _ = _ := by ring
          exact_mod_cast hnat
        refine hstep.trans ?_
        by_cases h134 : (C₁ ∩ C₃).Nonempty ∧ (C₁ ∩ C₄).Nonempty
        · rcases h134 with ⟨h13, h14⟩
          by_cases h34 : (C₃ ∩ C₄).Nonempty
          · rw [(hQ_pair G₃ G₄ hQ3 hQ4).1 h34]
            have hle : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
                ((Nat.card ↥Q₁ * Nat.card ↥(Q₃ ⊓ Q₄) : ℕ) : ℚ) ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
              have h1 : Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
                have := hcard_pair_le (Q₁ ⊓ Q₃) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
                have heq : (Q₁ ⊓ Q₃) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₁ Q₃ Q₄
                rwa [heq] at this
              exact_mod_cast (Nat.mul_le_mul (hQ_le_inf G₁ G₃) (hQ_le_inf G₁ G₄)).trans
                (h1.trans (Nat.mul_le_mul_left _ (Subgroup.card_le_of_le (inf_le_inf_right Q₄ inf_le_right))))
            exact hle.trans hI_ge_1
          · have hgt := hStep0_I3_1 hQ1 hQ3 hQ4 h13 h14 h34
            have hle : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
                ((Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) := by
              rw [div_le_iff₀ (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
              have h1 : Nat.card ↥(Q₁ ⊓ Q₃) * Nat.card ↥(Q₁ ⊓ Q₄) ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := by
                have := hcard_pair_le (Q₁ ⊓ Q₃) (Q₁ ⊓ Q₄) Q₁ inf_le_left inf_le_left
                have heq : (Q₁ ⊓ Q₃) ⊓ (Q₁ ⊓ Q₄) = Q₁ ⊓ Q₃ ⊓ Q₄ := inf_ab_ac Q₁ Q₃ Q₄
                rwa [heq] at this
              have hmul : Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) ≤
                  Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄))) := by
                calc _ ≤ Nat.card ↥Q₁ * Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) := (Nat.mul_le_mul (hQ_le_inf G₁ G₃) (hQ_le_inf G₁ G₄)).trans h1
                  _ = Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) * (Nat.card ↥Q₁ * 1) := by ring
                  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Nat.card_pos)
              exact_mod_cast hmul
            exact hle.trans ((by exact_mod_cast (hgt.le.trans hI3a_le) : (Nat.card ↥(Q₁ ⊓ Q₃ ⊓ Q₄) : ℚ) ≤ (I₃ : ℚ)).trans hI_ge_I3)
        · have hle : ((Nat.card ↥(Qof (G₁ ⊓ G₃)) * Nat.card ↥(Qof (G₁ ⊓ G₄)) : ℕ) : ℚ) /
              ((Nat.card ↥Q₁ * Nat.card ↥(Qof (G₃ ⊓ G₄)) : ℕ) : ℚ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr (mul_pos Nat.card_pos Nat.card_pos))]
            by_cases h13 : (C₁ ∩ C₃).Nonempty
            · have h14 : ¬ (C₁ ∩ C₄).Nonempty := fun h => h134 ⟨h13, h⟩
              rw [(hQ_pair G₁ G₄ hQ1 hQ4).2 h14, Subgroup.card_bot, mul_one]
              exact_mod_cast ((hQ_le_inf G₁ G₃).trans (Subgroup.card_le_of_le inf_le_left)).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
            · rw [(hQ_pair G₁ G₃ hQ1 hQ3).2 h13, Subgroup.card_bot, one_mul]
              exact_mod_cast ((hQ_le_inf G₁ G₄).trans (Subgroup.card_le_of_le inf_le_left)).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
          exact hle.trans hI_ge_1

end Theorem4

end InfoTheory.PaperProofs.IngletonOddOrderGroups
