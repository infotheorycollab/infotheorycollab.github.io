import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.Prelim

/-!
# Theorem 6 (`thm:central-profile`): Exact Central-Prime Quotient Profile

For any minimal violator `G` with offender `(G₁, G₂, G₃, G₄)`:
- **(a)** `Gᵢ ∩ Z(G) = 1` for all `i`, and `Gᵢ Gⱼ ∩ Z(G) = 1` for all five active pairs.
- **(b)** For every central subgroup `N ≤ Z(G)` of prime order `p`, projecting to `G ⧸ N`
  preserves the orders of all five active pair intersections and `G₁₂₃, G₁₂₄`, multiplies
  `|G₃₄|` by `p`, and divides the Ingleton ratio by `p` (with `R / p ≤ 1`).
- **(c)** `1 < R ≤ p` for every prime `p ∣ |Z(G)|`; if `G` is a `p`-group, then `R = p`.
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped Pointwise

section CentralProfile

variable {G : Type*} [Group G] [Finite G]

/-- Any subgroup of `Z(G)` is normal in `G`. -/
theorem normal_of_le_center {N : Subgroup G} (hN : N ≤ Subgroup.center G) : N.Normal := by
  constructor
  intro n hn g
  have hcomm := Subgroup.mem_center_iff.mp (hN hn) g
  have : g * n * g⁻¹ = n := by
    calc g * n * g⁻¹ = (n * g) * g⁻¹ := by rw [hcomm]
      _ = n := by group
  rwa [this]

/-- Lift-difference subgroup `S(A, B, N) = {n ∈ N | ∃ a ∈ A, ∃ b ∈ B, n = a * b⁻¹}` when
    `N ≤ Z(G)`: this is a subgroup of `N` (since `N` is central!). -/
def centralLiftDiff (A B N : Subgroup G) (hN : N ≤ Subgroup.center G) : Subgroup G where
  carrier := {n | n ∈ N ∧ ∃ a ∈ A, ∃ b ∈ B, n = a * b⁻¹}
  one_mem' := ⟨N.one_mem, 1, A.one_mem, 1, B.one_mem, by simp⟩
  mul_mem' := by
    rintro n₁ n₂ ⟨hn₁, a₁, ha₁, b₁, hb₁, rfl⟩ ⟨hn₂, a₂, ha₂, b₂, hb₂, rfl⟩
    refine ⟨N.mul_mem hn₁ hn₂, a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
    have hcomm := Subgroup.mem_center_iff.mp (hN hn₂) a₁
    have hcomm' := Subgroup.mem_center_iff.mp (hN hn₂) b₁⁻¹
    -- (a₁ * b₁⁻¹) * (a₂ * b₂⁻¹) = a₁ * (a₂ * b₂⁻¹) * b₁⁻¹ = (a₁ * a₂) * (b₁ * b₂)⁻¹
    calc a₁ * b₁⁻¹ * (a₂ * b₂⁻¹)
        = a₁ * (b₁⁻¹ * (a₂ * b₂⁻¹)) := by group
      _ = a₁ * ((a₂ * b₂⁻¹) * b₁⁻¹) := by rw [← hcomm']
      _ = a₁ * a₂ * (b₁ * b₂)⁻¹ := by group
  inv_mem' := by
    rintro n ⟨hn, a, ha, b, hb, rfl⟩
    refine ⟨N.inv_mem hn, a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
    -- (a * b⁻¹)⁻¹ = b * a⁻¹; since it's central, b * a⁻¹ = a⁻¹ * (b * a⁻¹) * a = a⁻¹ * b
    calc (a * b⁻¹)⁻¹ = a⁻¹ * (a * (a * b⁻¹)⁻¹) := by group
      _ = a⁻¹ * ((a * b⁻¹)⁻¹ * a) := by rw [← Subgroup.mem_center_iff.mp (hN (N.inv_mem hn)) a]
      _ = a⁻¹ * (b⁻¹)⁻¹ := by group

/-- Order of `(N ⊔ A) ⊓ B` when `N ≤ Z(G)` and `N ⊓ A = ⊥`:
    `|(N ⊔ A) ⊓ B| = |centralLiftDiff A B N| * |A ⊓ B|`. -/
theorem card_sup_inf_eq_liftDiff {A B N : Subgroup G} (hN : N ≤ Subgroup.center G)
    (hNA : N ⊓ A = ⊥) :
    Nat.card ↥((N ⊔ A) ⊓ B) =
      Nat.card ↥(centralLiftDiff A B N hN) * Nat.card ↥(A ⊓ B) := by
  haveI : N.Normal := normal_of_le_center hN
  -- Map `φ : (N ⊔ A) ⊓ B →* centralLiftDiff A B N hN`: for `b = n * a ∈ (N ⊔ A) ⊓ B`,
  -- send `b` to `n⁻¹ = a * b⁻¹ ∈ centralLiftDiff A B N hN`.
  -- Wait: `n` is unique since `N ⊓ A = ⊥`!
  have hex : ∀ x : ↥((N ⊔ A) ⊓ B), ∃! n : ↥(centralLiftDiff A B N hN),
      ∃ a ∈ A, x.1 = n.1⁻¹ * a := by
    rintro ⟨b, hbNA, hbB⟩
    rcases (mem_sup_iff_mul_of_normal_left b).mp hbNA with ⟨n, hn, a, ha, rfl⟩
    have hmem : n⁻¹ ∈ centralLiftDiff A B N hN :=
      ⟨N.inv_mem hn, a, ha, n * a, hbB, by group⟩
    refine ⟨⟨n⁻¹, hmem⟩, ⟨a, ha, by simp⟩, ?_⟩
    rintro ⟨n', hn'⟩ ⟨a', ha', heq⟩
    dsimp only at heq
    apply Subtype.ext
    have hna : n' * n = a' * a⁻¹ := by
      calc n' * n = n' * (n * a) * a⁻¹ := by group
        _ = n' * (n'⁻¹ * a') * a⁻¹ := by rw [heq]
        _ = a' * a⁻¹ := by group
    have hbot : n' * n ∈ N ⊓ A := ⟨N.mul_mem hn'.1 hn, hna ▸ A.mul_mem ha' (A.inv_mem ha)⟩
    rw [hNA, Subgroup.mem_bot] at hbot
    exact eq_inv_of_mul_eq_one_left hbot
  classical
  let φfun : ↥((N ⊔ A) ⊓ B) → ↥(centralLiftDiff A B N hN) := fun x => (hex x).choose
  have hφ_spec : ∀ x, ∃ a ∈ A, x.1 = (φfun x).1⁻¹ * a := fun x => (hex x).choose_spec.1
  let φ : ↥((N ⊔ A) ⊓ B) →* ↥(centralLiftDiff A B N hN) :=
    { toFun := φfun
      map_one' := ((hex 1).choose_spec.2 1 ⟨1, A.one_mem, by simp⟩).symm
      map_mul' := fun x y => by
        obtain ⟨ax, hax, hx⟩ := hφ_spec x
        obtain ⟨ay, hay, hy⟩ := hφ_spec y
        refine ((hex (x * y)).choose_spec.2 (φfun x * φfun y) ?_).symm
        refine ⟨ax * ay, A.mul_mem hax hay, ?_⟩
        have hc := Subgroup.mem_center_iff.mp (hN (N.inv_mem (φfun y).2.1)) ax
        calc (x * y).1 = x.1 * y.1 := rfl
          _ = ((φfun x).1⁻¹ * ax) * ((φfun y).1⁻¹ * ay) := by rw [hx, hy]
          _ = (φfun x).1⁻¹ * (ax * (φfun y).1⁻¹) * ay := by group
          _ = (φfun x).1⁻¹ * ((φfun y).1⁻¹ * ax) * ay := by rw [← hc]
          _ = (φfun x * φfun y).1⁻¹ * (ax * ay) := by
              have hcomm2 := Subgroup.mem_center_iff.mp (hN (φfun y).2.1) (φfun x).1
              have hinv : ((φfun x).1 * (φfun y).1)⁻¹ = (φfun x).1⁻¹ * (φfun y).1⁻¹ := by
                rw [hcomm2, mul_inv_rev]
              change (φfun x).1⁻¹ * ((φfun y).1⁻¹ * ax) * ay =
                ((φfun x).1 * (φfun y).1)⁻¹ * (ax * ay)
              rw [hinv]; group }
  have hsurj : Function.Surjective φ := by
    rintro ⟨n, hn, a, ha, b, hb, rfl⟩
    have hbNA : b ∈ N ⊔ A := by
      rw [mem_sup_iff_mul_of_normal_left]
      exact ⟨(a * b⁻¹)⁻¹, N.inv_mem hn, a, ha, by group⟩
    refine ⟨⟨b, hbNA, hb⟩, ?_⟩
    exact ((hex ⟨b, hbNA, hb⟩).choose_spec.2 ⟨a * b⁻¹, hn, a, ha, b, hb, rfl⟩
      ⟨a, ha, by change b = (a * b⁻¹)⁻¹ * a; group⟩).symm
  have hker : Nat.card ↥φ.ker = Nat.card ↥(A ⊓ B) := by
    refine Nat.card_congr
      ⟨fun x => ⟨x.1.1, by
          obtain ⟨a, ha, hx⟩ := hφ_spec x.1
          have h1 : (φfun x.1).1 = 1 := Subtype.ext_iff.mp x.2
          rw [h1, inv_one, one_mul] at hx
          exact ⟨hx ▸ ha, x.1.2.2⟩⟩,
       fun y => ⟨⟨y.1, Subgroup.mem_sup_right y.2.1, y.2.2⟩, by
          change φfun ⟨y.1, Subgroup.mem_sup_right y.2.1, y.2.2⟩ = 1
          exact ((hex ⟨y.1, Subgroup.mem_sup_right y.2.1, y.2.2⟩).choose_spec.2 1
            ⟨y.1, y.2.1, by simp⟩).symm⟩, ?_, ?_⟩
    · intro ⟨⟨_, _⟩, _⟩; rfl
    · intro ⟨_, _⟩; rfl
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hq, hker]

/-- When `N ≤ Z(G)` has prime order `p` and `N ⊓ A = ⊥`, `|(N ⊔ A) ⊓ B|` is either `|A ⊓ B|`
    (if `centralLiftDiff A B N = ⊥`) or `p * |A ⊓ B|` (if `centralLiftDiff A B N = N`). -/
theorem card_sup_inf_of_prime_center {A B N : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hN : N ≤ Subgroup.center G) (hcardN : Nat.card ↥N = p) (hNA : N ⊓ A = ⊥) :
    (centralLiftDiff A B N hN = ⊥ ∧ Nat.card ↥((N ⊔ A) ⊓ B) = Nat.card ↥(A ⊓ B)) ∨
    (centralLiftDiff A B N hN = N ∧ Nat.card ↥((N ⊔ A) ⊓ B) = p * Nat.card ↥(A ⊓ B)) := by
  have hle : centralLiftDiff A B N hN ≤ N := fun x hx => hx.1
  have hdvd : Nat.card ↥(centralLiftDiff A B N hN) ∣ p :=
    hcardN ▸ Subgroup.card_dvd_of_le hle
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · left
    refine ⟨Subgroup.card_eq_one.mp h1, ?_⟩
    rw [card_sup_inf_eq_liftDiff hN hNA, h1, one_mul]
  · right
    have heq : centralLiftDiff A B N hN = N :=
      Subgroup.eq_of_le_of_card_ge hle (hcardN ▸ hp'.ge)
    refine ⟨heq, ?_⟩
    rw [card_sup_inf_eq_liftDiff hN hNA, hp']

/-- Symmetry: `centralLiftDiff A B N = centralLiftDiff B A N`. -/
theorem centralLiftDiff_comm (A B N : Subgroup G) (hN : N ≤ Subgroup.center G) :
    centralLiftDiff A B N hN = centralLiftDiff B A N hN := by
  ext n
  constructor
  · rintro ⟨hn, a, ha, b, hb, rfl⟩
    have hmem : (a * b⁻¹)⁻¹ ∈ centralLiftDiff B A N hN :=
      ⟨N.inv_mem hn, b, hb, a, ha, by group⟩
    simpa using (centralLiftDiff B A N hN).inv_mem hmem
  · rintro ⟨hn, b, hb, a, ha, rfl⟩
    have hmem : (b * a⁻¹)⁻¹ ∈ centralLiftDiff A B N hN :=
      ⟨N.inv_mem hn, a, ha, b, hb, by group⟩
    simpa using (centralLiftDiff A B N hN).inv_mem hmem

/-- Core prime-order central subgroup analysis for Theorem 6. -/
private theorem thm_central_profile_prime {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄)
    (N : Subgroup G) (p : ℕ) (hp : p.Prime) (hNZ : N ≤ Subgroup.center G)
    (hcardN : Nat.card ↥N = p) :
    centralLiftDiff G₁ G₂ N hNZ = ⊥ ∧
    centralLiftDiff G₁ G₃ N hNZ = ⊥ ∧
    centralLiftDiff G₁ G₄ N hNZ = ⊥ ∧
    centralLiftDiff G₂ G₃ N hNZ = ⊥ ∧
    centralLiftDiff G₂ G₄ N hNZ = ⊥ ∧
    centralLiftDiff G₃ G₄ N hNZ = N ∧
    ingletonRatio G₁ G₂ G₃ G₄ ≤ (p : ℚ) := by
  have hZ := lem_quotient_inf_center_eq_bot hmin hoff
  have hNnorm : N.Normal := normal_of_le_center hNZ
  have hNne : N ≠ ⊥ := by
    intro hbot; rw [hbot, Subgroup.card_bot] at hcardN; exact hp.ne_one hcardN.symm
  have hN1 : N ⊓ G₁ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₁ hNZ).trans (by rw [inf_comm, hZ.1]))
  have hN2 : N ⊓ G₂ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₂ hNZ).trans (by rw [inf_comm, hZ.2.1]))
  have hN3 : N ⊓ G₃ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₃ hNZ).trans (by rw [inf_comm, hZ.2.2.1]))
  have hN4 : N ⊓ G₄ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₄ hNZ).trans (by rw [inf_comm, hZ.2.2.2]))
  have hsat_N3 : ingletonRatio G₁ G₂ (N ⊔ G₃) G₄ ≤ 1 := by
    rw [ingletonRatio_le_one_iff]
    by_contra hnot
    exact hmin.2 N hNne (lem_quotient_violator hnot (Or.inr (Or.inr (Or.inl le_sup_left))))
  have hsat_N4 : ingletonRatio G₁ G₂ G₃ (N ⊔ G₄) ≤ 1 := by
    rw [ingletonRatio_le_one_iff]
    by_contra hnot
    exact hmin.2 N hNne (lem_quotient_violator hnot (Or.inr (Or.inr (Or.inr le_sup_left))))
  have hsat_N1 : ingletonRatio (N ⊔ G₁) G₂ G₃ G₄ ≤ 1 := by
    rw [ingletonRatio_le_one_iff]
    by_contra hnot
    exact hmin.2 N hNne (lem_quotient_violator hnot (Or.inl le_sup_left))
  have hRgt : 1 < ingletonRatio G₁ G₂ G₃ G₄ := (one_lt_ingletonRatio_iff _ _ _ _).mpr hoff
  have hR_lt_N3 : ingletonRatio G₁ G₂ (N ⊔ G₃) G₄ < ingletonRatio G₁ G₂ G₃ G₄ :=
    lt_of_le_of_lt hsat_N3 hRgt
  have hR_lt_N4 : ingletonRatio G₁ G₂ G₃ (N ⊔ G₄) < ingletonRatio G₁ G₂ G₃ G₄ :=
    lt_of_le_of_lt hsat_N4 hRgt
  have hstep3 : ∀ H₁ H₂ H₃ H₄ : Subgroup G,
      N ⊓ H₁ = ⊥ → N ⊓ H₂ = ⊥ → N ⊓ H₃ = ⊥ → N ⊓ H₄ = ⊥ →
      ingletonRatio H₁ H₂ (N ⊔ H₃) H₄ < ingletonRatio H₁ H₂ H₃ H₄ →
      centralLiftDiff H₁ H₃ N hNZ = ⊥ ∧ centralLiftDiff H₂ H₃ N hNZ = ⊥ ∧
      centralLiftDiff H₃ H₄ N hNZ = N := by
    intro H₁ H₂ H₃ H₄ h1 h2 h3 h4 hlt
    have hcomm13 : H₁ ⊓ (N ⊔ H₃) = (N ⊔ H₃) ⊓ H₁ := inf_comm _ _
    have hcomm23 : H₂ ⊓ (N ⊔ H₃) = (N ⊔ H₃) ⊓ H₂ := inf_comm _ _
    have hcomm123 : H₁ ⊓ H₂ ⊓ (N ⊔ H₃) = (N ⊔ H₃) ⊓ (H₁ ⊓ H₂) := inf_comm _ _
    have hmu_le1 : centralLiftDiff H₃ (H₁ ⊓ H₂) N hNZ ≤ centralLiftDiff H₃ H₁ N hNZ := by
      rintro n ⟨hn, a, ha, b, hb, rfl⟩; exact ⟨hn, a, ha, b, hb.1, rfl⟩
    have hmu_le2 : centralLiftDiff H₃ (H₁ ⊓ H₂) N hNZ ≤ centralLiftDiff H₃ H₂ N hNZ := by
      rintro n ⟨hn, a, ha, b, hb, rfl⟩; exact ⟨hn, a, ha, b, hb.2, rfl⟩
    rw [ingletonRatio_eq_div, ingletonRatio_eq_div,
      div_lt_div_iff₀ (by exact_mod_cast ingletonDen_pos H₁ H₂ (N ⊔ H₃) H₄)
        (by exact_mod_cast ingletonDen_pos H₁ H₂ H₃ H₄)] at hlt
    norm_cast at hlt
    unfold ingletonNum ingletonDen at hlt
    rw [hcomm13, hcomm23, hcomm123] at hlt
    have hlt' :
        Nat.card ↥((N ⊔ H₃) ⊓ H₁) * Nat.card ↥((N ⊔ H₃) ⊓ H₂) *
          Nat.card ↥(H₃ ⊓ H₄) * Nat.card ↥(H₁ ⊓ H₂ ⊓ H₃) <
        Nat.card ↥(H₁ ⊓ H₃) * Nat.card ↥(H₂ ⊓ H₃) *
          Nat.card ↥((N ⊔ H₃) ⊓ H₄) * Nat.card ↥((N ⊔ H₃) ⊓ (H₁ ⊓ H₂)) := by
      refine Nat.lt_of_mul_lt_mul_right (a := Nat.card ↥(H₁ ⊓ H₂) * Nat.card ↥(H₁ ⊓ H₄) *
        Nat.card ↥(H₂ ⊓ H₄) * Nat.card ↥H₁ * Nat.card ↥H₂ * Nat.card ↥(H₁ ⊓ H₂ ⊓ H₄)) ?_
      linarith
    have hpow_ex : ∀ {A B : Subgroup G}, N ⊓ A = ⊥ →
        ∃ d : ℕ, d ≤ 1 ∧ (d = 0 ↔ centralLiftDiff A B N hNZ = ⊥) ∧
          (d = 1 ↔ centralLiftDiff A B N hNZ = N) ∧
          Nat.card ↥((N ⊔ A) ⊓ B) = p ^ d * Nat.card ↥(A ⊓ B) := by
      intro A B hNA
      rcases card_sup_inf_of_prime_center (A := A) (B := B) hp hNZ hcardN hNA with ⟨e, hc⟩ | ⟨e, hc⟩
      · exact ⟨0, by omega, ⟨fun _ => e, fun _ => rfl⟩,
          ⟨fun h => by omega, fun h => absurd (e.symm.trans h) hNne.symm⟩, by simpa using hc⟩
      · exact ⟨1, by omega,
          ⟨fun h => by omega, fun h => absurd (e.symm.trans h) hNne⟩,
          ⟨fun _ => e, fun _ => rfl⟩, by simpa using hc⟩
    obtain ⟨d13, hd13_le, hd13_0, _, hc13⟩ := hpow_ex (A := H₃) (B := H₁) h3
    obtain ⟨d23, hd23_le, hd23_0, _, hc23⟩ := hpow_ex (A := H₃) (B := H₂) h3
    obtain ⟨d34, hd34_le, _, hd34_1, hc34⟩ := hpow_ex (A := H₃) (B := H₄) h3
    obtain ⟨d123, hd123_le, _, hd123_1, hc123⟩ := hpow_ex (A := H₃) (B := H₁ ⊓ H₂) h3
    rw [inf_comm H₃ H₁] at hc13
    rw [inf_comm H₃ H₂] at hc23
    rw [inf_comm H₃ (H₁ ⊓ H₂)] at hc123
    rw [hc13, hc23, hc34, hc123] at hlt'
    have hpow_lt : p ^ (d13 + d23) < p ^ (d34 + d123) := by
      refine Nat.lt_of_mul_lt_mul_right (a := Nat.card ↥(H₁ ⊓ H₃) * Nat.card ↥(H₂ ⊓ H₃) *
        Nat.card ↥(H₃ ⊓ H₄) * Nat.card ↥(H₁ ⊓ H₂ ⊓ H₃)) ?_
      have hl : p ^ (d13 + d23) * (Nat.card ↥(H₁ ⊓ H₃) * Nat.card ↥(H₂ ⊓ H₃) *
          Nat.card ↥(H₃ ⊓ H₄) * Nat.card ↥(H₁ ⊓ H₂ ⊓ H₃)) =
          p ^ d13 * Nat.card ↥(H₁ ⊓ H₃) * (p ^ d23 * Nat.card ↥(H₂ ⊓ H₃)) *
          Nat.card ↥(H₃ ⊓ H₄) * Nat.card ↥(H₁ ⊓ H₂ ⊓ H₃) := by rw [pow_add]; ring
      have hr : p ^ (d34 + d123) * (Nat.card ↥(H₁ ⊓ H₃) * Nat.card ↥(H₂ ⊓ H₃) *
          Nat.card ↥(H₃ ⊓ H₄) * Nat.card ↥(H₁ ⊓ H₂ ⊓ H₃)) =
          Nat.card ↥(H₁ ⊓ H₃) * Nat.card ↥(H₂ ⊓ H₃) * (p ^ d34 * Nat.card ↥(H₃ ⊓ H₄)) *
          (p ^ d123 * Nat.card ↥(H₁ ⊓ H₂ ⊓ H₃)) := by rw [pow_add]; ring
      rw [hl, hr]; exact hlt'
    have hexp_lt : d13 + d23 < d34 + d123 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
    have h123_le1 : d123 ≤ d13 := by
      by_contra hgt; push Not at hgt
      have h1' : d123 = 1 := by omega
      have h0' : d13 = 0 := by omega
      have hNle := hmu_le1
      rw [hd123_1.mp h1', hd13_0.mp h0'] at hNle
      exact hNne (le_bot_iff.mp hNle)
    have h123_le2 : d123 ≤ d23 := by
      by_contra hgt; push Not at hgt
      have h1' : d123 = 1 := by omega
      have h0' : d23 = 0 := by omega
      have hNle := hmu_le2
      rw [hd123_1.mp h1', hd23_0.mp h0'] at hNle
      exact hNne (le_bot_iff.mp hNle)
    have e13 : d13 = 0 := by omega
    have e23 : d23 = 0 := by omega
    have e34 : d34 = 1 := by omega
    rw [centralLiftDiff_comm H₁ H₃, centralLiftDiff_comm H₂ H₃]
    exact ⟨hd13_0.mp e13, hd23_0.mp e23, hd34_1.mp e34⟩
  have ⟨d13, d23, d34⟩ := hstep3 G₁ G₂ G₃ G₄ hN1 hN2 hN3 hN4 hR_lt_N3
  have ⟨d14, d24, _⟩ := hstep3 G₁ G₂ G₄ G₃ hN1 hN2 hN4 hN3 (by
    rw [ingletonRatio_swap34 G₁ G₂ G₃ (N ⊔ G₄), ingletonRatio_swap34 G₁ G₂ G₃ G₄]; exact hR_lt_N4)
  have hcard_NG1 : Nat.card ↥(N ⊔ G₁) = p * Nat.card ↥G₁ := by
    have := card_sup_mul_card_inf_of_normal_left N G₁
    rw [hN1, Subgroup.card_bot, mul_one, hcardN] at this
    exact this
  have hcard_NG1_3 : Nat.card ↥((N ⊔ G₁) ⊓ G₃) = Nat.card ↥(G₁ ⊓ G₃) := by
    rw [card_sup_inf_eq_liftDiff hNZ hN1, d13, Subgroup.card_bot, one_mul]
  have hcard_NG1_4 : Nat.card ↥((N ⊔ G₁) ⊓ G₄) = Nat.card ↥(G₁ ⊓ G₄) := by
    rw [card_sup_inf_eq_liftDiff hNZ hN1, d14, Subgroup.card_bot, one_mul]
  have hNG1_3_eq : (N ⊔ G₁) ⊓ G₃ = G₁ ⊓ G₃ :=
    (Subgroup.eq_of_le_of_card_ge (inf_le_inf_right G₃ le_sup_right) hcard_NG1_3.le).symm
  have hNG1_4_eq : (N ⊔ G₁) ⊓ G₄ = G₁ ⊓ G₄ :=
    (Subgroup.eq_of_le_of_card_ge (inf_le_inf_right G₄ le_sup_right) hcard_NG1_4.le).symm
  have hNG1_23 : (N ⊔ G₁) ⊓ G₂ ⊓ G₃ = G₁ ⊓ G₂ ⊓ G₃ := by
    calc (N ⊔ G₁) ⊓ G₂ ⊓ G₃ = ((N ⊔ G₁) ⊓ G₃) ⊓ G₂ := by ext x; simp only [Subgroup.mem_inf]; tauto
      _ = (G₁ ⊓ G₃) ⊓ G₂ := by rw [hNG1_3_eq]
      _ = G₁ ⊓ G₂ ⊓ G₃ := by ext x; simp only [Subgroup.mem_inf]; tauto
  have hNG1_24 : (N ⊔ G₁) ⊓ G₂ ⊓ G₄ = G₁ ⊓ G₂ ⊓ G₄ := by
    calc (N ⊔ G₁) ⊓ G₂ ⊓ G₄ = ((N ⊔ G₁) ⊓ G₄) ⊓ G₂ := by ext x; simp only [Subgroup.mem_inf]; tauto
      _ = (G₁ ⊓ G₄) ⊓ G₂ := by rw [hNG1_4_eq]
      _ = G₁ ⊓ G₂ ⊓ G₄ := by ext x; simp only [Subgroup.mem_inf]; tauto
  rcases card_sup_inf_of_prime_center (A := G₁) (B := G₂) hp hNZ hcardN hN1 with ⟨d12, hc12⟩ | ⟨d12, hc12⟩
  · have hrat : ingletonRatio (N ⊔ G₁) G₂ G₃ G₄ = ingletonRatio G₁ G₂ G₃ G₄ / (p : ℚ) := by
      unfold ingletonRatio
      rw [hc12, hcard_NG1_3, hcard_NG1_4, hcard_NG1, hNG1_23, hNG1_24]
      push_cast
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      ring
    have hRle : ingletonRatio G₁ G₂ G₃ G₄ ≤ (p : ℚ) := by
      rw [hrat, div_le_one (by exact_mod_cast hp.pos)] at hsat_N1
      exact hsat_N1
    exact ⟨d12, d13, d14, d23, d24, d34, hRle⟩
  · exfalso
    have hrat : ingletonRatio (N ⊔ G₁) G₂ G₃ G₄ = ingletonRatio G₁ G₂ G₃ G₄ := by
      unfold ingletonRatio
      rw [hc12, hcard_NG1_3, hcard_NG1_4, hcard_NG1, hNG1_23, hNG1_24]
      push_cast
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      calc ((p : ℚ) * Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
              Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)) /
            ((p : ℚ) * Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
              Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))
          = ((p : ℚ) * (Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
              Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄))) /
            ((p : ℚ) * (Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
              Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄))) := by ring
        _ = _ := mul_div_mul_left _ _ hp0
    linarith

/-- **Theorem 6 (`thm:central-profile`)**: Exact central-prime quotient profile for minimal violators. -/
theorem thm_central_profile {G₁ G₂ G₃ G₄ : Subgroup G}
    (hmin : IsMinimalViolator G) (hoff : IsIngletonOffender G₁ G₂ G₃ G₄) :
    -- (a) Gᵢ ∩ Z(G) = 1 and Gᵢ Gⱼ ∩ Z(G) = 1 for all 5 active pairs
    ((G₁ ⊓ Subgroup.center G = ⊥ ∧ G₂ ⊓ Subgroup.center G = ⊥ ∧
      G₃ ⊓ Subgroup.center G = ⊥ ∧ G₄ ⊓ Subgroup.center G = ⊥) ∧
     (centralLiftDiff G₁ G₂ (Subgroup.center G) le_rfl = ⊥ ∧
      centralLiftDiff G₁ G₃ (Subgroup.center G) le_rfl = ⊥ ∧
      centralLiftDiff G₁ G₄ (Subgroup.center G) le_rfl = ⊥ ∧
      centralLiftDiff G₂ G₃ (Subgroup.center G) le_rfl = ⊥ ∧
      centralLiftDiff G₂ G₄ (Subgroup.center G) le_rfl = ⊥)) ∧
    -- (b) For every prime-order central subgroup N ≤ Z(G) of order p:
    (∀ (N : Subgroup G) (p : ℕ), p.Prime → (hNZ : N ≤ Subgroup.center G) → Nat.card ↥N = p →
      letI : N.Normal := normal_of_le_center hNZ
      let π := QuotientGroup.mk' N
      Nat.card ↥(G₁.map π ⊓ G₂.map π) = Nat.card ↥(G₁ ⊓ G₂) ∧
      Nat.card ↥(G₁.map π ⊓ G₃.map π) = Nat.card ↥(G₁ ⊓ G₃) ∧
      Nat.card ↥(G₁.map π ⊓ G₄.map π) = Nat.card ↥(G₁ ⊓ G₄) ∧
      Nat.card ↥(G₂.map π ⊓ G₃.map π) = Nat.card ↥(G₂ ⊓ G₃) ∧
      Nat.card ↥(G₂.map π ⊓ G₄.map π) = Nat.card ↥(G₂ ⊓ G₄) ∧
      Nat.card ↥(G₁.map π ⊓ G₂.map π ⊓ G₃.map π) = Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) ∧
      Nat.card ↥(G₁.map π ⊓ G₂.map π ⊓ G₄.map π) = Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) ∧
      Nat.card ↥(G₃.map π ⊓ G₄.map π) = p * Nat.card ↥(G₃ ⊓ G₄) ∧
      ingletonRatio (G₁.map π) (G₂.map π) (G₃.map π) (G₄.map π) =
        ingletonRatio G₁ G₂ G₃ G₄ / (p : ℚ) ∧
      ingletonRatio G₁ G₂ G₃ G₄ / (p : ℚ) ≤ 1) ∧
    -- (c) 1 < R ≤ p for every prime p ∣ |Z(G)|; and if G is a p-group then R = p.
    (∀ p : ℕ, p.Prime → p ∣ Nat.card ↥(Subgroup.center G) →
      1 < ingletonRatio G₁ G₂ G₃ G₄ ∧ ingletonRatio G₁ G₂ G₃ G₄ ≤ (p : ℚ)) ∧
    (∀ p : ℕ, p.Prime → IsPGroup p G → ingletonRatio G₁ G₂ G₃ G₄ = (p : ℚ)) := by
  have hZ := lem_quotient_inf_center_eq_bot hmin hoff
  have hprime_N := thm_central_profile_prime hmin hoff
  -- Now assemble parts (a), (b), (c)!
  have hpart_a_pair : ∀ A B : Subgroup G,
      (∀ (N : Subgroup G) (p : ℕ), p.Prime → (hNZ : N ≤ Subgroup.center G) → Nat.card ↥N = p →
        centralLiftDiff A B N hNZ = ⊥) →
      centralLiftDiff A B (Subgroup.center G) le_rfl = ⊥ := by
    intro A B hAB
    by_contra hne
    have hgt : 1 < Nat.card ↥(centralLiftDiff A B (Subgroup.center G) le_rfl) := by
      have hpos : 0 < Nat.card ↥(centralLiftDiff A B (Subgroup.center G) le_rfl) := Nat.card_pos
      have hne1 : Nat.card ↥(centralLiftDiff A B (Subgroup.center G) le_rfl) ≠ 1 :=
        fun h1 => hne (Subgroup.card_eq_one.mp h1)
      omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fintype ↥(centralLiftDiff A B (Subgroup.center G) le_rfl) := Fintype.ofFinite _
    obtain ⟨⟨x, hx⟩, hord⟩ := exists_prime_orderOf_dvd_card
      (G := ↥(centralLiftDiff A B (Subgroup.center G) le_rfl)) p
      (by rwa [← Nat.card_eq_fintype_card])
    let N : Subgroup G := Subgroup.zpowers x
    have hNZ : N ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hx.1
    have hcardN : Nat.card ↥N = p := by
      rw [Nat.card_zpowers, ← hord]
      exact Subgroup.orderOf_coe (H := centralLiftDiff A B (Subgroup.center G) le_rfl) ⟨x, hx⟩
    have hbot := hAB N p hp hNZ hcardN
    have hxN : x ∈ centralLiftDiff A B N hNZ := ⟨Subgroup.mem_zpowers x, hx.2⟩
    rw [hbot, Subgroup.mem_bot] at hxN
    have hord1 : orderOf (⟨x, hx⟩ : ↥(centralLiftDiff A B (Subgroup.center G) le_rfl)) = 1 := by
      rw [orderOf_eq_one_iff]; exact Subtype.ext hxN
    rw [hord] at hord1
    exact hp.ne_one hord1
  refine ⟨⟨hZ, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hpart_a_pair G₁ G₂ (fun N p hp hNZ hcardN => (hprime_N N p hp hNZ hcardN).1)
  · exact hpart_a_pair G₁ G₃ (fun N p hp hNZ hcardN => (hprime_N N p hp hNZ hcardN).2.1)
  · exact hpart_a_pair G₁ G₄ (fun N p hp hNZ hcardN => (hprime_N N p hp hNZ hcardN).2.2.1)
  · exact hpart_a_pair G₂ G₃ (fun N p hp hNZ hcardN => (hprime_N N p hp hNZ hcardN).2.2.2.1)
  · exact hpart_a_pair G₂ G₄ (fun N p hp hNZ hcardN => (hprime_N N p hp hNZ hcardN).2.2.2.2.1)
  -- Part (b)
  · intro N p hp hNZ hcardN
    haveI hNnorm : N.Normal := normal_of_le_center hNZ
    let π := QuotientGroup.mk' N
    have ⟨d12, d13, d14, d23, d24, d34, hRle⟩ := hprime_N N p hp hNZ hcardN
    have hN1 : N ⊓ G₁ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₁ hNZ).trans (by rw [inf_comm, hZ.1]))
    have hN2 : N ⊓ G₂ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₂ hNZ).trans (by rw [inf_comm, hZ.2.1]))
    have hN3 : N ⊓ G₃ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₃ hNZ).trans (by rw [inf_comm, hZ.2.2.1]))
    have hN4 : N ⊓ G₄ = ⊥ := le_bot_iff.mp ((inf_le_inf_right G₄ hNZ).trans (by rw [inf_comm, hZ.2.2.2]))
    have hcomap_map : ∀ H : Subgroup G, (H.map π).comap π = N ⊔ H := fun H => by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
    have hcard_comap : ∀ K : Subgroup (G ⧸ N),
        Nat.card ↥(K.comap π) = Nat.card ↥N * Nat.card ↥K := by
      intro K
      let f : ↥(K.comap π) →* ↥K :=
        { toFun := fun x => ⟨π x.1, x.2⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
        exact ⟨⟨x, hy⟩, rfl⟩
      have hker : Nat.card ↥f.ker = Nat.card ↥N := by
        refine Nat.card_congr
          ⟨fun x => ⟨x.1.1, by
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
    have hcard_map_eq : ∀ H : Subgroup G, N ⊓ H = ⊥ → Nat.card ↥(H.map π) = Nat.card ↥H := by
      intro H hNH
      have h1 : Nat.card ↥(N ⊔ H) = Nat.card ↥N * Nat.card ↥(H.map π) := by
        rw [← hcomap_map H, hcard_comap]
      have h2 := card_sup_mul_card_inf_of_normal_left N H
      rw [hNH, Subgroup.card_bot, mul_one, h1] at h2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
    have hmap_inf : ∀ A B : Subgroup G, N ⊓ B = ⊥ →
        Nat.card ↥(A.map π ⊓ B.map π) = Nat.card ↥((N ⊔ A) ⊓ B) := by
      intro A B hNB
      have h1 : Nat.card ↥((N ⊔ A) ⊓ (N ⊔ B)) = Nat.card ↥N * Nat.card ↥(A.map π ⊓ B.map π) := by
        have : (A.map π ⊓ B.map π).comap π = (N ⊔ A) ⊓ (N ⊔ B) := by
          rw [Subgroup.comap_inf, hcomap_map, hcomap_map]
        rw [← this, hcard_comap]
      have hded : (N ⊔ A) ⊓ (N ⊔ B) = N ⊔ ((N ⊔ A) ⊓ B) := by
        rw [inf_comm, sup_inf_of_le_of_normal (le_sup_left : N ≤ N ⊔ A), inf_comm]
      have hinf_bot : N ⊓ ((N ⊔ A) ⊓ B) = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_left N inf_le_right).trans hNB.le)
      have h2 := card_sup_mul_card_inf_of_normal_left N ((N ⊔ A) ⊓ B)
      rw [hinf_bot, Subgroup.card_bot, mul_one, ← hded, h1] at h2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
    have hc12 : Nat.card ↥(G₁.map π ⊓ G₂.map π) = Nat.card ↥(G₁ ⊓ G₂) := by
      rw [hmap_inf G₁ G₂ hN2, card_sup_inf_eq_liftDiff hNZ hN1, d12, Subgroup.card_bot, one_mul]
    have hc13 : Nat.card ↥(G₁.map π ⊓ G₃.map π) = Nat.card ↥(G₁ ⊓ G₃) := by
      rw [hmap_inf G₁ G₃ hN3, card_sup_inf_eq_liftDiff hNZ hN1, d13, Subgroup.card_bot, one_mul]
    have hc14 : Nat.card ↥(G₁.map π ⊓ G₄.map π) = Nat.card ↥(G₁ ⊓ G₄) := by
      rw [hmap_inf G₁ G₄ hN4, card_sup_inf_eq_liftDiff hNZ hN1, d14, Subgroup.card_bot, one_mul]
    have hc23 : Nat.card ↥(G₂.map π ⊓ G₃.map π) = Nat.card ↥(G₂ ⊓ G₃) := by
      rw [hmap_inf G₂ G₃ hN3, card_sup_inf_eq_liftDiff hNZ hN2, d23, Subgroup.card_bot, one_mul]
    have hc24 : Nat.card ↥(G₂.map π ⊓ G₄.map π) = Nat.card ↥(G₂ ⊓ G₄) := by
      rw [hmap_inf G₂ G₄ hN4, card_sup_inf_eq_liftDiff hNZ hN2, d24, Subgroup.card_bot, one_mul]
    have hc34 : Nat.card ↥(G₃.map π ⊓ G₄.map π) = p * Nat.card ↥(G₃ ⊓ G₄) := by
      rw [hmap_inf G₃ G₄ hN4, card_sup_inf_eq_liftDiff hNZ hN3, d34, hcardN]
    have hNG1_2_eq : (N ⊔ G₁) ⊓ G₂ = G₁ ⊓ G₂ := by
      have hcard_eq : Nat.card ↥((N ⊔ G₁) ⊓ G₂) = Nat.card ↥(G₁ ⊓ G₂) := by
        rw [card_sup_inf_eq_liftDiff hNZ hN1, d12, Subgroup.card_bot, one_mul]
      exact (Subgroup.eq_of_le_of_card_ge (inf_le_inf_right G₂ le_sup_right) hcard_eq.le).symm
    have hmap_inf3 : ∀ H : Subgroup G, N ⊓ H = ⊥ → centralLiftDiff G₁ H N hNZ = ⊥ →
        Nat.card ↥(G₁.map π ⊓ G₂.map π ⊓ H.map π) = Nat.card ↥(G₁ ⊓ G₂ ⊓ H) := by
      intro H hNH d1H
      have hNG1_H_eq : (N ⊔ G₁) ⊓ H = G₁ ⊓ H := by
        have hcard_eq : Nat.card ↥((N ⊔ G₁) ⊓ H) = Nat.card ↥(G₁ ⊓ H) := by
          rw [card_sup_inf_eq_liftDiff hNZ hN1, d1H, Subgroup.card_bot, one_mul]
        exact (Subgroup.eq_of_le_of_card_ge (inf_le_inf_right H le_sup_right) hcard_eq.le).symm
      have h1 : Nat.card ↥((N ⊔ G₁) ⊓ (N ⊔ G₂) ⊓ (N ⊔ H)) =
          Nat.card ↥N * Nat.card ↥(G₁.map π ⊓ G₂.map π ⊓ H.map π) := by
        have : (G₁.map π ⊓ G₂.map π ⊓ H.map π).comap π = (N ⊔ G₁) ⊓ (N ⊔ G₂) ⊓ (N ⊔ H) := by
          rw [Subgroup.comap_inf, Subgroup.comap_inf, hcomap_map, hcomap_map, hcomap_map]
        rw [← this, hcard_comap]
      have hded1 : (N ⊔ G₁) ⊓ (N ⊔ G₂) = N ⊔ (G₁ ⊓ G₂) := by
        rw [inf_comm, sup_inf_of_le_of_normal (le_sup_left : N ≤ N ⊔ G₁), inf_comm, hNG1_2_eq]
      have hded2 : (N ⊔ (G₁ ⊓ G₂)) ⊓ (N ⊔ H) = N ⊔ ((N ⊔ (G₁ ⊓ G₂)) ⊓ H) := by
        rw [inf_comm, sup_inf_of_le_of_normal (le_sup_left : N ≤ N ⊔ (G₁ ⊓ G₂)), inf_comm]
      have hmid : (N ⊔ (G₁ ⊓ G₂)) ⊓ H = G₁ ⊓ G₂ ⊓ H := by
        apply le_antisymm
        · intro x ⟨hx1, hxH⟩
          have hxG1 : x ∈ (N ⊔ G₁) ⊓ H :=
            ⟨(sup_le_sup_left inf_le_left N) hx1, hxH⟩
          rw [hNG1_H_eq] at hxG1
          have hxG2 : x ∈ (N ⊔ G₁) ⊓ G₂ := by
            -- Actually x ∈ N ⊔ (G₁ ⊓ G₂) and x ∈ G₁ ⇒ x ∈ (N ⊔ (G₁ ⊓ G₂)) ⊓ G₁ = ...
            -- Even simpler: x = n * y with n ∈ N, y ∈ G₁ ⊓ G₂; since x ∈ G₁ and y ∈ G₁, n = x * y⁻¹ ∈ N ⊓ G₁ = ⊥!
            rcases (mem_sup_iff_mul_of_normal_left x).mp hx1 with ⟨n, hn, y, hy, rfl⟩
            have hnG1 : n ∈ N ⊓ G₁ := ⟨hn, by
              have : (n * y) * y⁻¹ ∈ G₁ := G₁.mul_mem hxG1.1 (G₁.inv_mem hy.1)
              simpa using this⟩
            rw [hN1, Subgroup.mem_bot] at hnG1
            rw [hnG1, one_mul]
            exact ⟨Subgroup.mem_sup_right hy.1, hy.2⟩
          rw [hNG1_2_eq] at hxG2
          exact ⟨hxG2, hxH⟩
        · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right
      have hinf_bot : N ⊓ (G₁ ⊓ G₂ ⊓ H) = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_left N inf_le_right).trans hNH.le)
      have h2 := card_sup_mul_card_inf_of_normal_left N (G₁ ⊓ G₂ ⊓ H)
      rw [hded1, hded2, hmid] at h1
      rw [hinf_bot, Subgroup.card_bot, mul_one, h1] at h2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
    have hc123 := hmap_inf3 G₃ hN3 d13
    have hc124 := hmap_inf3 G₄ hN4 d14
    have hc1 := hcard_map_eq G₁ hN1
    have hc2 := hcard_map_eq G₂ hN2
    have hrat : ingletonRatio (G₁.map π) (G₂.map π) (G₃.map π) (G₄.map π) =
        ingletonRatio G₁ G₂ G₃ G₄ / (p : ℚ) := by
      unfold ingletonRatio
      rw [hc12, hc13, hc14, hc23, hc24, hc1, hc2, hc34, hc123, hc124]
      push_cast
      ring
    have hle1 : ingletonRatio G₁ G₂ G₃ G₄ / (p : ℚ) ≤ 1 :=
      (div_le_one (by exact_mod_cast hp.pos)).mpr hRle
    exact ⟨hc12, hc13, hc14, hc23, hc24, hc123, hc124, hc34, hrat, hle1⟩
  -- Part (c)
  · intro p hp hdvd
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fintype ↥(Subgroup.center G) := Fintype.ofFinite _
    obtain ⟨⟨x, hx⟩, hord⟩ := exists_prime_orderOf_dvd_card (G := ↥(Subgroup.center G)) p
      (by rwa [← Nat.card_eq_fintype_card])
    let N : Subgroup G := Subgroup.zpowers x
    have hNZ : N ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hx
    have hcardN : Nat.card ↥N = p := by
      rw [Nat.card_zpowers, ← hord]
      exact Subgroup.orderOf_coe (H := Subgroup.center G) ⟨x, hx⟩
    exact ⟨(one_lt_ingletonRatio_iff _ _ _ _).mpr hoff,
      (hprime_N N p hp hNZ hcardN).2.2.2.2.2.2⟩
  · intro p hp hpg
    haveI : Fact p.Prime := ⟨hp⟩
    have hZnt : Subgroup.center G ≠ ⊥ := by
      have hnt : Nontrivial G := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        exact hoff (satisfiesGroupIngleton_of_le G₁ G₂ G₃ G₄ (fun x _ => by
          rw [Subsingleton.elim x 1]; exact G₂.one_mem))
      have hcnt : Nontrivial ↥(Subgroup.center G) := hpg.center_nontrivial
      intro hbot
      obtain ⟨a, b, hab⟩ := hcnt
      have ha : a.1 = 1 := Subgroup.mem_bot.mp (by rw [← hbot]; exact a.2)
      have hb : b.1 = 1 := Subgroup.mem_bot.mp (by rw [← hbot]; exact b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
    have hdvd : p ∣ Nat.card ↥(Subgroup.center G) := by
      have hpgZ : IsPGroup p ↥(Subgroup.center G) := hpg.to_subgroup (Subgroup.center G)
      obtain ⟨k, hk⟩ := hpgZ.exists_card_eq
      have hk0 : k ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hk
        exact hZnt (Subgroup.card_eq_one.mp hk)
      rw [hk]; exact dvd_pow_self p hk0
    haveI : Fintype ↥(Subgroup.center G) := Fintype.ofFinite _
    obtain ⟨⟨x, hx⟩, hord⟩ := exists_prime_orderOf_dvd_card (G := ↥(Subgroup.center G)) p
      (by rwa [← Nat.card_eq_fintype_card])
    let N : Subgroup G := Subgroup.zpowers x
    have hNZ : N ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hx
    have hcardN : Nat.card ↥N = p := by
      rw [Nat.card_zpowers, ← hord]
      exact Subgroup.orderOf_coe (H := Subgroup.center G) ⟨x, hx⟩
    have hRle : ingletonRatio G₁ G₂ G₃ G₄ ≤ (p : ℚ) := (hprime_N N p hp hNZ hcardN).2.2.2.2.2.2
    have hRgt : 1 < ingletonRatio G₁ G₂ G₃ G₄ := (one_lt_ingletonRatio_iff _ _ _ _).mpr hoff
    -- In a p-group, every subgroup has order a power of p, so R is a ratio of powers of p,
    -- hence p^a / p^b in (1, p], which forces R = p!
    have hpow : ∀ H : Subgroup G, ∃ k : ℕ, Nat.card ↥H = p ^ k := fun H =>
      (hpg.to_subgroup H).exists_card_eq
    obtain ⟨k12, h12⟩ := hpow (G₁ ⊓ G₂)
    obtain ⟨k13, h13⟩ := hpow (G₁ ⊓ G₃)
    obtain ⟨k14, h14⟩ := hpow (G₁ ⊓ G₄)
    obtain ⟨k23, h23⟩ := hpow (G₂ ⊓ G₃)
    obtain ⟨k24, h24⟩ := hpow (G₂ ⊓ G₄)
    obtain ⟨k1, h1⟩ := hpow G₁
    obtain ⟨k2, h2⟩ := hpow G₂
    obtain ⟨k34, h34⟩ := hpow (G₃ ⊓ G₄)
    obtain ⟨k123, h123⟩ := hpow (G₁ ⊓ G₂ ⊓ G₃)
    obtain ⟨k124, h124⟩ := hpow (G₁ ⊓ G₂ ⊓ G₄)
    have hnum : ingletonNum G₁ G₂ G₃ G₄ = p ^ (k12 + k13 + k14 + k23 + k24) := by
      unfold ingletonNum; rw [h12, h13, h14, h23, h24]; ring
    have hden : ingletonDen G₁ G₂ G₃ G₄ = p ^ (k1 + k2 + k34 + k123 + k124) := by
      unfold ingletonDen; rw [h1, h2, h34, h123, h124]; ring
    set a := k12 + k13 + k14 + k23 + k24
    set b := k1 + k2 + k34 + k123 + k124
    rw [ingletonRatio_eq_div, hnum, hden] at hRgt hRle ⊢
    push_cast at hRgt hRle ⊢
    have hppos : (0 : ℚ) < (p : ℚ) ^ b := by exact_mod_cast pow_pos hp.pos b
    rw [one_lt_div hppos] at hRgt
    rw [div_le_iff₀ hppos] at hRle
    have hlt_nat : p ^ b < p ^ a := by exact_mod_cast hRgt
    have hle_nat : p ^ a ≤ p ^ (b + 1) := by
      have : ((p ^ a : ℕ) : ℚ) ≤ ((p ^ (b + 1) : ℕ) : ℚ) := by
        push_cast; rw [pow_succ']; exact hRle
      exact_mod_cast this
    have hab1 : b < a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_nat
    have hab2 : a ≤ b + 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_nat
    have ha_eq : a = b + 1 := by omega
    rw [ha_eq, pow_succ']
    field_simp [hppos.ne']

end CentralProfile

end InfoTheory.PaperProofs.IngletonOddOrderGroups
