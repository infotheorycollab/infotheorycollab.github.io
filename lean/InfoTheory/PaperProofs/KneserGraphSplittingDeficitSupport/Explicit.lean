import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Conormal
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.TransitiveTheta

/-!
# Corollary 1: explicit polynomial growth

`C₅ ↪ KG(5,2)` and `Paley(17) ↪ KG(29,5)` lift through Theorem 4 to
`imp(KG(5^r,2^r)) ≥ (√5/2)^r` and `imp(KG(29^r,5^r)) ≥ (√17/3)^r`.

`Paley(17)` is realized by its isomorphic copy `paleyNR`, the non-residue difference graph on
`ℤ₁₇` (`x ~ y` iff `x - y` is a quadratic non-residue): this is the graph induced by the
clique-cover sets, in which disjointness corresponds to a non-residue difference. It is
isomorphic to the residue graph via multiplication by the non-residue `3`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (KneserVertices kneserGraph VertexTransitive LovaszTransitive self_complementary_transitive_powers
    lovaszTheta_relabel)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

/-! ## Numerical lemmas -/

/-- `a/q < log_b (P/Q)` from the integer inequality `b^a Q^q < P^q`. -/
theorem lt_logb_of_nat {b P Q a q : ℕ} (hb : 1 < b) (hP : 0 < P) (hQ : 0 < Q) (hq : 0 < q)
    (h : b ^ a * Q ^ q < P ^ q) : (a : ℝ) / q < Real.logb b ((P : ℝ) / Q) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  rw [Real.lt_logb_iff_rpow_lt hbR (by positivity)]
  by_contra hle
  push Not at hle
  have h1 := pow_le_pow_left₀ (by positivity) hle q
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Real.rpow_natCast ((b : ℝ) ^ ((a : ℝ) / q)) q, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ hqR, Real.rpow_natCast, div_pow, div_le_iff₀ (by positivity)] at h1
  have h2 : ((P ^ q : ℕ) : ℝ) ≤ ((b ^ a * Q ^ q : ℕ) : ℝ) := by push_cast; exact h1
  have h3 := Nat.cast_le.1 h2
  omega

set_option exponentiation.threshold 10000 in
theorem two_pow_lt_five_pow : (2 : ℕ) ^ 9297 * 1 ^ 4004 < 5 ^ 4004 := by norm_num

set_option exponentiation.threshold 11000 in
theorem five_pow_lt_seventeen_pow : (5 : ℕ) ^ 4280 * 9 ^ 10831 < 17 ^ 10831 := by norm_num

/-- `½ log₂ 5 - 1 > 0.160964`. -/
theorem c5_exponent_gt : (0.160964 : ℝ) < 1 / 2 * log2 5 - 1 := by
  have h := lt_log2_div_of_nat (p := 5) (q := 1) (a := 9297) (b := 4004) (by norm_num)
    (by norm_num) (by norm_num) two_pow_lt_five_pow
  have e : ((5 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 5 := by norm_num
  rw [e] at h
  have : (2.321928 : ℝ) ≤ ((9297 : ℕ) : ℝ) / ((4004 : ℕ) : ℝ) := by norm_num
  linarith

/-- `log₅(√17/3) > 0.197581`. -/
theorem paley_exponent_gt : (0.197581 : ℝ) < Real.logb 5 (Real.sqrt 17 / 3) := by
  have h := lt_logb_of_nat (b := 5) (P := 17) (Q := 9) (a := 4280) (q := 10831) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) five_pow_lt_seventeen_pow
  have e : Real.sqrt 17 / 3 = Real.sqrt ((17 : ℕ) / (9 : ℕ)) := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ ((9 : ℕ) : ℝ))]
    have : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
      rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [this]; norm_num
  rw [e, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  have : (0.197581 : ℝ) ≤ 1 / 2 * (((4280 : ℕ) : ℝ) / ((10831 : ℕ) : ℝ)) := by norm_num
  push_cast at h ⊢
  linarith

/-- `(√5/2)^r = (2^r)^{½ log₂ 5 - 1}`. -/
theorem c5_rate_identity (r : ℕ) :
    (Real.sqrt 5 / 2) ^ r = ((2 : ℝ) ^ r) ^ (1 / 2 * log2 5 - 1) := by
  rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
  congr 1
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, mul_comm (1 / 2 : ℝ),
    Real.rpow_mul (by norm_num), rpow_log2 (by norm_num), Real.sqrt_eq_rpow]

/-- `(√17/3)^r = (5^r)^{log₅(√17/3)}`. -/
theorem paley_rate_identity (r : ℕ) :
    (Real.sqrt 17 / 3) ^ r = ((5 : ℝ) ^ r) ^ Real.logb 5 (Real.sqrt 17 / 3) := by
  rw [← Real.rpow_natCast (5 : ℝ) r, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

/-- For `k² ≤ n`, `s = min (k, n/k) = k`. -/
theorem sParam_eq_of_sq_le {n k : ℕ} (hk : 0 < k) (h : k ^ 2 ≤ n) : sParam n k = k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hR : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast h
  unfold sParam; apply min_eq_left
  rw [le_div_iff₀ hk0]; nlinarith

/-! ## The pentagon -/

/-- The set representation `j ↦ {j, j+2}` of `C₅` in `KG(5,2)`. -/
def c5Rep (j : ZMod 5) : Finset (ZMod 5) := {j, j + 2}

noncomputable def c5Embedding : InducedEmbedding (cycleGraph 5) (kneserGraph 5 2) :=
  kneserEmbeddingOfRep (β := ZMod 5) (by norm_num) (by simp) c5Rep (by decide) (by decide)
    (by decide)

/-- `C₅ ≅ C̄₅` via `j ↦ 2j`. -/
def c5SelfCompl : cycleGraph 5 ≃g (cycleGraph 5)ᶜ where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro a b
    revert a b
    decide

theorem lovaszTheta_c5_compl_le : lovaszTheta (cycleGraph 5)ᶜ ≤ Real.sqrt 5 := by
  rw [← lovaszTheta_relabel c5SelfCompl]; exact lovaszTheta_cycle5_le

/-- **Corollary 1, pentagon family (imperfection-ratio form).** -/
theorem c5_poly (r : ℕ) : (Real.sqrt 5 / 2) ^ r ≤ impRatio (kneserGraph (5 ^ r) (2 ^ r)) := by
  have h := conormal_lower_bound (W := ZMod 5) (by norm_num) c5Embedding r
    (a := 2) (T := Real.sqrt 5) (by rw [indepNumber_cycle5]; norm_num) lovaszTheta_c5_compl_le
  have e : (Fintype.card (ZMod 5) : ℝ) / (2 * Real.sqrt 5) = Real.sqrt 5 / 2 := by
    rw [ZMod.card]
    have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 5 := by positivity
    field_simp
    push_cast
    linarith
  rw [e] at h
  exact h.1.trans h.2

/-! ## Paley(17) -/

/-- Quadratic non-residues modulo `17`. -/
def nr17 : Finset (ZMod 17) := {3, 5, 6, 7, 10, 11, 12, 14}

/-- Quadratic residues modulo `17`. -/
def qr17 : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}

theorem qr17_eq_squares : ∀ d : ZMod 17, d ∈ qr17 ↔ d ≠ 0 ∧ ∃ x : ZMod 17, d = x * x := by
  decide

theorem nr17_neg : ∀ d : ZMod 17, d ∈ nr17 → -d ∈ nr17 := by decide

/-- The non-residue difference graph on `ℤ₁₇`, an isomorphic copy of `Paley(17)`. -/
def paleyNR : SimpleGraph (ZMod 17) where
  Adj x y := x ≠ y ∧ x - y ∈ nr17
  symm := ⟨fun x y h => ⟨h.1.symm, by
    have := nr17_neg _ h.2; rwa [neg_sub] at this⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance : DecidableRel paleyNR.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x - y ∈ nr17))

/-- `Paley(17)`, the quadratic-residue graph, is isomorphic to `paleyNR` via `x ↦ 3x`. -/
def paleyQR : SimpleGraph (ZMod 17) where
  Adj x y := x ≠ y ∧ x - y ∈ qr17
  symm := ⟨fun x y h => ⟨h.1.symm, by
    have : ∀ d : ZMod 17, d ∈ qr17 → -d ∈ qr17 := by decide
    have := this _ h.2; rwa [neg_sub] at this⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance : DecidableRel paleyQR.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x - y ∈ qr17))

def paleyIso : paleyQR ≃g paleyNR where
  toFun x := 3 * x
  invFun x := 6 * x
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro a b
    revert a b
    decide

def paleyNRSelfCompl : paleyNR ≃g paleyNRᶜ where
  toFun x := 3 * x
  invFun x := 6 * x
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro a b
    revert a b
    decide

/-- Translations are automorphisms. -/
def paleyNRTranslate (c : ZMod 17) : paleyNR ≃g paleyNR where
  toFun x := x + c
  invFun x := x - c
  left_inv x := by ring
  right_inv x := by ring
  map_rel_iff' := by
    intro a b
    change (a + c ≠ b + c ∧ a + c - (b + c) ∈ nr17) ↔ (a ≠ b ∧ a - b ∈ nr17)
    rw [show a + c - (b + c) = a - b by ring, add_left_injective c |>.ne_iff]

theorem paleyNR_vertexTransitive : VertexTransitive paleyNR := fun v w =>
  ⟨paleyNRTranslate (w - v), by change v + (w - v) = w; ring⟩

/-- The 29-clique-cover set representation of `Paley(17)` in `KG(29,5)`. -/
def paleyRep : ZMod 17 → Finset (Fin 29) := ![
  {0, 1, 2, 3, 4}, {0, 5, 6, 7, 8}, {1, 5, 9, 10, 27}, {6, 9, 11, 12, 13},
  {2, 11, 14, 15, 27}, {7, 11, 16, 17, 18}, {10, 14, 16, 19, 20}, {12, 16, 17, 21, 22},
  {2, 14, 21, 23, 28}, {0, 7, 17, 23, 24}, {5, 10, 19, 23, 25}, {9, 12, 22, 24, 25},
  {13, 15, 25, 26, 28}, {3, 15, 18, 24, 26}, {8, 18, 19, 20, 26}, {1, 3, 4, 20, 22},
  {4, 6, 8, 13, 21}]

theorem paleyRep_card : ∀ v, (paleyRep v).card = 5 := by decide

theorem paleyRep_inj : Function.Injective paleyRep := by
  intro a b h
  revert a b
  decide

theorem paleyRep_adj : ∀ u v, paleyNR.Adj u v ↔ Disjoint (paleyRep u) (paleyRep v) := by
  decide

noncomputable def paleyEmbedding : InducedEmbedding paleyNR (kneserGraph 29 5) :=
  kneserEmbeddingOfRep (β := Fin 29) (by norm_num) (by simp) paleyRep paleyRep_card
    paleyRep_inj paleyRep_adj

/-- No four vertices of `ℤ₁₇` have pairwise residue differences. -/
theorem no_residue_triangle_at_zero :
    ∀ a ∈ qr17, ∀ b ∈ qr17, ∀ c ∈ qr17, a ≠ b → a ≠ c → b ≠ c →
      a - b ∈ qr17 → a - c ∈ qr17 → b - c ∈ qr17 → False := by
  decide

theorem nonadj_mem_qr17 : ∀ x y : ZMod 17, x ≠ y → ¬ paleyNR.Adj x y → x - y ∈ qr17 := by
  decide

/-- `α(Paley(17)) ≤ 3`. -/
theorem indepNumber_paleyNR_le : indepNumber paleyNR ≤ 3 := by
  obtain ⟨S, hS, hcard⟩ := exists_indepSet_card_eq_indepNumber paleyNR
  rw [← hcard]
  by_contra h4
  push Not at h4
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  set T := S.image (fun x => x - s)
  have hTcard : T.card = S.card := Finset.card_image_of_injective _ (sub_left_injective)
  have hT : IsIndepSet paleyNR T := by
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    apply hS x' hx' y' hy'
    exact ((paleyNRTranslate (-s)).map_adj_iff).1 (by
      change paleyNR.Adj (x' + -s) (y' + -s)
      simpa [sub_eq_add_neg] using hxy)
  have h0 : (0 : ZMod 17) ∈ T := Finset.mem_image.2 ⟨s, hs, sub_self s⟩
  have hcard3 : 2 < (T.erase 0).card := by rw [Finset.card_erase_of_mem h0]; omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hcard3
  have ha0 := Finset.ne_of_mem_erase ha
  have hb0 := Finset.ne_of_mem_erase hb
  have hc0 := Finset.ne_of_mem_erase hc
  have haT := Finset.mem_of_mem_erase ha
  have hbT := Finset.mem_of_mem_erase hb
  have hcT := Finset.mem_of_mem_erase hc
  have q : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x - y ∈ qr17 := fun x hx y hy hxy =>
    nonadj_mem_qr17 x y hxy (hT x hx y hy)
  have qa := q a haT 0 h0 ha0
  have qb := q b hbT 0 h0 hb0
  have qc := q c hcT 0 h0 hc0
  rw [sub_zero] at qa qb qc
  exact no_residue_triangle_at_zero a qa b qb c qc hab hac hbc (q a haT b hbT hab)
    (q a haT c hcT hac) (q b hbT c hcT hbc)

/-- `ϑ(Paley(17)ᶜ) = √17`, from Lovász's vertex-transitive identity `ϑ(G)ϑ(Ḡ) = |V|`
(proved in the library as `lovaszTransitive_verified`). -/
theorem lovaszTheta_paleyNR_compl : lovaszTheta paleyNRᶜ = Real.sqrt 17 := by
  have hL : LovaszTransitive (ZMod 17) :=
    InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.lovaszTransitive_verified
  have h := (self_complementary_transitive_powers hL paleyNR_vertexTransitive
    paleyNRSelfCompl).1
  rw [← lovaszTheta_relabel paleyNRSelfCompl, h, ZMod.card]
  norm_num

/-- **Corollary 1, Paley family (imperfection-ratio form).** -/
theorem paley_poly (r : ℕ) :
    (Real.sqrt 17 / 3) ^ r ≤ impRatio (kneserGraph (29 ^ r) (5 ^ r)) := by
  have h := conormal_lower_bound (W := ZMod 17) (by norm_num) paleyEmbedding r
    (a := 3) (T := Real.sqrt 17) (by exact_mod_cast indepNumber_paleyNR_le)
    lovaszTheta_paleyNR_compl.le
  have e : (Fintype.card (ZMod 17) : ℝ) / (3 * Real.sqrt 17) = Real.sqrt 17 / 3 := by
    rw [ZMod.card]
    have hs : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 17 := by positivity
    field_simp
    push_cast
    linarith
  rw [e] at h
  exact h.1.trans h.2

/-- In both families `s = k`. -/
theorem explicit_families_s (r : ℕ) :
    sParam (5 ^ r) (2 ^ r) = (2 : ℝ) ^ r ∧ sParam (29 ^ r) (5 ^ r) = (5 : ℝ) ^ r := by
  constructor
  · rw [sParam_eq_of_sq_le (by positivity)]
    · push_cast; rfl
    · rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) r
  · rw [sParam_eq_of_sq_le (by positivity)]
    · push_cast; rfl
    · rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) r

/-- **Corollary 1 (deficit form).** -/
theorem explicit_poly_deficit (hS : SimonyiImperfectionIdentity)
    (r : ℕ) :
    (Real.sqrt 5 / 2) ^ r ≤ (2 : ℝ) ^ splittingDeficit (kneserGraph (5 ^ r) (2 ^ r)) ∧
      (Real.sqrt 17 / 3) ^ r ≤ (2 : ℝ) ^ splittingDeficit (kneserGraph (29 ^ r) (5 ^ r)) := by
  have h1 : Nonempty (KneserVertices (5 ^ r) (2 ^ r)) :=
    InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.kneserGraph_nonempty
      (Nat.pow_le_pow_left (by norm_num) r)
  have h2 : Nonempty (KneserVertices (29 ^ r) (5 ^ r)) :=
    InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.kneserGraph_nonempty
      (Nat.pow_le_pow_left (by norm_num) r)
  rw [two_rpow_splittingDeficit hS, two_rpow_splittingDeficit hS]
  exact ⟨c5_poly r, paley_poly r⟩

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
