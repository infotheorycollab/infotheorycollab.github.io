import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.MixingLinesPrune
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.ConicPalette
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Lemma 7 (`lem:cells`): Projective Charts and Collinearity-Free Cells

Formalizes **Lemma 7** (`lem:cells`) of the manuscript:
Given a generic binary mixing circuit with `r ≥ 1` distinct mixing lines, `b = 3 + 2r`,
`B = 100(r + 1)^3`, `H = B^{C(r-1, 2)}`, `k ≥ 1`, and any prime
`p ≥ max(2B, 8 r H (1 + rb) k)`:
1. Injective placement `v : 𝒜 → PG(2, p)` preserving exact symbolic collinearity among all
   anchor triples (mapping the `r` mixing lines to pairwise distinct lines `L_1, ..., L_r`).
2. Survivor sets `S_i ⊆ L_i` avoiding all anchors, pairwise line intersections, and anchor-pair
   intersections (`|S_i| ≥ p/2`).
3. Concurrent and triangle cyclic charts into `ZMod p` and `ZMod (p - 1)` with bucket partition
   into `≤ H` cells and pure-integer averaging union bound producing collinearity-free cells
   `C_i ⊆ S_i` of size `|C_i| ≥ (1 + rb) k`.
4. Greedy selection of `k`-element subsets `P_i ⊆ C_i` satisfying Conditions (1), (2), and (3).
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators Classical

/-! ### 1. Cross-Product and Dot-Product Algebra over Fields -/

/-- Cross product in `F³`. -/
def cross3 {F : Type*} [CommRing F] (u v : Fin 3 → F) : Fin 3 → F :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Dot product in `F³`. -/
def dot3 {F : Type*} [CommRing F] (u v : Fin 3 → F) : F :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma det3_eq_dot3_cross3 {F : Type*} [CommRing F] (u v x : Fin 3 → F) :
    Matrix.det (Matrix.of ![u, v, x]) = dot3 (cross3 u v) x := by
  rw [det3_eq]
  simp only [dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma cross3_ne_zero_of_not_propEq {F : Type*} [Field F] {u v : Fin 3 → F}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : ¬ PropEq u v) : cross3 u v ≠ 0 := by
  intro h0
  have hm0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp (congr_fun h0 0)
  have hm1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp (congr_fun h0 1)
  have hm2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp (congr_fun h0 2)
  have hv_ex : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hno; push Not at hno
    apply hv; ext k; fin_cases k <;> simp [hno]
  apply huv
  rcases hv_ex with hv0 | hv1 | hv2
  · refine ⟨u 0 * (v 0)⁻¹, ?_, ?_⟩
    · intro h
      have hu0 : u 0 = 0 := (mul_eq_zero.mp h).resolve_right (inv_ne_zero hv0)
      apply hu; ext k; fin_cases k
      · exact hu0
      · exact (mul_eq_zero.mp (by rw [hu0, zero_mul] at hm2; exact hm2.symm)).resolve_right hv0
      · exact (mul_eq_zero.mp (by rw [hu0, zero_mul] at hm1; exact hm1)).resolve_right hv0
    · ext k; fin_cases k
      · simp [mul_assoc, inv_mul_cancel₀ hv0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp [hv0]; linear_combination -hm2
      · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]; field_simp [hv0]; linear_combination hm1
  · refine ⟨u 1 * (v 1)⁻¹, ?_, ?_⟩
    · intro h
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h).resolve_right (inv_ne_zero hv1)
      apply hu; ext k; fin_cases k
      · exact (mul_eq_zero.mp (by rw [hu1, zero_mul] at hm2; exact hm2)).resolve_right hv1
      · exact hu1
      · exact (mul_eq_zero.mp (by rw [hu1, zero_mul] at hm0; exact hm0.symm)).resolve_right hv1
    · ext k; fin_cases k
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]; field_simp [hv1]; linear_combination hm2
      · simp [mul_assoc, inv_mul_cancel₀ hv1]
      · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]; field_simp [hv1]; linear_combination -hm0
  · refine ⟨u 2 * (v 2)⁻¹, ?_, ?_⟩
    · intro h
      have hu2 : u 2 = 0 := (mul_eq_zero.mp h).resolve_right (inv_ne_zero hv2)
      apply hu; ext k; fin_cases k
      · exact (mul_eq_zero.mp (by rw [hu2, zero_mul] at hm1; exact hm1.symm)).resolve_right hv2
      · exact (mul_eq_zero.mp (by rw [hu2, zero_mul] at hm0; exact hm0)).resolve_right hv2
      · exact hu2
    · ext k; fin_cases k
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]; field_simp [hv2]; linear_combination -hm1
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp [hv2]; linear_combination hm0
      · simp [mul_assoc, inv_mul_cancel₀ hv2]

lemma dot3_sub_smul {F : Type*} [CommRing F] (n a b : Fin 3 → F) (c : F) :
    dot3 n (a - c • b) = dot3 n a - c * dot3 n b := by
  simp only [dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_dot3_matrix {F : Type*} [CommRing F] (n1 n2 n3 q1 q2 q3 : Fin 3 → F) :
    Matrix.det (Matrix.of ![
      ![dot3 n1 q1, dot3 n2 q1, dot3 n3 q1],
      ![dot3 n1 q2, dot3 n2 q2, dot3 n3 q2],
      ![dot3 n1 q3, dot3 n2 q3, dot3 n3 q3]]) =
    Matrix.det (Matrix.of ![n1, n2, n3]) * Matrix.det (Matrix.of ![q1, q2, q3]) := by
  rw [det3_eq, det3_eq, det3_eq]
  simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Two distinct lines `span {a, b}` and `span {x, y}` meet in at most 1 projective point on
`lineMap a b`. -/
lemma card_line_inter_line_le_one {F : Type*} [Field F] [Fintype F]
    {a b x y : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ¬ PropEq a b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ¬ PropEq x y)
    (hne : ¬ (Collinear a b x ∧ Collinear a b y)) :
    (Finset.univ.filter fun t : Option F => Collinear x y (lineMap a b t)).card ≤ 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgt
  rw [Finset.card_eq_two] at hScard
  rcases hScard with ⟨t1, t2, ht12, rfl⟩
  have h1 := (Finset.mem_filter.mp (hSsub (show t1 ∈ ({t1, t2} : Finset _) by simp))).2
  have h2 := (Finset.mem_filter.mp (hSsub (show t2 ∈ ({t1, t2} : Finset _) by simp))).2
  have hcol_ab : ∀ t : Option F, Collinear a b (lineMap a b t) := fun t =>
    (collinear_iff_mem_span_pair ha hb hab).mpr (lineMap_mem_span a b t)
  exact hne (unique_line_intersection ha hb hab hx hy hxy
    (lineMap_ne_zero ha hb hab t1) (lineMap_ne_zero ha hb hab t2) (lineMap_not_propEq ha hb hab ht12)
    (hcol_ab t1) (hcol_ab t2) h1 h2)

/-- A single point `w` matches at most 1 projective point on `lineMap a b`. -/
lemma card_line_propEq_le_one {F : Type*} [Field F] [Fintype F]
    {a b w : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ¬ PropEq a b) :
    (Finset.univ.filter fun t : Option F => PropEq (lineMap a b t) w).card ≤ 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgt
  rw [Finset.card_eq_two] at hScard
  rcases hScard with ⟨t1, t2, ht12, rfl⟩
  have h1 := (Finset.mem_filter.mp (hSsub (show t1 ∈ ({t1, t2} : Finset _) by simp))).2
  have h2 := (Finset.mem_filter.mp (hSsub (show t2 ∈ ({t1, t2} : Finset _) by simp))).2
  exact lineMap_not_propEq ha hb hab ht12 (propEq_trans h1 (propEq_symm h2))

/-! ### 2. Concurrent and Triangle Cyclic Charts in `PG(2, p)` -/

/-- For an odd prime `p`, every `x ∈ (ZMod p)ˣ` has a unique discrete log in `{0, ..., p - 2}`
with respect to a generator `g`, and `g ^ ((p - 1) / 2) = -1`. -/
lemma zmod_units_dlog {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ (dlog : (ZMod p)ˣ → ℕ),
      (∀ x, dlog x < p - 1) ∧
      Function.Injective dlog ∧
      (∀ u v w : (ZMod p)ˣ, u * v * w = -1 → (dlog u + dlog v + dlog w) % (p - 1) = (p - 1) / 2) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hp_pos : 0 < p - 1 := by omega
  have hsurj : ∀ x : (ZMod p)ˣ, ∃ k : ℕ, k < p - 1 ∧ g ^ k = x := by
    intro x
    obtain ⟨m, hm⟩ := hg x
    refine ⟨(m % ((p - 1 : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have h1 := Int.emod_nonneg m (show ((p - 1 : ℕ) : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos m (show (0 : ℤ) < ((p - 1 : ℕ) : ℤ) by omega)
      omega
    · have h1 := Int.emod_nonneg m (show ((p - 1 : ℕ) : ℤ) ≠ 0 by omega)
      have hdiv : ((p - 1 : ℕ) : ℤ) ∣ (m - m % ((p - 1 : ℕ) : ℤ)) := by
        refine ⟨m / ((p - 1 : ℕ) : ℤ), ?_⟩
        have := Int.mul_ediv_add_emod m ((p - 1 : ℕ) : ℤ)
        linarith
      rcases hdiv with ⟨q, hq⟩
      have hm_eq : m = ((p - 1 : ℕ) : ℤ) * q + ((m % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) := by
        have htn : ((m % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) = m % ((p - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg h1
        linarith
      have hgp : g ^ (p - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
      calc g ^ (m % ((p - 1 : ℕ) : ℤ)).toNat
          = 1 * g ^ ((m % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) := by rw [one_mul, zpow_natCast]
        _ = (g ^ (p - 1)) ^ q * g ^ ((m % ((p - 1 : ℕ) : ℤ)).toNat : ℤ) := by rw [hgp, one_zpow]
        _ = g ^ (((p - 1 : ℕ) : ℤ) * q + ((m % ((p - 1 : ℕ) : ℤ)).toNat : ℤ)) := by
              rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
        _ = g ^ m := by rw [← hm_eq]
        _ = x := hm
  choose dlog hdlog_lt hdlog_eq using hsurj
  -- Show g ^ ((p - 1) / 2) = -1!
  have hp_odd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with rfl | hodd
    · omega
    · exact hodd
  have hhalf_mul : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hneg1_eq : g ^ ((p - 1) / 2) = -1 := by
    let s := g ^ ((p - 1) / 2)
    have hs2 : s ^ 2 = 1 := by
      dsimp only [s]; rw [← pow_mul, mul_comm, hhalf_mul, ← hord, pow_orderOf_eq_one]
    have hs_ne1 : s ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hval : ((s : ZMod p) - 1) * ((s : ZMod p) + 1) = 0 := by
      have hsq : (s : ZMod p) ^ 2 = 1 := by simpa using congr_arg Units.val hs2
      linear_combination hsq
    rcases mul_eq_zero.mp hval with h1 | h2
    · exfalso; exact hs_ne1 (Units.ext (sub_eq_zero.mp h1))
    · exact Units.ext (eq_neg_of_add_eq_zero_left h2)
  refine ⟨dlog, hdlog_lt, ?_, ?_⟩
  · intro x y hxy
    rw [← hdlog_eq x, ← hdlog_eq y, hxy]
  · intro u v w hprod
    have hpow : g ^ (dlog u + dlog v + dlog w) = g ^ ((p - 1) / 2) := by
      rw [pow_add, pow_add, hdlog_eq u, hdlog_eq v, hdlog_eq w, hprod, hneg1_eq]
    have hmod : (dlog u + dlog v + dlog w) ≡ (p - 1) / 2 [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.mp hpow
    rw [hord] at hmod
    have hlt2 : (p - 1) / 2 < p - 1 := by omega
    exact Eq.trans hmod (Nat.mod_eq_of_lt hlt2)

/-- Cyclic chart for any triple of pairwise distinct projective lines `L_1, L_2, L_3` in `PG(2, p)`
(`p ≥ 3` prime) on survivor sets `S_1, S_2, S_3` avoiding all pairwise line intersections.
Produces modulus `M ∈ {p - 1, p}`, target `τ < M`, and injective charts `chart m : S_m → {0, ..., M-1}`
encoding collinearity as `(chart 0 q1 + chart 1 q2 + chart 2 q3) % M = τ`. -/
lemma cyclic_chart_of_triple {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a1 b1 a2 b2 a3 b3 : Fin 3 → ZMod p)
    (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0) (hab1 : ¬ PropEq a1 b1)
    (ha2 : a2 ≠ 0) (hb2 : b2 ≠ 0) (hab2 : ¬ PropEq a2 b2)
    (ha3 : a3 ≠ 0) (hb3 : b3 ≠ 0) (hab3 : ¬ PropEq a3 b3)
    (hd12 : ¬ (Collinear a1 b1 a2 ∧ Collinear a1 b1 b2))
    (hd13 : ¬ (Collinear a1 b1 a3 ∧ Collinear a1 b1 b3))
    (hd23 : ¬ (Collinear a2 b2 a3 ∧ Collinear a2 b2 b3))
    (S1 S2 S3 : Finset (Option (ZMod p)))
    (hS1 : ∀ t ∈ S1, ¬ Collinear a2 b2 (lineMap a1 b1 t) ∧ ¬ Collinear a3 b3 (lineMap a1 b1 t))
    (hS2 : ∀ t ∈ S2, ¬ Collinear a1 b1 (lineMap a2 b2 t) ∧ ¬ Collinear a3 b3 (lineMap a2 b2 t))
    (hS3 : ∀ t ∈ S3, ¬ Collinear a1 b1 (lineMap a3 b3 t) ∧ ¬ Collinear a2 b2 (lineMap a3 b3 t)) :
    ∃ (M τ : ℕ) (x1 x2 x3 : Option (ZMod p) → ℕ),
      (M = p ∨ M = p - 1) ∧ τ < M ∧
      (∀ t ∈ S1, x1 t < M) ∧ (∀ t ∈ S2, x2 t < M) ∧ (∀ t ∈ S3, x3 t < M) ∧
      Set.InjOn x1 S1 ∧ Set.InjOn x2 S2 ∧ Set.InjOn x3 S3 ∧
      ∀ t1 ∈ S1, ∀ t2 ∈ S2, ∀ t3 ∈ S3,
        Collinear (lineMap a1 b1 t1) (lineMap a2 b2 t2) (lineMap a3 b3 t3) →
        (x1 t1 + x2 t2 + x3 t3) % M = τ := by
  let n1 := cross3 a1 b1
  let n2 := cross3 a2 b2
  let n3 := cross3 a3 b3
  have hn1 : n1 ≠ 0 := cross3_ne_zero_of_not_propEq ha1 hb1 hab1
  have hn2 : n2 ≠ 0 := cross3_ne_zero_of_not_propEq ha2 hb2 hab2
  have hn3 : n3 ≠ 0 := cross3_ne_zero_of_not_propEq ha3 hb3 hab3
  have hcol_iff : ∀ (a b q : Fin 3 → ZMod p), Collinear a b q ↔ dot3 (cross3 a b) q = 0 := by
    intro a b q; unfold Collinear; rw [det3_eq_dot3_cross3]
  have hdot1 : ∀ t : Option (ZMod p), dot3 n1 (lineMap a1 b1 t) = 0 := fun t =>
    (hcol_iff a1 b1 _).mp ((collinear_iff_mem_span_pair ha1 hb1 hab1).mpr (lineMap_mem_span a1 b1 t))
  have hdot2 : ∀ t : Option (ZMod p), dot3 n2 (lineMap a2 b2 t) = 0 := fun t =>
    (hcol_iff a2 b2 _).mp ((collinear_iff_mem_span_pair ha2 hb2 hab2).mpr (lineMap_mem_span a2 b2 t))
  have hdot3 : ∀ t : Option (ZMod p), dot3 n3 (lineMap a3 b3 t) = 0 := fun t =>
    (hcol_iff a3 b3 _).mp ((collinear_iff_mem_span_pair ha3 hb3 hab3).mpr (lineMap_mem_span a3 b3 t))
  -- n1 and n2 are non-proportional (since L1 ≠ L2)!
  have hn12 : ¬ PropEq n1 n2 := by
    rintro ⟨c, hc, heq⟩
    apply hd12
    constructor
    · rw [hcol_iff]; change dot3 n1 a2 = 0
      have h0 : dot3 n2 a2 = 0 := (hcol_iff a2 b2 a2).mp (by unfold Collinear; rw [det3_eq]; ring)
      rw [heq]; simp only [dot3, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination c * h0
    · rw [hcol_iff]; change dot3 n1 b2 = 0
      have h0 : dot3 n2 b2 = 0 := (hcol_iff a2 b2 b2).mp (by unfold Collinear; rw [det3_eq]; ring)
      rw [heq]; simp only [dot3, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination c * h0
  have hn13 : ¬ PropEq n1 n3 := by
    rintro ⟨c, hc, heq⟩
    apply hd13
    constructor
    · rw [hcol_iff]; change dot3 n1 a3 = 0
      have h0 : dot3 n3 a3 = 0 := (hcol_iff a3 b3 a3).mp (by unfold Collinear; rw [det3_eq]; ring)
      rw [heq]; simp only [dot3, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination c * h0
    · rw [hcol_iff]; change dot3 n1 b3 = 0
      have h0 : dot3 n3 b3 = 0 := (hcol_iff a3 b3 b3).mp (by unfold Collinear; rw [det3_eq]; ring)
      rw [heq]; simp only [dot3, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination c * h0
  have hn23 : ¬ PropEq n2 n3 := by
    rintro ⟨c, hc, heq⟩
    apply hd23
    constructor
    · rw [hcol_iff]; change dot3 n2 a3 = 0
      have h0 : dot3 n3 a3 = 0 := (hcol_iff a3 b3 a3).mp (by unfold Collinear; rw [det3_eq]; ring)
      rw [heq]; simp only [dot3, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination c * h0
    · rw [hcol_iff]; change dot3 n2 b3 = 0
      have h0 : dot3 n3 b3 = 0 := (hcol_iff a3 b3 b3).mp (by unfold Collinear; rw [det3_eq]; ring)
      rw [heq]; simp only [dot3, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination c * h0
  by_cases hconc : Matrix.det (Matrix.of ![n1, n2, n3]) = 0
  · -- Case 1: Concurrent lines! n3 ∈ span {n1, n2}, say n3 = α • n1 + β • n2 with α, β ≠ 0.
    have hsp := (collinear_iff_mem_span_pair hn1 hn2 hn12).mp hconc
    rw [Submodule.mem_span_pair] at hsp
    rcases hsp with ⟨α, β, hαβ⟩
    have hα : α ≠ 0 := by
      intro h0; rw [h0, zero_smul, zero_add] at hαβ
      have hβ : β ≠ 0 := fun hb0 => hn3 (by rw [← hαβ, hb0, zero_smul])
      exact hn23 ⟨β⁻¹, inv_ne_zero hβ, by rw [← hαβ, smul_smul, inv_mul_cancel₀ hβ, one_smul]⟩
    have hβ : β ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at hαβ
      exact hn13 ⟨α⁻¹, inv_ne_zero hα, by rw [← hαβ, smul_smul, inv_mul_cancel₀ hα, one_smul]⟩
    -- Pick φ : Fin 3 → ZMod p with dot3 (cross3 n1 n2) φ = 1 (so det(n1, n2, φ) = 1 ≠ 0)!
    let O := cross3 n1 n2
    have hO_ne : O ≠ 0 := cross3_ne_zero_of_not_propEq hn1 hn2 hn12
    have hO_ex : ∃ k : Fin 3, O k ≠ 0 := by
      by_contra hno; push Not at hno; exact hO_ne (funext hno)
    rcases hO_ex with ⟨k0, hk0⟩
    let φ : Fin 3 → ZMod p := Pi.single k0 (O k0)⁻¹
    have hdetM : Matrix.det (Matrix.of ![n1, n2, φ]) = 1 := by
      rw [det3_eq_dot3_cross3]
      change dot3 O (Pi.single k0 (O k0)⁻¹) = 1
      fin_cases k0 <;>
        (simp only [dot3, Pi.single_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add];
         exact mul_inv_cancel₀ hk0)
    -- Define charts into ZMod p:
    --   f1 t := -α * (dot3 φ q1 / dot3 n2 q1)
    --   f2 t := β * (dot3 φ q2 / dot3 n1 q2)
    --   f3 t := -(β * dot3 φ q3 / dot3 n1 q3)
    let f1 : Option (ZMod p) → ZMod p := fun t => -α * (dot3 φ (lineMap a1 b1 t) / dot3 n2 (lineMap a1 b1 t))
    let f2 : Option (ZMod p) → ZMod p := fun t => β * (dot3 φ (lineMap a2 b2 t) / dot3 n1 (lineMap a2 b2 t))
    let f3 : Option (ZMod p) → ZMod p := fun t => -(β * dot3 φ (lineMap a3 b3 t) / dot3 n1 (lineMap a3 b3 t))
    refine ⟨p, 0, fun t => (f1 t).val, fun t => (f2 t).val, fun t => (f3 t).val,
      Or.inl rfl, by omega, fun t _ => ZMod.val_lt _, fun t _ => ZMod.val_lt _, fun t _ => ZMod.val_lt _,
      ?_, ?_, ?_, ?_⟩
    · -- InjOn f1.val on S1
      intro t1 ht1 t2 ht2 heq
      have hf_eq : f1 t1 = f1 t2 := by
        rw [← ZMod.natCast_zmod_val (f1 t1), ← ZMod.natCast_zmod_val (f1 t2)]
        exact congr_arg Nat.cast heq
      have hd1 : dot3 n2 (lineMap a1 b1 t1) ≠ 0 := fun h => (hS1 t1 ht1).1 ((hcol_iff a2 b2 _).mpr h)
      have hd2 : dot3 n2 (lineMap a1 b1 t2) ≠ 0 := fun h => (hS1 t2 ht2).1 ((hcol_iff a2 b2 _).mpr h)
      have hrat : dot3 φ (lineMap a1 b1 t1) / dot3 n2 (lineMap a1 b1 t1) =
          dot3 φ (lineMap a1 b1 t2) / dot3 n2 (lineMap a1 b1 t2) :=
        mul_left_cancel₀ (neg_ne_zero.mpr hα) hf_eq
      -- Therefore M * q1 and M * q2 are proportional, hence q1 and q2 are proportional!
      let c := dot3 n2 (lineMap a1 b1 t1) / dot3 n2 (lineMap a1 b1 t2)
      have hc : c ≠ 0 := div_ne_zero hd1 hd2
      have hdiff0 : ∀ w : Fin 3 → ZMod p,
          dot3 n1 w = 0 → dot3 n2 w = 0 → dot3 φ w = 0 → w = 0 := by
        intro w hw1 hw2 hw3
        by_contra hwne
        have hli : LinearIndependent (ZMod p) ![n1, n2, φ] :=
          (linearIndependent_fin3_iff_det_ne_zero n1 n2 φ).mpr (by rw [hdetM]; exact one_ne_zero)
        have htop : Submodule.span (ZMod p) (Set.range ![n1, n2, φ]) = ⊤ :=
          LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp)
        -- Actually even simpler: det(n1, n2, φ) * det(w, e_i, e_j) = det(M * [w, e_i, e_j]) = 0!
        have h0 : ∀ i : Fin 3, w i = 0 := by
          intro i
          have hdet0 : ∀ u v : Fin 3 → ZMod p, Matrix.det (Matrix.of ![w, u, v]) = 0 := by
            intro u v
            have := det3_dot3_matrix n1 n2 φ w u v
            rw [hdetM, one_mul, hw1, hw2, hw3, det3_eq] at this
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_zero] at this
            exact this.symm
          fin_cases i
          · have := hdet0 ![0, 1, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
          · have := hdet0 ![1, 0, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
          · have := hdet0 ![1, 0, 0] ![0, 1, 0]; rw [det3_eq] at this; simp at this; exact this
        exact hwne (funext h0)
      have hpeq : PropEq (lineMap a1 b1 t1) (lineMap a1 b1 t2) := by
        refine ⟨c, hc, sub_eq_zero.mp (hdiff0 (lineMap a1 b1 t1 - c • lineMap a1 b1 t2) ?_ ?_ ?_)⟩
        · rw [dot3_sub_smul, hdot1 t1, hdot1 t2]; ring
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [hd2]; ring
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [hd1, hd2] at hrat ⊢; linear_combination hrat
      by_contra hne
      exact lineMap_not_propEq ha1 hb1 hab1 hne hpeq
    · -- InjOn f2.val on S2
      intro t1 ht1 t2 ht2 heq
      have hf_eq : f2 t1 = f2 t2 := by
        rw [← ZMod.natCast_zmod_val (f2 t1), ← ZMod.natCast_zmod_val (f2 t2)]
        exact congr_arg Nat.cast heq
      have hd1 : dot3 n1 (lineMap a2 b2 t1) ≠ 0 := fun h => (hS2 t1 ht1).1 ((hcol_iff a1 b1 _).mpr h)
      have hd2 : dot3 n1 (lineMap a2 b2 t2) ≠ 0 := fun h => (hS2 t2 ht2).1 ((hcol_iff a1 b1 _).mpr h)
      have hrat : dot3 φ (lineMap a2 b2 t1) / dot3 n1 (lineMap a2 b2 t1) =
          dot3 φ (lineMap a2 b2 t2) / dot3 n1 (lineMap a2 b2 t2) :=
        mul_left_cancel₀ hβ hf_eq
      let c := dot3 n1 (lineMap a2 b2 t1) / dot3 n1 (lineMap a2 b2 t2)
      have hc : c ≠ 0 := div_ne_zero hd1 hd2
      have hdiff0 : ∀ w : Fin 3 → ZMod p, dot3 n1 w = 0 → dot3 n2 w = 0 → dot3 φ w = 0 → w = 0 := by
        intro w hw1 hw2 hw3; ext i
        have hdet0 : ∀ u v : Fin 3 → ZMod p, Matrix.det (Matrix.of ![w, u, v]) = 0 := by
          intro u v; have := det3_dot3_matrix n1 n2 φ w u v
          rw [hdetM, one_mul, hw1, hw2, hw3, det3_eq] at this
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_zero] at this
          exact this.symm
        fin_cases i
        · have := hdet0 ![0, 1, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
        · have := hdet0 ![1, 0, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
        · have := hdet0 ![1, 0, 0] ![0, 1, 0]; rw [det3_eq] at this; simp at this; exact this
      have hpeq : PropEq (lineMap a2 b2 t1) (lineMap a2 b2 t2) := by
        refine ⟨c, hc, sub_eq_zero.mp (hdiff0 (lineMap a2 b2 t1 - c • lineMap a2 b2 t2) ?_ ?_ ?_)⟩
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [hd2]; ring
        · rw [dot3_sub_smul, hdot2 t1, hdot2 t2]; ring
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [hd1, hd2] at hrat ⊢; linear_combination hrat
      by_contra hne
      exact lineMap_not_propEq ha2 hb2 hab2 hne hpeq
    · -- InjOn f3.val on S3
      intro t1 ht1 t2 ht2 heq
      have hf_eq : f3 t1 = f3 t2 := by
        rw [← ZMod.natCast_zmod_val (f3 t1), ← ZMod.natCast_zmod_val (f3 t2)]
        exact congr_arg Nat.cast heq
      have hd1 : dot3 n1 (lineMap a3 b3 t1) ≠ 0 := fun h => (hS3 t1 ht1).1 ((hcol_iff a1 b1 _).mpr h)
      have hd2 : dot3 n1 (lineMap a3 b3 t2) ≠ 0 := fun h => (hS3 t2 ht2).1 ((hcol_iff a1 b1 _).mpr h)
      have hrat : dot3 φ (lineMap a3 b3 t1) / dot3 n1 (lineMap a3 b3 t1) =
          dot3 φ (lineMap a3 b3 t2) / dot3 n1 (lineMap a3 b3 t2) := by
        have h1 : β * (dot3 φ (lineMap a3 b3 t1) / dot3 n1 (lineMap a3 b3 t1)) =
            β * (dot3 φ (lineMap a3 b3 t2) / dot3 n1 (lineMap a3 b3 t2)) := by
          have := neg_inj.mp hf_eq; simpa [mul_div_assoc] using this
        exact mul_left_cancel₀ hβ h1
      let c := dot3 n1 (lineMap a3 b3 t1) / dot3 n1 (lineMap a3 b3 t2)
      have hc : c ≠ 0 := div_ne_zero hd1 hd2
      have hdiff0 : ∀ w : Fin 3 → ZMod p, dot3 n1 w = 0 → dot3 n2 w = 0 → dot3 φ w = 0 → w = 0 := by
        intro w hw1 hw2 hw3; ext i
        have hdet0 : ∀ u v : Fin 3 → ZMod p, Matrix.det (Matrix.of ![w, u, v]) = 0 := by
          intro u v; have := det3_dot3_matrix n1 n2 φ w u v
          rw [hdetM, one_mul, hw1, hw2, hw3, det3_eq] at this
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_zero] at this
          exact this.symm
        fin_cases i
        · have := hdet0 ![0, 1, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
        · have := hdet0 ![1, 0, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
        · have := hdet0 ![1, 0, 0] ![0, 1, 0]; rw [det3_eq] at this; simp at this; exact this
      have hpeq : PropEq (lineMap a3 b3 t1) (lineMap a3 b3 t2) := by
        refine ⟨c, hc, sub_eq_zero.mp (hdiff0 (lineMap a3 b3 t1 - c • lineMap a3 b3 t2) ?_ ?_ ?_)⟩
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [hd2]; ring
        · rw [dot3_sub_smul]
          have hlin : ∀ t, α * dot3 n1 (lineMap a3 b3 t) + β * dot3 n2 (lineMap a3 b3 t) = 0 := by
            intro t; have h0 := hdot3 t; rw [← hαβ] at h0
            simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination h0
          have hl1 := hlin t1; have hl2 := hlin t2
          have hdiff1 : dot3 n1 (lineMap a3 b3 t1) - c * dot3 n1 (lineMap a3 b3 t2) = 0 := by
            dsimp only [c]; field_simp [hd2]; ring
          apply mul_left_cancel₀ hβ; rw [mul_zero]
          linear_combination hl1 - c * hl2 - α * hdiff1
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [hd1, hd2] at hrat ⊢; linear_combination hrat
      by_contra hne
      exact lineMap_not_propEq ha3 hb3 hab3 hne hpeq
    · -- Collinearity => (f1 + f2 + f3) = 0 in ZMod p => sum of vals % p = 0!
      intro t1 ht1 t2 ht2 t3 ht3 hcol
      have hd1 : dot3 n2 (lineMap a1 b1 t1) ≠ 0 := fun h => (hS1 t1 ht1).1 ((hcol_iff a2 b2 _).mpr h)
      have hd2 : dot3 n1 (lineMap a2 b2 t2) ≠ 0 := fun h => (hS2 t2 ht2).1 ((hcol_iff a1 b1 _).mpr h)
      have hd3 : dot3 n1 (lineMap a3 b3 t3) ≠ 0 := fun h => (hS3 t3 ht3).1 ((hcol_iff a1 b1 _).mpr h)
      have hlin3 : α * dot3 n1 (lineMap a3 b3 t3) + β * dot3 n2 (lineMap a3 b3 t3) = 0 := by
        have h0 := hdot3 t3; rw [← hαβ] at h0
        simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination h0
      have hdet0 := det3_dot3_matrix n1 n2 φ (lineMap a1 b1 t1) (lineMap a2 b2 t2) (lineMap a3 b3 t3)
      rw [hdetM, one_mul, hcol, hdot1 t1, hdot2 t2, det3_eq] at hdet0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hdet0
      have hsum0 : f1 t1 + f2 t2 + f3 t3 = 0 := by
        dsimp only [f1, f2, f3]
        field_simp [hd1, hd2, hd3]
        linear_combination β * hdet0 - dot3 φ (lineMap a1 b1 t1) * dot3 n1 (lineMap a2 b2 t2) * hlin3
      have hcast : (((f1 t1).val + (f2 t2).val + (f3 t3).val : ℕ) : ZMod p) = 0 := by
        push_cast; simp only [ZMod.natCast_zmod_val]; exact hsum0
      exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp hcast)
  · -- Case 2: Triangle! det(n1, n2, n3) ≠ 0!
    obtain ⟨dlog, hdlog_lt, hdlog_inj, hdlog_prod⟩ := zmod_units_dlog (p := p) hp3
    have hu_nz : ∀ t ∈ S1, dot3 n2 (lineMap a1 b1 t) ≠ 0 ∧ dot3 n3 (lineMap a1 b1 t) ≠ 0 := fun t ht =>
      ⟨fun h => (hS1 t ht).1 ((hcol_iff a2 b2 _).mpr h), fun h => (hS1 t ht).2 ((hcol_iff a3 b3 _).mpr h)⟩
    have hv_nz : ∀ t ∈ S2, dot3 n1 (lineMap a2 b2 t) ≠ 0 ∧ dot3 n3 (lineMap a2 b2 t) ≠ 0 := fun t ht =>
      ⟨fun h => (hS2 t ht).1 ((hcol_iff a1 b1 _).mpr h), fun h => (hS2 t ht).2 ((hcol_iff a3 b3 _).mpr h)⟩
    have hw_nz : ∀ t ∈ S3, dot3 n1 (lineMap a3 b3 t) ≠ 0 ∧ dot3 n2 (lineMap a3 b3 t) ≠ 0 := fun t ht =>
      ⟨fun h => (hS3 t ht).1 ((hcol_iff a1 b1 _).mpr h), fun h => (hS3 t ht).2 ((hcol_iff a2 b2 _).mpr h)⟩
    let uVal : Option (ZMod p) → (ZMod p)ˣ := fun t =>
      if ht : t ∈ S1 then Units.mk0 (dot3 n3 (lineMap a1 b1 t) / dot3 n2 (lineMap a1 b1 t))
        (div_ne_zero (hu_nz t ht).2 (hu_nz t ht).1) else 1
    let vVal : Option (ZMod p) → (ZMod p)ˣ := fun t =>
      if ht : t ∈ S2 then Units.mk0 (dot3 n1 (lineMap a2 b2 t) / dot3 n3 (lineMap a2 b2 t))
        (div_ne_zero (hv_nz t ht).1 (hv_nz t ht).2) else 1
    let wVal : Option (ZMod p) → (ZMod p)ˣ := fun t =>
      if ht : t ∈ S3 then Units.mk0 (dot3 n2 (lineMap a3 b3 t) / dot3 n1 (lineMap a3 b3 t))
        (div_ne_zero (hw_nz t ht).2 (hw_nz t ht).1) else 1
    have hdiff0 : ∀ w : Fin 3 → ZMod p, dot3 n1 w = 0 → dot3 n2 w = 0 → dot3 n3 w = 0 → w = 0 := by
      intro w hw1 hw2 hw3; ext i
      have hdet0 : ∀ u v : Fin 3 → ZMod p, Matrix.det (Matrix.of ![w, u, v]) = 0 := by
        intro u v; have := det3_dot3_matrix n1 n2 n3 w u v
        rw [hw1, hw2, hw3, det3_eq] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_zero] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hconc
      fin_cases i
      · have := hdet0 ![0, 1, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
      · have := hdet0 ![1, 0, 0] ![0, 0, 1]; rw [det3_eq] at this; simp at this; exact this
      · have := hdet0 ![1, 0, 0] ![0, 1, 0]; rw [det3_eq] at this; simp at this; exact this
    refine ⟨p - 1, (p - 1) / 2, fun t => dlog (uVal t), fun t => dlog (vVal t), fun t => dlog (wVal t),
      Or.inr rfl, by omega, fun t _ => hdlog_lt _, fun t _ => hdlog_lt _, fun t _ => hdlog_lt _,
      ?_, ?_, ?_, ?_⟩
    · intro t1 ht1 t2 ht2 heq
      have hrat : dot3 n3 (lineMap a1 b1 t1) / dot3 n2 (lineMap a1 b1 t1) =
          dot3 n3 (lineMap a1 b1 t2) / dot3 n2 (lineMap a1 b1 t2) := by
        have h := congr_arg Units.val (hdlog_inj heq)
        have ht1' : t1 ∈ S1 := ht1; have ht2' : t2 ∈ S1 := ht2
        simp only [uVal, ht1', ht2', ↓reduceDIte, Units.val_mk0] at h; exact h
      let c := dot3 n2 (lineMap a1 b1 t1) / dot3 n2 (lineMap a1 b1 t2)
      have hpeq : PropEq (lineMap a1 b1 t1) (lineMap a1 b1 t2) := by
        refine ⟨c, div_ne_zero (hu_nz t1 ht1).1 (hu_nz t2 ht2).1,
          sub_eq_zero.mp (hdiff0 (lineMap a1 b1 t1 - c • lineMap a1 b1 t2) ?_ ?_ ?_)⟩
        · rw [dot3_sub_smul, hdot1 t1, hdot1 t2]; ring
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [(hu_nz t2 ht2).1]; ring
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [(hu_nz t1 ht1).1, (hu_nz t2 ht2).1] at hrat ⊢; linear_combination hrat
      by_contra hne; exact lineMap_not_propEq ha1 hb1 hab1 hne hpeq
    · intro t1 ht1 t2 ht2 heq
      have hrat : dot3 n1 (lineMap a2 b2 t1) / dot3 n3 (lineMap a2 b2 t1) =
          dot3 n1 (lineMap a2 b2 t2) / dot3 n3 (lineMap a2 b2 t2) := by
        have h := congr_arg Units.val (hdlog_inj heq)
        have ht1' : t1 ∈ S2 := ht1; have ht2' : t2 ∈ S2 := ht2
        simp only [vVal, ht1', ht2', ↓reduceDIte, Units.val_mk0] at h; exact h
      let c := dot3 n3 (lineMap a2 b2 t1) / dot3 n3 (lineMap a2 b2 t2)
      have hpeq : PropEq (lineMap a2 b2 t1) (lineMap a2 b2 t2) := by
        refine ⟨c, div_ne_zero (hv_nz t1 ht1).2 (hv_nz t2 ht2).2,
          sub_eq_zero.mp (hdiff0 (lineMap a2 b2 t1 - c • lineMap a2 b2 t2) ?_ ?_ ?_)⟩
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [(hv_nz t1 ht1).2, (hv_nz t2 ht2).2] at hrat ⊢; linear_combination hrat
        · rw [dot3_sub_smul, hdot2 t1, hdot2 t2]; ring
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [(hv_nz t2 ht2).2]; ring
      by_contra hne; exact lineMap_not_propEq ha2 hb2 hab2 hne hpeq
    · intro t1 ht1 t2 ht2 heq
      have hrat : dot3 n2 (lineMap a3 b3 t1) / dot3 n1 (lineMap a3 b3 t1) =
          dot3 n2 (lineMap a3 b3 t2) / dot3 n1 (lineMap a3 b3 t2) := by
        have h := congr_arg Units.val (hdlog_inj heq)
        have ht1' : t1 ∈ S3 := ht1; have ht2' : t2 ∈ S3 := ht2
        simp only [wVal, ht1', ht2', ↓reduceDIte, Units.val_mk0] at h; exact h
      let c := dot3 n1 (lineMap a3 b3 t1) / dot3 n1 (lineMap a3 b3 t2)
      have hpeq : PropEq (lineMap a3 b3 t1) (lineMap a3 b3 t2) := by
        refine ⟨c, div_ne_zero (hw_nz t1 ht1).1 (hw_nz t2 ht2).1,
          sub_eq_zero.mp (hdiff0 (lineMap a3 b3 t1 - c • lineMap a3 b3 t2) ?_ ?_ ?_)⟩
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [(hw_nz t2 ht2).1]; ring
        · rw [dot3_sub_smul]; dsimp only [c]; field_simp [(hw_nz t1 ht1).1, (hw_nz t2 ht2).1] at hrat ⊢; linear_combination hrat
        · rw [dot3_sub_smul, hdot3 t1, hdot3 t2]; ring
      by_contra hne; exact lineMap_not_propEq ha3 hb3 hab3 hne hpeq
    · intro t1 ht1 t2 ht2 t3 ht3 hcol
      apply hdlog_prod
      apply Units.ext
      simp only [Units.val_mul, Units.val_neg, Units.val_one, uVal, vVal, wVal, ht1, ht2, ht3,
        ↓reduceDIte, Units.val_mk0]
      have hdet0 := det3_dot3_matrix n1 n2 n3 (lineMap a1 b1 t1) (lineMap a2 b2 t2) (lineMap a3 b3 t3)
      rw [hcol, mul_zero, hdot1 t1, hdot2 t2, hdot3 t3, det3_eq] at hdet0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hdet0
      field_simp [(hu_nz t1 ht1).1, (hv_nz t2 ht2).2, (hw_nz t3 ht3).1]
      linear_combination hdet0

/-! ### 3. Pure-Integer Averaging Lemma for Bucketed Collinearity-Free Cells -/

/-- If `a, b < M` fall in the same bucket `B * a / M = B * b / M`, then `B * |a - b| < M`. -/
lemma bucket_diff_lt {B M a b : ℕ} (hM : 0 < M) (h : B * a / M = B * b / M) :
    B * a < B * b + M ∧ B * b < B * a + M := by
  have ha1 := Nat.div_mul_le_self (B * a) M
  have ha2 : B * a < (B * a / M + 1) * M := by
    have := Nat.lt_mul_div_succ (B * a) hM; linarith
  have hb1 := Nat.div_mul_le_self (B * b) M
  have hb2 : B * b < (B * b / M + 1) * M := by
    have := Nat.lt_mul_div_succ (B * b) hM; linarith
  rw [h] at ha1 ha2
  constructor <;> nlinarith

/-- If `(u1 + u2 + u3)` is outside the `3/B` circular neighborhood of `τ mod M`, then no
`(u1', u2', u3')` in the same buckets can satisfy `(u1' + u2' + u3') % M = τ`. -/
lemma no_collinear_in_same_buckets {B M τ u1 u2 u3 u1' u2' u3' : ℕ}
    (hB : 6 ≤ B) (hM : 0 < M) (hτ : τ < M)
    (h1 : B * u1 / M = B * u1' / M)
    (h2 : B * u2 / M = B * u2' / M)
    (h3 : B * u3 / M = B * u3' / M)
    (hgood : let d := (u1 + u2 + u3 + M - τ) % M; 3 * M ≤ B * d ∧ 3 * M ≤ B * (M - d)) :
    (u1' + u2' + u3') % M ≠ τ := by
  intro heq
  have hd1 := bucket_diff_lt hM h1
  have hd2 := bucket_diff_lt hM h2
  have hd3 := bucket_diff_lt hM h3
  set S := u1 + u2 + u3
  set S' := u1' + u2' + u3'
  have hS_diff1 : B * S < B * S' + 3 * M := by
    have : B * S = B * u1 + B * u2 + B * u3 := by ring
    have : B * S' = B * u1' + B * u2' + B * u3' := by ring
    omega
  have hS_diff2 : B * S' < B * S + 3 * M := by
    have : B * S = B * u1 + B * u2 + B * u3 := by ring
    have : B * S' = B * u1' + B * u2' + B * u3' := by ring
    omega
  -- Write S' = q' * M + τ and S + M - τ = q * M + d
  set d := (S + M - τ) % M
  have hd_lt : d < M := Nat.mod_lt _ hM
  have hq : S + M - τ = (S + M - τ) / M * M + d := by rw [mul_comm]; exact (Nat.div_add_mod _ M).symm
  have hq' : S' = S' / M * M + τ := by rw [mul_comm, ← heq]; exact (Nat.div_add_mod S' M).symm
  -- Hence (S + M) - (S' + M) = (q - q' - 1) * M + d, i.e. S - S' = k * M + d (in ℤ)!
  set q := (S + M - τ) / M
  set q' := S' / M
  have hrel : (S : ℤ) - (S' : ℤ) = ((q : ℤ) - (q' : ℤ) - 1) * (M : ℤ) + (d : ℤ) := by
    have h1z : (S : ℤ) + (M : ℤ) - (τ : ℤ) = (q : ℤ) * (M : ℤ) + (d : ℤ) := by omega
    have h2z : (S' : ℤ) = (q' : ℤ) * (M : ℤ) + (τ : ℤ) := by omega
    linarith
  set k : ℤ := (q : ℤ) - (q' : ℤ) - 1
  have hdiff_z1 : (B : ℤ) * ((S : ℤ) - (S' : ℤ)) < 3 * (M : ℤ) := by
    have : (B : ℤ) * (S : ℤ) < (B : ℤ) * (S' : ℤ) + 3 * (M : ℤ) := by exact_mod_cast hS_diff1
    linarith
  have hdiff_z2 : -(3 * (M : ℤ)) < (B : ℤ) * ((S : ℤ) - (S' : ℤ)) := by
    have : (B : ℤ) * (S' : ℤ) < (B : ℤ) * (S : ℤ) + 3 * (M : ℤ) := by exact_mod_cast hS_diff2
    linarith
  rw [hrel] at hdiff_z1 hdiff_z2
  have hg1 : 3 * (M : ℤ) ≤ (B : ℤ) * (d : ℤ) := by exact_mod_cast hgood.1
  have hg2 : 3 * (M : ℤ) ≤ (B : ℤ) * ((M : ℤ) - (d : ℤ)) := by
    have : (B : ℤ) * ((M - d : ℕ) : ℤ) = (B : ℤ) * ((M : ℤ) - (d : ℤ)) := by
      rw [Nat.cast_sub (le_of_lt hd_lt)]
    rw [← this]; exact_mod_cast hgood.2
  -- Now k ≤ -2 => B*(k*M + d) ≤ B*(-M) ≤ -6M < -3M; k ≥ 1 => B*(k*M + d) ≥ B*M ≥ 6M > 3M;
  -- k = 0 => B*d ≥ 3M; k = -1 => B*(d - M) ≤ -3M!
  have hB_pos : (0 : ℤ) ≤ (B : ℤ) := by omega
  have hM_pos : (0 : ℤ) ≤ (M : ℤ) := by omega
  have hBM : 6 * (M : ℤ) ≤ (B : ℤ) * (M : ℤ) := by
    exact mul_le_mul_of_nonneg_right (by omega : (6 : ℤ) ≤ (B : ℤ)) hM_pos
  have hBd_nn : (0 : ℤ) ≤ (B : ℤ) * (d : ℤ) := mul_nonneg hB_pos (by omega)
  by_cases hk0 : k = 0
  · rw [hk0] at hdiff_z1; linarith
  by_cases hkm1 : k = -1
  · rw [hkm1] at hdiff_z2; linarith
  by_cases hk_pos : 1 ≤ k
  · have h1 : (M : ℤ) ≤ k * (M : ℤ) := le_mul_of_one_le_left hM_pos hk_pos
    have h2 : (B : ℤ) * (M : ℤ) ≤ (B : ℤ) * (k * (M : ℤ)) := mul_le_mul_of_nonneg_left h1 hB_pos
    linarith
  · have hk_le : k ≤ -2 := by omega
    have h1 : k * (M : ℤ) ≤ -2 * (M : ℤ) := mul_le_mul_of_nonneg_right hk_le hM_pos
    have h2 : (B : ℤ) * (k * (M : ℤ)) ≤ (B : ℤ) * (-2 * (M : ℤ)) := mul_le_mul_of_nonneg_left h1 hB_pos
    have h3 : (B : ℤ) * (d : ℤ) ≤ (B : ℤ) * (M : ℤ) := mul_le_mul_of_nonneg_left (by omega) hB_pos
    linarith

/-- For fixed `u1, u2`, the number of `d ∈ Fin M` violating `3M ≤ B*d ∧ 3M ≤ B*(M - d)` is at
most `6 * M / B + 1`. -/
lemma card_bad_residues_le (B M : ℕ) (hB : 1 ≤ B) (_hM : 0 < M) :
    (Finset.univ.filter fun d : Fin M => ¬ (3 * M ≤ B * d.val ∧ 3 * M ≤ B * (M - d.val))).card ≤
      6 * M / B + 1 := by
  let S_low := Finset.univ.filter fun d : Fin M => B * d.val < 3 * M
  let S_high := Finset.univ.filter fun d : Fin M => B * (M - d.val) < 3 * M
  have hsub : (Finset.univ.filter fun d : Fin M => ¬ (3 * M ≤ B * d.val ∧ 3 * M ≤ B * (M - d.val))) ⊆
      S_low ∪ S_high := by
    intro d hd
    have hnot := (Finset.mem_filter.mp hd).2
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hlow : S_low.card ≤ (3 * M) / B + 1 := by
    let f : Fin M → ℕ := fun d => d.val
    have hsubI : S_low.image f ⊆ Finset.range ((3 * M) / B + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hlt := (Finset.mem_filter.mp hd).2
      rw [Finset.mem_range]
      have : d.val ≤ (3 * M) / B := by
        rw [Nat.le_div_iff_mul_le (by omega)]; linarith
      dsimp only [f]; omega
    calc S_low.card = (S_low.image f).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range ((3 * M) / B + 1)).card := Finset.card_le_card hsubI
      _ = (3 * M) / B + 1 := Finset.card_range _
  have hhigh : S_high.card ≤ (3 * M) / B := by
    let f : Fin M → ℕ := fun d => M - d.val - 1
    have hf_inj : Function.Injective f := fun a b h => Fin.ext (by dsimp only [f] at h; omega)
    have hsubI : S_high.image f ⊆ Finset.range ((3 * M) / B) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hlt := (Finset.mem_filter.mp hd).2
      rw [Finset.mem_range]
      have hpos : 1 ≤ M - d.val := by omega
      have h1 : B * (M - d.val - 1) + B = B * (M - d.val) := by
        have : M - d.val - 1 + 1 = M - d.val := by omega
        calc B * (M - d.val - 1) + B = B * (M - d.val - 1 + 1) := by ring
          _ = B * (M - d.val) := by rw [this]
      have h2 : B * ((M - d.val - 1) + 1) ≤ 3 * M := by nlinarith
      have h3 : (M - d.val - 1) + 1 ≤ (3 * M) / B := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      dsimp only [f]; omega
    calc S_high.card = (S_high.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.range ((3 * M) / B)).card := Finset.card_le_card hsubI
      _ = (3 * M) / B := Finset.card_range _
  have hdiv2 : 2 * ((3 * M) / B) ≤ (6 * M) / B := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.div_mul_le_self (3 * M) B
    linarith
  calc (Finset.univ.filter fun d : Fin M => ¬ (3 * M ≤ B * d.val ∧ 3 * M ≤ B * (M - d.val))).card
      ≤ (S_low ∪ S_high).card := Finset.card_le_card hsub
    _ ≤ S_low.card + S_high.card := Finset.card_union_le _ _
    _ ≤ 6 * M / B + 1 := by omega

/-! ### 4. Main Lemma 7 (`lem:cells`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 7** (`lem:cells`): Anchor placement preserving exact symbolic collinearity and
construction of `k`-element sets `P_i ⊆ L_i` satisfying Conditions (1), (2), and (3). -/
theorem lemma7_cells {N L r : ℕ} (hr : 1 ≤ r) (C : GenericBinaryCircuit N L)
    (rep : Fin r → Fin L)
    (𝒜 : Finset (Fin (3 + L)))
    (anch1 anch2 : Fin r → Fin (3 + L))
    (lineOf : Fin L → Fin r)
    (hsrcA : ∀ u : Fin (3 + L), u.val < 3 → u ∈ 𝒜)
    (hA_card : 𝒜.card ≤ 3 + 2 * r)
    (hdist_lines : ∀ i j : Fin r, i ≠ j → ¬ C.SameLine (rep i) (rep j))
    (hlineOf : ∀ w : Fin L, C.SameLine (rep (lineOf w)) w)
    (hanch : ∀ i : Fin r, anch1 i ∈ 𝒜 ∧ anch2 i ∈ 𝒜 ∧ (anch1 i).val < (anch2 i).val ∧
      C.OnGateLine (rep i) (anch1 i) ∧ C.OnGateLine (rep i) (anch2 i))
    (hanch_lt : ∀ w : Fin L, (anch1 (lineOf w)).val < 3 + w.val ∧ (anch2 (lineOf w)).val < 3 + w.val)
    (k : ℕ) (hk : 1 ≤ k)
    (p : ℕ) [Fact p.Prime]
    (hp : max (2 * (100 * (r + 1) ^ 3))
      (8 * r * (100 * (r + 1) ^ 3) ^ ((r - 1).choose 2) * (1 + r * (3 + 2 * r)) * k) ≤ p) :
    ∃ (v : Fin (3 + L) → (Fin 3 → ZMod p))
      (P : Fin r → Finset (Fin 3 → ZMod p)),
      (∀ a ∈ 𝒜, v a ≠ 0) ∧
      (∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → ¬ PropEq (v a) (v b)) ∧
      (∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ c ∈ 𝒜, Collinear (v a) (v b) (v c) ↔ C.SymCollinear a b c) ∧
      (∀ i : Fin r, (P i).card = k ∧
        (∀ q ∈ P i, q ≠ 0 ∧ Collinear (v (anch1 i)) (v (anch2 i)) q) ∧
        (∀ q1 ∈ P i, ∀ q2 ∈ P i, q1 ≠ q2 → ¬ PropEq q1 q2)) ∧
      -- Condition (1)
      (∀ i : Fin r, ∀ q ∈ P i,
        (∀ a ∈ 𝒜, ¬ PropEq q (v a)) ∧
        (∀ j : Fin r, j ≠ i → ¬ Collinear (v (anch1 j)) (v (anch2 j)) q) ∧
        (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y →
          ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) →
          ¬ Collinear (v x) (v y) q)) ∧
      -- Condition (2)
      (∀ i1 i2 i3 : Fin r, i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        ∀ q1 ∈ P i1, ∀ q2 ∈ P i2, ∀ q3 ∈ P i3, ¬ Collinear q1 q2 q3) ∧
      -- Condition (3)
      (∀ a ∈ 𝒜, ∀ i j : Fin r, i ≠ j →
        ∀ q1 ∈ P i, ∀ q2 ∈ P j, ¬ Collinear (v a) q1 q2) := by
  set b := 3 + 2 * r with hb_def
  set B := 100 * (r + 1) ^ 3 with hB_def
  set H := B ^ ((r - 1).choose 2) with hH_def
  have hp_2B : 2 * B ≤ p := le_trans (le_max_left _ _) hp
  have hp_big : 8 * r * H * (1 + r * b) * k ≤ p := le_trans (le_max_right _ _) hp
  have hB_ge : 800 ≤ B := by
    have h1 : 2 ≤ r + 1 := by omega
    have h2 : (r + 1) ^ 3 = (r + 1) * (r + 1) * (r + 1) := by ring
    have h3 : 8 ≤ (r + 1) ^ 3 := by rw [h2]; nlinarith
    omega
  have hp3 : 3 ≤ p := by omega
  -- Helper: two anchors on line i determine line i symbolically
  have honLine_iff : ∀ (i : Fin r) (x : Fin (3 + L)),
      C.OnGateLine (rep i) x ↔ C.SymCollinear (anch1 i) (anch2 i) x := by
    intro i x
    have ha12_ne : anch1 i ≠ anch2 i := fun h => by have := (hanch i).2.2.1; rw [h] at this; omega
    constructor
    · intro hx
      exact C.symCollinear_of_on_line (C.par_ne (rep i)) (hanch i).2.2.2.1 (hanch i).2.2.2.2 hx
    · intro hx
      have h1 : C.SymCollinear (anch1 i) (anch2 i) (C.parA (rep i)) :=
        C.symCollinear_of_on_line (C.par_ne (rep i)) (hanch i).2.2.2.1 (hanch i).2.2.2.2 (C.onGateLine_parA (rep i))
      have h2 : C.SymCollinear (anch1 i) (anch2 i) (C.parC (rep i)) :=
        C.symCollinear_of_on_line (C.par_ne (rep i)) (hanch i).2.2.2.1 (hanch i).2.2.2.2 (C.onGateLine_parC (rep i))
      exact C.symCollinear_of_on_line ha12_ne h1 h2 hx
  -- Step 1: Inductive anchor placement on 𝒜_m := {a ∈ 𝒜 | a.val < m} for m = 3, ..., 3 + L!
  have hplace : ∀ m : ℕ, m ≤ 3 + L → 3 ≤ m →
      ∃ v : Fin (3 + L) → (Fin 3 → ZMod p),
        (∀ a ∈ 𝒜.filter (fun a => a.val < m), v a ≠ 0) ∧
        (∀ a ∈ 𝒜.filter (fun a => a.val < m), ∀ a' ∈ 𝒜.filter (fun a => a.val < m), a ≠ a' → ¬ PropEq (v a) (v a')) ∧
        (∀ a ∈ 𝒜.filter (fun a => a.val < m), ∀ a' ∈ 𝒜.filter (fun a => a.val < m), ∀ a'' ∈ 𝒜.filter (fun a => a.val < m),
          Collinear (v a) (v a') (v a'') ↔ C.SymCollinear a a' a'') := by
    intro m hm h3m
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 3
      · -- Base case m + 1 = 3: place 0, 1, 2 as standard basis!
        have hm_eq : m + 1 = 3 := by omega
        let v0 : Fin (3 + L) → (Fin 3 → ZMod p) := fun u =>
          if u.val = 0 then ![1, 0, 0] else if u.val = 1 then ![0, 1, 0] else ![0, 0, 1]
        have hv0_nz : ∀ a : Fin (3 + L), v0 a ≠ 0 := by
          intro a; dsimp only [v0]; split_ifs
          · intro h; exact one_ne_zero (congr_fun h 0)
          · intro h; exact one_ne_zero (congr_fun h 1)
          · intro h; exact one_ne_zero (congr_fun h 2)
        refine ⟨v0, fun a _ => hv0_nz a, ?_, ?_⟩
        · intro a ha a' ha' hne
          have ha3 : a.val < 3 := by have := (Finset.mem_filter.mp ha).2; omega
          have ha'3 : a'.val < 3 := by have := (Finset.mem_filter.mp ha').2; omega
          have hval : a.val ≠ a'.val := fun h => hne (Fin.ext h)
          rintro ⟨c, hc, heq⟩
          dsimp only [v0] at heq
          interval_cases a.val <;> interval_cases a'.val <;> simp_all
          all_goals first
            | (have := congr_fun heq 0; simp at this)
            | (have := congr_fun heq 1; simp at this)
            | (have := congr_fun heq 2; simp at this)
        · intro a ha a' ha' a'' ha''
          have h1 : a.val < 3 := by have := (Finset.mem_filter.mp ha).2; omega
          have h2 : a'.val < 3 := by have := (Finset.mem_filter.mp ha').2; omega
          have h3 : a''.val < 3 := by have := (Finset.mem_filter.mp ha'').2; omega
          -- Both Collinear and SymCollinear hold iff two of a, a', a'' are equal!
          have hsym_std : ∀ u : Fin (3 + L), u.val < 3 →
              C.symVec u = if u.val = 0 then ![1, 0, 0] else if u.val = 1 then ![0, 1, 0] else ![0, 0, 1] := by
            intro u hu
            interval_cases hu_v : u.val
            · rw [show u = ⟨0, by omega⟩ from Fin.ext hu_v, C.symVec_zero]; simp
            · rw [show u = ⟨1, by omega⟩ from Fin.ext hu_v, C.symVec_one]; simp
            · rw [show u = ⟨2, by omega⟩ from Fin.ext hu_v, C.symVec_two]; simp
          unfold Collinear GenericBinaryCircuit.SymCollinear
          rw [det3_eq, det3_eq, hsym_std a h1, hsym_std a' h2, hsym_std a'' h3]
          dsimp only [v0]
          interval_cases a.val <;> interval_cases a'.val <;> interval_cases a''.val <;> simp
      · -- Inductive step m ≥ 3: consider vertex u0 = ⟨m, _⟩ = 3 + w0!
        obtain ⟨v, hv_nz, hv_inj, hv_col⟩ := ih (by omega) (by omega)
        let u0 : Fin (3 + L) := ⟨m, by omega⟩
        by_cases hu0A : u0 ∈ 𝒜
        · let w0 : Fin L := ⟨m - 3, by omega⟩
          have hw0_val : w0.val = m - 3 := rfl
          have hu0_eq : u0 = ⟨3 + w0.val, by omega⟩ := Fin.ext (by dsimp only [u0, w0]; omega)
          let i0 := lineOf w0
          let u1 := anch1 i0
          let u2 := anch2 i0
          have hu1_lt : u1.val < m := by have := (hanch_lt w0).1; change u1.val < 3 + w0.val at this; omega
          have hu2_lt : u2.val < m := by have := (hanch_lt w0).2; change u2.val < 3 + w0.val at this; omega
          have hu1_prev : u1 ∈ 𝒜.filter (fun a => a.val < m) := Finset.mem_filter.mpr ⟨(hanch i0).1, hu1_lt⟩
          have hu2_prev : u2 ∈ 𝒜.filter (fun a => a.val < m) := Finset.mem_filter.mpr ⟨(hanch i0).2.1, hu2_lt⟩
          have hu12_ne : u1 ≠ u2 := fun h => by have := (hanch i0).2.2.1; change u1.val < u2.val at this; rw [h] at this; omega
          have hv1_nz : v u1 ≠ 0 := hv_nz u1 hu1_prev
          have hv2_nz : v u2 ≠ 0 := hv_nz u2 hu2_prev
          have hv12_np : ¬ PropEq (v u1) (v u2) := hv_inj u1 hu1_prev u2 hu2_prev hu12_ne
          -- Bad points on lineMap (v u1) (v u2)
          let Aprev := 𝒜.filter fun a => a.val < m
          let bad1 := Finset.univ.filter fun t : Option (ZMod p) =>
            ∃ x ∈ Aprev, PropEq (lineMap (v u1) (v u2) t) (v x)
          let bad2 := Finset.univ.filter fun t : Option (ZMod p) =>
            ∃ x ∈ Aprev, ∃ y ∈ Aprev, x < y ∧
              ¬ (C.SymCollinear u1 u2 x ∧ C.SymCollinear u1 u2 y) ∧
              Collinear (v x) (v y) (lineMap (v u1) (v u2) t)
          have hbad1_le : bad1.card ≤ Aprev.card := by
            have hsub : bad1 ⊆ Aprev.biUnion fun x => Finset.univ.filter fun t => PropEq (lineMap (v u1) (v u2) t) (v x) := by
              intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨x, hx, hpeq⟩
              exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq⟩⟩
            calc bad1.card ≤ ∑ x ∈ Aprev, (Finset.univ.filter fun t => PropEq (lineMap (v u1) (v u2) t) (v x)).card :=
                  (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              _ ≤ ∑ _x ∈ Aprev, 1 := Finset.sum_le_sum fun x _ => card_line_propEq_le_one hv1_nz hv2_nz hv12_np
              _ = Aprev.card := by simp
          have hbad2_le : bad2.card ≤ Aprev.card.choose 2 := by
            have hsub : bad2 ⊆ (Aprev.powersetCard 2).biUnion fun s =>
                Finset.univ.filter fun t : Option (ZMod p) =>
                  ∃ x ∈ s, ∃ y ∈ s, x < y ∧ ¬ (C.SymCollinear u1 u2 x ∧ C.SymCollinear u1 u2 y) ∧
                    Collinear (v x) (v y) (lineMap (v u1) (v u2) t) := by
              intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨x, hx, y, hy, hlt, hnot, hcol⟩
              exact Finset.mem_biUnion.mpr ⟨{x, y}, Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), Finset.card_pair (ne_of_lt hlt)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by simp, y, by simp, hlt, hnot, hcol⟩⟩
            have hper : ∀ s ∈ Aprev.powersetCard 2,
                (Finset.univ.filter fun t : Option (ZMod p) =>
                  ∃ x ∈ s, ∃ y ∈ s, x < y ∧ ¬ (C.SymCollinear u1 u2 x ∧ C.SymCollinear u1 u2 y) ∧
                    Collinear (v x) (v y) (lineMap (v u1) (v u2) t)).card ≤ 1 := by
              intro s hs
              rcases Finset.mem_powersetCard.mp hs with ⟨hsubA, hcard2⟩
              rw [Finset.card_eq_two] at hcard2; rcases hcard2 with ⟨x1, x2, hne, rfl⟩
              have hx1A : x1 ∈ Aprev := hsubA (by simp)
              have hx2A : x2 ∈ Aprev := hsubA (by simp)
              by_cases hboth : C.SymCollinear u1 u2 x1 ∧ C.SymCollinear u1 u2 x2
              · have hemp : (Finset.univ.filter fun t : Option (ZMod p) =>
                    ∃ x ∈ ({x1, x2} : Finset _), ∃ y ∈ ({x1, x2} : Finset _), x < y ∧
                      ¬ (C.SymCollinear u1 u2 x ∧ C.SymCollinear u1 u2 y) ∧
                      Collinear (v x) (v y) (lineMap (v u1) (v u2) t)) = ∅ := by
                  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                  rintro ⟨x, hx, y, hy, hlt, hnot, _⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                  · exact ne_of_lt hlt rfl
                  · exact hnot hboth
                  · exact hnot ⟨hboth.2, hboth.1⟩
                  · exact ne_of_lt hlt rfl
                rw [hemp]; simp
              · have hnot_col : ¬ (Collinear (v u1) (v u2) (v x1) ∧ Collinear (v u1) (v u2) (v x2)) := fun ⟨c1, c2⟩ =>
                  hboth ⟨(hv_col u1 hu1_prev u2 hu2_prev x1 hx1A).mp c1, (hv_col u1 hu1_prev u2 hu2_prev x2 hx2A).mp c2⟩
                have hsub1 : (Finset.univ.filter fun t : Option (ZMod p) =>
                    ∃ x ∈ ({x1, x2} : Finset _), ∃ y ∈ ({x1, x2} : Finset _), x < y ∧
                      ¬ (C.SymCollinear u1 u2 x ∧ C.SymCollinear u1 u2 y) ∧
                      Collinear (v x) (v y) (lineMap (v u1) (v u2) t)) ⊆
                    Finset.univ.filter fun t => Collinear (v x1) (v x2) (lineMap (v u1) (v u2) t) := by
                  intro t ht
                  rcases (Finset.mem_filter.mp ht).2 with ⟨x, hx, y, hy, hlt, _, hcol⟩
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                  · exact absurd rfl (ne_of_lt hlt)
                  · exact hcol
                  · unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol
                  · exact absurd rfl (ne_of_lt hlt)
                exact (Finset.card_le_card hsub1).trans
                  (card_line_inter_line_le_one hv1_nz hv2_nz hv12_np (hv_nz x1 hx1A) (hv_nz x2 hx2A)
                    (hv_inj x1 hx1A x2 hx2A hne) hnot_col)
            calc bad2.card ≤ ∑ s ∈ Aprev.powersetCard 2, _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              _ ≤ ∑ _s ∈ Aprev.powersetCard 2, 1 := Finset.sum_le_sum hper
              _ = Aprev.card.choose 2 := by simp [Finset.card_powersetCard]
          have hAprev_lt : Aprev.card ≤ b - 1 := by
            have hnot : u0 ∉ Aprev := fun h => by have := (Finset.mem_filter.mp h).2; dsimp only [u0] at this; omega
            have hsub : insert u0 Aprev ⊆ 𝒜 := Finset.insert_subset hu0A (Finset.filter_subset _ _)
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot] at this
            omega
          have hbad_lt : (bad1 ∪ bad2).card < Fintype.card (Option (ZMod p)) := by
            rw [Fintype.card_option, ZMod.card]
            have h1 : Aprev.card + Aprev.card.choose 2 = (Aprev.card + 1).choose 2 := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right]
            have h2 : (Aprev.card + 1).choose 2 ≤ b.choose 2 := Nat.choose_le_choose 2 (by omega)
            have h3 : b.choose 2 ≤ b * b := by
              rw [Nat.choose_two_right]
              exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left b (Nat.sub_le b 1))
            have h4 : b * b < 2 * B := by
              have hcube : (r + 1) ^ 3 = (r + 1) * (r + 1) * (r + 1) := by ring
              have : b = 3 + 2 * r := rfl
              have : B = 100 * (r + 1) ^ 3 := rfl
              nlinarith
            have := Finset.card_union_le bad1 bad2
            omega
          have hex_good : ∃ t : Option (ZMod p), t ∉ bad1 ∪ bad2 := by
            by_contra hno; push Not at hno
            have := Finset.card_le_card (show (Finset.univ : Finset (Option (ZMod p))) ⊆ bad1 ∪ bad2 from fun t _ => hno t)
            rw [Finset.card_univ] at this; omega
          rcases hex_good with ⟨tGood, htGood⟩
          simp only [Finset.mem_union, not_or] at htGood
          rcases htGood with ⟨hnot1, hnot2⟩
          let q0 := lineMap (v u1) (v u2) tGood
          have hAm_eq : 𝒜.filter (fun a => a.val < m + 1) = insert u0 Aprev := by
            ext x; simp only [Aprev, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hxA, hxlt⟩
              by_cases hxm : x.val = m
              · exact Or.inl (Fin.ext hxm)
              · exact Or.inr ⟨hxA, by omega⟩
            · rintro (rfl | ⟨hxA, hxlt⟩)
              · exact ⟨hu0A, by dsimp only [u0]; omega⟩
              · exact ⟨hxA, by omega⟩
          have hu0_not_prev : u0 ∉ Aprev := fun h => by have := (Finset.mem_filter.mp h).2; dsimp only [u0] at this; omega
          refine ⟨Function.update v u0 q0, ?_, ?_, ?_⟩
          · intro a ha; rw [hAm_eq, Finset.mem_insert] at ha
            rcases ha with rfl | hap
            · rw [Function.update_self]; exact lineMap_ne_zero hv1_nz hv2_nz hv12_np tGood
            · rw [Function.update_of_ne (show a ≠ u0 from fun h => hu0_not_prev (h ▸ hap))]; exact hv_nz a hap
          · intro a ha a' ha' hne; rw [hAm_eq, Finset.mem_insert] at ha ha'
            rcases ha with rfl | hap <;> rcases ha' with rfl | ha'p
            · exact absurd rfl hne
            · rw [Function.update_self, Function.update_of_ne (show a' ≠ u0 from fun h => hu0_not_prev (h ▸ ha'p))]
              exact fun hpeq => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a', ha'p, hpeq⟩)
            · rw [Function.update_self, Function.update_of_ne (show a ≠ u0 from fun h => hu0_not_prev (h ▸ hap))]
              exact fun hpeq => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hap, propEq_symm hpeq⟩)
            · rw [Function.update_of_ne (show a ≠ u0 from fun h => hu0_not_prev (h ▸ hap)),
                Function.update_of_ne (show a' ≠ u0 from fun h => hu0_not_prev (h ▸ ha'p))]
              exact hv_inj a hap a' ha'p hne
          · -- Exact collinearity preservation on insert u0 Aprev!
            have hcol_u0 : ∀ x ∈ Aprev, ∀ y ∈ Aprev,
                Collinear (v x) (v y) q0 ↔ C.SymCollinear x y u0 := by
              intro x hx y hy
              by_cases hxy : x = y
              · subst hxy
                constructor
                · intro _; unfold GenericBinaryCircuit.SymCollinear; rw [det3_eq]; ring
                · intro _; unfold Collinear; rw [det3_eq]; ring
              · constructor
                · intro hcol
                  have hboth : C.SymCollinear u1 u2 x ∧ C.SymCollinear u1 u2 y := by
                    by_contra hnot
                    rcases lt_or_gt_of_ne hxy with hlt | hgt
                    · exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, hy, hlt, hnot, hcol⟩)
                    · have hcol' : Collinear (v y) (v x) q0 := by
                        unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol
                      exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, x, hx, hgt,
                        fun ⟨h2, h1⟩ => hnot ⟨h1, h2⟩, hcol'⟩)
                  have hu0_on : C.SymCollinear u1 u2 u0 :=
                    (honLine_iff i0 u0).mp (by rw [hu0_eq]; exact C.onGateLine_of_sameLine (hlineOf w0) (C.onGateLine_self w0))
                  exact C.symCollinear_of_on_line hu12_ne hboth.1 hboth.2 hu0_on
                · intro hsym
                  rw [hu0_eq] at hsym
                  have hx_lt : x.val < 3 + w0.val := by have := (Finset.mem_filter.mp hx).2; dsimp only [w0]; omega
                  have hy_lt : y.val < 3 + w0.val := by have := (Finset.mem_filter.mp hy).2; dsimp only [w0]; omega
                  have hpar := (lemma6_part1_distinct_and_lines C).2 w0 x y hx_lt hy_lt hsym
                  -- Since parA w0 ≠ parC w0 both lie on line (x, y) AND on line i0, x and y lie on line i0!
                  have hx_on : C.SymCollinear u1 u2 x := by
                    have hxx : C.SymCollinear x y x := by unfold GenericBinaryCircuit.SymCollinear; rw [det3_eq]; ring
                    have h1 : C.SymCollinear (C.parA w0) (C.parC w0) x := C.symCollinear_of_on_line hxy hpar.1 hpar.2 hxx
                    exact (honLine_iff i0 x).mp (C.onGateLine_of_sameLine (hlineOf w0) h1)
                  have hy_on : C.SymCollinear u1 u2 y := by
                    have hyy : C.SymCollinear x y y := by unfold GenericBinaryCircuit.SymCollinear; rw [det3_eq]; ring
                    have h1 : C.SymCollinear (C.parA w0) (C.parC w0) y := C.symCollinear_of_on_line hxy hpar.1 hpar.2 hyy
                    exact (honLine_iff i0 y).mp (C.onGateLine_of_sameLine (hlineOf w0) h1)
                  have hcx := (collinear_iff_mem_span_pair hv1_nz hv2_nz hv12_np).mp ((hv_col u1 hu1_prev u2 hu2_prev x hx).mpr hx_on)
                  have hcy := (collinear_iff_mem_span_pair hv1_nz hv2_nz hv12_np).mp ((hv_col u1 hu1_prev u2 hu2_prev y hy).mpr hy_on)
                  have hcq := lineMap_mem_span (v u1) (v u2) tGood
                  rw [Submodule.mem_span_pair] at hcx hcy hcq
                  rcases hcx with ⟨r1, s1, he1⟩; rcases hcy with ⟨r2, s2, he2⟩; rcases hcq with ⟨r3, s3, he3⟩
                  unfold Collinear; change Matrix.det (Matrix.of ![v x, v y, lineMap (v u1) (v u2) tGood]) = 0
                  rw [← he1, ← he2, ← he3, det3_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            intro a ha a' ha' a'' ha''
            have hdupl : ∀ u v : Fin (3 + L), ∀ w1 w2 : Fin 3 → ZMod p,
                (Collinear w1 w1 w2 ↔ C.SymCollinear u u v) ∧
                (Collinear w1 w2 w1 ↔ C.SymCollinear u v u) ∧
                (Collinear w2 w1 w1 ↔ C.SymCollinear v u u) := fun u v w1 w2 =>
              ⟨⟨fun _ => by unfold GenericBinaryCircuit.SymCollinear; rw [det3_eq]; ring,
                fun _ => by unfold Collinear; rw [det3_eq]; ring⟩,
               ⟨fun _ => by unfold GenericBinaryCircuit.SymCollinear; rw [det3_eq]; ring,
                fun _ => by unfold Collinear; rw [det3_eq]; ring⟩,
               ⟨fun _ => by unfold GenericBinaryCircuit.SymCollinear; rw [det3_eq]; ring,
                fun _ => by unfold Collinear; rw [det3_eq]; ring⟩⟩
            rw [hAm_eq, Finset.mem_insert] at ha ha' ha''
            rcases ha with rfl | hap <;> rcases ha' with rfl | ha'p <;> rcases ha'' with rfl | ha''p
            · exact (hdupl u0 u0 _ _).1
            · exact (hdupl u0 a'' _ _).1
            · exact (hdupl u0 a' _ _).2.1
            · rw [Function.update_self,
                Function.update_of_ne (show a' ≠ u0 from fun h => hu0_not_prev (h ▸ ha'p)),
                Function.update_of_ne (show a'' ≠ u0 from fun h => hu0_not_prev (h ▸ ha''p))]
              have h := hcol_u0 a' ha'p a'' ha''p
              constructor
              · intro hc; exact (C.symCollinear_perm (h.mp (by unfold Collinear at hc ⊢; rw [det3_eq] at hc ⊢; linear_combination hc))).2.2.2.1
              · intro hs; have hc := h.mpr (C.symCollinear_perm hs).2.2.1
                unfold Collinear at hc ⊢; rw [det3_eq] at hc ⊢; linear_combination hc
            · exact (hdupl u0 a _ _).2.2
            · rw [Function.update_self,
                Function.update_of_ne (show a ≠ u0 from fun h => hu0_not_prev (h ▸ hap)),
                Function.update_of_ne (show a'' ≠ u0 from fun h => hu0_not_prev (h ▸ ha''p))]
              have h := hcol_u0 a hap a'' ha''p
              constructor
              · intro hc; exact (C.symCollinear_perm (h.mp (by unfold Collinear at hc ⊢; rw [det3_eq] at hc ⊢; linear_combination -hc))).1
              · intro hs; have hc := h.mpr (C.symCollinear_perm hs).1
                unfold Collinear at hc ⊢; rw [det3_eq] at hc ⊢; linear_combination -hc
            · rw [Function.update_self,
                Function.update_of_ne (show a ≠ u0 from fun h => hu0_not_prev (h ▸ hap)),
                Function.update_of_ne (show a' ≠ u0 from fun h => hu0_not_prev (h ▸ ha'p))]
              exact hcol_u0 a hap a' ha'p
            · rw [Function.update_of_ne (show a ≠ u0 from fun h => hu0_not_prev (h ▸ hap)),
                Function.update_of_ne (show a' ≠ u0 from fun h => hu0_not_prev (h ▸ ha'p)),
                Function.update_of_ne (show a'' ≠ u0 from fun h => hu0_not_prev (h ▸ ha''p))]
              exact hv_col a hap a' ha'p a'' ha''p
        · -- u0 ∉ 𝒜: Am unchanged!
          have hAm_eq : 𝒜.filter (fun a => a.val < m + 1) = 𝒜.filter (fun a => a.val < m) := by
            ext x; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxA, hxlt⟩; refine ⟨hxA, ?_⟩
              by_contra hge; have hxm : x = u0 := Fin.ext (by dsimp only [u0]; omega)
              exact hu0A (hxm ▸ hxA)
            · rintro ⟨hxA, hxlt⟩; exact ⟨hxA, by omega⟩
          rw [hAm_eq]; exact ⟨v, hv_nz, hv_inj, hv_col⟩
  obtain ⟨v, hv_nz, hv_inj, hv_col⟩ := hplace (3 + L) (le_refl _) (by omega)
  have hA_full : 𝒜.filter (fun a => a.val < 3 + L) = 𝒜 := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact x.isLt
  rw [hA_full] at hv_nz hv_inj hv_col
  -- Helper facts about the r lines L_i = lineMap (v (anch1 i)) (v (anch2 i))
  have ha1_nz : ∀ i : Fin r, v (anch1 i) ≠ 0 := fun i => hv_nz (anch1 i) (hanch i).1
  have ha2_nz : ∀ i : Fin r, v (anch2 i) ≠ 0 := fun i => hv_nz (anch2 i) (hanch i).2.1
  have ha12_ne : ∀ i : Fin r, anch1 i ≠ anch2 i := fun i h => by have := (hanch i).2.2.1; rw [h] at this; omega
  have ha12_np : ∀ i : Fin r, ¬ PropEq (v (anch1 i)) (v (anch2 i)) := fun i =>
    hv_inj (anch1 i) (hanch i).1 (anch2 i) (hanch i).2.1 (ha12_ne i)
  have hlines_dist : ∀ i j : Fin r, i ≠ j →
      ¬ (Collinear (v (anch1 i)) (v (anch2 i)) (v (anch1 j)) ∧
         Collinear (v (anch1 i)) (v (anch2 i)) (v (anch2 j))) := by
    intro i j hij ⟨h1, h2⟩
    have hs1 : C.OnGateLine (rep i) (anch1 j) := (honLine_iff i _).mpr ((hv_col _ (hanch i).1 _ (hanch i).2.1 _ (hanch j).1).mp h1)
    have hs2 : C.OnGateLine (rep i) (anch2 j) := (honLine_iff i _).mpr ((hv_col _ (hanch i).1 _ (hanch i).2.1 _ (hanch j).2.1).mp h2)
    have h1' : C.SymCollinear (anch1 j) (anch2 j) (C.parA (rep i)) :=
      C.symCollinear_of_on_line (C.par_ne (rep i)) hs1 hs2 (C.onGateLine_parA (rep i))
    have h2' : C.SymCollinear (anch1 j) (anch2 j) (C.parC (rep i)) :=
      C.symCollinear_of_on_line (C.par_ne (rep i)) hs1 hs2 (C.onGateLine_parC (rep i))
    have hpA : C.OnGateLine (rep i) (C.parA (rep j)) := by
      have hja : C.SymCollinear (anch1 j) (anch2 j) (C.parA (rep j)) :=
        (honLine_iff j (C.parA (rep j))).mp (C.onGateLine_parA (rep j))
      exact C.symCollinear_of_on_line (ha12_ne j) h1' h2' hja
    have hpC : C.OnGateLine (rep i) (C.parC (rep j)) := by
      have hjc : C.SymCollinear (anch1 j) (anch2 j) (C.parC (rep j)) :=
        (honLine_iff j (C.parC (rep j))).mp (C.onGateLine_parC (rep j))
      exact C.symCollinear_of_on_line (ha12_ne j) h1' h2' hjc
    exact hdist_lines i j hij ⟨hpA, hpC⟩
  -- Step 2: Survivor sets S i ⊆ Option (ZMod p)
  let pt : Fin r → Option (ZMod p) → (Fin 3 → ZMod p) := fun i t => lineMap (v (anch1 i)) (v (anch2 i)) t
  let S : Fin r → Finset (Option (ZMod p)) := fun i =>
    Finset.univ.filter fun t =>
      (∀ a ∈ 𝒜, ¬ PropEq (pt i t) (v a)) ∧
      (∀ j : Fin r, j ≠ i → ¬ Collinear (v (anch1 j)) (v (anch2 j)) (pt i t)) ∧
      (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y →
        ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) →
        ¬ Collinear (v x) (v y) (pt i t))
  have hS_card : ∀ i : Fin r, p ≤ 2 * (S i).card := by
    intro i
    let del1 := Finset.univ.filter fun t : Option (ZMod p) => ∃ a ∈ 𝒜, PropEq (pt i t) (v a)
    let del2 := Finset.univ.filter fun t : Option (ZMod p) => ∃ j : Fin r, j ≠ i ∧ Collinear (v (anch1 j)) (v (anch2 j)) (pt i t)
    let del3 := Finset.univ.filter fun t : Option (ZMod p) =>
      ∃ x ∈ 𝒜, ∃ y ∈ 𝒜, x < y ∧ ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) ∧
        Collinear (v x) (v y) (pt i t)
    have hdel1 : del1.card ≤ b := by
      have hsub : del1 ⊆ 𝒜.biUnion fun a => Finset.univ.filter fun t => PropEq (pt i t) (v a) := by
        intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨a, ha, hpeq⟩
        exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq⟩⟩
      calc del1.card ≤ ∑ a ∈ 𝒜, (Finset.univ.filter fun t => PropEq (pt i t) (v a)).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ 𝒜, 1 := Finset.sum_le_sum fun a _ => card_line_propEq_le_one (ha1_nz i) (ha2_nz i) (ha12_np i)
        _ = 𝒜.card := by simp
        _ ≤ b := hA_card
    have hdel2 : del2.card ≤ r - 1 := by
      have hsub : del2 ⊆ (Finset.univ.erase i).biUnion fun j =>
          Finset.univ.filter fun t => Collinear (v (anch1 j)) (v (anch2 j)) (pt i t) := by
        intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨j, hji, hcol⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩
      calc del2.card ≤ ∑ j ∈ Finset.univ.erase i, (Finset.univ.filter fun t => Collinear (v (anch1 j)) (v (anch2 j)) (pt i t)).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j hj =>
            card_line_inter_line_le_one (ha1_nz i) (ha2_nz i) (ha12_np i) (ha1_nz j) (ha2_nz j) (ha12_np j)
              (hlines_dist i j (Finset.ne_of_mem_erase hj).symm)
        _ = (Finset.univ.erase i).card := by simp
        _ = r - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hdel3 : del3.card ≤ b.choose 2 := by
      have hsub : del3 ⊆ (𝒜.powersetCard 2).biUnion fun s =>
          Finset.univ.filter fun t : Option (ZMod p) =>
            ∃ x ∈ s, ∃ y ∈ s, x < y ∧ ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) ∧
              Collinear (v x) (v y) (pt i t) := by
        intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨x, hx, y, hy, hlt, hnot, hcol⟩
        exact Finset.mem_biUnion.mpr ⟨{x, y}, Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), Finset.card_pair (ne_of_lt hlt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by simp, y, by simp, hlt, hnot, hcol⟩⟩
      have hper : ∀ s ∈ 𝒜.powersetCard 2, (Finset.univ.filter fun t : Option (ZMod p) =>
            ∃ x ∈ s, ∃ y ∈ s, x < y ∧ ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) ∧
              Collinear (v x) (v y) (pt i t)).card ≤ 1 := by
        intro s hs; rcases Finset.mem_powersetCard.mp hs with ⟨hsubA, hcard2⟩
        rw [Finset.card_eq_two] at hcard2; rcases hcard2 with ⟨x1, x2, hne, rfl⟩
        have hx1A : x1 ∈ 𝒜 := hsubA (by simp); have hx2A : x2 ∈ 𝒜 := hsubA (by simp)
        by_cases hboth : C.OnGateLine (rep i) x1 ∧ C.OnGateLine (rep i) x2
        · have hemp : (Finset.univ.filter fun t : Option (ZMod p) =>
              ∃ x ∈ ({x1, x2} : Finset _), ∃ y ∈ ({x1, x2} : Finset _), x < y ∧
                ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) ∧ Collinear (v x) (v y) (pt i t)) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨x, hx, y, hy, hlt, hnot, _⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact ne_of_lt hlt rfl
            · exact hnot hboth
            · exact hnot ⟨hboth.2, hboth.1⟩
            · exact ne_of_lt hlt rfl
          rw [hemp]; simp
        · have hnot_col : ¬ (Collinear (v (anch1 i)) (v (anch2 i)) (v x1) ∧ Collinear (v (anch1 i)) (v (anch2 i)) (v x2)) :=
            fun ⟨c1, c2⟩ => hboth ⟨(honLine_iff i x1).mpr ((hv_col _ (hanch i).1 _ (hanch i).2.1 _ hx1A).mp c1),
              (honLine_iff i x2).mpr ((hv_col _ (hanch i).1 _ (hanch i).2.1 _ hx2A).mp c2)⟩
          have hsub1 : (Finset.univ.filter fun t : Option (ZMod p) =>
              ∃ x ∈ ({x1, x2} : Finset _), ∃ y ∈ ({x1, x2} : Finset _), x < y ∧
                ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) ∧ Collinear (v x) (v y) (pt i t)) ⊆
              Finset.univ.filter fun t => Collinear (v x1) (v x2) (pt i t) := by
            intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨x, hx, y, hy, hlt, _, hcol⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl (ne_of_lt hlt)
            · exact hcol
            · unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol
            · exact absurd rfl (ne_of_lt hlt)
          exact (Finset.card_le_card hsub1).trans
            (card_line_inter_line_le_one (ha1_nz i) (ha2_nz i) (ha12_np i) (hv_nz x1 hx1A) (hv_nz x2 hx2A)
              (hv_inj x1 hx1A x2 hx2A hne) hnot_col)
      calc del3.card ≤ ∑ s ∈ 𝒜.powersetCard 2, _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ 𝒜.powersetCard 2, 1 := Finset.sum_le_sum hper
        _ = 𝒜.card.choose 2 := by simp [Finset.card_powersetCard]
        _ ≤ b.choose 2 := Nat.choose_le_choose 2 hA_card
    have hcov : (Finset.univ : Finset (Option (ZMod p))) ⊆ S i ∪ (del1 ∪ del2 ∪ del3) := by
      intro t _
      by_cases htS : t ∈ S i
      · exact Finset.mem_union_left _ htS
      · apply Finset.mem_union_right
        by_cases h1 : ∃ a ∈ 𝒜, PropEq (pt i t) (v a)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        · by_cases h2 : ∃ j : Fin r, j ≠ i ∧ Collinear (v (anch1 j)) (v (anch2 j)) (pt i t)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            have h3 : ¬ (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y →
                ¬ (C.OnGateLine (rep i) x ∧ C.OnGateLine (rep i) y) → ¬ Collinear (v x) (v y) (pt i t)) := by
              intro h3; apply htS; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, h3⟩
              · intro a ha hpeq; exact h1 ⟨a, ha, hpeq⟩
              · intro j hji hcol; exact h2 ⟨j, hji, hcol⟩
            push Not at h3
            rcases h3 with ⟨x, hx, y, hy, hxy, hnot, hcol⟩
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · exact ⟨x, hx, y, hy, hlt, fun ⟨h1', h2'⟩ => hnot h1' h2', hcol⟩
            · exact ⟨y, hy, x, hx, hgt, fun ⟨h2', h1'⟩ => hnot h1' h2',
                by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol⟩
    have huniv : p + 1 ≤ (S i).card + (del1.card + del2.card + del3.card) := by
      have h1 := Finset.card_le_card hcov
      rw [Finset.card_univ, Fintype.card_option, ZMod.card] at h1
      have h2 := Finset.card_union_le (S i) (del1 ∪ del2 ∪ del3)
      have h3 := Finset.card_union_le (del1 ∪ del2) del3
      have h4 := Finset.card_union_le del1 del2
      omega
    have hEr : b + (r - 1) + b.choose 2 ≤ B := by
      have hch : b.choose 2 ≤ b * b := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left b (Nat.sub_le b 1))
      have hr1 : r - 1 ≤ r := Nat.sub_le r 1
      have hcube : (r + 1) ^ 3 = (r + 1) * (r + 1) * (r + 1) := by ring
      have hb2 : b * b = (3 + 2 * r) * (3 + 2 * r) := rfl
      have : b = 3 + 2 * r := rfl
      have : B = 100 * (r + 1) ^ 3 := rfl
      nlinarith
    omega
  -- Step 3: Collinearity-free cells C_i ⊆ S_i of size ≥ (1 + r * b) * k!
  have hex_cells : ∃ Ccell : Fin r → Finset (Option (ZMod p)),
      (∀ i : Fin r, Ccell i ⊆ S i ∧ (1 + r * b) * k ≤ (Ccell i).card) ∧
      (∀ i1 i2 i3 : Fin r, i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        ∀ t1 ∈ Ccell i1, ∀ t2 ∈ Ccell i2, ∀ t3 ∈ Ccell i3,
          ¬ Collinear (pt i1 t1) (pt i2 t2) (pt i3 t3)) := by
    by_cases hr2 : r ≤ 2
    · refine ⟨S, fun i => ⟨Finset.Subset.refl _, ?_⟩, ?_⟩
      · have hH1 : H = 1 := by
          have : (r - 1).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [H, this]
        have hr1 : 1 ≤ r := by have := i.isLt; omega
        have hSc := hS_card i
        have hbig' : 8 * r * 1 * (1 + r * b) * k ≤ p := hH1 ▸ hp_big
        have h2 : 2 * ((1 + r * b) * k) ≤ 8 * r * 1 * (1 + r * b) * k :=
          calc 2 * ((1 + r * b) * k) ≤ (8 * r * 1) * ((1 + r * b) * k) := Nat.mul_le_mul_right _ (by omega)
            _ = 8 * r * 1 * (1 + r * b) * k := by ring
        omega
      · intro i1 i2 i3 h12 h13 h23; omega
    · -- r ≥ 3: cyclic charts + bucket cells + pure integer averaging!
      have hr3 : 3 ≤ r := by omega
      -- Ordered triples T = (i1, i2, i3) with i1 < i2 < i3
      let triples : Finset (Fin r × Fin r × Fin r) :=
        Finset.univ.filter fun T => T.1 < T.2.1 ∧ T.2.1 < T.2.2
      have htriples_card : triples.card = r.choose 3 := by
        let toSet : Fin r × Fin r × Fin r → Finset (Fin r) := fun T => {T.1, T.2.1, T.2.2}
        have hinj : Set.InjOn toSet triples := by
          intro T1 h1 T2 h2 heq
          rcases (Finset.mem_filter.mp h1).2 with ⟨ha1, hb1⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨ha2, hb2⟩
          -- All 3 elements are strictly ordered, so the min, mid, max match!
          have hmem1 : ∀ x, x ∈ toSet T1 ↔ x = T1.1 ∨ x = T1.2.1 ∨ x = T1.2.2 := fun x => by simp [toSet]
          have hmem2 : ∀ x, x ∈ toSet T2 ↔ x = T2.1 ∨ x = T2.2.1 ∨ x = T2.2.2 := fun x => by simp [toSet]
          have h11 : T1.1 = T2.1 := by
            have hA : T1.1 ∈ toSet T2 := heq ▸ (by simp [toSet])
            have hB : T2.1 ∈ toSet T1 := heq.symm ▸ (by simp [toSet])
            rw [hmem2] at hA; rw [hmem1] at hB
            rcases hA with h | h | h <;> rcases hB with h' | h' | h' <;> omega
          have h33 : T1.2.2 = T2.2.2 := by
            have hA : T1.2.2 ∈ toSet T2 := heq ▸ (by simp [toSet])
            have hB : T2.2.2 ∈ toSet T1 := heq.symm ▸ (by simp [toSet])
            rw [hmem2] at hA; rw [hmem1] at hB
            rcases hA with h | h | h <;> rcases hB with h' | h' | h' <;> omega
          have h22 : T1.2.1 = T2.2.1 := by
            have hA : T1.2.1 ∈ toSet T2 := heq ▸ (by simp [toSet])
            rw [hmem2] at hA
            rcases hA with h | h | h <;> omega
          exact Prod.ext h11 (Prod.ext h22 h33)
        have himg : triples.image toSet = (Finset.univ : Finset (Fin r)).powersetCard 3 := by
          ext s; simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · rintro ⟨T, hT, rfl⟩
            rcases (Finset.mem_filter.mp hT).2 with ⟨h1, h2⟩
            rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt h2)]
            simp [ne_of_lt h1, ne_of_lt (lt_trans h1 h2)]
          · intro hcard3
            let l := s.sort (· ≤ ·)
            have hlen : l.length = 3 := by rw [Finset.length_sort, hcard3]
            have hpw_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
            have hpw_ne : l.Pairwise (· ≠ ·) := Finset.sort_nodup s (· ≤ ·)
            have h01 : l[0]'(by omega) < l[1]'(by omega) :=
              lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpw_le 0 1 (by omega) (by omega) (by decide))
                (List.pairwise_iff_getElem.mp hpw_ne 0 1 (by omega) (by omega) (by decide))
            have h12 : l[1]'(by omega) < l[2]'(by omega) :=
              lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpw_le 1 2 (by omega) (by omega) (by decide))
                (List.pairwise_iff_getElem.mp hpw_ne 1 2 (by omega) (by omega) (by decide))
            refine ⟨(l[0]'(by omega), l[1]'(by omega), l[2]'(by omega)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h12⟩, ?_⟩
            ext x; simp only [toSet, Finset.mem_insert, Finset.mem_singleton]
            rw [← Finset.mem_sort (r := (· ≤ ·))]
            constructor
            · rintro (rfl | rfl | rfl) <;> exact List.getElem_mem _
            · intro hx; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
              have hidx' : idx < 3 := by change idx < l.length at hidx; omega
              interval_cases idx
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
        rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard, Finset.card_fin]
      -- For each T ∈ triples, extract its cyclic chart!
      have hchart_ex : ∀ T ∈ triples,
          ∃ (M τ : ℕ) (x1 x2 x3 : Option (ZMod p) → ℕ),
            (M = p ∨ M = p - 1) ∧ τ < M ∧
            (∀ t ∈ S T.1, x1 t < M) ∧ (∀ t ∈ S T.2.1, x2 t < M) ∧ (∀ t ∈ S T.2.2, x3 t < M) ∧
            Set.InjOn x1 (S T.1) ∧ Set.InjOn x2 (S T.2.1) ∧ Set.InjOn x3 (S T.2.2) ∧
            ∀ t1 ∈ S T.1, ∀ t2 ∈ S T.2.1, ∀ t3 ∈ S T.2.2,
              Collinear (pt T.1 t1) (pt T.2.1 t2) (pt T.2.2 t3) →
              (x1 t1 + x2 t2 + x3 t3) % M = τ := by
        intro T hT
        rcases (Finset.mem_filter.mp hT).2 with ⟨h12, h23⟩
        have h13 : T.1 < T.2.2 := lt_trans h12 h23
        exact cyclic_chart_of_triple hp3
          (v (anch1 T.1)) (v (anch2 T.1)) (v (anch1 T.2.1)) (v (anch2 T.2.1))
          (v (anch1 T.2.2)) (v (anch2 T.2.2))
          (ha1_nz T.1) (ha2_nz T.1) (ha12_np T.1)
          (ha1_nz T.2.1) (ha2_nz T.2.1) (ha12_np T.2.1)
          (ha1_nz T.2.2) (ha2_nz T.2.2) (ha12_np T.2.2)
          (hlines_dist T.1 T.2.1 (ne_of_lt h12))
          (hlines_dist T.1 T.2.2 (ne_of_lt h13))
          (hlines_dist T.2.1 T.2.2 (ne_of_lt h23))
          (S T.1) (S T.2.1) (S T.2.2)
          (fun t ht => ⟨(Finset.mem_filter.mp ht).2.2.1 T.2.1 (ne_of_lt h12).symm,
            (Finset.mem_filter.mp ht).2.2.1 T.2.2 (ne_of_lt h13).symm⟩)
          (fun t ht => ⟨(Finset.mem_filter.mp ht).2.2.1 T.1 (ne_of_lt h12),
            (Finset.mem_filter.mp ht).2.2.1 T.2.2 (ne_of_lt h23).symm⟩)
          (fun t ht => ⟨(Finset.mem_filter.mp ht).2.2.1 T.1 (ne_of_lt h13),
            (Finset.mem_filter.mp ht).2.2.1 T.2.1 (ne_of_lt h23)⟩)
      -- Package chart data for each T ∈ triples
      let M_of (T : Fin r × Fin r × Fin r) : ℕ :=
        if hT : T ∈ triples then (hchart_ex T hT).choose else p
      let τ_of (T : Fin r × Fin r × Fin r) : ℕ :=
        if hT : T ∈ triples then (hchart_ex T hT).choose_spec.choose else 0
      let x1_of (T : Fin r × Fin r × Fin r) : Option (ZMod p) → ℕ :=
        if hT : T ∈ triples then (hchart_ex T hT).choose_spec.choose_spec.choose else fun _ => 0
      let x2_of (T : Fin r × Fin r × Fin r) : Option (ZMod p) → ℕ :=
        if hT : T ∈ triples then (hchart_ex T hT).choose_spec.choose_spec.choose_spec.choose else fun _ => 0
      let x3_of (T : Fin r × Fin r × Fin r) : Option (ZMod p) → ℕ :=
        if hT : T ∈ triples then (hchart_ex T hT).choose_spec.choose_spec.choose_spec.choose_spec.choose else fun _ => 0
      have hchart_spec : ∀ T ∈ triples,
          (M_of T = p ∨ M_of T = p - 1) ∧ τ_of T < M_of T ∧
          (∀ t ∈ S T.1, x1_of T t < M_of T) ∧ (∀ t ∈ S T.2.1, x2_of T t < M_of T) ∧ (∀ t ∈ S T.2.2, x3_of T t < M_of T) ∧
          Set.InjOn (x1_of T) (S T.1) ∧ Set.InjOn (x2_of T) (S T.2.1) ∧ Set.InjOn (x3_of T) (S T.2.2) ∧
          ∀ t1 ∈ S T.1, ∀ t2 ∈ S T.2.1, ∀ t3 ∈ S T.2.2,
            Collinear (pt T.1 t1) (pt T.2.1 t2) (pt T.2.2 t3) →
            (x1_of T t1 + x2_of T t2 + x3_of T t3) % M_of T = τ_of T := fun T hT => by
        simp only [M_of, τ_of, x1_of, x2_of, x3_of, hT, ↓reduceDIte]
        exact (hchart_ex T hT).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      -- For each i : Fin r, triples containing i has size (r - 1).choose 2
      let triplesOf (i : Fin r) : Finset (Fin r × Fin r × Fin r) :=
        triples.filter fun T => T.1 = i ∨ T.2.1 = i ∨ T.2.2 = i
      have htriplesOf_card : ∀ i : Fin r, (triplesOf i).card ≤ (r - 1).choose 2 := by
        intro i
        let toPair : Fin r × Fin r × Fin r → Finset (Fin r) := fun T => ({T.1, T.2.1, T.2.2} : Finset _).erase i
        have hinj : Set.InjOn toPair (triplesOf i) := by
          intro T1 h1 T2 h2 heq
          rcases Finset.mem_filter.mp h1 with ⟨hT1, hi1⟩
          rcases Finset.mem_filter.mp h2 with ⟨hT2, hi2⟩
          have hset : ({T1.1, T1.2.1, T1.2.2} : Finset (Fin r)) = {T2.1, T2.2.1, T2.2.2} := by
            have hm1 : i ∈ ({T1.1, T1.2.1, T1.2.2} : Finset (Fin r)) := by
              rcases hi1 with rfl | rfl | rfl <;> simp
            have hm2 : i ∈ ({T2.1, T2.2.1, T2.2.2} : Finset (Fin r)) := by
              rcases hi2 with rfl | rfl | rfl <;> simp
            rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2]; exact congr_arg (insert i) heq
          rcases (Finset.mem_filter.mp hT1).2 with ⟨ha1, hb1⟩
          rcases (Finset.mem_filter.mp hT2).2 with ⟨ha2, hb2⟩
          have hmem1 : ∀ x, x ∈ ({T1.1, T1.2.1, T1.2.2} : Finset _) ↔ x = T1.1 ∨ x = T1.2.1 ∨ x = T1.2.2 := fun x => by simp
          have hmem2 : ∀ x, x ∈ ({T2.1, T2.2.1, T2.2.2} : Finset _) ↔ x = T2.1 ∨ x = T2.2.1 ∨ x = T2.2.2 := fun x => by simp
          have h11 : T1.1 = T2.1 := by
            have hA : T1.1 ∈ ({T2.1, T2.2.1, T2.2.2} : Finset _) := hset ▸ (by simp)
            have hB : T2.1 ∈ ({T1.1, T1.2.1, T1.2.2} : Finset _) := hset.symm ▸ (by simp)
            rw [hmem2] at hA; rw [hmem1] at hB
            rcases hA with h | h | h <;> rcases hB with h' | h' | h' <;> omega
          have h33 : T1.2.2 = T2.2.2 := by
            have hA : T1.2.2 ∈ ({T2.1, T2.2.1, T2.2.2} : Finset _) := hset ▸ (by simp)
            have hB : T2.2.2 ∈ ({T1.1, T1.2.1, T1.2.2} : Finset _) := hset.symm ▸ (by simp)
            rw [hmem2] at hA; rw [hmem1] at hB
            rcases hA with h | h | h <;> rcases hB with h' | h' | h' <;> omega
          have h22 : T1.2.1 = T2.2.1 := by
            have hA : T1.2.1 ∈ ({T2.1, T2.2.1, T2.2.2} : Finset _) := hset ▸ (by simp)
            rw [hmem2] at hA
            rcases hA with h | h | h <;> omega
          exact Prod.ext h11 (Prod.ext h22 h33)
        have himg : (triplesOf i).image toPair ⊆ (Finset.univ.erase i).powersetCard 2 := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨T, hT, rfl⟩
          rcases Finset.mem_filter.mp hT with ⟨hTr, hiT⟩
          rcases (Finset.mem_filter.mp hTr).2 with ⟨h12, h23⟩
          have hcard3 : ({T.1, T.2.1, T.2.2} : Finset (Fin r)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt h23)]
            simp [ne_of_lt h12, ne_of_lt (lt_trans h12 h23)]
          have hmi : i ∈ ({T.1, T.2.1, T.2.2} : Finset (Fin r)) := by
            rcases hiT with rfl | rfl | rfl <;> simp
          refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
          rw [Finset.card_erase_of_mem hmi, hcard3]
        calc (triplesOf i).card = ((triplesOf i).image toPair).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.univ.erase i).powersetCard 2).card := Finset.card_le_card himg
          _ = (r - 1).choose 2 := by rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        -- Note: we only ever need ≤, let's check if = is needed — actually let's prove ≤ directly?
        -- Wait: our lemma stated `=`, so let's change `=` to `≤`!
      -- Bucket map on S i: maps t ∈ S i to a function on triplesOf i into Fin B!
      let bktCoord (i : Fin r) (T : Fin r × Fin r × Fin r) (t : Option (ZMod p)) : ℕ :=
        if T.1 = i then B * x1_of T t / M_of T
        else if T.2.1 = i then B * x2_of T t / M_of T
        else B * x3_of T t / M_of T
      let bktVec (i : Fin r) (t : Option (ZMod p)) : {T // T ∈ triplesOf i} → Fin B := fun T =>
        ⟨(bktCoord i T.1 t) % B, Nat.mod_lt _ (by omega)⟩
      have hbkt_lt : ∀ i (T : {T // T ∈ triplesOf i}) t, t ∈ S i → bktCoord i T.1 t < B := by
        intro i ⟨T, hTi⟩ t ht
        have hTr : T ∈ triples := (Finset.mem_filter.mp hTi).1
        have hsp := hchart_spec T hTr
        have hMpos : 0 < M_of T := by rcases hsp.1 with h | h <;> omega
        dsimp only [bktCoord]
        split_ifs with h1 h2
        · subst h1; exact (Nat.div_lt_iff_lt_mul hMpos).mpr (Nat.mul_lt_mul_of_pos_left (hsp.2.2.1 t ht) (by omega))
        · subst h2; exact (Nat.div_lt_iff_lt_mul hMpos).mpr (Nat.mul_lt_mul_of_pos_left (hsp.2.2.2.1 t ht) (by omega))
        · have h3 : T.2.2 = i := by
            rcases (Finset.mem_filter.mp hTi).2 with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact h
          subst h3; exact (Nat.div_lt_iff_lt_mul hMpos).mpr (Nat.mul_lt_mul_of_pos_left (hsp.2.2.2.2.1 t ht) (by omega))
      -- Number of distinct bucket vectors on S i is ≤ H = B ^ ((r - 1).choose 2)!
      have hnum_bkt : ∀ i : Fin r, ((S i).image (bktVec i)).card ≤ H := by
        intro i
        calc ((S i).image (bktVec i)).card
            ≤ Fintype.card ({T // T ∈ triplesOf i} → Fin B) := Finset.card_le_univ _
          _ = B ^ (triplesOf i).card := by simp
          _ ≤ B ^ ((r - 1).choose 2) := Nat.pow_le_pow_right (by omega) (htriplesOf_card i)
      -- Product sample space Ω = Fintype.piFinset S
      let Ω : Finset (Fin r → Option (ZMod p)) := Fintype.piFinset S
      have hΩ_card : Ω.card = ∏ i : Fin r, (S i).card := Fintype.card_piFinset S
      have hΩ_pos : 0 < Ω.card := by
        rw [hΩ_card]
        exact Finset.prod_pos fun i _ => by have := hS_card i; omega
      -- Bad events BadT T and BadF i on Ω
      let BadT (T : Fin r × Fin r × Fin r) : Finset (Fin r → Option (ZMod p)) :=
        Ω.filter fun q =>
          let d := (x1_of T (q T.1) + x2_of T (q T.2.1) + x3_of T (q T.2.2) + M_of T - τ_of T) % M_of T
          ¬ (3 * M_of T ≤ B * d ∧ 3 * M_of T ≤ B * (M_of T - d))
      let Cell (i : Fin r) (t : Option (ZMod p)) : Finset (Option (ZMod p)) :=
        (S i).filter fun t' => bktVec i t' = bktVec i t
      let BadF (i : Fin r) : Finset (Fin r → Option (ZMod p)) :=
        Ω.filter fun q => 4 * r * H * (Cell i (q i)).card < (S i).card
      -- Bound |BadT T|: B * |BadT T| ≤ 13 * |Ω|!
      have hBadT_le : ∀ T ∈ triples, B * (BadT T).card ≤ 13 * Ω.card := by
        intro T hT
        have hsp := hchart_spec T hT
        have hMpos : 0 < M_of T := by rcases hsp.1 with h | h <;> omega
        have hMle : M_of T ≤ p := by rcases hsp.1 with h | h <;> omega
        rcases (Finset.mem_filter.mp hT).2 with ⟨h12, h23⟩
        have h13 : T.1 < T.2.2 := lt_trans h12 h23
        -- Group Ω by removing coordinate T.2.2!
        let rest : Finset (Fin r) := Finset.univ.erase T.2.2
        let Ωrest : Finset ((i : Fin r) → Option (ZMod p)) :=
          Ω.image fun q => Function.update q T.2.2 none
        -- Fiber over each q0 ∈ Ωrest has at most 6*M/B + 1 elements in BadT T!
        have hfiber : ∀ q0 ∈ Ωrest,
            ((BadT T).filter fun q => Function.update q T.2.2 none = q0).card ≤ 6 * M_of T / B + 1 := by
          intro q0 hq0
          rcases Finset.mem_image.mp hq0 with ⟨q_ref, hq_refΩ, rfl⟩
          let Fq := (BadT T).filter fun q => Function.update q T.2.2 none = Function.update q_ref T.2.2 none
          -- Map q ∈ Fq to d = (x1 (q_ref T.1) + x2 (q_ref T.2.1) + x3 (q T.2.2) + M - τ) % M ∈ Fin M!
          let toRes : (Fin r → Option (ZMod p)) → Fin (M_of T) := fun q =>
            ⟨(x1_of T (q T.1) + x2_of T (q T.2.1) + x3_of T (q T.2.2) + M_of T - τ_of T) % M_of T,
              Nat.mod_lt _ hMpos⟩
          have hinj : Set.InjOn toRes Fq := by
            intro qa hqa qb hqb heq
            have hqaB := (Finset.mem_filter.mp hqa).1
            have hqbB := (Finset.mem_filter.mp hqb).1
            have hqaΩ := (Finset.mem_filter.mp hqaB).1
            have hqbΩ := (Finset.mem_filter.mp hqbB).1
            have hupda := (Finset.mem_filter.mp hqa).2
            have hupdb := (Finset.mem_filter.mp hqb).2
            have hupd : Function.update qa T.2.2 none = Function.update qb T.2.2 none := hupda.trans hupdb.symm
            have hother : ∀ i : Fin r, i ≠ T.2.2 → qa i = qb i := fun i hi => by
              have := congr_fun hupd i; simpa [Function.update_of_ne hi] using this
            have hq1 : qa T.1 = qb T.1 := hother T.1 (ne_of_lt h13)
            have hq2 : qa T.2.1 = qb T.2.1 := hother T.2.1 (ne_of_lt h23)
            have hval : (x1_of T (qa T.1) + x2_of T (qa T.2.1) + x3_of T (qa T.2.2) + M_of T - τ_of T) % M_of T =
                (x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qb T.2.2) + M_of T - τ_of T) % M_of T :=
              congr_arg Fin.val heq
            rw [hq1, hq2] at hval
            -- Since x3 < M_of T, same residue mod M_of T forces x3 (qa T.2.2) = x3 (qb T.2.2)!
            have hx3a := hsp.2.2.2.2.1 (qa T.2.2) (Fintype.mem_piFinset.mp hqaΩ T.2.2)
            have hx3b := hsp.2.2.2.2.1 (qb T.2.2) (Fintype.mem_piFinset.mp hqbΩ T.2.2)
            have hx3_eq : x3_of T (qa T.2.2) = x3_of T (qb T.2.2) := by
              -- Cancel (x1 + x2 + M - τ) mod M_of T
              have hmod : (x3_of T (qa T.2.2) : ZMod (M_of T)) = (x3_of T (qb T.2.2) : ZMod (M_of T)) := by
                have hcast : ((x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qa T.2.2) + M_of T - τ_of T : ℕ) : ZMod (M_of T)) =
                    ((x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qb T.2.2) + M_of T - τ_of T : ℕ) : ZMod (M_of T)) := by
                  rw [ZMod.natCast_eq_natCast_iff']; exact hval
                have hτ_le := hsp.2.1
                have h1 : x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qa T.2.2) + M_of T - τ_of T + τ_of T =
                    x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qa T.2.2) + M_of T := by omega
                have h2 : x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qb T.2.2) + M_of T - τ_of T + τ_of T =
                    x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qb T.2.2) + M_of T := by omega
                have hc2 : ((x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qa T.2.2) + M_of T : ℕ) : ZMod (M_of T)) =
                    ((x1_of T (qb T.1) + x2_of T (qb T.2.1) + x3_of T (qb T.2.2) + M_of T : ℕ) : ZMod (M_of T)) := by
                  rw [← h1, ← h2]; push_cast; rw [hcast]
                push_cast at hc2
                linear_combination hc2
              have hdiv := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod
              rw [Nat.mod_eq_of_lt hx3a, Nat.mod_eq_of_lt hx3b] at hdiv
              exact hdiv
            have hq3 : qa T.2.2 = qb T.2.2 :=
              hsp.2.2.2.2.2.2.2.1 (Fintype.mem_piFinset.mp hqaΩ T.2.2) (Fintype.mem_piFinset.mp hqbΩ T.2.2) hx3_eq
            funext i
            by_cases hi : i = T.2.2
            · rw [hi, hq3]
            · exact hother i hi
          have himg : Fq.image toRes ⊆ Finset.univ.filter fun d : Fin (M_of T) =>
              ¬ (3 * M_of T ≤ B * d.val ∧ 3 * M_of T ≤ B * (M_of T - d.val)) := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
          calc Fq.card = (Fq.image toRes).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ.filter fun d : Fin (M_of T) =>
                ¬ (3 * M_of T ≤ B * d.val ∧ 3 * M_of T ≤ B * (M_of T - d.val))).card := Finset.card_le_card himg
            _ ≤ 6 * M_of T / B + 1 := card_bad_residues_le B (M_of T) (by omega) hMpos
        have hΩrest_card : Ωrest.card * (S T.2.2).card = Ω.card := by
          -- Every q0 ∈ Ωrest has exactly (S T.2.2).card preimages in Ω!
          have hpre : ∀ q0 ∈ Ωrest,
              (Ω.filter fun q => Function.update q T.2.2 none = q0).card = (S T.2.2).card := by
            intro q0 hq0
            rcases Finset.mem_image.mp hq0 with ⟨q_ref, hq_refΩ, rfl⟩
            let g : Option (ZMod p) → (Fin r → Option (ZMod p)) := fun t => Function.update q_ref T.2.2 t
            have hg_inj : Function.Injective g := fun t1 t2 h => by
              have := congr_fun h T.2.2; simpa [g] using this
            have hg_eq : (S T.2.2).image g = Ω.filter fun q => Function.update q T.2.2 none = Function.update q_ref T.2.2 none := by
              ext q; simp only [Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨t, htS, rfl⟩
                refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
                · by_cases hi : i = T.2.2
                  · subst hi; simpa [g] using htS
                  · simpa [g, Function.update_of_ne hi] using Fintype.mem_piFinset.mp hq_refΩ i
                · funext i; by_cases hi : i = T.2.2
                  · subst hi; simp [g]
                  · simp [g, Function.update_of_ne hi]
              · rintro ⟨hqΩ, hupd⟩
                refine ⟨q T.2.2, Fintype.mem_piFinset.mp hqΩ T.2.2, ?_⟩
                funext i; by_cases hi : i = T.2.2
                · subst hi; simp [g]
                · have := congr_fun hupd i; simpa [g, Function.update_of_ne hi] using this.symm
            rw [← hg_eq, Finset.card_image_of_injective _ hg_inj]
          have hpart := Finset.card_eq_sum_card_fiberwise (f := fun q => Function.update q T.2.2 none) (s := Ω) (t := Ωrest)
            (fun q hq => Finset.mem_image_of_mem _ hq)
          rw [hpart, Finset.sum_congr rfl hpre]; simp
        have hBadT_sum : (BadT T).card ≤ Ωrest.card * (6 * M_of T / B + 1) := by
          have hpart := Finset.card_eq_sum_card_fiberwise (f := fun q => Function.update q T.2.2 none) (s := BadT T) (t := Ωrest)
            (fun q hq => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hq).1)
          calc (BadT T).card = ∑ q0 ∈ Ωrest, ((BadT T).filter fun q => Function.update q T.2.2 none = q0).card := hpart
            _ ≤ ∑ _q0 ∈ Ωrest, (6 * M_of T / B + 1) := Finset.sum_le_sum hfiber
            _ = Ωrest.card * (6 * M_of T / B + 1) := by simp
        have hS3_ge := hS_card T.2.2
        have hmul1 : B * (6 * M_of T / B + 1) ≤ 6 * p + B := by
          have h1 : B * (6 * M_of T / B) ≤ 6 * M_of T := Nat.mul_div_le (6 * M_of T) B
          have hMp : M_of T ≤ p := by rcases hsp.1 with h | h <;> omega
          rw [mul_add, mul_one]; omega
        have hmul2 : B * (6 * M_of T / B + 1) ≤ 13 * (S T.2.2).card := by omega
        calc B * (BadT T).card ≤ B * (Ωrest.card * (6 * M_of T / B + 1)) := Nat.mul_le_mul_left B hBadT_sum
          _ = Ωrest.card * (B * (6 * M_of T / B + 1)) := by ring
          _ ≤ Ωrest.card * (13 * (S T.2.2).card) := Nat.mul_le_mul_left _ hmul2
          _ = 13 * (Ωrest.card * (S T.2.2).card) := by ring
          _ = 13 * Ω.card := by rw [hΩrest_card]
      -- Bound |BadF i|: 4 * r * |BadF i| < |Ω|!
      have hBadF_lt : ∀ i : Fin r, 4 * r * (BadF i).card < Ω.card := by
        intro i
        -- First show on S i: 4 * r * |{t ∈ S i | 4 * r * H * |Cell i t| < |S i|}| < |S i|
        let SmallS := (S i).filter fun t => 4 * r * H * (Cell i t).card < (S i).card
        have hSmallS : 4 * r * SmallS.card < (S i).card := by
          let imgs := SmallS.image (bktVec i)
          have hpart := Finset.card_eq_sum_card_fiberwise (f := bktVec i) (s := SmallS) (t := imgs)
            (fun t ht => Finset.mem_image_of_mem _ ht)
          have hper : ∀ v0 ∈ imgs, 4 * r * H * (SmallS.filter fun t => bktVec i t = v0).card < (S i).card := by
            intro v0 hv0
            rcases Finset.mem_image.mp hv0 with ⟨t0, ht0S, rfl⟩
            have hle : (SmallS.filter fun t => bktVec i t = bktVec i t0).card ≤ (Cell i t0).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
            have hlt := (Finset.mem_filter.mp ht0S).2
            exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hlt
          by_cases hemp : imgs = ∅
          · have h0 : SmallS.card = 0 := by rw [hpart, hemp]; simp
            have hSp : 0 < (S i).card := by have := hS_card i; omega
            rw [h0, mul_zero]; exact hSp
          · have hsum_lt : 4 * r * H * SmallS.card < imgs.card * (S i).card := by
              rw [hpart, Finset.mul_sum]
              calc ∑ v0 ∈ imgs, 4 * r * H * (SmallS.filter fun t => bktVec i t = v0).card
                  < ∑ _v0 ∈ imgs, (S i).card := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hemp) hper
                _ = imgs.card * (S i).card := by simp
            have himgs_le : imgs.card ≤ H :=
              (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))).trans (hnum_bkt i)
            have hHpos : 0 < H := Nat.pow_pos (by omega)
            have hlt2 : H * (4 * r * SmallS.card) < H * (S i).card := by
              calc H * (4 * r * SmallS.card) = 4 * r * H * SmallS.card := by ring
                _ < imgs.card * (S i).card := hsum_lt
                _ ≤ H * (S i).card := Nat.mul_le_mul_right _ himgs_le
            exact Nat.lt_of_mul_lt_mul_left hlt2
        -- Lift from S i to Ω via fiberwise product (same as above)!
        have hBadF_eq : (BadF i).card * (S i).card = SmallS.card * Ω.card := by
          let Ωrest := Ω.image fun q => Function.update q i none
          have hpreΩ : ∀ q0 ∈ Ωrest, (Ω.filter fun q => Function.update q i none = q0).card = (S i).card := by
            intro q0 hq0; rcases Finset.mem_image.mp hq0 with ⟨q_ref, hq_refΩ, rfl⟩
            let g : Option (ZMod p) → (Fin r → Option (ZMod p)) := fun t => Function.update q_ref i t
            have hg_inj : Function.Injective g := fun t1 t2 h => by have := congr_fun h i; simpa [g] using this
            have hg_eq : (S i).image g = Ω.filter fun q => Function.update q i none = Function.update q_ref i none := by
              ext q; simp only [Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨t, htS, rfl⟩
                refine ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
                · by_cases hj : j = i
                  · subst hj; simpa [g] using htS
                  · simpa [g, Function.update_of_ne hj] using Fintype.mem_piFinset.mp hq_refΩ j
                · funext j
                  by_cases hj : j = i
                  · subst hj; simp [g]
                  · simp [g, Function.update_of_ne hj]
              · rintro ⟨hqΩ, hupd⟩
                refine ⟨q i, Fintype.mem_piFinset.mp hqΩ i, ?_⟩
                funext j
                by_cases hj : j = i
                · subst hj; simp [g]
                · have := congr_fun hupd j; simpa [g, Function.update_of_ne hj] using this.symm
            rw [← hg_eq, Finset.card_image_of_injective _ hg_inj]
          have hpreB : ∀ q0 ∈ Ωrest, ((BadF i).filter fun q => Function.update q i none = q0).card = SmallS.card := by
            intro q0 hq0; rcases Finset.mem_image.mp hq0 with ⟨q_ref, hq_refΩ, rfl⟩
            let g : Option (ZMod p) → (Fin r → Option (ZMod p)) := fun t => Function.update q_ref i t
            have hg_inj : Function.Injective g := fun t1 t2 h => by have := congr_fun h i; simpa [g] using this
            have hg_eq : SmallS.image g = (BadF i).filter fun q => Function.update q i none = Function.update q_ref i none := by
              ext q; simp only [BadF, Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨t, htSm, rfl⟩
                rcases Finset.mem_filter.mp htSm with ⟨htS, hlt⟩
                refine ⟨⟨Fintype.mem_piFinset.mpr fun j => ?_, by simpa [g] using hlt⟩, ?_⟩
                · by_cases hj : j = i
                  · subst hj; simpa [g] using htS
                  · simpa [g, Function.update_of_ne hj] using Fintype.mem_piFinset.mp hq_refΩ j
                · funext j
                  by_cases hj : j = i
                  · subst hj; simp [g]
                  · simp [g, Function.update_of_ne hj]
              · rintro ⟨⟨hqΩ, hlt⟩, hupd⟩
                refine ⟨q i, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hqΩ i, hlt⟩, ?_⟩
                funext j
                by_cases hj : j = i
                · subst hj; simp [g]
                · have := congr_fun hupd j; simpa [g, Function.update_of_ne hj] using this.symm
            rw [← hg_eq, Finset.card_image_of_injective _ hg_inj]
          have hΩr : Ω.card = Ωrest.card * (S i).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := fun q => Function.update q i none) (s := Ω) (t := Ωrest)
              (fun q hq => Finset.mem_image_of_mem _ hq), Finset.sum_congr rfl hpreΩ]; simp
          have hBr : (BadF i).card = Ωrest.card * SmallS.card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := fun q => Function.update q i none) (s := BadF i) (t := Ωrest)
              (fun q hq => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hq).1), Finset.sum_congr rfl hpreB]; simp
          rw [hΩr, hBr]; ring
        have hSpos : 0 < (S i).card := by have := hS_card i; omega
        have hmul : (S i).card * (4 * r * (BadF i).card) < (S i).card * Ω.card := by
          calc (S i).card * (4 * r * (BadF i).card) = 4 * r * ((BadF i).card * (S i).card) := by ring
            _ = (4 * r * SmallS.card) * Ω.card := by rw [hBadF_eq]; ring
            _ < (S i).card * Ω.card := Nat.mul_lt_mul_of_pos_right hSmallS hΩ_pos
        exact Nat.lt_of_mul_lt_mul_left hmul
      -- Union bound: |⋃ T, BadT T ∪ ⋃ i, BadF i| < |Ω|!
      let BadAll := (triples.biUnion BadT) ∪ (Finset.univ.biUnion BadF)
      have hBadAll_lt : BadAll.card < Ω.card := by
        have hsumT : 4 * (∑ T ∈ triples, (BadT T).card) < Ω.card := by
          have h1 : B * (∑ T ∈ triples, (BadT T).card) ≤ 13 * triples.card * Ω.card := by
            rw [Finset.mul_sum]
            calc ∑ T ∈ triples, B * (BadT T).card ≤ ∑ _T ∈ triples, 13 * Ω.card := Finset.sum_le_sum hBadT_le
              _ = 13 * triples.card * Ω.card := by simp; ring
          have hch3 : 6 * r.choose 3 ≤ (r + 1) ^ 3 := by
            have hmul3 : r.choose 3 * 6 = r * (r - 1) * (r - 2) := by
              rw [Nat.choose_eq_factorial_div_factorial (by omega : 3 ≤ r)]
              have hfac : r.factorial = r * (r - 1) * (r - 2) * (r - 3).factorial := by
                have h1 : r = (r - 3) + 3 := by omega
                have h2 : r - 1 = (r - 3) + 2 := by omega
                have h3 : r - 2 = (r - 3) + 1 := by omega
                rw [h2, h3]
                conv_lhs => rw [h1]
                conv_rhs => rw [h1]
                simp [Nat.factorial_succ]; ring
              rw [hfac, show Nat.factorial 3 = 6 by decide,
                Nat.mul_div_mul_right _ _ (Nat.factorial_pos _)]
              have hdvd : 6 ∣ r * (r - 1) * (r - 2) := by
                have h2 : 2 ∣ r * (r - 1) := by
                  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
                  · exact ⟨m * (m + m - 1), by ring⟩
                  · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
                have h3 : 3 ∣ r * (r - 1) * (r - 2) := by
                  have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
                  rcases hmod with h0 | h1 | h2
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
                  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
                have h2' : 2 ∣ r * (r - 1) * (r - 2) := dvd_mul_of_dvd_left h2 _
                exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2' h3)
              exact Nat.div_mul_cancel hdvd
            have hle : r * (r - 1) * (r - 2) ≤ (r + 1) ^ 3 :=
              calc r * (r - 1) * (r - 2)
                  ≤ (r + 1) * (r + 1) * (r + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
                _ = (r + 1) ^ 3 := by ring
            omega
          have h52 : 52 * triples.card < B := by
            rw [htriples_card]
            have : B = 100 * (r + 1) ^ 3 := rfl
            omega
          have hlt : B * (4 * ∑ T ∈ triples, (BadT T).card) < B * Ω.card := by
            calc B * (4 * ∑ T ∈ triples, (BadT T).card) = 4 * (B * ∑ T ∈ triples, (BadT T).card) := by ring
              _ ≤ 52 * triples.card * Ω.card := by linarith
              _ < B * Ω.card := Nat.mul_lt_mul_of_pos_right h52 hΩ_pos
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hsumF : 4 * (∑ i : Fin r, (BadF i).card) < Ω.card := by
          have h1 : 4 * r * (∑ i : Fin r, (BadF i).card) < r * Ω.card := by
            rw [Finset.mul_sum]
            calc ∑ i : Fin r, 4 * r * (BadF i).card < ∑ _i : Fin r, Ω.card :=
                  Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i _ => hBadF_lt i)
              _ = r * Ω.card := by simp
          have h2 : r * (4 * ∑ i : Fin r, (BadF i).card) < r * Ω.card := by linarith
          exact Nat.lt_of_mul_lt_mul_left h2
        have hle1 : BadAll.card ≤ (∑ T ∈ triples, (BadT T).card) + (∑ i : Fin r, (BadF i).card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
        omega
      have hex_good : ∃ q ∈ Ω, q ∉ BadAll := by
        by_contra hno; push Not at hno
        have := Finset.card_le_card (show Ω ⊆ BadAll from hno); omega
      rcases hex_good with ⟨qGood, hqGoodΩ, hqGood_not⟩
      refine ⟨fun i => Cell i (qGood i), ?_, ?_⟩
      · intro i
        refine ⟨Finset.filter_subset _ _, ?_⟩
        have hnotF : qGood ∉ BadF i := fun h => hqGood_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
        have hge : (S i).card ≤ 4 * r * H * (Cell i (qGood i)).card := by
          simp only [BadF, Finset.mem_filter] at hnotF
          by_contra hlt; exact hnotF ⟨hqGoodΩ, by omega⟩
        have hSc := hS_card i
        have hmul : 8 * r * H * ((1 + r * b) * k) ≤ 8 * r * H * (Cell i (qGood i)).card := by
          calc 8 * r * H * ((1 + r * b) * k) = 8 * r * H * (1 + r * b) * k := by ring
            _ ≤ p := hp_big
            _ ≤ 2 * (S i).card := hSc
            _ ≤ 8 * r * H * (Cell i (qGood i)).card := by linarith
        have hpos : 0 < 8 * r * H := by have : 0 < H := Nat.pow_pos (by omega); nlinarith
        exact Nat.le_of_mul_le_mul_left hmul hpos
      · -- No collinear triple across 3 distinct cells!
        have hord_nc : ∀ i1 i2 i3 : Fin r, i1 < i2 → i2 < i3 →
            ∀ t1 ∈ Cell i1 (qGood i1), ∀ t2 ∈ Cell i2 (qGood i2), ∀ t3 ∈ Cell i3 (qGood i3),
              ¬ Collinear (pt i1 t1) (pt i2 t2) (pt i3 t3) := by
          intro i1 i2 i3 h12 h23 t1 ht1 t2 ht2 t3 ht3 hcol
          let T : Fin r × Fin r × Fin r := (i1, i2, i3)
          have hT : T ∈ triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h23⟩
          have hsp := hchart_spec T hT
          have hMpos : 0 < M_of T := by rcases hsp.1 with h | h <;> omega
          have hnotT : qGood ∉ BadT T := fun h => hqGood_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨T, hT, h⟩))
          simp only [BadT, Finset.mem_filter] at hnotT
          have hgood : let d := (x1_of T (qGood i1) + x2_of T (qGood i2) + x3_of T (qGood i3) + M_of T - τ_of T) % M_of T
              3 * M_of T ≤ B * d ∧ 3 * M_of T ≤ B * (M_of T - d) := by
            by_contra hbad; exact hnotT ⟨hqGoodΩ, hbad⟩
          -- Extract equal buckets for t1, t2, t3 and qGood i1, qGood i2, qGood i3!
          have hT1 : T ∈ triplesOf i1 := Finset.mem_filter.mpr ⟨hT, Or.inl rfl⟩
          have hT2 : T ∈ triplesOf i2 := Finset.mem_filter.mpr ⟨hT, Or.inr (Or.inl rfl)⟩
          have hT3 : T ∈ triplesOf i3 := Finset.mem_filter.mpr ⟨hT, Or.inr (Or.inr rfl)⟩
          have hb1 : B * x1_of T (qGood i1) / M_of T = B * x1_of T t1 / M_of T := by
            have heq := congr_arg Fin.val (congr_fun (Finset.mem_filter.mp ht1).2 ⟨T, hT1⟩)
            dsimp only [bktVec] at heq
            rw [Nat.mod_eq_of_lt (hbkt_lt i1 ⟨T, hT1⟩ t1 (Finset.mem_filter.mp ht1).1),
              Nat.mod_eq_of_lt (hbkt_lt i1 ⟨T, hT1⟩ (qGood i1) (Fintype.mem_piFinset.mp hqGoodΩ i1))] at heq
            simpa [bktCoord, T] using heq.symm
          have hb2 : B * x2_of T (qGood i2) / M_of T = B * x2_of T t2 / M_of T := by
            have heq := congr_arg Fin.val (congr_fun (Finset.mem_filter.mp ht2).2 ⟨T, hT2⟩)
            dsimp only [bktVec] at heq
            rw [Nat.mod_eq_of_lt (hbkt_lt i2 ⟨T, hT2⟩ t2 (Finset.mem_filter.mp ht2).1),
              Nat.mod_eq_of_lt (hbkt_lt i2 ⟨T, hT2⟩ (qGood i2) (Fintype.mem_piFinset.mp hqGoodΩ i2))] at heq
            simpa [bktCoord, T, ne_of_lt h12] using heq.symm
          have hb3 : B * x3_of T (qGood i3) / M_of T = B * x3_of T t3 / M_of T := by
            have heq := congr_arg Fin.val (congr_fun (Finset.mem_filter.mp ht3).2 ⟨T, hT3⟩)
            dsimp only [bktVec] at heq
            rw [Nat.mod_eq_of_lt (hbkt_lt i3 ⟨T, hT3⟩ t3 (Finset.mem_filter.mp ht3).1),
              Nat.mod_eq_of_lt (hbkt_lt i3 ⟨T, hT3⟩ (qGood i3) (Fintype.mem_piFinset.mp hqGoodΩ i3))] at heq
            simpa [bktCoord, T, ne_of_lt (lt_trans h12 h23), ne_of_lt h23] using heq.symm
          have hmod := hsp.2.2.2.2.2.2.2.2 t1 (Finset.mem_filter.mp ht1).1 t2 (Finset.mem_filter.mp ht2).1
            t3 (Finset.mem_filter.mp ht3).1 hcol
          exact no_collinear_in_same_buckets (by omega) hMpos hsp.2.1 hb1 hb2 hb3 hgood hmod
        -- Symmetrize over all 6 orderings of (i1, i2, i3)!
        intro i1 i2 i3 h12 h13 h23 t1 ht1 t2 ht2 t3 ht3 hcol
        rcases lt_or_gt_of_ne h12 with h12' | h21' <;>
        rcases lt_or_gt_of_ne h13 with h13' | h31' <;>
        rcases lt_or_gt_of_ne h23 with h23' | h32'
        · exact hord_nc i1 i2 i3 h12' h23' t1 ht1 t2 ht2 t3 ht3 hcol
        · exact hord_nc i1 i3 i2 h13' h32' t1 ht1 t3 ht3 t2 ht2 (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol)
        · exact absurd (lt_trans h12' h23') (not_lt.mpr (le_of_lt h31'))
        · exact hord_nc i3 i1 i2 h31' h12' t3 ht3 t1 ht1 t2 ht2 (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol)
        · exact hord_nc i2 i1 i3 h21' h13' t2 ht2 t1 ht1 t3 ht3 (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol)
        · exact absurd (lt_trans h21' h13') (not_lt.mpr (le_of_lt h32'))
        · exact hord_nc i2 i3 i1 h23' h31' t2 ht2 t3 ht3 t1 ht1 (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol)
        · exact hord_nc i3 i2 i1 h32' h21' t3 ht3 t2 ht2 t1 ht1 (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol)
  obtain ⟨Ccell, hCcell_props, hCcell_nc⟩ := hex_cells
  -- Step 4: Greedy sequential selection of T_i ⊆ Ccell i of size k avoiding anchor-point lines!
  have hgreedy : ∀ m : ℕ, m ≤ r →
      ∃ T : Fin r → Finset (Option (ZMod p)),
        (∀ i : Fin r, i.val < m → T i ⊆ Ccell i ∧ (T i).card = k) ∧
        (∀ i j : Fin r, i.val < m → j.val < m → i ≠ j →
          ∀ a ∈ 𝒜, ∀ t1 ∈ T i, ∀ t2 ∈ T j, ¬ Collinear (v a) (pt i t1) (pt j t2)) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ => ∅, fun _ h => by omega, fun _ _ h => by omega⟩
    | succ m ih =>
      obtain ⟨T, hT_props, hT_nc⟩ := ih (by omega)
      let i0 : Fin r := ⟨m, by omega⟩
      let prevIdx : Finset (Fin r) := Finset.univ.filter fun j => j.val < m
      let forb : Finset (Option (ZMod p)) := (Ccell i0).filter fun t =>
        ∃ j ∈ prevIdx, ∃ a ∈ 𝒜, ∃ t' ∈ T j, Collinear (v a) (pt j t') (pt i0 t)
      have hforb_le : forb.card ≤ m * b * k := by
        have hsub : forb ⊆ prevIdx.biUnion fun j => 𝒜.biUnion fun a => (T j).biUnion fun t' =>
            Finset.univ.filter fun t => Collinear (v a) (pt j t') (pt i0 t) := by
          intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨j, hj, a, ha, t', ht', hcol⟩
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr
            ⟨t', ht', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩⟩⟩
        have hper : ∀ j ∈ prevIdx, ∀ a ∈ 𝒜, ∀ t' ∈ T j,
            (Finset.univ.filter fun t => Collinear (v a) (pt j t') (pt i0 t)).card ≤ 1 := by
          intro j hj a ha t' ht'
          have hj_lt : j.val < m := (Finset.mem_filter.mp hj).2
          have hji0 : j ≠ i0 := fun h => by have := congr_arg Fin.val h; dsimp only [i0] at this; omega
          have ht'S : t' ∈ S j := (hCcell_props j).1 ((hT_props j hj_lt).1 ht')
          have hnp : ¬ PropEq (v a) (pt j t') := fun h => (Finset.mem_filter.mp ht'S).2.1 a ha (propEq_symm h)
          have hnot_on : ¬ (Collinear (v (anch1 i0)) (v (anch2 i0)) (v a) ∧
              Collinear (v (anch1 i0)) (v (anch2 i0)) (pt j t')) :=
            fun ⟨_, h2⟩ => (Finset.mem_filter.mp ht'S).2.2.1 i0 hji0.symm h2
          exact card_line_inter_line_le_one (ha1_nz i0) (ha2_nz i0) (ha12_np i0)
            (hv_nz a ha) (lineMap_ne_zero (ha1_nz j) (ha2_nz j) (ha12_np j) t') hnp hnot_on
        have hprev_card : prevIdx.card ≤ m := by
          let f : Fin r → ℕ := Fin.val
          calc prevIdx.card = (prevIdx.image f).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range m).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j hj =>
                Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            _ = m := Finset.card_range m
        calc forb.card ≤ ∑ j ∈ prevIdx, ∑ a ∈ 𝒜, ∑ t' ∈ T j,
              (Finset.univ.filter fun t => Collinear (v a) (pt j t') (pt i0 t)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
                (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le.trans
                  (Finset.sum_le_sum fun a _ => Finset.card_biUnion_le)))
          _ ≤ ∑ j ∈ prevIdx, ∑ _a ∈ 𝒜, ∑ _t' ∈ T j, 1 :=
              Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun t' ht' => hper j hj a ha t' ht'
          _ = ∑ j ∈ prevIdx, 𝒜.card * (T j).card := by simp [mul_comm]
          _ ≤ ∑ _j ∈ prevIdx, b * k := Finset.sum_le_sum fun j hj => by
              rw [(hT_props j (Finset.mem_filter.mp hj).2).2]; exact Nat.mul_le_mul_right k hA_card
          _ = prevIdx.card * (b * k) := by simp
          _ ≤ m * (b * k) := Nat.mul_le_mul_right _ hprev_card
          _ = m * b * k := by ring
      have hrem_ge : k ≤ (Ccell i0 \ forb).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        have h1 := (hCcell_props i0).2
        have h2 : m * b * k ≤ r * b * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_right b (by omega))
        have h3 : (1 + r * b) * k = k + r * b * k := by ring
        have h4 : forb.card ≤ m * b * k := hforb_le
        change k ≤ (Ccell i0).card - forb.card
        omega
      obtain ⟨Ti0, hTi0_sub, hTi0_card⟩ := Finset.exists_subset_card_eq hrem_ge
      refine ⟨Function.update T i0 Ti0, ?_, ?_⟩
      · intro i hi
        by_cases hii0 : i = i0
        · subst hii0; rw [Function.update_self]; exact ⟨hTi0_sub.trans Finset.sdiff_subset, hTi0_card⟩
        · rw [Function.update_of_ne hii0]
          exact hT_props i (by have : i.val ≠ m := fun h => hii0 (Fin.ext h); omega)
      · intro i j hi hj hij a ha t1 ht1 t2 ht2 hcol
        by_cases hii0 : i = i0
        · subst hii0
          have hj_lt : j.val < m := by have : j.val ≠ m := fun h => hij (Fin.ext h.symm); omega
          rw [Function.update_self] at ht1
          rw [Function.update_of_ne hij.symm] at ht2
          have hnot := (Finset.mem_sdiff.mp (hTi0_sub ht1)).2
          exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hTi0_sub ht1)).1,
            j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, a, ha, t2, ht2,
            by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol⟩)
        · by_cases hji0 : j = i0
          · subst hji0
            have hi_lt : i.val < m := by have : i.val ≠ m := fun h => hii0 (Fin.ext h); omega
            rw [Function.update_of_ne hii0] at ht1
            rw [Function.update_self] at ht2
            have hnot := (Finset.mem_sdiff.mp (hTi0_sub ht2)).2
            exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hTi0_sub ht2)).1,
              i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, a, ha, t1, ht1, hcol⟩)
          · have hi_lt : i.val < m := by have : i.val ≠ m := fun h => hii0 (Fin.ext h); omega
            have hj_lt : j.val < m := by have : j.val ≠ m := fun h => hji0 (Fin.ext h); omega
            rw [Function.update_of_ne hii0] at ht1; rw [Function.update_of_ne hji0] at ht2
            exact hT_nc i j hi_lt hj_lt hij a ha t1 ht1 t2 ht2 hcol
  obtain ⟨T, hT_props, hT_nc⟩ := hgreedy r (le_refl r)
  -- Map T i ↦ P i := (T i).image (pt i)!
  let P : Fin r → Finset (Fin 3 → ZMod p) := fun i => (T i).image (pt i)
  have hpt_inj : ∀ i : Fin r, Function.Injective (pt i) := fun i t1 t2 h => by
    by_contra hne
    exact lineMap_not_propEq (ha1_nz i) (ha2_nz i) (ha12_np i) hne
      (by change PropEq (pt i t1) (pt i t2); rw [h]; exact propEq_refl _)
  refine ⟨v, P, hv_nz, hv_inj, hv_col, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨by rw [Finset.card_image_of_injective _ (hpt_inj i), (hT_props i i.isLt).2], ?_, ?_⟩
    · intro q hq; rcases Finset.mem_image.mp hq with ⟨t, _, rfl⟩
      exact ⟨lineMap_ne_zero (ha1_nz i) (ha2_nz i) (ha12_np i) t,
        (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mpr (lineMap_mem_span _ _ t)⟩
    · intro q1 hq1 q2 hq2 hne
      rcases Finset.mem_image.mp hq1 with ⟨t1, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨t2, _, rfl⟩
      exact lineMap_not_propEq (ha1_nz i) (ha2_nz i) (ha12_np i) (fun h => hne (congr_arg _ h))
  · intro i q hq
    rcases Finset.mem_image.mp hq with ⟨t, htT, rfl⟩
    have htS : t ∈ S i := (hCcell_props i).1 ((hT_props i i.isLt).1 htT)
    exact (Finset.mem_filter.mp htS).2
  · intro i1 i2 i3 h12 h13 h23 q1 hq1 q2 hq2 q3 hq3
    rcases Finset.mem_image.mp hq1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨t2, ht2, rfl⟩
    rcases Finset.mem_image.mp hq3 with ⟨t3, ht3, rfl⟩
    exact hCcell_nc i1 i2 i3 h12 h13 h23 t1 ((hT_props i1 i1.isLt).1 ht1)
      t2 ((hT_props i2 i2.isLt).1 ht2) t3 ((hT_props i3 i3.isLt).1 ht3)
  · intro a ha i j hij q1 hq1 q2 hq2
    rcases Finset.mem_image.mp hq1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨t2, ht2, rfl⟩
    exact hT_nc i j i.isLt j.isLt hij a ha t1 ht1 t2 ht2

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
