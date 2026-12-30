import Mathlib.Algebra.BigOperators.Field
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.Model
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.Divergence

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-- Rademacher sign value `+1` (`true`) or `-1` (`false`). -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signVal_true : signVal true = 1 := rfl
@[simp] lemma signVal_false : signVal false = -1 := rfl
lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num [signVal]
lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by cases b <;> norm_num [signVal]

/-- Sign-negated vector `-z`. -/
def negSign {h : ℕ} (z : Fin h → Bool) : Fin h → Bool := fun i => !z i

/-- Opposite-sign Paninski distribution `P_z` on `Fin k` supported on `{0, ..., 2h - 1}`
    where `h = ⌊k / 2⌋`. -/
noncomputable def paninskiDist (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (z : Fin (k / 2) → Bool) : Dist k where
  prob x :=
    if hx : x.1 < 2 * (k / 2) then
      if x.1 % 2 = 0 then
        (1 + ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ))
      else
        (1 - ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ))
    else 0
  nonneg x := by
    split_ifs with hx hmod
    · have hh : (0 : ℝ) < 2 * ((k / 2 : ℕ) : ℝ) := by
        have : 1 ≤ k / 2 := by omega
        positivity
      have hnum : 0 ≤ 1 + ε * signVal (z ⟨x.1 / 2, by omega⟩) := by
        cases z ⟨x.1 / 2, by omega⟩ <;> simp [signVal] <;> linarith
      exact div_nonneg hnum hh.le
    · have hh : (0 : ℝ) < 2 * ((k / 2 : ℕ) : ℝ) := by
        have : 1 ≤ k / 2 := by omega
        positivity
      have hnum : 0 ≤ 1 - ε * signVal (z ⟨x.1 / 2, by omega⟩) := by
        cases z ⟨x.1 / 2, by omega⟩ <;> simp [signVal] <;> linarith
      exact div_nonneg hnum hh.le
    · exact le_rfl
  sum_eq_one := by
    let h := k / 2
    have hh : 1 ≤ h := by omega
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    -- Sum over `Fin k` equals sum over pairs `i : Fin h` of `2i` and `2i + 1`
    have hpair : ∑ x : Fin k, (if hx : x.1 < 2 * (k / 2) then
        if x.1 % 2 = 0 then (1 + ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ))
        else (1 - ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ)) else 0) =
        ∑ i : Fin (k / 2), ((1 + ε * signVal (z i)) / (2 * ((k / 2 : ℕ) : ℝ)) +
                      (1 - ε * signVal (z i)) / (2 * ((k / 2 : ℕ) : ℝ))) := by
      have hsplit : ∑ x : Fin k, (if hx : x.1 < 2 * (k / 2) then
          if x.1 % 2 = 0 then (1 + ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ))
          else (1 - ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ)) else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)),
            (if hx : x.1 < 2 * (k / 2) then
              if x.1 % 2 = 0 then (1 + ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ))
              else (1 - ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ)) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.1 < 2 * (k / 2) <;> simp [hx]
      rw [hsplit]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)))
        (t := Finset.univ) (g := fun x : Fin k => if hx : x.1 < 2 * (k / 2) then (⟨x.1 / 2, by omega⟩ : Fin (k / 2)) else ⟨0, hh⟩)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_lt : i.1 < k / 2 := i.2
      have hfib : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2))).filter
          (fun x => (if hx : x.1 < 2 * (k / 2) then (⟨x.1 / 2, by omega⟩ : Fin (k / 2)) else ⟨0, hh⟩) = i) =
          {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx, heq⟩
          rw [dite_eq_left hx] at heq
          have : x.1 / 2 = i.1 := by simpa [Fin.ext_iff] using heq
          have hx_or : x.1 = 2 * i.1 ∨ x.1 = 2 * i.1 + 1 := by omega
          rcases hx_or with h0 | h1
          · left; exact Fin.ext h0
          · right; exact Fin.ext h1
        · rintro (rfl | rfl)
          · have hlt : 2 * i.1 < 2 * (k / 2) := by omega
            refine ⟨hlt, ?_⟩
            rw [dite_eq_left hlt]
            exact Fin.ext (show (2 * i.1) / 2 = i.1 by omega)
          · have hlt : 2 * i.1 + 1 < 2 * (k / 2) := by omega
            refine ⟨hlt, ?_⟩
            rw [dite_eq_left hlt]
            exact Fin.ext (show (2 * i.1 + 1) / 2 = i.1 by omega)
      rw [hfib, Finset.sum_pair (by intro heq; simp [Fin.ext_iff] at heq)]
      have h0lt : 2 * i.1 < 2 * (k / 2) := by omega
      have h1lt : 2 * i.1 + 1 < 2 * (k / 2) := by omega
      have h0mod : (2 * i.1) % 2 = 0 := by omega
      have h1mod : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
      have h0div : (⟨(2 * i.1) / 2, by omega⟩ : Fin (k / 2)) = i := Fin.ext (show (2 * i.1) / 2 = i.1 by omega)
      have h1div : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin (k / 2)) = i := Fin.ext (show (2 * i.1 + 1) / 2 = i.1 by omega)
      simp only [h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div]
    rw [hpair]
    have hh_ne : ((k / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k / 2 ≠ 0)
    have hinner : ∀ i : Fin (k / 2),
        (1 + ε * signVal (z i)) / (2 * ((k / 2 : ℕ) : ℝ)) + (1 - ε * signVal (z i)) / (2 * ((k / 2 : ℕ) : ℝ)) =
        1 / ((k / 2 : ℕ) : ℝ) := by
      intro i; field_simp [hh_ne]; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hh_ne]

/-- Uniform reference distribution `U_{2h}` on `{0, ..., 2h - 1} ⊆ Fin k`. -/
noncomputable def unif2hDist (k : ℕ) (hk : 2 ≤ k) : Dist k where
  prob x := if x.1 < 2 * (k / 2) then 1 / (2 * ((k / 2 : ℕ) : ℝ)) else 0
  nonneg x := by
    split_ifs
    · have : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by
        have : 1 ≤ k / 2 := by omega
        positivity
      positivity
    · exact le_rfl
  sum_eq_one := by
    let h := k / 2
    have hh : 1 ≤ h := by omega
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    rw [← Finset.sum_filter, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)).card = 2 * h := by
      have hbij : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)) =
          Finset.univ.image (fun j : Fin (2 * h) => (⟨j.1, by omega⟩ : Fin k)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa [Fin.ext_iff] using hab))]
      simp
    rw [hcard, nsmul_eq_mul]
    push_cast
    change 2 * ((k / 2 : ℕ) : ℝ) * (1 / (2 * ((k / 2 : ℕ) : ℝ))) = 1
    have hh_ne : ((k / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k / 2 ≠ 0)
    field_simp [hh_ne]

/-- Opposite-sign Paninski pairs satisfy `‖P_z - P_{-z}‖_TV = ε`. -/
lemma tvDist_paninski_negSign (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (z : Fin (k / 2) → Bool) :
    tvDist (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z)) = ε := by
  let h := k / 2
  have hh : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  unfold tvDist
  have hterm : ∀ x : Fin k,
      |paninskiDist k hk ε hε0 hε1 z x - paninskiDist k hk ε hε0 hε1 (negSign z) x| =
      if x.1 < 2 * h then ε / (h : ℝ) else 0 := by
    intro x
    change |(if hx : x.1 < 2 * h then
        if x.1 % 2 = 0 then (1 + ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ))
        else (1 - ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ)) else 0) -
      (if hx : x.1 < 2 * h then
        if x.1 % 2 = 0 then (1 + ε * signVal (negSign z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ))
        else (1 - ε * signVal (negSign z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ)) else 0)| = _
    simp only [negSign, signVal_not]
    split_ifs with hx hmod
    · have hsub : (1 + ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ)) -
          (1 + ε * -signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ)) =
          (ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (h : ℝ) := by
        field_simp [hh_pos.ne']; ring
      rw [hsub, abs_div, abs_mul, abs_of_pos hε0, abs_of_pos hh_pos]
      cases z ⟨x.1 / 2, by omega⟩ <;> simp [signVal]
    · have hsub : (1 - ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ)) -
          (1 - ε * -signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * (h : ℝ)) =
          -(ε * signVal (z ⟨x.1 / 2, by omega⟩)) / (h : ℝ) := by
        field_simp [hh_pos.ne']; ring
      rw [hsub, abs_div, abs_neg, abs_mul, abs_of_pos hε0, abs_of_pos hh_pos]
      cases z ⟨x.1 / 2, by omega⟩ <;> simp [signVal]
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)).card = 2 * h := by
    have hbij : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)) =
        Finset.univ.image (fun j : Fin (2 * h) => (⟨j.1, by omega⟩ : Fin k)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa [Fin.ext_iff] using hab))]
    simp
  rw [hcard, nsmul_eq_mul]
  push_cast
  field_simp [hh_pos.ne']

/-! ### Prefix transcript law factorization for adaptive SI protocols -/

section TranscriptLaw

variable {k n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Distribution of the `(r+1)`-st speaker's sample given prefix `H`. -/
def stepDist (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r < 2 * n) (H : Fin r → Y) : Dist k :=
  Sum.elim (fun _ => P) (fun _ => Q) (prot.speaker r hr H)

/-- Single-step message probability `Pr[W_{r+1} = y | H_r = H]`. -/
noncomputable def stepProb (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r < 2 * n) (H : Fin r → Y) (y : Y) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin k => prot.enc r hr H x = y),
    (stepDist prot P Q r hr H) x

lemma stepProb_nonneg (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r < 2 * n) (H : Fin r → Y) (y : Y) :
    0 ≤ stepProb prot P Q r hr H y :=
  Finset.sum_nonneg fun x _ => (stepDist prot P Q r hr H).nonneg x

lemma sum_stepProb (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r < 2 * n) (H : Fin r → Y) :
    ∑ y : Y, stepProb prot P Q r hr H y = 1 := by
  unfold stepProb
  rw [Finset.sum_fiberwise_of_maps_to (g := prot.enc r hr H) (fun _ _ => Finset.mem_univ _)]
  exact (stepDist prot P Q r hr H).sum_eq_one

/-- Product-form prefix transcript probability. -/
noncomputable def prefixProb (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r ≤ 2 * n) (H : Fin r → Y) : ℝ :=
  ∏ s : Fin r, stepProb prot P Q s.1 (lt_of_lt_of_le s.2 hr)
    (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s)

lemma prefixProb_nonneg (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r ≤ 2 * n) (H : Fin r → Y) :
    0 ≤ prefixProb prot P Q r hr H :=
  Finset.prod_nonneg fun s _ => stepProb_nonneg prot P Q _ _ _ _

lemma prefixProb_zero (prot : DetSIProtocol k n Y) (P Q : Dist k) (H : Fin 0 → Y) :
    prefixProb prot P Q 0 (Nat.zero_le _) H = 1 := by
  simp [prefixProb]

/-- Appending one message `y` to a prefix `H : Fin r → Y`. -/
def snocPrefix {r : ℕ} (H : Fin r → Y) (y : Y) : Fin (r + 1) → Y :=
  fun j => if hj : j.1 < r then H ⟨j.1, hj⟩ else y

/-- Equivalence `(Fin (r + 1) → Y) ≃ (Fin r → Y) × Y`. -/
def prefixSnocEquiv (r : ℕ) : (Fin (r + 1) → Y) ≃ (Fin r → Y) × Y where
  toFun H := (fun j : Fin r => H ⟨j.1, Nat.lt_succ_of_lt j.2⟩, H ⟨r, Nat.lt_succ_self r⟩)
  invFun p := snocPrefix p.1 p.2
  left_inv H := by
    funext j
    simp only [snocPrefix]
    split_ifs with hj
    · rfl
    · have : j.1 = r := by omega
      exact congrArg H (Fin.ext this.symm)
  right_inv p := by
    rcases p with ⟨H, y⟩
    ext j
    · simp [snocPrefix, j.2]
    · simp [snocPrefix]

lemma prefixProb_snoc (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r < 2 * n) (H : Fin r → Y) (y : Y) :
    prefixProb prot P Q (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) =
      prefixProb prot P Q r (Nat.le_of_lt hr) H * stepProb prot P Q r hr H y := by
  unfold prefixProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    have hsnoc : snocPrefix H y s.castSucc = H s := by simp [snocPrefix, s.2]
    rw [hsnoc]
    congr 1
    funext j; simp [snocPrefix, lt_trans j.2 s.2]
  · have hlast : snocPrefix H y (Fin.last r) = y := by simp [snocPrefix, Fin.last]
    rw [hlast]
    congr 1
    funext j; simp [snocPrefix, j.2]

lemma sum_prefixProb (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r ≤ 2 * n) :
    ∑ H : Fin r → Y, prefixProb prot P Q r hr H = 1 := by
  induction r with
  | zero =>
    rw [Fintype.sum_unique]
    exact prefixProb_zero prot P Q _
  | succ r ih =>
    rw [← Equiv.sum_comp (prefixSnocEquiv r).symm, Fintype.sum_prod_type]
    simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [prefixProb_snoc prot P Q r hr, ← Finset.mul_sum, sum_stepProb, mul_one]
    exact ih (Nat.le_of_lt hr)

/-- Adaptive speaking order preserves exact product factorization of prefix transcript probabilities. -/
lemma runPrefix_prob_eq (prot : DetSIProtocol k n Y) (P Q : Dist k)
    (r : ℕ) (hr : r ≤ 2 * n) (H : Fin r → Y) (hY : Nonempty Y) :
    (∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
      if prot.runPrefix x y r hr = H then prodProb P x * prodProb Q y else 0) =
    prefixProb prot P Q r hr H := by
  classical
  -- Extend `H` to a full transcript `Hext : Fin (2 * n) → Y` to invoke `prot.speaker_inj`.
  let y0 : Y := Classical.arbitrary Y
  let Hext : Fin (2 * n) → Y := fun s => if hs : s.1 < r then H ⟨s.1, hs⟩ else y0
  let sp : Fin r → Fin n ⊕ Fin n := fun s =>
    prot.speaker s.1 (lt_of_lt_of_le s.2 hr) (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩)
  have hsp_inj : Function.Injective sp := by
    intro s1 s2 heq
    have hfull := prot.speaker_inj Hext
    have h1 : sp s1 = prot.speaker s1.1 (lt_of_lt_of_le s1.2 hr)
        (fun j : Fin s1.1 => Hext ⟨j.1, lt_trans j.2 (lt_of_lt_of_le s1.2 hr)⟩) := by
      simp only [sp]; congr 1; funext j; simp [Hext, lt_trans j.2 s1.2]
    have h2 : sp s2 = prot.speaker s2.1 (lt_of_lt_of_le s2.2 hr)
        (fun j : Fin s2.1 => Hext ⟨j.1, lt_trans j.2 (lt_of_lt_of_le s2.2 hr)⟩) := by
      simp only [sp]; congr 1; funext j; simp [Hext, lt_trans j.2 s2.2]
    have hfin : (⟨s1.1, lt_of_lt_of_le s1.2 hr⟩ : Fin (2 * n)) =
        ⟨s2.1, lt_of_lt_of_le s2.2 hr⟩ := hfull (by simpa [h1, h2] using heq)
    exact Fin.ext (by simpa [Fin.ext_iff] using hfin)
  -- Characterize `runPrefix x y r hr = H` coordinatewise on `sp s`.
  have hiff : ∀ (x y : Fin n → Fin k),
      prot.runPrefix x y r hr = H ↔
      ∀ s : Fin r, prot.enc s.1 (lt_of_lt_of_le s.2 hr)
        (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (Sum.elim x y (sp s)) = H s := by
    intro x y
    constructor
    · intro hEq s
      have hagree : prot.runPrefix x y (s.1 + 1) (Nat.succ_le_of_lt (lt_of_lt_of_le s.2 hr)) ⟨s.1, Nat.lt_succ_self _⟩ =
          H s := by
        rw [← hEq]
        exact (prot.runPrefix_agree x y (s.1 + 1) r _ hr (Nat.succ_le_of_lt s.2) ⟨s.1, Nat.lt_succ_self _⟩).symm
      have hprev : prot.runPrefix x y s.1 (Nat.le_of_lt (lt_of_lt_of_le s.2 hr)) =
          (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) := by
        funext j; rw [← hEq]
        exact (prot.runPrefix_agree x y s.1 r _ hr (Nat.le_of_lt s.2) j).symm
      simp only [DetSIProtocol.runPrefix, lt_irrefl, ↓reduceDIte, hprev] at hagree
      exact hagree
    · intro hall
      funext s
      suffices ∀ m (hm : m < r), prot.runPrefix x y r hr ⟨m, hm⟩ = H ⟨m, hm⟩ from this s.1 s.2
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        have hstep : prot.runPrefix x y r hr ⟨m, hm⟩ =
            prot.runPrefix x y (m + 1) (Nat.succ_le_of_lt (lt_of_lt_of_le hm hr)) ⟨m, Nat.lt_succ_self m⟩ :=
          prot.runPrefix_agree x y (m + 1) r _ hr (Nat.succ_le_of_lt hm) ⟨m, Nat.lt_succ_self m⟩
        rw [hstep]
        simp only [DetSIProtocol.runPrefix, lt_irrefl, ↓reduceDIte]
        have hprev : prot.runPrefix x y m (Nat.le_of_lt (lt_of_lt_of_le hm hr)) =
            (fun j : Fin m => H ⟨j.1, lt_trans j.2 hm⟩) := by
          funext j
          rw [← ih j.1 j.2 (lt_trans j.2 hm)]
          exact (prot.runPrefix_agree x y m r _ hr (Nat.le_of_lt hm) j).symm
        rw [hprev]
        exact hall ⟨m, hm⟩
  -- Reindex `(x, y)` to `w : Fin n ⊕ Fin n → Fin k`
  let e : (Fin n ⊕ Fin n → Fin k) ≃ (Fin n → Fin k) × (Fin n → Fin k) :=
    Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin k)
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  have hprod : ∀ w : Fin n ⊕ Fin n → Fin k,
      prodProb P (e w).1 * prodProb Q (e w).2 =
      ∏ u : Fin n ⊕ Fin n, (Sum.elim (fun _ => P) (fun _ => Q) u) (w u) := by
    intro w
    simp only [e, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, prodProb, Fintype.prod_sum_type]
    rfl
  have hcond : ∀ w : Fin n ⊕ Fin n → Fin k,
      (if prot.runPrefix (e w).1 (e w).2 r hr = H then
        prodProb P (e w).1 * prodProb Q (e w).2 else 0) =
      ∏ u : Fin n ⊕ Fin n,
        if hu : ∃ s : Fin r, sp s = u then
          if prot.enc (Classical.choose hu).1 (lt_of_lt_of_le (Classical.choose hu).2 hr)
              (fun j => H ⟨j.1, lt_trans j.2 (Classical.choose hu).2⟩) (w u) = H (Classical.choose hu)
          then (Sum.elim (fun _ => P) (fun _ => Q) u) (w u) else 0
        else (Sum.elim (fun _ => P) (fun _ => Q) u) (w u) := by
    intro w
    have helim : Sum.elim (e w).1 (e w).2 = w := by
      funext u; cases u <;> rfl
    rw [hprod]
    by_cases hall : ∀ s : Fin r, prot.enc s.1 (lt_of_lt_of_le s.2 hr)
        (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (w (sp s)) = H s
    · have hrun : prot.runPrefix (e w).1 (e w).2 r hr = H := (hiff _ _).mpr (by simpa [helim] using hall)
      rw [if_pos hrun]
      refine Finset.prod_congr rfl fun u _ => ?_
      split_ifs with hu hok
      · rfl
      · exfalso
        have hch := Classical.choose_spec hu
        have hval := hall (Classical.choose hu)
        rw [hch] at hval
        exact hok hval
      · rfl
    · have hrun : prot.runPrefix (e w).1 (e w).2 r hr ≠ H := fun h => hall (by simpa [helim] using (hiff _ _).mp h)
      rw [if_neg hrun]
      push Not at hall
      rcases hall with ⟨s0, hs0⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (sp s0))
      have hu : ∃ s : Fin r, sp s = sp s0 := ⟨s0, rfl⟩
      rw [dite_eq_left hu]
      have hch_eq : Classical.choose hu = s0 := hsp_inj (Classical.choose_spec hu)
      rw [hch_eq]
      exact if_neg hs0
  rw [Finset.sum_congr rfl (fun w _ => hcond w)]
  rw [← Fintype.prod_sum (fun u x =>
    if hu : ∃ s : Fin r, sp s = u then
      if prot.enc (Classical.choose hu).1 (lt_of_lt_of_le (Classical.choose hu).2 hr)
          (fun j => H ⟨j.1, lt_trans j.2 (Classical.choose hu).2⟩) x = H (Classical.choose hu)
      then (Sum.elim (fun _ => P) (fun _ => Q) u) x else 0
    else (Sum.elim (fun _ => P) (fun _ => Q) u) x)]
  -- Evaluate each factor: `1` for `u ∉ range sp`, and `stepProb` for `u = sp s`
  have hsplit := Finset.prod_mul_prod_compl (Finset.univ.image sp)
    (fun u : Fin n ⊕ Fin n => ∑ x : Fin k,
      if hu : ∃ s : Fin r, sp s = u then
        if prot.enc (Classical.choose hu).1 (lt_of_lt_of_le (Classical.choose hu).2 hr)
            (fun j => H ⟨j.1, lt_trans j.2 (Classical.choose hu).2⟩) x = H (Classical.choose hu)
        then (Sum.elim (fun _ => P) (fun _ => Q) u) x else 0
      else (Sum.elim (fun _ => P) (fun _ => Q) u) x)
  rw [← hsplit]
  have hcompl : ∏ u ∈ (Finset.univ.image sp)ᶜ,
      (∑ x : Fin k,
        if hu : ∃ s : Fin r, sp s = u then
          if prot.enc (Classical.choose hu).1 (lt_of_lt_of_le (Classical.choose hu).2 hr)
              (fun j => H ⟨j.1, lt_trans j.2 (Classical.choose hu).2⟩) x = H (Classical.choose hu)
          then (Sum.elim (fun _ => P) (fun _ => Q) u) x else 0
        else (Sum.elim (fun _ => P) (fun _ => Q) u) x) = 1 := by
    refine Finset.prod_eq_one fun u hu => ?_
    have hno : ¬ ∃ s : Fin r, sp s = u := by
      simpa [Finset.mem_compl, Finset.mem_image] using hu
    have hcongr : ∀ x : Fin k,
        (if hu : ∃ s : Fin r, sp s = u then
          if prot.enc (Classical.choose hu).1 (lt_of_lt_of_le (Classical.choose hu).2 hr)
              (fun j => H ⟨j.1, lt_trans j.2 (Classical.choose hu).2⟩) x = H (Classical.choose hu)
          then (Sum.elim (fun _ => P) (fun _ => Q) u) x else 0
        else (Sum.elim (fun _ => P) (fun _ => Q) u) x) =
        (Sum.elim (fun _ => P) (fun _ => Q) u) x := fun x => dite_eq_right (fun h => absurd h hno)
    rw [Finset.sum_congr rfl (fun x _ => hcongr x)]
    exact (Sum.elim (fun _ => P) (fun _ => Q) u).sum_eq_one
  rw [hcompl, mul_one, Finset.prod_image (fun a _ b _ h => hsp_inj h)]
  unfold prefixProb stepProb stepDist
  refine Finset.prod_congr rfl fun s _ => ?_
  have hu : ∃ s' : Fin r, sp s' = sp s := ⟨s, rfl⟩
  have hch : Classical.choose hu = s := hsp_inj (Classical.choose_spec hu)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dite_eq_left hu]
  dsimp only [sp]
  generalize Classical.choose hu = s' at hch ⊢
  subst hch
  rfl

lemma acceptProb_eq_sum_prefixProb (prot : DetSIProtocol k n Y) (P Q : Dist k) (hY : Nonempty Y) :
    prot.acceptProb P Q =
      ∑ H : Fin (2 * n) → Y, prefixProb prot P Q (2 * n) le_rfl H *
        (if prot.decide H then (1 : ℝ) else 0) := by
  unfold DetSIProtocol.acceptProb DetSIProtocol.runTranscript
  have h1 : ∀ H : Fin (2 * n) → Y,
      prefixProb prot P Q (2 * n) le_rfl H * (if prot.decide H then (1 : ℝ) else 0) =
      ∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k,
        (if prot.runPrefix x y (2 * n) le_rfl = H then prodProb P x * prodProb Q y else 0) *
          (if prot.decide H then (1 : ℝ) else 0) := by
    intro H
    rw [← runPrefix_prob_eq prot P Q (2 * n) le_rfl H hY, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (prot.runPrefix x y (2 * n) le_rfl)]
  · simp
  · intro H _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end TranscriptLaw

/-! ### Active-point martingale potential and Lemma 2 -/

section ActivePointCore

variable {k n : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Speaker's sign `η = +1` (for `P`-users or under `H_0`), `η = -1` (for `Q`-users under `H_1`). -/
def speakerSign (b : Bool) (sp : Fin n ⊕ Fin n) : Bool :=
  match sp with
  | Sum.inl _ => true
  | Sum.inr _ => !b

/-- Joint law of `(Z, H_r)` under mixture `M_b` (`b = false` for `M_0`, `b = true` for `M_1`). -/
noncomputable def jointPrefixLaw (prot : DetSIProtocol k n Y) (b : Bool)
    (r : ℕ) (hr : r ≤ 2 * n) (z : Fin (k / 2) → Bool) (H : Fin r → Y) : ℝ :=
  ((2 : ℝ) ^ (k / 2))⁻¹ *
    prefixProb prot
      (paninskiDist k hk ε hε0 hε1 z)
      (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z))
      r hr H

lemma jointPrefixLaw_nonneg (prot : DetSIProtocol k n Y) (b : Bool)
    (r : ℕ) (hr : r ≤ 2 * n) (z : Fin (k / 2) → Bool) (H : Fin r → Y) :
    0 ≤ jointPrefixLaw hk hε0 hε1 prot b r hr z H := by
  unfold jointPrefixLaw
  exact mul_nonneg (by positivity) (prefixProb_nonneg _ _ _ _ _ _)

/-- Marginal law of `H_r` under mixture `M_b`. -/
noncomputable def margPrefixLaw (prot : DetSIProtocol k n Y) (b : Bool)
    (r : ℕ) (hr : r ≤ 2 * n) (H : Fin r → Y) : ℝ :=
  ∑ z : Fin (k / 2) → Bool, jointPrefixLaw hk hε0 hε1 prot b r hr z H

/-- Reference law of `H_r` under `U_{2h}`. -/
noncomputable def unifPrefixLaw (prot : DetSIProtocol k n Y)
    (r : ℕ) (hr : r ≤ 2 * n) (H : Fin r → Y) : ℝ :=
  prefixProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H

/-- Leave-one-out posterior mean `M_r^{(i)}(H, z_{-i}) = E[Z_i | H_r = H, Z_{-i} = z_{-i}]`. -/
noncomputable def condMean (prot : DetSIProtocol k n Y) (b : Bool)
    (i : Fin (k / 2)) (r : ℕ) (hr : r ≤ 2 * n) (H : Fin r → Y) (z : Fin (k / 2) → Bool) : ℝ :=
  let wp := jointPrefixLaw hk hε0 hε1 prot b r hr (Function.update z i true) H
  let wm := jointPrefixLaw hk hε0 hε1 prot b r hr (Function.update z i false) H
  (wp - wm) / (wp + wm)

/-- Leave-one-out squared posterior potential `V_r = ∑_i E[(E[Z_i | H_r, Z_{-i}])^2]`. -/
noncomputable def potentialV (prot : DetSIProtocol k n Y) (b : Bool)
    (r : ℕ) (hr : r ≤ 2 * n) : ℝ :=
  ∑ i : Fin (k / 2), ∑ H : Fin r → Y, ∑ z : Fin (k / 2) → Bool,
    jointPrefixLaw hk hε0 hε1 prot b r hr z H * (condMean hk hε0 hε1 prot b i r hr H z) ^ 2

lemma potentialV_zero (prot : DetSIProtocol k n Y) (b : Bool) :
    potentialV hk hε0 hε1 prot b 0 (Nat.zero_le _) = 0 := by
  unfold potentialV condMean jointPrefixLaw
  simp [prefixProb_zero]

/-- Elementary scalar inequality at the heart of Lemma 2:
    if `0 ≤ p ≤ 1`, `0 ≤ a`, `0 ≤ c`, `0 < ε < 1`, `0 < h`,
    `qp = ((a + 1)(1 + ε) + c(1 - ε)) / (2h)`, `qm = (a(1 + ε) + (c + 1)(1 - ε)) / (2h)`,
    `q = p * qp + (1 - p) * qm`, then
    `q * ((p * qp - (1 - p) * qm) / q - (2 * p - 1))^2 ≤ (8 * ε^2 / h) * (p / (a + 1))`. -/
lemma scalar_active_step_bound {p a c ε h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hc : 0 ≤ c) (hε0 : 0 < ε) (hε1 : ε < 1) (hh : 0 < h) :
    let qp := ((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * h)
    let qm := (a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * h)
    let q := p * qp + (1 - p) * qm
    q * ((p * qp - (1 - p) * qm) / q - (2 * p - 1)) ^ 2 ≤ (8 * ε ^ 2 / h) * (p / (a + 1)) := by
  intro qp qm q
  have hdiff : qp - qm = ε / h := by
    simp only [qp, qm]; field_simp [hh.ne']; ring
  have hq_lb : (a + p) / (2 * h) ≤ q := by
    simp only [q, qp, qm]
    rw [div_le_iff₀ (by positivity : 0 < 2 * h)]
    have : (p * (((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * h)) +
        (1 - p) * ((a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * h))) * (2 * h) =
        (a + p) * (1 + ε) + (c + 1 - p) * (1 - ε) := by
      field_simp [hh.ne']; ring
    rw [this]
    have h1 : 0 ≤ (a + p) * ε := by positivity
    have h2 : 0 ≤ (c + 1 - p) * (1 - ε) := mul_nonneg (by linarith) (by linarith)
    linarith
  by_cases hq0 : q = 0
  · rw [hq0, zero_mul]
    positivity
  · have hqpos : 0 < q := by
      have hqnn : 0 ≤ q := le_trans (by positivity) hq_lb
      exact lt_of_le_of_ne hqnn (Ne.symm hq0)
    have hnum : (p * qp - (1 - p) * qm) / q - (2 * p - 1) =
        2 * p * (1 - p) * (qp - qm) / q := by
      field_simp [hqpos.ne']
      simp only [q]; ring
    rw [hnum, hdiff]
    have hlhs : q * (2 * p * (1 - p) * (ε / h) / q) ^ 2 =
        4 * p ^ 2 * (1 - p) ^ 2 * ε ^ 2 / (h ^ 2 * q) := by
      field_simp [hqpos.ne', hh.ne']; ring
    rw [hlhs]
    by_cases hp_zero : p = 0
    · simp [hp_zero]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
      have hap_pos : 0 < a + p := by linarith
      have h1 : 4 * p ^ 2 * (1 - p) ^ 2 * ε ^ 2 / (h ^ 2 * q) ≤
          (8 * ε ^ 2 / h) * (p ^ 2 / (a + p)) := by
        have h1mp : (1 - p) ^ 2 ≤ 1 := by nlinarith
        have hstep1 : 4 * p ^ 2 * (1 - p) ^ 2 * ε ^ 2 / (h ^ 2 * q) ≤
            4 * p ^ 2 * 1 * ε ^ 2 / (h ^ 2 * q) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mp (by positivity)) (by positivity)
        have hstep2 : 4 * p ^ 2 * 1 * ε ^ 2 / (h ^ 2 * q) ≤
            4 * p ^ 2 * 1 * ε ^ 2 / (h ^ 2 * ((a + p) / (2 * h))) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hq_lb (by positivity)
        have hEq : 4 * p ^ 2 * 1 * ε ^ 2 / (h ^ 2 * ((a + p) / (2 * h))) =
            (8 * ε ^ 2 / h) * (p ^ 2 / (a + p)) := by
          field_simp [hh.ne', hap_pos.ne']; ring
        linarith
      have h2 : p ^ 2 / (a + p) ≤ p / (a + 1) := by
        rw [div_le_div_iff₀ hap_pos (by linarith)]
        nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1), mul_nonneg ha hp0]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Active point of pair `j` under sign `η * z_j` (in `Fin k`). -/
def activePoint (j : Fin (k / 2)) (s : Bool) : Fin k :=
  if s then ⟨2 * j.1, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩

/-- Indicator (`1` or `0`) that cell `f⁻¹(y)` contains the active point of pair `j`. -/
def activeInd (f : Fin k → Y) (y : Y) (η : Bool)
    (z : Fin (k / 2) → Bool) (j : Fin (k / 2)) : ℝ :=
  if f (activePoint j (Bool.xor (!η) (z j))) = y then 1 else 0

/-- Total number of active points in cell `f⁻¹(y)`. -/
def activeCount (f : Fin k → Y) (y : Y) (η : Bool)
    (z : Fin (k / 2) → Bool) : ℝ :=
  ∑ j : Fin (k / 2), activeInd f y η z j

/-- Indicator that cell `f⁻¹(y)` splits pair `i` (contains exactly one of `2i, 2i+1`). -/
def splitPair (f : Fin k → Y) (y : Y) (i : Fin (k / 2)) : Prop :=
  (f ⟨2 * i.1, by omega⟩ = y) ≠ (f ⟨2 * i.1 + 1, by omega⟩ = y)

set_option maxHeartbeats 800000 in
/-- **Lemma 2 (Active-Point Potential Increment Bound).**
    Even sharper: bounded by `8 ε² min(|Y|, 2h) / h`, which implies both
    `≤ 8 ε² L_max / h` (when `|Y| ≤ L_max`) and `≤ 16 ε²` (centralized `L_max = 2h`). -/
theorem lemma_active_increment_sharp (prot : DetSIProtocol k n Y) (b : Bool)
    (r : ℕ) (hr : r < 2 * n) :
    potentialV hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) -
      potentialV hk hε0 hε1 prot b r (Nat.le_of_lt hr) ≤
    8 * ε ^ 2 * ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ) / ((k / 2 : ℕ) : ℝ) := by
  classical
  let h := k / 2
  have hh : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  -- Rewrite `potentialV (r + 1)` via `prefixSnocEquiv r`
  have hV_diff :
      potentialV hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) -
        potentialV hk hε0 hε1 prot b r (Nat.le_of_lt hr) =
      ∑ H : Fin r → Y, ∑ i : Fin h,
        ((∑ y : Y, ∑ z : Fin h → Bool,
            jointPrefixLaw hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) z (snocPrefix H y) *
              (condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) z) ^ 2) -
         (∑ z : Fin h → Bool,
            jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
              (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2)) := by
    unfold potentialV
    rw [← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (prefixSnocEquiv r).symm, Fintype.sum_prod_type]
    simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk]
    rw [← Finset.sum_sub_distrib]
  -- Bound the inner increment for each fixed `H : Fin r → Y`
  suffices hH_bound : ∀ H : Fin r → Y,
      ∑ i : Fin h,
        ((∑ y : Y, ∑ z : Fin h → Bool,
            jointPrefixLaw hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) z (snocPrefix H y) *
              (condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) z) ^ 2) -
         (∑ z : Fin h → Bool,
            jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
              (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2)) ≤
      (8 * ε ^ 2 * ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) / (h : ℝ)) *
        margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H by
    rw [hV_diff]
    calc
      _ ≤ ∑ H : Fin r → Y,
            (8 * ε ^ 2 * ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) / (h : ℝ)) *
              margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H :=
        Finset.sum_le_sum fun H _ => hH_bound H
      _ = (8 * ε ^ 2 * ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) / (h : ℝ)) *
            ∑ H : Fin r → Y, margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H := by
        rw [← Finset.mul_sum]
      _ = 8 * ε ^ 2 * ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) / (h : ℝ) := by
        have hsum_marg : ∑ H : Fin r → Y, margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H = 1 := by
          unfold margPrefixLaw jointPrefixLaw
          rw [Finset.sum_comm]
          have h1 : ∀ z : Fin (k / 2) → Bool,
              ∑ H : Fin r → Y, ((2 : ℝ) ^ (k / 2))⁻¹ *
                prefixProb prot (paninskiDist k hk ε hε0 hε1 z)
                  (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) r (Nat.le_of_lt hr) H =
              ((2 : ℝ) ^ (k / 2))⁻¹ := by
            intro z; rw [← Finset.mul_sum, sum_prefixProb, mul_one]
          rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp
        rw [hsum_marg, mul_one]
  intro H
  let f : Fin k → Y := prot.enc r hr H
  let η : Bool := speakerSign b (prot.speaker r hr H)
  -- Helper: step probability for `z` at `(r, H, y)`
  let qStep : (Fin h → Bool) → Y → ℝ := fun z y =>
    stepProb prot
      (paninskiDist k hk ε hε0 hε1 z)
      (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z))
      r hr H y
  have hjoint_snoc : ∀ z y,
      jointPrefixLaw hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) z (snocPrefix H y) =
      jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H * qStep z y := by
    intro z y
    unfold jointPrefixLaw
    rw [prefixProb_snoc prot _ _ r hr H y]
    ring
  have hqStep_eq : ∀ z y,
      qStep z y = ∑ j : Fin h,
        ((if f ⟨2 * j.1, by omega⟩ = y then
            (1 + ε * signVal (Bool.xor (!η) (z j))) / (2 * (h : ℝ)) else 0) +
         (if f ⟨2 * j.1 + 1, by omega⟩ = y then
            (1 - ε * signVal (Bool.xor (!η) (z j))) / (2 * (h : ℝ)) else 0)) := by
    intro z y
    unfold qStep stepProb stepDist
    rw [Finset.sum_filter]
    have hsp : (Sum.elim (fun _ => paninskiDist k hk ε hε0 hε1 z)
        (fun _ => paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) (prot.speaker r hr H)) =
        paninskiDist k hk ε hε0 hε1 (if η then z else negSign z) := by
      cases hspk : prot.speaker r hr H with
      | inl _ => simp [η, speakerSign, hspk]
      | inr _ =>
        cases b <;> simp [η, speakerSign, hspk]
    rw [hsp]
    have hfilter : ∑ x : Fin k, (if f x = y then paninskiDist k hk ε hε0 hε1 (if η then z else negSign z) x else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)),
          (if f x = y then paninskiDist k hk ε hε0 hε1 (if η then z else negSign z) x else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 < 2 * (k / 2)
      · simp [hx]
      · simp [hx, paninskiDist]
    rw [hfilter]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)))
      (t := Finset.univ)
      (g := fun x : Fin k => if hx : x.1 < 2 * (k / 2) then (⟨x.1 / 2, by omega⟩ : Fin (k / 2)) else ⟨0, hh⟩)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.1 < k / 2 := j.2
    have hfib : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2))).filter
        (fun x => (if hx : x.1 < 2 * (k / 2) then (⟨x.1 / 2, by omega⟩ : Fin (k / 2)) else ⟨0, hh⟩) = j) =
        {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx, heq⟩
        rw [dite_eq_left hx] at heq
        have : x.1 / 2 = j.1 := by simpa [Fin.ext_iff] using heq
        have hx_or : x.1 = 2 * j.1 ∨ x.1 = 2 * j.1 + 1 := by omega
        rcases hx_or with h0 | h1
        · left; exact Fin.ext h0
        · right; exact Fin.ext h1
      · rintro (rfl | rfl)
        · have hlt : 2 * j.1 < 2 * (k / 2) := by omega
          refine ⟨hlt, ?_⟩; rw [dite_eq_left hlt]; exact Fin.ext (show (2 * j.1) / 2 = j.1 by omega)
        · have hlt : 2 * j.1 + 1 < 2 * (k / 2) := by omega
          refine ⟨hlt, ?_⟩; rw [dite_eq_left hlt]; exact Fin.ext (show (2 * j.1 + 1) / 2 = j.1 by omega)
    rw [hfib, Finset.sum_pair (by intro heq; simp [Fin.ext_iff] at heq)]
    have h0lt : 2 * j.1 < 2 * (k / 2) := by omega
    have h1lt : 2 * j.1 + 1 < 2 * (k / 2) := by omega
    have h0mod : (2 * j.1) % 2 = 0 := by omega
    have h1mod : ¬ ((2 * j.1 + 1) % 2 = 0) := by omega
    have h0div : (⟨(2 * j.1) / 2, by omega⟩ : Fin (k / 2)) = j := Fin.ext (show (2 * j.1) / 2 = j.1 by omega)
    have h1div : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (k / 2)) = j := Fin.ext (show (2 * j.1 + 1) / 2 = j.1 by omega)
    have hxor : (if η then z else negSign z) j = Bool.xor (!η) (z j) := by
      cases η <;> cases hzj : z j <;> simp [negSign, hzj]
    dsimp only [h]
    simp only [paninskiDist, h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div, hxor]
  -- Now bound each `i : Fin h` termwise in `z` using the active-point ratio `I_{i,y}(z) / A_y(z)`
  have hi_bound : ∀ i : Fin h,
      ((∑ y : Y, ∑ z : Fin h → Bool,
          jointPrefixLaw hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) z (snocPrefix H y) *
            (condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) z) ^ 2) -
       (∑ z : Fin h → Bool,
          jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
            (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2)) ≤
      (8 * ε ^ 2 / (h : ℝ)) *
        ∑ y : Y, ∑ z : Fin h → Bool,
          jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
            (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0) := by
    intro i
    -- Pair each `z` with `Function.update z i true` and `Function.update z i false`
    -- Notice: for any `g : (Fin h → Bool) → ℝ`, `∑ z, g z = (1/2) ∑ z, (g (update z i true) + g (update z i false))`.
    have hpair_sum : ∀ g : (Fin h → Bool) → ℝ,
        ∑ z : Fin h → Bool, g z =
          (1 / 2 : ℝ) * ∑ z : Fin h → Bool, (g (Function.update z i true) + g (Function.update z i false)) := by
      intro g
      have h1 : ∑ z : Fin h → Bool, g (Function.update z i true) =
          2 * ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g z := by
        rw [Finset.sum_filter]
        have hsplit : ∑ z : Fin h → Bool, g (Function.update z i true) =
            (∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g (Function.update z i true)) +
            (∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g (Function.update z i true)) := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun z _ h1 h2 => by rw [h1] at h2; cases h2)]
          congr 1; ext z; simp
        rw [hsplit]
        have ha : ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g (Function.update z i true) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g z :=
          Finset.sum_congr rfl fun z hz => by
            rw [Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hz).2.symm]
        have hb : ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g (Function.update z i true) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g z := by
          refine Finset.sum_bij (fun z _ => Function.update z i true) ?_ ?_ ?_ ?_
          · intro z _; simp
          · intro z1 hz1 z2 hz2 heq
            funext j
            by_cases hj : j = i
            · subst hj
              rw [(Finset.mem_filter.mp hz1).2, (Finset.mem_filter.mp hz2).2]
            · have := congrFun heq j
              simpa [Function.update, hj] using this
          · intro z hz
            refine ⟨Function.update z i false, by simp, ?_⟩
            funext j; by_cases hj : j = i
            · subst hj; simp [(Finset.mem_filter.mp hz).2]
            · simp [Function.update, hj]
          · intro z _; rfl
        rw [ha, hb, Finset.sum_filter]; ring
      have h2 : ∑ z : Fin h → Bool, g (Function.update z i false) =
          2 * ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g z := by
        have hsplit : ∑ z : Fin h → Bool, g (Function.update z i false) =
            (∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g (Function.update z i false)) +
            (∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g (Function.update z i false)) := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun z _ h1 h2 => by rw [h1] at h2; cases h2)]
          congr 1; ext z; simp
        rw [hsplit]
        have ha : ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g (Function.update z i false) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g z :=
          Finset.sum_congr rfl fun z hz => by
            rw [Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hz).2.symm]
        have hb : ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g (Function.update z i false) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g z := by
          refine Finset.sum_bij (fun z _ => Function.update z i false) ?_ ?_ ?_ ?_
          · intro z _; simp
          · intro z1 hz1 z2 hz2 heq
            funext j
            by_cases hj : j = i
            · subst hj
              rw [(Finset.mem_filter.mp hz1).2, (Finset.mem_filter.mp hz2).2]
            · have := congrFun heq j
              simpa [Function.update, hj] using this
          · intro z hz
            refine ⟨Function.update z i true, by simp, ?_⟩
            funext j; by_cases hj : j = i
            · subst hj; simp [(Finset.mem_filter.mp hz).2]
            · simp [Function.update, hj]
          · intro z _; rfl
        rw [ha, hb]; ring
      rw [Finset.sum_add_distrib, h1, h2]
      have htot : (∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true), g z) +
          (∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g z) =
          ∑ z : Fin h → Bool, g z := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun z _ h1 h2 => by rw [h1] at h2; cases h2)]
        congr 1; ext z; simp
      linarith
    -- Apply `hpair_sum` to LHS and RHS
    rw [Finset.sum_comm]
    rw [hpair_sum (fun z => ∑ y : Y,
        jointPrefixLaw hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) z (snocPrefix H y) *
          (condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) z) ^ 2)]
    rw [hpair_sum (fun z =>
        jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
          (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y z => _)]
    rw [hpair_sum (fun z => ∑ y : Y,
        jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
          (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0))]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    -- Now fix `z : Fin h → Bool` (we only depend on `z_{-i}`).
    let zp := Function.update z i true
    let zm := Function.update z i false
    set wp := jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) zp H
    set wm := jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) zm H
    have hwp : 0 ≤ wp := jointPrefixLaw_nonneg hk hε0 hε1 prot b r (Nat.le_of_lt hr) zp H
    have hwm : 0 ≤ wm := jointPrefixLaw_nonneg hk hε0 hε1 prot b r (Nat.le_of_lt hr) zm H
    set W := wp + wm
    -- Simplify `condMean` at `zp` and `zm` (they are equal!)
    have hcm_eq : condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H zp = (wp - wm) / W ∧
        condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H zm = (wp - wm) / W := by
      constructor <;> simp [condMean, wp, wm, W, zp, zm]
    have hcm_snoc : ∀ y,
        condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) zp =
          (wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y) ∧
        condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) zm =
          (wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y) := by
      intro y
      constructor <;> simp [condMean, hjoint_snoc, wp, wm, zp, zm]
    -- Simplify LHS for fixed `z`:
    have hlhs_z :
        ((∑ y : Y, jointPrefixLaw hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) zp (snocPrefix H y) *
            (condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) zp) ^ 2) +
         (∑ y : Y, jointPrefixLaw hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) zm (snocPrefix H y) *
            (condMean hk hε0 hε1 prot b i (r + 1) (Nat.succ_le_of_lt hr) (snocPrefix H y) zm) ^ 2)) -
        (wp * (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H zp) ^ 2 +
         wm * (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H zm) ^ 2) =
        ∑ y : Y,
          (wp * qStep zp y + wm * qStep zm y) *
            ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y) - (wp - wm) / W) ^ 2 := by
      simp_rw [hjoint_snoc, (hcm_snoc _).1, (hcm_snoc _).2, hcm_eq.1, hcm_eq.2]
      rw [← Finset.sum_add_distrib]
      have hsq_sum : ∑ y : Y, (wp * qStep zp y + wm * qStep zm y) = W := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hqp1 : ∑ y : Y, qStep zp y = 1 := sum_stepProb _ _ _ _ _ _
        have hqm1 : ∑ y : Y, qStep zm y = 1 := sum_stepProb _ _ _ _ _ _
        rw [hqp1, hqm1]; ring
      have hlin_sum : ∑ y : Y, (wp * qStep zp y + wm * qStep zm y) *
          ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y)) = wp - wm := by
        have hterm : ∀ y : Y, (wp * qStep zp y + wm * qStep zm y) *
            ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y)) =
            wp * qStep zp y - wm * qStep zm y := by
          intro y
          by_cases h0 : wp * qStep zp y + wm * qStep zm y = 0
          · have h1 : 0 ≤ wp * qStep zp y := mul_nonneg hwp (stepProb_nonneg _ _ _ _ _ _ _)
            have h2 : 0 ≤ wm * qStep zm y := mul_nonneg hwm (stepProb_nonneg _ _ _ _ _ _ _)
            have h1' : wp * qStep zp y = 0 := by linarith
            have h2' : wm * qStep zm y = 0 := by linarith
            rw [h0, zero_mul, h1', h2', sub_self]
          · exact mul_div_cancel₀ _ h0
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hqp1 : ∑ y : Y, qStep zp y = 1 := sum_stepProb _ _ _ _ _ _
        have hqm1 : ∑ y : Y, qStep zm y = 1 := sum_stepProb _ _ _ _ _ _
        rw [hqp1, hqm1]; ring
      -- Expand `(M'(y) - M)^2 = M'(y)^2 - 2 M M'(y) + M^2`
      have hexp : ∑ y : Y,
          (wp * qStep zp y + wm * qStep zm y) *
            ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y) - (wp - wm) / W) ^ 2 =
          (∑ y : Y, (wp * qStep zp y + wm * qStep zm y) *
            ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y)) ^ 2) -
          2 * ((wp - wm) / W) * (∑ y : Y, (wp * qStep zp y + wm * qStep zm y) *
            ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y))) +
          ((wp - wm) / W) ^ 2 * (∑ y : Y, (wp * qStep zp y + wm * qStep zm y)) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hexp, hlin_sum, hsq_sum]
      by_cases hW0 : W = 0
      · have hwp0 : wp = 0 := by linarith
        have hwm0 : wm = 0 := by linarith
        simp [hwp0, hwm0, W]
      · have h1 : (wp + wm) * ((wp - wm) / W) ^ 2 = ((wp - wm) / W) * (wp - wm) := by
          have : wp + wm = W := rfl
          rw [this]; field_simp [hW0]
        have h2 : ∑ y : Y, (wp * qStep zp y * ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y)) ^ 2 +
            wm * qStep zm y * ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y)) ^ 2) =
            ∑ y : Y, (wp * qStep zp y + wm * qStep zm y) *
              ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y)) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [h2]
        have : W * ((wp - wm) / W) ^ 2 = (wp - wm) * ((wp - wm) / W) := by field_simp [hW0]
        linarith
    rw [hlhs_z, ← Finset.sum_add_distrib, Finset.mul_sum]
    -- Now compare term by term in `y : Y`!
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hW0 : W = 0
    · have hwp0 : wp = 0 := by linarith
      have hwm0 : wm = 0 := by linarith
      simp [hwp0, hwm0]
    · have hWpos : 0 < W := lt_of_le_of_ne (by linarith) (Ne.symm hW0)
      by_cases hsp : splitPair f y i
      · -- Cell `C_y` splits pair `i`!
        rw [if_pos hsp, if_pos hsp]
        -- Let `a` = number of active points from `j ≠ i`, `c` = number of inactive points from `j ≠ i`
        set a : ℝ := ∑ j ∈ Finset.univ.erase i, activeInd f y η z j
        set c : ℝ := ∑ j ∈ Finset.univ.erase i,
          if f (activePoint j (!(Bool.xor (!η) (z j)))) = y then (1 : ℝ) else 0
        have ha : 0 ≤ a := Finset.sum_nonneg fun j _ => by unfold activeInd; split_ifs <;> norm_num
        have hc : 0 ≤ c := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
        -- Helper: for any `z'` agreeing with `z` outside `i`, express `qStep z' y` in terms of `a, c` and `activeInd z' i`
        have hq_form : ∀ z' : Fin h → Bool, (∀ j ≠ i, z' j = z j) →
            qStep z' y =
              ((a + activeInd f y η z' i) * (1 + ε) +
               (c + (1 - activeInd f y η z' i)) * (1 - ε)) / (2 * (h : ℝ)) := by
          intro z' hz'
          rw [hqStep_eq z' y, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hrest : ∑ j ∈ Finset.univ.erase i,
              ((if f ⟨2 * j.1, by omega⟩ = y then
                  (1 + ε * signVal (Bool.xor (!η) (z' j))) / (2 * (h : ℝ)) else 0) +
               (if f ⟨2 * j.1 + 1, by omega⟩ = y then
                  (1 - ε * signVal (Bool.xor (!η) (z' j))) / (2 * (h : ℝ)) else 0)) =
              (a * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ)) := by
            have hterm : ∀ j ∈ Finset.univ.erase i,
                (if f ⟨2 * j.1, by omega⟩ = y then
                    (1 + ε * signVal (Bool.xor (!η) (z' j))) / (2 * (h : ℝ)) else 0) +
                (if f ⟨2 * j.1 + 1, by omega⟩ = y then
                    (1 - ε * signVal (Bool.xor (!η) (z' j))) / (2 * (h : ℝ)) else 0) =
                (activeInd f y η z j * (1 + ε) +
                 (if f (activePoint j (!(Bool.xor (!η) (z j)))) = y then (1 : ℝ) else 0) * (1 - ε)) /
                  (2 * (h : ℝ)) := by
              intro j hj
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              rw [hz' j hne]
              unfold activeInd activePoint
              cases Bool.xor (!η) (z j) <;> simp [signVal] <;> split_ifs <;> ring
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← Finset.sum_mul]
          have hi_term :
              (if f ⟨2 * i.1, by omega⟩ = y then
                  (1 + ε * signVal (Bool.xor (!η) (z' i))) / (2 * (h : ℝ)) else 0) +
              (if f ⟨2 * i.1 + 1, by omega⟩ = y then
                  (1 - ε * signVal (Bool.xor (!η) (z' i))) / (2 * (h : ℝ)) else 0) =
              (activeInd f y η z' i * (1 + ε) + (1 - activeInd f y η z' i) * (1 - ε)) / (2 * (h : ℝ)) := by
            unfold splitPair at hsp
            unfold activeInd activePoint
            by_cases h0 : f ⟨2 * i.1, by omega⟩ = y
            · have h1 : f ⟨2 * i.1 + 1, by omega⟩ ≠ y := fun h1 => hsp (by simp [h0, h1])
              cases Bool.xor (!η) (z' i) <;> simp [h0, h1, signVal] <;> ring
            · have h1 : f ⟨2 * i.1 + 1, by omega⟩ = y := by
                by_contra h1'; exact hsp (by simp [h0, h1'])
              cases Bool.xor (!η) (z' i) <;> simp [h0, h1, signVal] <;> ring
          rw [hrest, hi_term]; ring
        -- Exactly one of `zp, zm` has `activeInd = 1` and the other has `activeInd = 0`
        have hact_xor :
            (activeInd f y η zp i = 1 ∧ activeInd f y η zm i = 0) ∨
            (activeInd f y η zp i = 0 ∧ activeInd f y η zm i = 1) := by
          unfold splitPair at hsp
          unfold activeInd activePoint
          simp only [zp, zm, Function.update_self]
          by_cases h0 : f ⟨2 * i.1, by omega⟩ = y
          · have h1 : f ⟨2 * i.1 + 1, by omega⟩ ≠ y := fun h1 => hsp (by simp [h0, h1])
            cases η <;> simp [h0, h1]
          · have h1 : f ⟨2 * i.1 + 1, by omega⟩ = y := by
              by_contra h1'; exact hsp (by simp [h0, h1'])
            cases η <;> simp [h0, h1]
        have hcnt_zp : activeCount f y η zp = a + activeInd f y η zp i := by
          unfold activeCount
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [activeInd, zp, Function.update, hne]
        have hcnt_zm : activeCount f y η zm = a + activeInd f y η zm i := by
          unfold activeCount
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [activeInd, zm, Function.update, hne]
        have hqp_eq := hq_form zp (fun j hj => by simp [zp, Function.update, hj])
        have hqm_eq := hq_form zm (fun j hj => by simp [zm, Function.update, hj])
        rcases hact_xor with ⟨h1, h0⟩ | ⟨h0, h1⟩
        · -- `zp` is active (`I = 1`), `zm` is inactive (`I = 0`)
          rw [h1] at hqp_eq; rw [h0] at hqm_eq
          have hsc := scalar_active_step_bound (p := wp / W) (a := a) (c := c)
            (div_nonneg hwp hWpos.le) ((div_le_one hWpos).mpr (by linarith)) ha hc hε0 hε1 hh_pos
          have h1mp : 1 - wp / W = wm / W := by
            have : W = wp + wm := rfl
            field_simp [hWpos.ne']; ring
          have hmulW := mul_le_mul_of_nonneg_left hsc hWpos.le
          have hlhs_match :
              W * (((wp / W) * (((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))) +
                    (1 - wp / W) * ((a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ)))) *
                   (((wp / W) * (((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))) -
                     (1 - wp / W) * ((a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ)))) /
                    ((wp / W) * (((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))) +
                     (1 - wp / W) * ((a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ)))) -
                    (2 * (wp / W) - 1)) ^ 2) =
              (wp * qStep zp y + wm * qStep zm y) *
                ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y) - (wp - wm) / W) ^ 2 := by
            rw [h1mp, hqp_eq, hqm_eq]
            simp only [sub_self, zero_add, add_zero]
            have h2p : 2 * (wp / W) - 1 = (wp - wm) / W := by
              have : W = wp + wm := rfl
              field_simp [hWpos.ne']; ring
            rw [h2p]
            set A := ((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))
            set B := (a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ))
            have hdiv : (wp / W * A - wm / W * B) / (wp / W * A + wm / W * B) =
                (wp * A - wm * B) / (wp * A + wm * B) := by
              have hnum : wp / W * A - wm / W * B = (wp * A - wm * B) / W := by ring
              have hden : wp / W * A + wm / W * B = (wp * A + wm * B) / W := by ring
              rw [hnum, hden, div_div_div_cancel_right₀ hWpos.ne']
            rw [hdiv]
            have hfac : W * (wp / W * A + wm / W * B) = wp * A + wm * B := by
              field_simp [hWpos.ne']
            calc
              W * ((wp / W * A + wm / W * B) * ((wp * A - wm * B) / (wp * A + wm * B) - (wp - wm) / W) ^ 2)
                = (W * (wp / W * A + wm / W * B)) * ((wp * A - wm * B) / (wp * A + wm * B) - (wp - wm) / W) ^ 2 := by ring
              _ = (wp * A + wm * B) * ((wp * A - wm * B) / (wp * A + wm * B) - (wp - wm) / W) ^ 2 := by rw [hfac]
              _ = _ := by simp only [A, B]; ring
          have hrhs_match :
              W * ((8 * ε ^ 2 / (h : ℝ)) * ((wp / W) / (a + 1))) =
              8 * ε ^ 2 / (h : ℝ) *
                (wp * (activeInd f y η zp i / activeCount f y η zp) +
                 wm * (activeInd f y η zm i / activeCount f y η zm)) := by
            rw [hcnt_zp, hcnt_zm, h1, h0, zero_div, mul_zero, add_zero]
            field_simp [hWpos.ne']
          linarith
        · -- `zm` is active (`I = 1`), `zp` is inactive (`I = 0`)
          rw [h0] at hqp_eq; rw [h1] at hqm_eq
          have hsc := scalar_active_step_bound (p := wm / W) (a := a) (c := c)
            (div_nonneg hwm hWpos.le) ((div_le_one hWpos).mpr (by linarith)) ha hc hε0 hε1 hh_pos
          have h1mp : 1 - wm / W = wp / W := by
            have : W = wp + wm := rfl
            field_simp [hWpos.ne']; ring
          have hmulW := mul_le_mul_of_nonneg_left hsc hWpos.le
          have hlhs_match :
              W * (((wm / W) * (((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))) +
                    (1 - wm / W) * ((a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ)))) *
                   (((wm / W) * (((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))) -
                     (1 - wm / W) * ((a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ)))) /
                    ((wm / W) * (((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))) +
                     (1 - wm / W) * ((a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ)))) -
                    (2 * (wm / W) - 1)) ^ 2) =
              (wp * qStep zp y + wm * qStep zm y) *
                ((wp * qStep zp y - wm * qStep zm y) / (wp * qStep zp y + wm * qStep zm y) - (wp - wm) / W) ^ 2 := by
            rw [h1mp, hqp_eq, hqm_eq]
            simp only [sub_self, zero_add, add_zero]
            have h2p : 2 * (wm / W) - 1 = -((wp - wm) / W) := by
              have : W = wp + wm := rfl
              field_simp [hWpos.ne']; ring
            rw [h2p]
            set A := ((a + 1) * (1 + ε) + c * (1 - ε)) / (2 * (h : ℝ))
            set B := (a * (1 + ε) + (c + 1) * (1 - ε)) / (2 * (h : ℝ))
            have hdiv : (wm / W * A - wp / W * B) / (wm / W * A + wp / W * B) =
                -((wp * B - wm * A) / (wp * B + wm * A)) := by
              have hnum : wm / W * A - wp / W * B = -(wp * B - wm * A) / W := by ring
              have hden : wm / W * A + wp / W * B = (wp * B + wm * A) / W := by ring
              rw [hnum, hden, div_div_div_cancel_right₀ hWpos.ne', neg_div]
            rw [hdiv]
            have hsq : (-((wp * B - wm * A) / (wp * B + wm * A)) - -((wp - wm) / W)) ^ 2 =
                ((wp * B - wm * A) / (wp * B + wm * A) - (wp - wm) / W) ^ 2 := by ring
            rw [hsq]
            have hfac : W * (wm / W * A + wp / W * B) = wp * B + wm * A := by
              field_simp [hWpos.ne']; ring
            calc
              W * ((wm / W * A + wp / W * B) * ((wp * B - wm * A) / (wp * B + wm * A) - (wp - wm) / W) ^ 2)
                = (W * (wm / W * A + wp / W * B)) * ((wp * B - wm * A) / (wp * B + wm * A) - (wp - wm) / W) ^ 2 := by ring
              _ = (wp * B + wm * A) * ((wp * B - wm * A) / (wp * B + wm * A) - (wp - wm) / W) ^ 2 := by rw [hfac]
              _ = _ := by simp only [A, B]; ring
          have hrhs_match :
              W * ((8 * ε ^ 2 / (h : ℝ)) * ((wm / W) / (a + 1))) =
              8 * ε ^ 2 / (h : ℝ) *
                (wp * (activeInd f y η zp i / activeCount f y η zp) +
                 wm * (activeInd f y η zm i / activeCount f y η zm)) := by
            rw [hcnt_zp, hcnt_zm, h1, h0, zero_div, mul_zero, zero_add]
            field_simp [hWpos.ne']
          linarith
      · -- Cell `C_y` does NOT split pair `i`: `qStep zp y = qStep zm y`, so update is `0`!
        rw [if_neg hsp, if_neg hsp, mul_zero, mul_zero, add_zero, mul_zero]
        have hqeq : qStep zp y = qStep zm y := by
          rw [hqStep_eq zp y, hqStep_eq zm y]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj
            unfold splitPair at hsp
            by_cases h0 : f ⟨2 * j.1, by omega⟩ = y
            · have h1 : f ⟨2 * j.1 + 1, by omega⟩ = y := by
                by_contra h1'; exact hsp (by simp [h0, h1'])
              simp only [h0, h1, ↓reduceIte]
              ring
            · have h1 : f ⟨2 * j.1 + 1, by omega⟩ ≠ y := fun h1 => hsp (by simp [h0, h1])
              simp [h0, h1]
          · simp [zp, zm, Function.update, hj]
        rw [hqeq]
        by_cases hq0 : qStep zm y = 0
        · simp [hq0]
        · have hdiv : (wp * qStep zm y - wm * qStep zm y) / (wp * qStep zm y + wm * qStep zm y) =
              (wp - wm) / W := by
            have h1 : wp * qStep zm y - wm * qStep zm y = (wp - wm) * qStep zm y := by ring
            have h2 : wp * qStep zm y + wm * qStep zm y = W * qStep zm y := by simp only [W]; ring
            rw [h1, h2, mul_div_mul_right _ _ hq0]
          rw [hdiv, sub_self, zero_pow two_ne_zero, mul_zero]
  -- Sum `hi_bound` over `i : Fin h` and use `∑ i, S_{i,y} I_{i,y}/A_y ≤ 1_{y ∈ f([2h])}`
  calc
    _ ≤ ∑ i : Fin h, (8 * ε ^ 2 / (h : ℝ)) *
          ∑ y : Y, ∑ z : Fin h → Bool,
            jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
              (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0) :=
      Finset.sum_le_sum fun i _ => hi_bound i
    _ = (8 * ε ^ 2 / (h : ℝ)) *
          ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
            ∑ y : Y, ∑ i : Fin h,
              (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0) := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        ∑ i : Fin h, ∑ y : Y, ∑ z : Fin h → Bool,
            jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
              (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0)
          = ∑ y : Y, ∑ i : Fin h, ∑ z : Fin h → Bool,
              jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0) :=
            Finset.sum_comm
        _ = ∑ y : Y, ∑ z : Fin h → Bool, ∑ i : Fin h,
              jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ z : Fin h → Bool, ∑ y : Y, ∑ i : Fin h,
              jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun z _ => by
            simp_rw [← Finset.mul_sum]
    _ ≤ (8 * ε ^ 2 / (h : ℝ)) *
          ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
            ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun z _ => ?_
      apply mul_le_mul_of_nonneg_left _ (jointPrefixLaw_nonneg hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H)
      -- Bound `∑ y, ∑ i, ...` by `|f([2h])| ≤ min(|Y|, 2h)`
      let img : Finset Y := (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)).image f
      have himg_card : (img.card : ℝ) ≤ ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) := by
        have hc1 : img.card ≤ Fintype.card Y := Finset.card_le_univ img
        have hc2 : img.card ≤ 2 * h := by
          calc img.card ≤ (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)).card := Finset.card_image_le
            _ = 2 * h := by
              have hbij : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * h)) =
                  Finset.univ.image (fun j : Fin (2 * h) => (⟨j.1, by omega⟩ : Fin k)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
                · rintro ⟨j, rfl⟩; exact j.2
              rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa [Fin.ext_iff] using hab))]
              simp
        exact_mod_cast le_min hc1 hc2
      calc
        ∑ y : Y, ∑ i : Fin h,
            (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0)
          ≤ ∑ y : Y, if y ∈ img then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hy : y ∈ img
            · rw [if_pos hy]
              have hle1 : ∑ i : Fin h,
                  (if splitPair f y i then activeInd f y η z i / activeCount f y η z else 0) ≤
                  ∑ i : Fin h, activeInd f y η z i / activeCount f y η z := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs
                · exact le_rfl
                · apply div_nonneg
                  · unfold activeInd; split_ifs <;> norm_num
                  · exact Finset.sum_nonneg fun j _ => by unfold activeInd; split_ifs <;> norm_num
              have hle2 : ∑ i : Fin h, activeInd f y η z i / activeCount f y η z ≤ 1 := by
                rw [← Finset.sum_div]
                change activeCount f y η z / activeCount f y η z ≤ 1
                by_cases hA : activeCount f y η z = 0
                · simp [hA]
                · rw [div_self hA]
              exact le_trans hle1 hle2
            · rw [if_neg hy]
              have hzero : ∀ i : Fin h, ¬ splitPair f y i := by
                intro i hsp
                have hnot0 : f ⟨2 * i.1, by omega⟩ ≠ y := fun h0 =>
                  hy (Finset.mem_image.mpr ⟨⟨2 * i.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, h0⟩)
                have hnot1 : f ⟨2 * i.1 + 1, by omega⟩ ≠ y := fun h1 =>
                  hy (Finset.mem_image.mpr ⟨⟨2 * i.1 + 1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, h1⟩)
                exact hsp (by simp [hnot0, hnot1])
              simp [hzero]
        _ = (img.card : ℝ) := by simp
        _ ≤ ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) := himg_card
    _ = (8 * ε ^ 2 * ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) / (h : ℝ)) *
          margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H := by
      rw [← Finset.sum_mul]
      change (8 * ε ^ 2 / (h : ℝ)) * (margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H * _) = _
      ring

/-- **Lemma 2 (Active-Point Potential Increment Bound)** in the exact form stated in `main.tex`. -/
theorem lemma_active_increment (prot : DetSIProtocol k n Y) (b : Bool)
    {L_max : ℕ} (hcard : Fintype.card Y ≤ L_max) (r : ℕ) (hr : r < 2 * n) :
    potentialV hk hε0 hε1 prot b (r + 1) (Nat.succ_le_of_lt hr) -
      potentialV hk hε0 hε1 prot b r (Nat.le_of_lt hr) ≤
    8 * ε ^ 2 * (L_max : ℝ) / ((k / 2 : ℕ) : ℝ) := by
  have h1 := lemma_active_increment_sharp hk hε0 hε1 prot b r hr
  have hle : ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ) ≤ (L_max : ℝ) := by
    have : min (Fintype.card Y) (2 * (k / 2)) ≤ L_max := le_trans (min_le_left _ _) hcard
    exact_mod_cast this
  have hh_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by
    have : 1 ≤ k / 2 := by omega
    positivity
  refine le_trans h1 ?_
  apply div_le_div_of_nonneg_right _ hh_pos.le
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- Inducting Lemma 2 from `V_0 = 0` gives `V_r ≤ 8 ε² min(|Y|, 2h) r / h`. -/
lemma potentialV_le_sharp (prot : DetSIProtocol k n Y) (b : Bool)
    (r : ℕ) (hr : r ≤ 2 * n) :
    potentialV hk hε0 hε1 prot b r hr ≤
      8 * ε ^ 2 * ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ) / ((k / 2 : ℕ) : ℝ) * (r : ℝ) := by
  induction r with
  | zero =>
    simp [potentialV_zero]
  | succ r ih =>
    have hstep := lemma_active_increment_sharp hk hε0 hε1 prot b r hr
    have hprev := ih (Nat.le_of_lt hr)
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
    rw [hcast]; linarith

/-- KL chain rule + DPI + `KL ≤ χ²` + Jensen for deterministic SI protocols. -/
theorem kl_margPrefixLaw_le (prot : DetSIProtocol k n Y) (b : Bool)
    (r : ℕ) (hr : r ≤ 2 * n) :
    klFin (margPrefixLaw hk hε0 hε1 prot b r hr) (unifPrefixLaw hk prot r hr) ≤
      (ε ^ 2 / ((k / 2 : ℕ) : ℝ)) *
        ∑ s : Fin r, potentialV hk hε0 hε1 prot b s.1 (Nat.le_of_lt (lt_of_lt_of_le s.2 hr)) := by
  classical
  let h := k / 2
  have hh : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  induction r with
  | zero =>
    simp only [klFin, Fintype.sum_unique, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    unfold margPrefixLaw jointPrefixLaw unifPrefixLaw klTerm
    simp only [prefixProb_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ((2 ^ h : ℕ) : ℝ) * ((2 : ℝ) ^ h)⁻¹ = 1 := by push_cast; field_simp
    rw [h1]; simp
  | succ r ih =>
    -- Split `klFin` at `r + 1` into `klFin` at `r` plus conditional KL at step `r`
    have hkl_chain :
        klFin (margPrefixLaw hk hε0 hε1 prot b (r + 1) hr) (unifPrefixLaw hk prot (r + 1) hr) =
        klFin (margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr))
              (unifPrefixLaw hk prot r (Nat.le_of_lt hr)) +
        ∑ H : Fin r → Y, margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H *
          klFin
            (fun y => margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) /
                      margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H)
            (fun y => stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y) := by
      unfold klFin
      rw [← Equiv.sum_comp (prefixSnocEquiv r).symm, Fintype.sum_prod_type]
      simp only [prefixSnocEquiv, Equiv.coe_fn_symm_mk]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun H _ => ?_
      set pH := margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H
      set uH := unifPrefixLaw hk prot r (Nat.le_of_lt hr) H
      have hpH_nn : 0 ≤ pH := Finset.sum_nonneg fun z _ => jointPrefixLaw_nonneg hk hε0 hε1 prot b r _ z H
      have huH_nn : 0 ≤ uH := prefixProb_nonneg prot _ _ r _ H
      -- Absolute continuity: `pH = 0` whenever `uH = 0`, and `p(H, y) = 0` whenever `pH = 0` or `u(y|H) = 0`
      have hsum_y : ∑ y : Y, margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) = pH := by
        unfold margPrefixLaw jointPrefixLaw
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp_rw [prefixProb_snoc prot _ _ r (Nat.lt_of_succ_le hr) H]
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_stepProb, mul_one]
        rfl
      have habs_Hy : ∀ y, margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) = 0 ∨
          0 < unifPrefixLaw hk prot (r + 1) hr (snocPrefix H y) := by
        intro y
        by_cases h0 : unifPrefixLaw hk prot (r + 1) hr (snocPrefix H y) = 0
        · left
          -- Since `P_z(x) ≤ 2 U_{2h}(x)`, `prefixProb P_z ≤ 2^{r+1} prefixProb U_{2h} = 0`
          have hle2 : ∀ z, prefixProb prot (paninskiDist k hk ε hε0 hε1 z)
              (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) (r + 1) hr (snocPrefix H y) ≤
              (2 : ℝ) ^ (r + 1) * unifPrefixLaw hk prot (r + 1) hr (snocPrefix H y) := by
            intro z
            unfold prefixProb unifPrefixLaw
            have hstep_le : ∀ s : Fin (r + 1),
                stepProb prot (paninskiDist k hk ε hε0 hε1 z)
                  (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z))
                  s.1 (lt_of_lt_of_le s.2 hr)
                  (fun j : Fin s.1 => snocPrefix H y ⟨j.1, lt_trans j.2 s.2⟩) (snocPrefix H y s) ≤
                2 * stepProb prot (unif2hDist k hk) (unif2hDist k hk)
                  s.1 (lt_of_lt_of_le s.2 hr)
                  (fun j : Fin s.1 => snocPrefix H y ⟨j.1, lt_trans j.2 s.2⟩) (snocPrefix H y s) := by
              intro s
              unfold stepProb stepDist
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun x _ => ?_
              have hpoint : ∀ z', paninskiDist k hk ε hε0 hε1 z' x ≤ 2 * unif2hDist k hk x := by
                intro z'
                simp only [paninskiDist, unif2hDist]
                split_ifs with hx hmod
                · rw [mul_one_div]
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  cases z' ⟨x.1 / 2, by omega⟩ <;> simp [signVal] <;> linarith
                · rw [mul_one_div]
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  cases z' ⟨x.1 / 2, by omega⟩ <;> simp [signVal] <;> linarith
                · norm_num
              cases prot.speaker s.1 (lt_of_lt_of_le s.2 hr) _ <;> simp [hpoint]
            have hprod_le : ∀ (S : Finset (Fin (r + 1))),
                ∏ s ∈ S, stepProb prot (paninskiDist k hk ε hε0 hε1 z)
                  (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z))
                  s.1 (lt_of_lt_of_le s.2 hr)
                  (fun j : Fin s.1 => snocPrefix H y ⟨j.1, lt_trans j.2 s.2⟩) (snocPrefix H y s) ≤
                ∏ s ∈ S, (2 * stepProb prot (unif2hDist k hk) (unif2hDist k hk)
                  s.1 (lt_of_lt_of_le s.2 hr)
                  (fun j : Fin s.1 => snocPrefix H y ⟨j.1, lt_trans j.2 s.2⟩) (snocPrefix H y s)) := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (hstep_le a) ih (Finset.prod_nonneg fun i _ => stepProb_nonneg _ _ _ _ _ _ _)
                  (mul_nonneg (by norm_num) (stepProb_nonneg _ _ _ _ _ _ _))
            calc
              ∏ s : Fin (r + 1), stepProb prot (paninskiDist k hk ε hε0 hε1 z)
                  (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z))
                  s.1 (lt_of_lt_of_le s.2 hr)
                  (fun j : Fin s.1 => snocPrefix H y ⟨j.1, lt_trans j.2 s.2⟩) (snocPrefix H y s)
                ≤ ∏ s : Fin (r + 1), (2 * stepProb prot (unif2hDist k hk) (unif2hDist k hk)
                    s.1 (lt_of_lt_of_le s.2 hr)
                    (fun j : Fin s.1 => snocPrefix H y ⟨j.1, lt_trans j.2 s.2⟩) (snocPrefix H y s)) :=
                hprod_le Finset.univ
              _ = (2 : ℝ) ^ (r + 1) * ∏ s : Fin (r + 1), stepProb prot (unif2hDist k hk) (unif2hDist k hk)
                    s.1 (lt_of_lt_of_le s.2 hr)
                    (fun j : Fin s.1 => snocPrefix H y ⟨j.1, lt_trans j.2 s.2⟩) (snocPrefix H y s) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          apply le_antisymm _ (Finset.sum_nonneg fun z _ => jointPrefixLaw_nonneg hk hε0 hε1 prot b _ _ z _)
          calc
            margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y)
              = ∑ z : Fin h → Bool, ((2 : ℝ) ^ h)⁻¹ * _ := rfl
            _ ≤ ∑ _z : Fin h → Bool, ((2 : ℝ) ^ h)⁻¹ * ((2 : ℝ) ^ (r + 1) * unifPrefixLaw hk prot (r + 1) hr (snocPrefix H y)) :=
                Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hle2 z) (by positivity)
            _ = 0 := by simp [h0]
        · right
          exact lt_of_le_of_ne (prefixProb_nonneg _ _ _ _ _ _) (Ne.symm h0)
      by_cases hpH0 : pH = 0
      · have hpy0 : ∀ y, margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) = 0 := by
          intro y
          have hnn : ∀ y', 0 ≤ margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y') :=
            fun y' => Finset.sum_nonneg fun z _ => jointPrefixLaw_nonneg hk hε0 hε1 prot b _ _ z _
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hnn y')).mp (by rw [hsum_y, hpH0]) y (Finset.mem_univ y)
        simp [klTerm, pH, hpH0, hpy0]
      · have hpHpos : 0 < pH := lt_of_le_of_ne hpH_nn (Ne.symm hpH0)
        have huHpos : 0 < uH := by
          by_contra hu0
          have huH0 : uH = 0 := le_antisymm (not_lt.mp hu0) huH_nn
          have hpy0 : ∀ y, margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) = 0 := fun y =>
            (habs_Hy y).resolve_right (by
              have hu_snoc : unifPrefixLaw hk prot (r + 1) hr (snocPrefix H y) =
                  uH * stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y :=
                prefixProb_snoc prot _ _ r hr H y
              rw [hu_snoc, huH0, zero_mul]; exact lt_irrefl 0)
          have : pH = 0 := by rw [← hsum_y]; simp [hpy0]
          exact hpH0 this
        rw [Finset.mul_sum]
        have hterm : ∀ y : Y,
            klTerm (margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y))
                   (unifPrefixLaw hk prot (r + 1) hr (snocPrefix H y)) =
            margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) * Real.log (pH / uH) +
            pH * klTerm (margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) / pH)
                        (stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y) := by
          intro y
          set pHy := margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y)
          set ustep := stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y
          have huHy : unifPrefixLaw hk prot (r + 1) hr (snocPrefix H y) = uH * ustep :=
            prefixProb_snoc prot _ _ r hr H y
          by_cases hpHy0 : pHy = 0
          · simp [klTerm, hpHy0]
          · have hpHypos : 0 < pHy :=
              lt_of_le_of_ne (Finset.sum_nonneg fun z _ => jointPrefixLaw_nonneg hk hε0 hε1 prot b _ _ z _) (Ne.symm hpHy0)
            have huHypos : 0 < uH * ustep := by
              rw [← huHy]; exact (habs_Hy y).resolve_left hpHy0
            have hustep_pos : 0 < ustep := pos_of_mul_pos_right huHypos huHpos.le
            have hdiv_ne : pHy / pH ≠ 0 := (div_pos hpHypos hpHpos).ne'
            simp only [klTerm, hpHy0, hdiv_ne, ↓reduceIte, huHy]
            have hlog : Real.log (pHy / (uH * ustep)) = Real.log (pH / uH) + Real.log (pHy / pH / ustep) := by
              have hEq : pHy / (uH * ustep) = (pH / uH) * (pHy / pH / ustep) := by
                field_simp [hpHpos.ne', huHpos.ne', hustep_pos.ne']
              rw [hEq, Real.log_mul (div_pos hpHpos huHpos).ne' (div_pos (div_pos hpHypos hpHpos) hustep_pos).ne']
            rw [hlog]
            field_simp [hpHpos.ne']
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_y]
        simp [klTerm, hpH0]
    -- Bound the conditional KL at each `H` using DPI + `KL ≤ χ²` + Jensen
    have hcond_bound :
        ∑ H : Fin r → Y, margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H *
          klFin
            (fun y => margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) /
                      margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H)
            (fun y => stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y) ≤
        (ε ^ 2 / (h : ℝ)) * potentialV hk hε0 hε1 prot b r (Nat.le_of_lt hr) := by
      -- For each `H`, apply DPI to the predictive sample distribution `Pbar_H` vs `U_{2h}`
      have hH_kl : ∀ H : Fin r → Y,
          margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H *
            klFin
              (fun y => margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) /
                        margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H)
              (fun y => stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y) ≤
          (ε ^ 2 / (h : ℝ)) * ∑ i : Fin h,
            ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
              (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2 := by
        intro H
        set pH := margPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) H
        have hpH_nn : 0 ≤ pH := Finset.sum_nonneg fun z _ => jointPrefixLaw_nonneg hk hε0 hε1 prot b r _ z H
        by_cases hpH0 : pH = 0
        · rw [hpH0, zero_mul]
          apply mul_nonneg (by positivity)
          exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ =>
            mul_nonneg (jointPrefixLaw_nonneg hk hε0 hε1 prot b r _ z H) (sq_nonneg _)
        · have hpHpos : 0 < pH := lt_of_le_of_ne hpH_nn (Ne.symm hpH0)
          -- Define predictive sample distribution `Pbar : Fin k → ℝ`
          let Pbar : Fin k → ℝ := fun x =>
            (∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
              (stepDist prot (paninskiDist k hk ε hε0 hε1 z)
                (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) r hr H) x) / pH
          have hPbar_nn : ∀ x, 0 ≤ Pbar x := fun x =>
            div_nonneg (Finset.sum_nonneg fun z _ =>
              mul_nonneg (jointPrefixLaw_nonneg hk hε0 hε1 prot b r _ z H) ((stepDist _ _ _ _ _ _).nonneg x))
              hpHpos.le
          have hPbar_sum : ∑ x : Fin k, Pbar x = 1 := by
            simp only [Pbar, ← Finset.sum_div]
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, Dist.sum_prob, mul_one]
            exact div_self hpHpos.ne'
          have hU_nn : ∀ x : Fin k, 0 ≤ unif2hDist k hk x := fun x => (unif2hDist k hk).nonneg x
          have hU_sum : ∑ x : Fin k, unif2hDist k hk x = 1 := (unif2hDist k hk).sum_eq_one
          have hPbar_abs : ∀ x : Fin k, Pbar x = 0 ∨ 0 < unif2hDist k hk x := by
            intro x
            by_cases hx : x.1 < 2 * (k / 2)
            · right; simp [unif2hDist, hx]; exact hk
            · left
              simp only [Pbar]
              have hz0 : ∀ z, (stepDist prot (paninskiDist k hk ε hε0 hε1 z)
                  (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) r hr H) x = 0 := by
                intro z; unfold stepDist
                cases prot.speaker r hr H <;> simp [paninskiDist, hx]
              simp [hz0]
          -- Show pushforward of `Pbar` under `prot.enc r hr H` equals `p(H, y) / pH`
          have hpush_P : ∀ y : Y,
              (∑ x ∈ Finset.univ.filter (fun x : Fin k => prot.enc r hr H x = y), Pbar x) =
              margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) / pH := by
            intro y
            simp only [Pbar, ← Finset.sum_div]
            congr 1
            rw [Finset.sum_comm]
            unfold margPrefixLaw jointPrefixLaw
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.mul_sum, prefixProb_snoc prot _ _ r hr H y]
            unfold stepProb; ring
          have hpush_U : ∀ y : Y,
              (∑ x ∈ Finset.univ.filter (fun x : Fin k => prot.enc r hr H x = y), unif2hDist k hk x) =
              stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y := by
            intro y
            unfold stepProb stepDist
            cases prot.speaker r hr H <;> rfl
          have hdpi := klFin_dpi (prot.enc r hr H) hPbar_nn hU_nn hPbar_sum hU_sum hPbar_abs
          have hdpi' : klFin
              (fun y => margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) / pH)
              (fun y => stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y) ≤
              klFin Pbar (unif2hDist k hk) := by
            convert hdpi using 1
            unfold klFin
            exact Finset.sum_congr rfl fun y _ => by dsimp only; rw [hpush_P y, hpush_U y]
          -- Bound `klFin Pbar U_{2h}` by `∑_{x < 2h} (Pbar x - U x)^2 / U x = (ε^2 / h) ∑ i, μ_i^2`
          let μ : Fin h → ℝ := fun i =>
            (∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H * signVal (z i)) / pH
          have hkl_chi2 : klFin Pbar (unif2hDist k hk) ≤ (ε ^ 2 / (h : ℝ)) * ∑ i : Fin h, (μ i) ^ 2 := by
            rw [klFin_eq_sum_klTermNonneg hPbar_sum hU_sum]
            have hle_sum : ∑ x : Fin k, klTermNonneg (Pbar x) (unif2hDist k hk x) ≤
                ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)),
                  (Pbar x - unif2hDist k hk x) ^ 2 / unif2hDist k hk x := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases hx : x.1 < 2 * (k / 2)
              · rw [if_pos hx]
                exact klTermNonneg_le_chi2 (hPbar_nn x) (by simp [unif2hDist, hx]; exact hk)
              · rw [if_neg hx]
                have hpx0 : Pbar x = 0 := (hPbar_abs x).resolve_right (by simp [unif2hDist, hx])
                have hux0 : unif2hDist k hk x = 0 := by simp [unif2hDist, hx]
                simp [klTermNonneg, klTerm, hpx0, hux0]
            refine le_trans hle_sum ?_
            -- Compute `Pbar x - U x = ± ε * η * μ_i / (2h)` for `x < 2h`
            let η : Bool := speakerSign b (prot.speaker r hr H)
            have hPbar_sub : ∀ (x : Fin k) (hx : x.1 < 2 * (k / 2)),
                (Pbar x - unif2hDist k hk x) ^ 2 / unif2hDist k hk x =
                (ε ^ 2 / (2 * ((k / 2 : ℕ) : ℝ))) * (μ ⟨x.1 / 2, by omega⟩) ^ 2 := by
              intro x hx
              have hUval : unif2hDist k hk x = 1 / (2 * ((k / 2 : ℕ) : ℝ)) := by simp [unif2hDist, hx]
              have hsp_val : ∀ z : Fin (k / 2) → Bool,
                  (stepDist prot (paninskiDist k hk ε hε0 hε1 z)
                    (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) r hr H) x =
                  (1 + (if x.1 % 2 = 0 then 1 else -1) * ε * signVal η * signVal (z ⟨x.1 / 2, by omega⟩)) /
                    (2 * ((k / 2 : ℕ) : ℝ)) := by
                intro z
                unfold stepDist
                cases hspk : prot.speaker r hr H with
                | inl _ =>
                  simp only [Sum.elim_inl, paninskiDist, hx, ↓reduceDIte, η, speakerSign, hspk, signVal_true]
                  split_ifs <;> ring
                | inr _ =>
                  cases b <;> simp only [Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, paninskiDist,
                    hx, ↓reduceDIte, η, speakerSign, hspk, Bool.not_false, Bool.not_true,
                    signVal_true, signVal_false, negSign, signVal_not] <;> split_ifs <;> ring
              have hPbar_eq : Pbar x - unif2hDist k hk x =
                  (if x.1 % 2 = 0 then 1 else -1) * ε * signVal η * μ ⟨x.1 / 2, by omega⟩ / (2 * ((k / 2 : ℕ) : ℝ)) := by
                simp only [Pbar, hUval, hsp_val, μ]
                have hsum_split : ∑ z : Fin (k / 2) → Bool,
                    jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                      ((1 + (if x.1 % 2 = 0 then 1 else -1) * ε * signVal η * signVal (z ⟨x.1 / 2, by omega⟩)) /
                        (2 * ((k / 2 : ℕ) : ℝ))) =
                    (pH + (if x.1 % 2 = 0 then 1 else -1) * ε * signVal η *
                      ∑ z : Fin (k / 2) → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                        signVal (z ⟨x.1 / 2, by omega⟩)) / (2 * ((k / 2 : ℕ) : ℝ)) := by
                  simp_rw [← mul_div_assoc]
                  rw [← Finset.sum_div]
                  congr 1
                  rw [Finset.mul_sum]
                  change _ = (∑ z, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H) + _
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun z _ => by ring
                rw [hsum_split]
                have hh_ne : ((k / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k / 2 ≠ 0)
                field_simp [hpHpos.ne', hh_ne]
                ring
              rw [hPbar_eq, hUval]
              have hs1 : ((if x.1 % 2 = 0 then (1 : ℝ) else -1)) ^ 2 = 1 := by split_ifs <;> norm_num
              have hs2 : signVal η ^ 2 = 1 := signVal_sq η
              have hh_ne : ((k / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k / 2 ≠ 0)
              calc
                ((if x.1 % 2 = 0 then (1 : ℝ) else -1) * ε * signVal η * μ ⟨x.1 / 2, by omega⟩ / (2 * ((k / 2 : ℕ) : ℝ))) ^ 2 /
                    (1 / (2 * ((k / 2 : ℕ) : ℝ)))
                  = ((if x.1 % 2 = 0 then (1 : ℝ) else -1) ^ 2 * signVal η ^ 2) *
                    (ε ^ 2 / (2 * ((k / 2 : ℕ) : ℝ))) * (μ ⟨x.1 / 2, by omega⟩) ^ 2 := by
                    field_simp [hh_ne]
                _ = (ε ^ 2 / (2 * ((k / 2 : ℕ) : ℝ))) * (μ ⟨x.1 / 2, by omega⟩) ^ 2 := by
                    rw [hs1, hs2, one_mul, one_mul]
            have hrew_sum : ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)),
                (Pbar x - unif2hDist k hk x) ^ 2 / unif2hDist k hk x =
                ∑ x ∈ Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)),
                  (if hx : x.1 < 2 * (k / 2) then
                    (ε ^ 2 / (2 * ((k / 2 : ℕ) : ℝ))) * (μ ⟨x.1 / 2, by omega⟩) ^ 2 else 0) :=
              Finset.sum_congr rfl fun x hx => by
                have hlt : x.1 < 2 * (k / 2) := (Finset.mem_filter.mp hx).2
                rw [dite_eq_left hlt]
                exact hPbar_sub x hlt
            rw [hrew_sum]
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2)))
              (t := Finset.univ)
              (g := fun x : Fin k => if hx : x.1 < 2 * (k / 2) then (⟨x.1 / 2, by omega⟩ : Fin (k / 2)) else ⟨0, hh⟩)
              (fun _ _ => Finset.mem_univ _)]
            rw [Finset.mul_sum]
            refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
            have hi_lt : i.1 < k / 2 := i.2
            have hfib : (Finset.univ.filter (fun x : Fin k => x.1 < 2 * (k / 2))).filter
                (fun x => (if hx : x.1 < 2 * (k / 2) then (⟨x.1 / 2, by omega⟩ : Fin (k / 2)) else ⟨0, hh⟩) = i) =
                {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hx, heq⟩; rw [dite_eq_left hx] at heq
                have : x.1 / 2 = i.1 := by simpa [Fin.ext_iff] using heq
                have hx_or : x.1 = 2 * i.1 ∨ x.1 = 2 * i.1 + 1 := by omega
                rcases hx_or with h0 | h1
                · left; exact Fin.ext h0
                · right; exact Fin.ext h1
              · rintro (rfl | rfl)
                · have hlt : 2 * i.1 < 2 * (k / 2) := by omega
                  refine ⟨hlt, ?_⟩; rw [dite_eq_left hlt]; exact Fin.ext (show (2 * i.1) / 2 = i.1 by omega)
                · have hlt : 2 * i.1 + 1 < 2 * (k / 2) := by omega
                  refine ⟨hlt, ?_⟩; rw [dite_eq_left hlt]; exact Fin.ext (show (2 * i.1 + 1) / 2 = i.1 by omega)
            rw [hfib, Finset.sum_pair (by intro heq; simp [Fin.ext_iff] at heq)]
            have h0lt : 2 * i.1 < 2 * (k / 2) := by omega
            have h1lt : 2 * i.1 + 1 < 2 * (k / 2) := by omega
            have h0div : (⟨(2 * i.1) / 2, by omega⟩ : Fin (k / 2)) = i := Fin.ext (show (2 * i.1) / 2 = i.1 by omega)
            have h1div : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin (k / 2)) = i := Fin.ext (show (2 * i.1 + 1) / 2 = i.1 by omega)
            simp only [h0lt, h1lt, ↓reduceDIte, h0div, h1div]
            ring
          -- Jensen / Cauchy-Schwarz: `pH * (μ i)^2 ≤ ∑ z, joint(z, H) * (condMean i H z)^2`
          have hjensen : ∀ i : Fin h,
              pH * (μ i) ^ 2 ≤
                ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                  (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2 := by
            intro i
            -- First show `∑ z, joint(z, H) * condMean i H z = pH * μ i`
            have hexp_eq :
                ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                  condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z =
                ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                  signVal (z i) := by
              -- Split into `z i = true` and `z i = false` and pair via `update`
              have hsplit_fun : ∀ g : (Fin h → Bool) → ℝ,
                  ∑ z : Fin h → Bool, g z =
                    (∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true),
                      (g z + g (Function.update z i false))) := by
                intro g
                rw [Finset.sum_add_distrib]
                have h2 : ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = true),
                    g (Function.update z i false) =
                    ∑ z ∈ Finset.univ.filter (fun z : Fin h → Bool => z i = false), g z := by
                  refine Finset.sum_bij (fun z _ => Function.update z i false) ?_ ?_ ?_ ?_
                  · intro z _; simp
                  · intro z1 hz1 z2 hz2 heq
                    funext j; by_cases hj : j = i
                    · subst hj; rw [(Finset.mem_filter.mp hz1).2, (Finset.mem_filter.mp hz2).2]
                    · have := congrFun heq j; simpa [Function.update, hj] using this
                  · intro z hz
                    refine ⟨Function.update z i true, by simp, ?_⟩
                    funext j; by_cases hj : j = i
                    · subst hj; simp [(Finset.mem_filter.mp hz).2]
                    · simp [Function.update, hj]
                  · intro z _; rfl
                rw [h2, ← Finset.sum_union (Finset.disjoint_filter.mpr fun z _ h1 h2 => by rw [h1] at h2; cases h2)]
                congr 1; ext z; simp
              rw [hsplit_fun, hsplit_fun]
              refine Finset.sum_congr rfl fun z hz => ?_
              have hzt : z i = true := (Finset.mem_filter.mp hz).2
              have hz_upd : Function.update z i true = z := Function.update_eq_self_iff.mpr hzt.symm
              simp only [condMean, hz_upd, Function.update_idem, Function.update_self, hzt,
                signVal_true, signVal_false, mul_one, mul_neg]
              set a := jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H
              set c := jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) (Function.update z i false) H
              by_cases hac : a + c = 0
              · have ha0 : a = 0 := by
                  have := jointPrefixLaw_nonneg hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H
                  have := jointPrefixLaw_nonneg hk hε0 hε1 prot b r (Nat.le_of_lt hr) (Function.update z i false) H
                  linarith
                have hc0 : c = 0 := by linarith
                simp [ha0, hc0]
              · field_simp [hac]; ring
            -- Expand `0 ≤ ∑ w * (X - μ)^2 = ∑ w * X^2 - pH * μ^2`
            have hnonneg : 0 ≤ ∑ z : Fin h → Bool,
                jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                  (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z - μ i) ^ 2 :=
              Finset.sum_nonneg fun z _ =>
                mul_nonneg (jointPrefixLaw_nonneg hk hε0 hε1 prot b r _ z H) (sq_nonneg _)
            have hexp : ∑ z : Fin h → Bool,
                jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                  (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z - μ i) ^ 2 =
                (∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                  (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2) -
                2 * μ i * (∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                  condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) +
                (μ i) ^ 2 * pH := by
              change _ = _ - _ + (μ i) ^ 2 * ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => by ring
            rw [hexp, hexp_eq] at hnonneg
            have hmu : (∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                signVal (z i)) = pH * μ i := by
              simp only [μ]; field_simp [hpHpos.ne']
            rw [hmu] at hnonneg
            nlinarith
          calc
            pH * klFin
                (fun y => margPrefixLaw hk hε0 hε1 prot b (r + 1) hr (snocPrefix H y) / pH)
                (fun y => stepProb prot (unif2hDist k hk) (unif2hDist k hk) r hr H y)
              ≤ pH * ((ε ^ 2 / (h : ℝ)) * ∑ i : Fin h, (μ i) ^ 2) :=
                mul_le_mul_of_nonneg_left (le_trans hdpi' hkl_chi2) hpHpos.le
            _ = (ε ^ 2 / (h : ℝ)) * ∑ i : Fin h, pH * (μ i) ^ 2 := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (ε ^ 2 / (h : ℝ)) * ∑ i : Fin h,
                  ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                    (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hjensen i) (by positivity)
      calc
        _ ≤ ∑ H : Fin r → Y, (ε ^ 2 / (h : ℝ)) * ∑ i : Fin h,
              ∑ z : Fin h → Bool, jointPrefixLaw hk hε0 hε1 prot b r (Nat.le_of_lt hr) z H *
                (condMean hk hε0 hε1 prot b i r (Nat.le_of_lt hr) H z) ^ 2 :=
          Finset.sum_le_sum fun H _ => hH_kl H
        _ = (ε ^ 2 / (h : ℝ)) * potentialV hk hε0 hε1 prot b r (Nat.le_of_lt hr) := by
          rw [← Finset.mul_sum]
          congr 1
          unfold potentialV
          exact Finset.sum_comm
    rw [hkl_chain, Fin.sum_univ_castSucc, mul_add]
    exact add_le_add (ih (Nat.le_of_lt hr)) hcond_bound

/-- Deterministic SI TV gap bound between `M_0` and `M_1`. -/
lemma detSI_mix_gap_lt (prot : DetSIProtocol k n Y) (hn : 1 ≤ n) (hY : Nonempty Y) :
    ((2 : ℝ) ^ (k / 2))⁻¹ *
      ∑ z : Fin (k / 2) → Bool,
        (prot.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
         prot.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))) <
    4 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ) /
      ((k / 2 : ℕ) : ℝ) := by
  classical
  let h := k / 2
  have hh : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  let L : ℕ := min (Fintype.card Y) (2 * h)
  have hL_pos : 0 < (L : ℝ) := by
    have h1 : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr hY
    have h2 : 1 ≤ 2 * h := by omega
    have : 1 ≤ L := le_min h1 h2
    positivity
  -- Bound `klFin (M_b) (U) < 16 n^2 ε^4 L / h^2` for `b ∈ {false, true}`
  have hkl_lt : ∀ b : Bool,
      klFin (margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl) (unifPrefixLaw hk prot (2 * n) le_rfl) <
      16 * (n : ℝ) ^ 2 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 := by
    intro b
    have h1 := kl_margPrefixLaw_le hk hε0 hε1 prot b (2 * n) le_rfl
    have h2 : ∑ s : Fin (2 * n), potentialV hk hε0 hε1 prot b s.1 (Nat.le_of_lt s.2) ≤
        ∑ s : Fin (2 * n), (8 * ε ^ 2 * (L : ℝ) / (h : ℝ) * (s.1 : ℝ)) :=
      Finset.sum_le_sum fun s _ => potentialV_le_sharp hk hε0 hε1 prot b s.1 (Nat.le_of_lt s.2)
    have hsum_s : ∑ s : Fin (2 * n), (s.1 : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
      have hnat : 2 * ∑ s ∈ Finset.range (2 * n), s = 2 * n * (2 * n - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two (2 * n)
      have hfin : ∑ s : Fin (2 * n), (s.1 : ℝ) = ∑ s ∈ Finset.range (2 * n), (s : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range]
      rw [hfin]
      have hcast : (2 : ℝ) * ∑ s ∈ Finset.range (2 * n), (s : ℝ) =
          (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) := by
        have h1' : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h2' := congrArg (fun m : ℕ => (m : ℝ)) hnat
        push_cast at h2'
        rw [h1'] at h2'
        linarith
      linarith
    have h3 : (ε ^ 2 / (h : ℝ)) * ∑ s : Fin (2 * n), (8 * ε ^ 2 * (L : ℝ) / (h : ℝ) * (s.1 : ℝ)) =
        8 * ε ^ 4 * (L : ℝ) * ((n : ℝ) * (2 * (n : ℝ) - 1)) / (h : ℝ) ^ 2 := by
      rw [← Finset.mul_sum, hsum_s]; ring
    have hstrict : (n : ℝ) * (2 * (n : ℝ) - 1) < 2 * (n : ℝ) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    have h4 : 8 * ε ^ 4 * (L : ℝ) * ((n : ℝ) * (2 * (n : ℝ) - 1)) / (h : ℝ) ^ 2 <
        16 * (n : ℝ) ^ 2 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 := by
      have hfac : 0 < 8 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 := by positivity
      have hm := mul_lt_mul_of_pos_left hstrict hfac
      have hl : 8 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 * ((n : ℝ) * (2 * (n : ℝ) - 1)) =
          8 * ε ^ 4 * (L : ℝ) * ((n : ℝ) * (2 * (n : ℝ) - 1)) / (h : ℝ) ^ 2 := by ring
      have hr' : 8 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2) =
          16 * (n : ℝ) ^ 2 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 := by ring
      linarith
    calc
      klFin (margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl) (unifPrefixLaw hk prot (2 * n) le_rfl)
        ≤ (ε ^ 2 / (h : ℝ)) * ∑ s : Fin (2 * n), potentialV hk hε0 hε1 prot b s.1 (Nat.le_of_lt s.2) := h1
      _ ≤ (ε ^ 2 / (h : ℝ)) * ∑ s : Fin (2 * n), (8 * ε ^ 2 * (L : ℝ) / (h : ℝ) * (s.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * ε ^ 4 * (L : ℝ) * ((n : ℝ) * (2 * (n : ℝ) - 1)) / (h : ℝ) ^ 2 := h3
      _ < 16 * (n : ℝ) ^ 2 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 := h4
  -- Pinsker for `b = false` and `b = true`
  have htv_lt : ∀ b : Bool,
      (1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
        |margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H - unifPrefixLaw hk prot (2 * n) le_rfl H| <
      2 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ) := by
    intro b
    have hp_nn : ∀ H, 0 ≤ margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H :=
      fun H => Finset.sum_nonneg fun z _ => jointPrefixLaw_nonneg hk hε0 hε1 prot b _ _ z H
    have hu_nn : ∀ H, 0 ≤ unifPrefixLaw hk prot (2 * n) le_rfl H :=
      fun H => prefixProb_nonneg prot _ _ _ _ H
    have hp1 : ∑ H, margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H = 1 := by
      unfold margPrefixLaw jointPrefixLaw
      rw [Finset.sum_comm]
      have h1 : ∀ z : Fin (k / 2) → Bool,
          ∑ H : Fin (2 * n) → Y, ((2 : ℝ) ^ (k / 2))⁻¹ *
            prefixProb prot (paninskiDist k hk ε hε0 hε1 z)
              (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) (2 * n) le_rfl H =
          ((2 : ℝ) ^ (k / 2))⁻¹ := fun z => by rw [← Finset.mul_sum, sum_prefixProb, mul_one]
      rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    have hu1 : ∑ H, unifPrefixLaw hk prot (2 * n) le_rfl H = 1 := sum_prefixProb _ _ _ _ _
    have habs : ∀ H, margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H = 0 ∨
        0 < unifPrefixLaw hk prot (2 * n) le_rfl H := by
      intro H
      by_cases h0 : unifPrefixLaw hk prot (2 * n) le_rfl H = 0
      · left
        have hle2 : ∀ z, prefixProb prot (paninskiDist k hk ε hε0 hε1 z)
            (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) (2 * n) le_rfl H ≤
            (2 : ℝ) ^ (2 * n) * unifPrefixLaw hk prot (2 * n) le_rfl H := by
          intro z
          unfold unifPrefixLaw prefixProb
          have hstep_le : ∀ s : Fin (2 * n),
              stepProb prot (paninskiDist k hk ε hε0 hε1 z)
                (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) s.1 s.2
                (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s) ≤
              2 * stepProb prot (unif2hDist k hk) (unif2hDist k hk) s.1 s.2
                (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s) := by
            intro s
            unfold stepProb stepDist
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun x _ => ?_
            have hpt : ∀ z', paninskiDist k hk ε hε0 hε1 z' x ≤ 2 * unif2hDist k hk x := by
              intro z'; simp only [paninskiDist, unif2hDist]
              split_ifs with hx hmod
              · rw [mul_one_div]
                apply div_le_div_of_nonneg_right _ (by positivity)
                cases z' ⟨x.1 / 2, by omega⟩ <;> simp [signVal] <;> linarith
              · rw [mul_one_div]
                apply div_le_div_of_nonneg_right _ (by positivity)
                cases z' ⟨x.1 / 2, by omega⟩ <;> simp [signVal] <;> linarith
              · norm_num
            cases prot.speaker s.1 s.2 _ <;> simp [hpt]
          have hprod_le : ∀ (S : Finset (Fin (2 * n))),
              ∏ s ∈ S, stepProb prot (paninskiDist k hk ε hε0 hε1 z)
                (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) s.1 s.2
                (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s) ≤
              ∏ s ∈ S, (2 * stepProb prot (unif2hDist k hk) (unif2hDist k hk) s.1 s.2
                (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s)) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hstep_le a) ih (Finset.prod_nonneg fun i _ => stepProb_nonneg _ _ _ _ _ _ _)
                (mul_nonneg (by norm_num) (stepProb_nonneg _ _ _ _ _ _ _))
          calc
            ∏ s : Fin (2 * n), stepProb prot (paninskiDist k hk ε hε0 hε1 z)
                (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) s.1 s.2
                (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s)
              ≤ ∏ s : Fin (2 * n), (2 * stepProb prot (unif2hDist k hk) (unif2hDist k hk) s.1 s.2
                  (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s)) :=
                hprod_le Finset.univ
            _ = (2 : ℝ) ^ (2 * n) * ∏ s : Fin (2 * n), stepProb prot (unif2hDist k hk) (unif2hDist k hk) s.1 s.2
                  (fun j : Fin s.1 => H ⟨j.1, lt_trans j.2 s.2⟩) (H s) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        apply le_antisymm _ (hp_nn H)
        calc
          margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H
            ≤ ∑ _z : Fin h → Bool, ((2 : ℝ) ^ h)⁻¹ * ((2 : ℝ) ^ (2 * n) * unifPrefixLaw hk prot (2 * n) le_rfl H) :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hle2 z) (by positivity)
          _ = 0 := by simp [h0]
      · right; exact lt_of_le_of_ne (hu_nn H) (Ne.symm h0)
    have hpin := pinsker_fin hp_nn hu_nn hp1 hu1 habs
    have hsq : ((1 / 2 : ℝ) * ∑ H, |margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H -
          unifPrefixLaw hk prot (2 * n) le_rfl H|) ^ 2 <
        (2 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ)) ^ 2 := by
      have hkl := hkl_lt b
      have hrhs_sq : (2 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ)) ^ 2 =
          8 * (n : ℝ) ^ 2 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt hL_pos.le]
        ring
      rw [hrhs_sq]
      have hpin' : 2 * ((1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
          |margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H - unifPrefixLaw hk prot (2 * n) le_rfl H|) ^ 2 ≤
          klFin (margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl) (unifPrefixLaw hk prot (2 * n) le_rfl) := hpin
      have h16 : 16 * (n : ℝ) ^ 2 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2 =
          2 * (8 * (n : ℝ) ^ 2 * ε ^ 4 * (L : ℝ) / (h : ℝ) ^ 2) := by ring
      linarith
    have htv_nn : 0 ≤ (1 / 2 : ℝ) * ∑ H, |margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H -
        unifPrefixLaw hk prot (2 * n) le_rfl H| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ) := by positivity
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * ∑ H, |margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H -
        unifPrefixLaw hk prot (2 * n) le_rfl H| -
        2 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ))]
  -- Relate acceptance gap to TV distance `‖M_0 - M_1‖_TV ≤ ‖M_0 - U‖_TV + ‖M_1 - U‖_TV`
  have hgap_eq :
      ((2 : ℝ) ^ h)⁻¹ * ∑ z : Fin h → Bool,
        (prot.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
         prot.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))) =
      ∑ H : Fin (2 * n) → Y,
        (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
         margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H) *
          (if prot.decide H then (1 : ℝ) else 0) := by
    simp_rw [acceptProb_eq_sum_prefixProb prot _ _ hY, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold margPrefixLaw jointPrefixLaw
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hgap_eq]
  have hgap_le_tv :
      ∑ H : Fin (2 * n) → Y,
        (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
         margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H) *
          (if prot.decide H then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
        |margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
         margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H| := by
    have hsum0 : ∑ H : Fin (2 * n) → Y,
        (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
         margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∀ b, ∑ H, margPrefixLaw hk hε0 hε1 prot b (2 * n) le_rfl H = 1 := by
        intro b; unfold margPrefixLaw jointPrefixLaw; rw [Finset.sum_comm]
        have hz : ∀ z : Fin (k / 2) → Bool,
            ∑ H : Fin (2 * n) → Y, ((2 : ℝ) ^ (k / 2))⁻¹ *
              prefixProb prot (paninskiDist k hk ε hε0 hε1 z)
                (paninskiDist k hk ε hε0 hε1 (if b then negSign z else z)) (2 * n) le_rfl H =
            ((2 : ℝ) ^ (k / 2))⁻¹ := fun z => by rw [← Finset.mul_sum, sum_prefixProb, mul_one]
        rw [Finset.sum_congr rfl (fun z _ => hz z), Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      rw [h1 false, h1 true, sub_self]
    have h2 : ∑ H : Fin (2 * n) → Y,
        (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
         margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H) *
          (2 * (if prot.decide H then (1 : ℝ) else 0) - 1) ≤
        ∑ H : Fin (2 * n) → Y,
          |margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
           margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H| := by
      refine Finset.sum_le_sum fun H _ => ?_
      split_ifs
      · simp only [mul_one]; linarith [le_abs_self (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
          margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H)]
      · simp only [mul_zero, zero_sub, mul_neg, mul_one]
        exact neg_le_abs _
    have hrew : ∑ H : Fin (2 * n) → Y,
        (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
         margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H) *
          (2 * (if prot.decide H then (1 : ℝ) else 0) - 1) =
        2 * (∑ H : Fin (2 * n) → Y,
          (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
           margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H) *
            (if prot.decide H then (1 : ℝ) else 0)) -
        (∑ H : Fin (2 * n) → Y,
          (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
           margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun H _ => by ring
    linarith [h2, hrew, hsum0]
  have htri :
      (1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
        |margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H -
         margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H| ≤
      (1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
        |margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H - unifPrefixLaw hk prot (2 * n) le_rfl H| +
      (1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
        |margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H - unifPrefixLaw hk prot (2 * n) le_rfl H| := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun H _ => ?_
    have := abs_sub_le (margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H)
      (unifPrefixLaw hk prot (2 * n) le_rfl H)
      (margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H)
    rw [abs_sub_comm (unifPrefixLaw hk prot (2 * n) le_rfl H)] at this
    exact this
  have hlt_final :
      (1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
        |margPrefixLaw hk hε0 hε1 prot false (2 * n) le_rfl H - unifPrefixLaw hk prot (2 * n) le_rfl H| +
      (1 / 2 : ℝ) * ∑ H : Fin (2 * n) → Y,
        |margPrefixLaw hk hε0 hε1 prot true (2 * n) le_rfl H - unifPrefixLaw hk prot (2 * n) le_rfl H| <
      4 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ) := by
    have h0 := htv_lt false
    have h1 := htv_lt true
    calc
      _ < (2 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ)) +
          (2 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ)) := add_lt_add h0 h1
      _ = 4 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ) := by ring
  exact lt_of_le_of_lt (le_trans hgap_le_tv htri) hlt_final

end ActivePointCore

/-! ### Theorem 3 (Sequentially Interactive Communication Converse) -/

/-- Helper: valid SI closeness tester needs `n ≥ 1`. -/
lemma validSI_pos_n {k n L_max : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Y : Type} [Fintype Y] (π : SIProtocol k n Y) (hval : IsValidTester π.acceptProb ε) :
    1 ≤ n := by
  by_contra hn0
  have hn : n = 0 := by omega
  subst hn
  let z0 : Fin (k / 2) → Bool := fun _ => true
  let P := paninskiDist k hk ε hε0 hε1 z0
  let Q := paninskiDist k hk ε hε0 hε1 (negSign z0)
  have htv : ε ≤ tvDist P Q := by rw [tvDist_paninski_negSign]
  have h1 := hval.1 P
  have h2 := hval.2 P Q htv
  have heq : π.acceptProb P P = π.acceptProb P Q := by
    have hdet : ∀ u, (π.prot u).acceptProb P P = (π.prot u).acceptProb P Q := by
      intro u; unfold DetSIProtocol.acceptProb; simp [prodProb]
    exact tsum_congr fun u => congrArg ((π.μ u).toReal * ·) (hdet u)
  linarith

/-- **Theorem 3 (General SI Communication Converse, eq. (5))**:
    Every valid `2n`-user public-coin SI closeness tester with `|Y| ≤ L_max` obeys
    `n > ⌊k/2⌋ / (12√2 ε² √(min(|Y|, 2⌊k/2⌋)))`, and in particular
    `n > ⌊k/2⌋ / (12√2 ε² √L_max)`. -/
theorem theorem_si_comm_lb_sharp {k n : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Y : Type} [Fintype Y] (π : SIProtocol k n Y) (hval : IsValidTester π.acceptProb ε) :
    ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ)) < (n : ℝ) := by
  classical
  have hn : 1 ≤ n := validSI_pos_n hk hε0 hε1 π hval (L_max := Fintype.card Y)
  have hY : Nonempty Y := by
    -- `π.μ` has total mass `1`, so `π.U` is nonempty; `enc 0` maps `Fin k` (nonempty) to `Y`.
    have hU : Nonempty π.U := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have h1 := hval.1 (unif2hDist k hk)
      have h0 : π.acceptProb (unif2hDist k hk) (unif2hDist k hk) = 0 := by
        unfold SIProtocol.acceptProb; exact tsum_empty
      linarith
    rcases hU with ⟨u0⟩
    exact ⟨(π.prot u0).enc 0 (by omega) Fin.elim0 ⟨0, by omega⟩⟩
  set h := k / 2
  have hh : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  let L : ℕ := min (Fintype.card Y) (2 * h)
  have hL_pos : 0 < (L : ℝ) := by
    have h1 : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr hY
    have h2 : 1 ≤ 2 * h := by omega
    have : 1 ≤ L := le_min h1 h2
    positivity
  set B : ℝ := 4 * Real.sqrt 2 * (n : ℝ) * ε ^ 2 * Real.sqrt (L : ℝ) / (h : ℝ)
  -- Average `hval.1` and `hval.2` over `z : Fin h → Bool`: gap is `≥ 1/3`
  have hgap_ge : (1 / 3 : ℝ) ≤
      ((2 : ℝ) ^ h)⁻¹ * ∑ z : Fin h → Bool,
        (π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
         π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))) := by
    have hterm : ∀ z : Fin h → Bool, (1 / 3 : ℝ) ≤
        π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
        π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z)) := by
      intro z
      have h1 := hval.1 (paninskiDist k hk ε hε0 hε1 z)
      have h2 := hval.2 (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))
        (by rw [tvDist_paninski_negSign])
      linarith
    calc
      (1 / 3 : ℝ) = ((2 : ℝ) ^ h)⁻¹ * ∑ _z : Fin h → Bool, (1 / 3 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hterm z) (by positivity)
  -- Swap finite sum over `z` with `tsum` over `u : π.U`
  have hmu_sum : HasSum (fun u : π.U => (π.μ u).toReal) 1 := by
    have h1 : HasSum (fun u : π.U => (π.μ u).toReal) 1 := by
      have hs := ENNReal.summable_toReal (by rw [π.μ.tsum_coe]; exact ENNReal.one_ne_top)
      rw [← ENNReal.toReal_one, ← π.μ.tsum_coe, ENNReal.tsum_toReal_eq (fun u => π.μ.apply_ne_top u)]
      exact hs.hasSum
    exact h1
  have hsummable_acc : ∀ P Q : Dist k, Summable (fun u : π.U => (π.μ u).toReal * (π.prot u).acceptProb P Q) := by
    intro P Q
    refine Summable.of_nonneg_of_le
      (fun u => mul_nonneg ENNReal.toReal_nonneg ((π.prot u).acceptProb_nonneg P Q))
      (fun u => mul_le_of_le_one_right ENNReal.toReal_nonneg ((π.prot u).acceptProb_le_one P Q))
      hmu_sum.summable
  have hswap :
      ((2 : ℝ) ^ h)⁻¹ * ∑ z : Fin h → Bool,
        (π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
         π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))) =
      ∑' u : π.U, (π.μ u).toReal *
        (((2 : ℝ) ^ h)⁻¹ * ∑ z : Fin h → Bool,
          ((π.prot u).acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
           (π.prot u).acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z)))) := by
    unfold SIProtocol.acceptProb
    simp_rw [← Summable.tsum_sub (hsummable_acc _ _) (hsummable_acc _ _)]
    rw [← Summable.tsum_finsetSum (fun z _ => (hsummable_acc _ _).sub (hsummable_acc _ _)), ← tsum_mul_left]
    congr 1; funext u
    simp_rw [← mul_sub, ← Finset.mul_sum]; ring
  -- Pointwise `< B` gives `tsum < B` since `∑' u, (π.μ u).toReal = 1`
  have hgap_lt :
      ((2 : ℝ) ^ h)⁻¹ * ∑ z : Fin h → Bool,
        (π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
         π.acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))) < B := by
    rw [hswap]
    have hsum_lhs : Summable (fun u : π.U => (π.μ u).toReal *
        (((2 : ℝ) ^ h)⁻¹ * ∑ z : Fin h → Bool,
          ((π.prot u).acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
           (π.prot u).acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))))) := by
      have h1 := ((summable_sum (s := (Finset.univ : Finset (Fin (k / 2) → Bool))) (fun z _ => (hsummable_acc
        (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z)).sub (hsummable_acc
        (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))))).mul_left ((2 : ℝ) ^ h)⁻¹)
      refine h1.congr fun u => ?_
      simp_rw [← mul_sub, ← Finset.mul_sum]; ring
    have hsum_rhs : Summable (fun u : π.U => (π.μ u).toReal * B) := hmu_sum.summable.mul_right B
    -- There exists `u0 : π.U` with `(π.μ u0).toReal > 0`
    have hex_pos : ∃ u0 : π.U, 0 < (π.μ u0).toReal := by
      by_contra hall
      push Not at hall
      have hzero : (fun u : π.U => (π.μ u).toReal) = fun _ => 0 := by
        funext u; exact le_antisymm (hall u) ENNReal.toReal_nonneg
      have h0 : ∑' u : π.U, (π.μ u).toReal = 0 := by rw [hzero, tsum_zero]
      linarith [hmu_sum.tsum_eq]
    rcases hex_pos with ⟨u0, hu0⟩
    have hlt_tsum :
        (∑' u : π.U, (π.μ u).toReal *
          (((2 : ℝ) ^ h)⁻¹ * ∑ z : Fin h → Bool,
            ((π.prot u).acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 z) -
             (π.prot u).acceptProb (paninskiDist k hk ε hε0 hε1 z) (paninskiDist k hk ε hε0 hε1 (negSign z))))) <
        ∑' u : π.U, (π.μ u).toReal * B := by
      refine Summable.tsum_lt_tsum (i := u0) (fun u => ?_) ?_ hsum_lhs hsum_rhs
      · exact mul_le_mul_of_nonneg_left (detSI_mix_gap_lt hk hε0 hε1 (π.prot u) hn hY).le ENNReal.toReal_nonneg
      · exact mul_lt_mul_of_pos_left (detSI_mix_gap_lt hk hε0 hε1 (π.prot u0) hn hY) hu0
    rw [tsum_mul_right, hmu_sum.tsum_eq, one_mul] at hlt_tsum
    exact hlt_tsum
  have h13_lt_B : (1 / 3 : ℝ) < B := lt_of_le_of_lt hgap_ge hgap_lt
  simp only [B] at h13_lt_B
  rw [div_lt_iff₀ (by positivity : 0 < 12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (L : ℝ))]
  rw [lt_div_iff₀ hh_pos] at h13_lt_B
  linarith

/-- **Theorem 3 (General SI Communication Converse, eq. (5)).** -/
theorem theorem_si_comm_lb {k n L_max : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Y : Type} [Fintype Y] (hcard : Fintype.card Y ≤ L_max)
    (π : SIProtocol k n Y) (hval : IsValidTester π.acceptProb ε) :
    ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (L_max : ℝ)) < (n : ℝ) := by
  have h1 := theorem_si_comm_lb_sharp hk hε0 hε1 π hval
  have hle : Real.sqrt ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ) ≤ Real.sqrt (L_max : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : min (Fintype.card Y) (2 * (k / 2)) ≤ L_max := le_trans (min_le_left _ _) hcard
    exact_mod_cast this
  have hLmin_pos : 0 < Real.sqrt ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ) := by
    have hn := validSI_pos_n hk hε0 hε1 π hval (L_max := L_max)
    have hY : Nonempty Y := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have hU : Nonempty π.U := by
        by_contra hUe
        rw [not_nonempty_iff] at hUe
        have h1' := hval.1 (unif2hDist k hk)
        have h0' : π.acceptProb (unif2hDist k hk) (unif2hDist k hk) = 0 := by
          unfold SIProtocol.acceptProb; exact tsum_empty
        linarith
      rcases hU with ⟨u0⟩
      exact hemp.elim ((π.prot u0).enc 0 (by omega) Fin.elim0 ⟨0, by omega⟩)
    have h1' : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr hY
    have h2' : 1 ≤ 2 * (k / 2) := by omega
    have : 1 ≤ min (Fintype.card Y) (2 * (k / 2)) := le_min h1' h2'
    exact Real.sqrt_pos.mpr (by positivity)
  have hdiv : ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (L_max : ℝ)) ≤
      ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt ((min (Fintype.card Y) (2 * (k / 2)) : ℕ) : ℝ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact lt_of_le_of_lt hdiv h1

/-- Helper: `⌊k / 2⌋ ≥ k / 3` for all `k ≥ 2`. -/
lemma half_ge_third {k : ℕ} (hk : 2 ≤ k) : (k : ℝ) / 3 ≤ ((k / 2 : ℕ) : ℝ) := by
  have : k ≤ 3 * (k / 2) := by omega
  have hcast : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- **Theorem 3(1), Fixed-length**: `n > (1/51) A(k, ε, ℓ)` for all valid fixed-length SI testers. -/
theorem theorem_si_comm_lb_fixed {k n : ℕ} (hk : 3 ≤ k) {ε ℓ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hℓ1 : 1 ≤ ℓ)
    (hval : ValidSI k ε (fixedBudget ℓ) n) :
    (1 / 51 : ℝ) * scaleA k ε ℓ < (n : ℝ) := by
  rcases hval with ⟨Y, hFin, hcard, π, hvalid⟩
  have h1 := theorem_si_comm_lb (by omega : 2 ≤ k) hε0 hε1 hcard π hvalid
  -- `fixedBudget ℓ = 2^{⌊ℓ⌋} ≤ 2^ℓ`, so `√(fixedBudget ℓ) ≤ 2^{ℓ/2}`
  have hbud : ((fixedBudget ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    unfold fixedBudget
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  have hsqrt_bud : Real.sqrt (fixedBudget ℓ : ℝ) ≤ (2 : ℝ) ^ (ℓ / 2) := by
    have hsq : (2 : ℝ) ^ ℓ = ((2 : ℝ) ^ (ℓ / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hsq] at hbud
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hbud⟩
  have h36 : 36 * Real.sqrt 2 < 51 := by
    have hsq : (36 * Real.sqrt 2) ^ 2 < 51 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hA : (1 / 51 : ℝ) * scaleA k ε ℓ <
      ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (fixedBudget ℓ : ℝ)) := by
    unfold scaleA
    have hhalf := half_ge_third (by omega : 2 ≤ k)
    have hbud_pos : 0 < Real.sqrt (fixedBudget ℓ : ℝ) := by
      unfold fixedBudget; exact Real.sqrt_pos.mpr (by positivity)
    have h2pos : 0 < (2 : ℝ) ^ (ℓ / 2) := by positivity
    calc
      (1 / 51 : ℝ) * ((k : ℝ) / (ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)))
        = (k : ℝ) / (51 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)) := by ring
      _ < (k : ℝ) / (36 * Real.sqrt 2 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)) := by
          apply div_lt_div_of_pos_left (by positivity) (by positivity)
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h36 (by positivity)) h2pos
      _ = ((k : ℝ) / 3) / (12 * Real.sqrt 2 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)) := by ring
      _ ≤ ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)) :=
          div_le_div_of_nonneg_right hhalf (by positivity)
      _ ≤ ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (fixedBudget ℓ : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrt_bud (by positivity)
  exact lt_trans hA h1

/-- **Theorem 3(1), Variable-length**: `n > (1/72) A(k, ε, ℓ)` for all valid variable-length SI testers. -/
theorem theorem_si_comm_lb_var {k n : ℕ} (hk : 3 ≤ k) {ε ℓ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hℓ1 : 1 ≤ ℓ)
    (hval : ValidSI k ε (varBudget ℓ) n) :
    (1 / 72 : ℝ) * scaleA k ε ℓ < (n : ℝ) := by
  rcases hval with ⟨Y, hFin, hcard, π, hvalid⟩
  have h1 := theorem_si_comm_lb (by omega : 2 ≤ k) hε0 hε1 hcard π hvalid
  -- `varBudget ℓ = 2^{⌊ℓ⌋ + 1} - 1 < 2 * 2^ℓ`
  have hbud : ((varBudget ℓ : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ := by
    unfold varBudget
    have hle : 2 ^ (⌊ℓ⌋₊ + 1) - 1 ≤ 2 ^ (⌊ℓ⌋₊ + 1) := Nat.sub_le _ _
    have hcast : ((2 ^ (⌊ℓ⌋₊ + 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (⌊ℓ⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hle
    have hpow : ((2 ^ (⌊ℓ⌋₊ + 1) : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ (⌊ℓ⌋₊ : ℝ)) := by
      rw [pow_succ]; push_cast; rw [Real.rpow_natCast]; ring
    have hfl : (2 : ℝ) ^ (⌊ℓ⌋₊ : ℝ) ≤ (2 : ℝ) ^ ℓ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
    linarith
  have hsqrt_bud : Real.sqrt (varBudget ℓ : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ (ℓ / 2) := by
    have hsq : 2 * (2 : ℝ) ^ ℓ = (Real.sqrt 2 * (2 : ℝ) ^ (ℓ / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    rw [hsq] at hbud
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hbud⟩
  have hbud_pos : 0 < Real.sqrt (varBudget ℓ : ℝ) := by
    unfold varBudget
    have hge1 : 1 ≤ 2 ^ (⌊ℓ⌋₊ + 1) - 1 := by
      have : 2 ≤ 2 ^ (⌊ℓ⌋₊ + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (⌊ℓ⌋₊ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Real.sqrt_pos.mpr (by positivity)
  have hA : (1 / 72 : ℝ) * scaleA k ε ℓ ≤
      ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (varBudget ℓ : ℝ)) := by
    unfold scaleA
    have hhalf := half_ge_third (by omega : 2 ≤ k)
    have hmul : 12 * Real.sqrt 2 * ε ^ 2 * (Real.sqrt 2 * (2 : ℝ) ^ (ℓ / 2)) =
        24 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        12 * Real.sqrt 2 * ε ^ 2 * (Real.sqrt 2 * (2 : ℝ) ^ (ℓ / 2))
          = 12 * (Real.sqrt 2 * Real.sqrt 2) * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2) := by ring
        _ = 24 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2) := by rw [h2]; ring
    calc
      (1 / 72 : ℝ) * ((k : ℝ) / (ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)))
        = ((k : ℝ) / 3) / (24 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)) := by ring
      _ ≤ ((k / 2 : ℕ) : ℝ) / (24 * ε ^ 2 * (2 : ℝ) ^ (ℓ / 2)) :=
          div_le_div_of_nonneg_right hhalf (by positivity)
      _ = ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * (Real.sqrt 2 * (2 : ℝ) ^ (ℓ / 2))) := by
          rw [hmul]
      _ ≤ ((k / 2 : ℕ) : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (varBudget ℓ : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrt_bud (by positivity)
  exact lt_of_le_of_lt hA h1

/-- **Theorem 3(2), Centralized**: `n > √⌊k/2⌋ / (24 ε²) > √k / (42 ε²)` for all `k ≥ 2`. -/
theorem theorem_si_comm_lb_central {k n : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hval : ValidCentral k ε n) :
    Real.sqrt (k : ℝ) / (42 * ε ^ 2) < Real.sqrt ((k / 2 : ℕ) : ℝ) / (24 * ε ^ 2) ∧
    Real.sqrt ((k / 2 : ℕ) : ℝ) / (24 * ε ^ 2) < (n : ℝ) := by
  have hsi : ValidSI k ε k n := hval.toValidSI
  rcases hsi with ⟨Y, hFin, _, π, hvalid⟩
  have h1 := theorem_si_comm_lb_sharp hk hε0 hε1 π hvalid
  set h := k / 2
  have hh : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hle : Real.sqrt ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) ≤ Real.sqrt (2 * (h : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have : min (Fintype.card Y) (2 * h) ≤ 2 * h := min_le_right _ _
    have hcast : ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast this
    simpa using hcast
  have hLmin_pos : 0 < Real.sqrt ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ) := by
    have hn := validSI_pos_n hk hε0 hε1 π hvalid (L_max := k)
    have hY : Nonempty Y := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have hU : Nonempty π.U := by
        by_contra hUe
        rw [not_nonempty_iff] at hUe
        have h1' := hvalid.1 (unif2hDist k hk)
        have h0' : π.acceptProb (unif2hDist k hk) (unif2hDist k hk) = 0 := by
          unfold SIProtocol.acceptProb; exact tsum_empty
        linarith
      rcases hU with ⟨u0⟩
      exact hemp.elim ((π.prot u0).enc 0 (by omega) Fin.elim0 ⟨0, by omega⟩)
    have : 1 ≤ min (Fintype.card Y) (2 * h) := le_min (Fintype.card_pos_iff.mpr hY) (by omega)
    exact Real.sqrt_pos.mpr (by positivity)
  have hmid : Real.sqrt (h : ℝ) / (24 * ε ^ 2) < (n : ℝ) := by
    have hEq : Real.sqrt (h : ℝ) / (24 * ε ^ 2) =
        (h : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (2 * (h : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsh : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) := Real.mul_self_sqrt hh_pos.le
      have hsh_ne : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
      field_simp [hsh_ne]
      rw [Real.sq_sqrt hh_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hEq]
    have hdiv : (h : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt (2 * (h : ℝ))) ≤
        (h : ℝ) / (12 * Real.sqrt 2 * ε ^ 2 * Real.sqrt ((min (Fintype.card Y) (2 * h) : ℕ) : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    exact lt_of_le_of_lt hdiv h1
  have hleft : Real.sqrt (k : ℝ) / (42 * ε ^ 2) < Real.sqrt (h : ℝ) / (24 * ε ^ 2) := by
    have hhalf := half_ge_third hk
    have hsq : Real.sqrt ((k : ℝ) / 3) ≤ Real.sqrt (h : ℝ) := Real.sqrt_le_sqrt hhalf
    rw [Real.sqrt_div (by positivity)] at hsq
    have h24 : 24 * Real.sqrt 3 < 42 := by
      have hsq' : (24 * Real.sqrt 3) ^ 2 < 42 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    calc
      Real.sqrt (k : ℝ) / (42 * ε ^ 2)
        < Real.sqrt (k : ℝ) / (24 * Real.sqrt 3 * ε ^ 2) := by
          apply div_lt_div_of_pos_left (Real.sqrt_pos.mpr (by positivity)) (by positivity)
          exact mul_lt_mul_of_pos_right h24 (by positivity)
      _ = (Real.sqrt (k : ℝ) / Real.sqrt 3) / (24 * ε ^ 2) := by ring
      _ ≤ Real.sqrt (h : ℝ) / (24 * ε ^ 2) := div_le_div_of_nonneg_right hsq (by positivity)
  exact ⟨hleft, hmid⟩

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
