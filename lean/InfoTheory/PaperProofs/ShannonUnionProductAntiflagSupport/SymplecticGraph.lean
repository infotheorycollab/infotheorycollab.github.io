import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.RegularGram
import Mathlib.Data.ZMod.Basic

/-! General binary symplectic graphs `Σ_m` (for `m ≥ 2`), their four structural facts
(Lovász theta bounds, Haemers minrank upper bound, explicit `(2m+1)`-clique/independent set,
subspace independent set and diagonal product independent set), and vertex-transitivity of
`Σ_mᶜ` via symplectic transvections. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known
open WitsenhausenForestSubadditivity (MatrixFits)

/-- Vectors of `𝔽_2^{2m}` split into two `m`-tuples for the standard symplectic form. -/
abbrev SymplecticVec (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)

/-- Nonzero vectors of `𝔽_2^{2m}`, the vertex set of the symplectic graph `Σ_m`. -/
abbrev SymplecticVert (m : ℕ) := { v : SymplecticVec m // v ≠ 0 }

/-- Numerical parameters of the symplectic graph `Σ_m`:
`n = 4^m - 1`, `a = 2^m - 1`, `b = 2m + 1`, `c = 2^m + 1`. -/
def sympN (m : ℕ) : ℕ := 4 ^ m - 1
def sympA (m : ℕ) : ℕ := 2 ^ m - 1
def sympB (m : ℕ) : ℕ := 2 * m + 1
def sympC (m : ℕ) : ℕ := 2 ^ m + 1

/-- Standard alternating symplectic form on `𝔽_2^{2m}`. -/
def symplecticForm (m : ℕ) (u v : SymplecticVec m) : ZMod 2 :=
  ∑ t : Fin m, (u.1 t * v.2 t + u.2 t * v.1 t)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 :=
  (zmod2_eq_zero_or_one x).resolve_left hx

lemma symplecticForm_self (m : ℕ) (u : SymplecticVec m) : symplecticForm m u u = 0 := by
  simp only [symplecticForm]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [mul_comm (u.2 t) (u.1 t)]
  exact zmod2_add_self _

lemma symplecticForm_comm (m : ℕ) (u v : SymplecticVec m) :
    symplecticForm m u v = symplecticForm m v u := by
  simp only [symplecticForm]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma symplecticForm_zero_left (m : ℕ) (v : SymplecticVec m) : symplecticForm m 0 v = 0 := by
  simp [symplecticForm]

lemma symplecticForm_zero_right (m : ℕ) (u : SymplecticVec m) : symplecticForm m u 0 = 0 := by
  simp [symplecticForm]

lemma symplecticForm_add_left (m : ℕ) (u₁ u₂ v : SymplecticVec m) :
    symplecticForm m (u₁ + u₂) v = symplecticForm m u₁ v + symplecticForm m u₂ v := by
  simp only [symplecticForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (u₁.1 t + u₂.1 t) * v.2 t + (u₁.2 t + u₂.2 t) * v.1 t = _
  ring

lemma symplecticForm_add_right (m : ℕ) (u v₁ v₂ : SymplecticVec m) :
    symplecticForm m u (v₁ + v₂) = symplecticForm m u v₁ + symplecticForm m u v₂ := by
  rw [symplecticForm_comm, symplecticForm_add_left, symplecticForm_comm m v₁, symplecticForm_comm m v₂]

lemma symplecticForm_smul_left (m : ℕ) (a : ZMod 2) (u v : SymplecticVec m) :
    symplecticForm m (a • u) v = a * symplecticForm m u v := by
  simp only [symplecticForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (a * u.1 t) * v.2 t + (a * u.2 t) * v.1 t = _
  ring

lemma symplecticForm_smul_right (m : ℕ) (a : ZMod 2) (u v : SymplecticVec m) :
    symplecticForm m u (a • v) = a * symplecticForm m u v := by
  rw [symplecticForm_comm, symplecticForm_smul_left, symplecticForm_comm]

lemma symplecticVec_add_self {m : ℕ} (u : SymplecticVec m) : u + u = 0 := by
  ext t <;> exact zmod2_add_self _

lemma symplecticVec_nondegenerate {m : ℕ} {u : SymplecticVec m} (hu : u ≠ 0) :
    ∃ w : SymplecticVec m, symplecticForm m u w = 1 := by
  by_contra h
  push Not at h
  apply hu
  ext t
  · by_contra h1
    have h1' : u.1 t = 1 := zmod2_eq_one_of_ne_zero h1
    let w : SymplecticVec m := (0, Pi.single t 1)
    have hw : symplecticForm m u w = 1 := by
      simp [symplecticForm, w, Pi.single_apply, h1']
    exact h w hw
  · by_contra h2
    have h2' : u.2 t = 1 := zmod2_eq_one_of_ne_zero h2
    let w : SymplecticVec m := (Pi.single t 1, 0)
    have hw : symplecticForm m u w = 1 := by
      simp [symplecticForm, w, Pi.single_apply, h2']
    exact h w hw

lemma symplecticVec_sep {m : ℕ} {u v : SymplecticVec m} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ w : SymplecticVec m, symplecticForm m u w = 1 ∧ symplecticForm m v w = 0 := by
  by_contra h
  have himp : ∀ z, symplecticForm m v z = 0 → symplecticForm m u z = 0 := by
    intro z hzv
    by_contra hzu
    exact h ⟨z, zmod2_eq_one_of_ne_zero hzu, hzv⟩
  obtain ⟨w₀, hw₀⟩ := symplecticVec_nondegenerate hv
  cases hzw : symplecticForm m u w₀ |> zmod2_eq_zero_or_one with
  | inl hu0 =>
    obtain ⟨z, hz⟩ := symplecticVec_nondegenerate hu
    cases hzv : symplecticForm m v z |> zmod2_eq_zero_or_one with
    | inl hv0 => exact one_ne_zero (hz.symm.trans (himp z hv0))
    | inr hv1 =>
      have hvw : symplecticForm m v (z + w₀) = 0 := by
        rw [symplecticForm_add_right, hv1, hw₀]; decide
      have huw := himp (z + w₀) hvw
      rw [symplecticForm_add_right, hz, hu0, add_zero] at huw
      exact one_ne_zero huw
  | inr hu1 =>
    have hne : u + v ≠ 0 := by
      intro h0
      apply huv
      have := congrArg (· + v) h0
      simpa [add_assoc, symplecticVec_add_self] using this
    obtain ⟨z, hz⟩ := symplecticVec_nondegenerate hne
    rw [symplecticForm_add_left] at hz
    cases hzv : symplecticForm m v z |> zmod2_eq_zero_or_one with
    | inl hv0 =>
      rw [himp z hv0, hv0, add_zero] at hz
      exact zero_ne_one hz
    | inr hv1 =>
      have hvw : symplecticForm m v (z + w₀) = 0 := by
        rw [symplecticForm_add_right, hv1, hw₀]; decide
      have huw := himp (z + w₀) hvw
      rw [symplecticForm_add_right, hu1] at huw
      have huz : symplecticForm m u z = 1 := by
        cases h' : symplecticForm m u z |> zmod2_eq_zero_or_one with
        | inl h0 => rw [h0, zero_add] at huw; exact absurd huw one_ne_zero
        | inr h1 => exact h1
      rw [huz, hv1] at hz
      exact absurd hz (by decide)

private lemma card_fiber_addHom {E F : Type*} [Fintype E] [Fintype F]
    [AddCommGroup E] [AddCommGroup F] [DecidableEq F]
    (f : E →+ F) (hf : Function.Surjective f) (y : F) :
    Fintype.card F * (Finset.univ.filter (fun x => f x = y)).card = Fintype.card E := by
  have heq : ∀ z : F, (Finset.univ.filter (fun x => f x = z)).card =
      (Finset.univ.filter (fun x => f x = 0)).card := by
    intro z
    obtain ⟨x₀, hx₀⟩ := hf z
    refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hx₀, sub_self]
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨w + x₀, ?_, by abel⟩
      simp [map_add, hw, hx₀]
  have hsum : ∑ z : F, (Finset.univ.filter (fun x => f x = z)).card = Fintype.card E := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  simp_rw [heq] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [heq y]
  exact hsum

lemma card_symplecticVec (m : ℕ) : Fintype.card (SymplecticVec m) = 4 ^ m := by
  simp only [SymplecticVec, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← mul_pow]
  norm_num

lemma card_symplecticVert (m : ℕ) : Fintype.card (SymplecticVert m) = sympN m := by
  classical
  have h := Fintype.card_subtype_compl (fun v : SymplecticVec m => v = 0)
  have h1 : Fintype.card { v : SymplecticVec m // v = 0 } = 1 := Fintype.card_unique
  rw [card_symplecticVec, h1] at h
  exact h

lemma symplecticVert_nonempty {m : ℕ} (hm : 1 ≤ m) : Nonempty (SymplecticVert m) := by
  refine ⟨⟨(fun _ => 1, fun _ => 0), fun h => ?_⟩⟩
  have h1 := congrFun (congrArg Prod.fst h) ⟨0, hm⟩
  exact one_ne_zero h1

lemma sympA_mul_sympC (m : ℕ) : sympA m * sympC m = sympN m := by
  dsimp [sympA, sympC, sympN]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have h4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
  zify [h1, h4]
  have h2 : (4 : ℤ) ^ m = (2 : ℤ) ^ m * (2 : ℤ) ^ m := by rw [← mul_pow]; norm_num
  rw [h2]
  ring

lemma sympB_le_sympC {m : ℕ} (hm : 2 ≤ m) : sympB m ≤ sympC m := by
  dsimp [sympB, sympC]
  suffices 2 * m ≤ 2 ^ m by omega
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

lemma sympB_lt_sympC {m : ℕ} (hm : 3 ≤ m) : sympB m < sympC m := by
  dsimp [sympB, sympC]
  suffices 2 * m < 2 ^ m by omega
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 2 < 2 ^ k := by
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

/-- The symplectic graph `Σ_m` on nonzero vectors of `𝔽_2^{2m}`:
distinct vectors are adjacent iff their symplectic pairing is `0`. -/
def symplecticGraph (m : ℕ) : SimpleGraph (SymplecticVert m) where
  Adj u v := u ≠ v ∧ symplecticForm m u.1 v.1 = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [symplecticForm_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma symplecticGraph_compl_adj_iff (m : ℕ) (u v : SymplecticVert m) :
    (symplecticGraph m)ᶜ.Adj u v ↔ symplecticForm m u.1 v.1 = 1 := by
  constructor
  · intro h
    by_contra hne
    have hz : symplecticForm m u.1 v.1 = 0 :=
      (zmod2_eq_zero_or_one _).resolve_right hne
    exact h.2 ⟨h.1, hz⟩
  · intro h
    refine ⟨?_, fun ha => one_ne_zero (h.symm.trans ha.2)⟩
    intro heq
    subst heq
    exact one_ne_zero (h.symm.trans (symplecticForm_self m u.1))

/-- Fiber count: for `u ≠ 0`, `2^{2m-1}` nonzero vectors `w` satisfy `ω(u, w) = 1`. -/
lemma card_symplecticForm_eq_one {m : ℕ} (hm : 1 ≤ m) (u : SymplecticVert m) :
    (Finset.univ.filter (fun w : SymplecticVert m => symplecticForm m u.1 w.1 = 1)).card =
      2 * 4 ^ (m - 1) := by
  classical
  let f : SymplecticVec m →+ ZMod 2 :=
    { toFun := fun w => symplecticForm m u.1 w
      map_zero' := symplecticForm_zero_right m u.1
      map_add' := symplecticForm_add_right m u.1 }
  have hf : Function.Surjective f := by
    intro y
    rcases zmod2_eq_zero_or_one y with rfl | rfl
    · exact ⟨0, symplecticForm_zero_right m u.1⟩
    · exact symplecticVec_nondegenerate u.2
  have hcard := card_fiber_addHom f hf 1
  rw [ZMod.card, card_symplecticVec] at hcard
  have hbij : (Finset.univ.filter (fun w : SymplecticVert m => symplecticForm m u.1 w.1 = 1)).card =
      (Finset.univ.filter (fun w : SymplecticVec m => f w = 1)).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact one_ne_zero (hw.symm.trans (symplecticForm_zero_right m u.1))
      exact ⟨⟨w, hw0⟩, by simp; exact hw, rfl⟩
  rw [hbij]
  have hpow : 4 ^ m = 2 * (2 * 4 ^ (m - 1)) := by
    have : 4 ^ m = 4 * 4 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
    omega
  omega

/-- Pair fiber count: for distinct nonzero `u, v`, `4^{m-1}` nonzero vectors `w` satisfy
`ω(u, w) = 1` and `ω(v, w) = 1`. -/
lemma card_symplecticForm_pair_eq_one {m : ℕ} (hm : 1 ≤ m) {u v : SymplecticVert m} (huv : u ≠ v) :
    (Finset.univ.filter (fun w : SymplecticVert m =>
        symplecticForm m u.1 w.1 = 1 ∧ symplecticForm m v.1 w.1 = 1)).card =
      4 ^ (m - 1) := by
  classical
  let f : SymplecticVec m →+ ZMod 2 × ZMod 2 :=
    { toFun := fun w => (symplecticForm m u.1 w, symplecticForm m v.1 w)
      map_zero' := by simp [symplecticForm_zero_right]
      map_add' := fun x y => by
        ext <;> simp [symplecticForm_add_right] }
  have hf : Function.Surjective f := by
    obtain ⟨w₁, hw₁u, hw₁v⟩ := symplecticVec_sep u.2 v.2 (Subtype.val_injective.ne huv)
    obtain ⟨w₂, hw₂v, hw₂u⟩ := symplecticVec_sep v.2 u.2 (Subtype.val_injective.ne huv.symm)
    rintro ⟨a, b⟩
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exact ⟨0, by simp [f, symplecticForm_zero_right]⟩
    · exact ⟨w₂, by simp [f, hw₂u, hw₂v]⟩
    · exact ⟨w₁, by simp [f, hw₁u, hw₁v]⟩
    · exact ⟨w₁ + w₂, by simp [f, symplecticForm_add_right, hw₁u, hw₁v, hw₂u, hw₂v]⟩
  have hcard := card_fiber_addHom f hf (1, 1)
  have hF : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  rw [hF, card_symplecticVec] at hcard
  have hbij : (Finset.univ.filter (fun w : SymplecticVert m =>
      symplecticForm m u.1 w.1 = 1 ∧ symplecticForm m v.1 w.1 = 1)).card =
      (Finset.univ.filter (fun w : SymplecticVec m => f w = (1, 1))).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact Prod.ext hw.1 hw.2
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hw1 : symplecticForm m u.1 w = 1 := congrArg Prod.fst hw
      have hw2 : symplecticForm m v.1 w = 1 := congrArg Prod.snd hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact one_ne_zero (hw1.symm.trans (symplecticForm_zero_right m u.1))
      exact ⟨⟨w, hw0⟩, by simp [hw1, hw2], rfl⟩
  rw [hbij]
  have hpow : 4 ^ m = 4 * 4 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  omega

/-- Real adjacency indicator of `Σ_mᶜ`. -/
private noncomputable def sympComplAdjMat (m : ℕ) (u v : SymplecticVert m) : ℝ :=
  if symplecticForm m u.1 v.1 = 1 then 1 else 0

private lemma sympComplAdjMat_row {m : ℕ} (hm : 1 ≤ m) (u : SymplecticVert m) :
    ∑ w : SymplecticVert m, sympComplAdjMat m u w = (2 * 4 ^ (m - 1) : ℝ) := by
  classical
  simp only [sympComplAdjMat, Finset.sum_boole]
  exact_mod_cast card_symplecticForm_eq_one hm u

private lemma sympComplAdjMat_two_walks {m : ℕ} (hm : 1 ≤ m) (u v : SymplecticVert m) :
    ∑ w : SymplecticVert m, sympComplAdjMat m u w * sympComplAdjMat m v w =
      (if u = v then (4 ^ (m - 1) : ℝ) else 0) + (4 ^ (m - 1) : ℝ) := by
  classical
  have hprod : ∀ w : SymplecticVert m,
      sympComplAdjMat m u w * sympComplAdjMat m v w =
        if symplecticForm m u.1 w.1 = 1 ∧ symplecticForm m v.1 w.1 = 1 then (1 : ℝ) else 0 := by
    intro w
    simp only [sympComplAdjMat]
    split_ifs <;> simp_all
  simp_rw [hprod, Finset.sum_boole]
  by_cases huv : u = v
  · subst huv
    simp only [and_self, ↓reduceIte]
    have h := card_symplecticForm_eq_one hm u
    rw [h]
    push_cast
    ring
  · simp only [huv, ↓reduceIte, zero_add]
    exact_mod_cast card_symplecticForm_pair_eq_one hm huv

/-- Fact (i), first half: `ϑ(Σ_mᶜ) ≤ 2^m - 1` for all `m ≥ 2` (in fact `m ≥ 1`). -/
theorem symplectic_compl_theta_le {m : ℕ} (hm : 1 ≤ m) :
    lovaszTheta (symplecticGraph m)ᶜ ≤ sympA m := by
  classical
  have : Nonempty (SymplecticVert m) := symplecticVert_nonempty hm
  let s : ℝ := (2 : ℝ) ^ (m - 1)
  let d : ℝ := 2 * (4 : ℝ) ^ (m - 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hs2 : s ^ 2 = (4 : ℝ) ^ (m - 1) := by
    dsimp [s]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2m : (2 : ℝ) ^ m = 2 * s := by
    dsimp [s]; conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have h4m : (4 : ℝ) ^ m = 4 * (4 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have hcard : (Fintype.card (SymplecticVert m) : ℝ) = (4 : ℝ) ^ m - 1 := by
    rw [card_symplecticVert, sympN]
    have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    rw [Nat.cast_sub h1]; push_cast; rfl
  have hcard_pos : (0 : ℝ) < (4 : ℝ) ^ m - 1 := by
    have : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hds : (d ^ 2 - s ^ 2) / (Fintype.card (SymplecticVert m) : ℝ) = (4 : ℝ) ^ (m - 1) := by
    rw [hcard, hs2, h4m]
    dsimp [d]
    have hne : 4 * (4 : ℝ) ^ (m - 1) - 1 ≠ 0 := by linarith [h4m, hcard_pos]
    rw [div_eq_iff hne]
    ring
  have hth := theta_le_of_two_walks (symplecticGraph m)ᶜ (sympComplAdjMat m) hs hd
    (fun x y => by simp [sympComplAdjMat, symplecticForm_comm])
    (fun x => by simp [sympComplAdjMat, symplecticForm_self])
    (fun x y hna => by
      simp only [sympComplAdjMat, ite_eq_right_iff]
      intro h1
      exact absurd ((symplecticGraph_compl_adj_iff m x y).2 h1) hna)
    (fun x => sympComplAdjMat_row hm x)
    (fun x y => by rw [hds, hs2]; exact sympComplAdjMat_two_walks hm x y)
  refine hth.trans_eq ?_
  rw [hcard, sympA, Nat.cast_sub (Nat.one_le_pow m 2 (by norm_num))]
  push_cast
  have hds_ratio : d / s = (2 : ℝ) ^ m := by
    dsimp [d]
    rw [← hs2, h2m]
    field_simp [hs.ne']
  rw [hds_ratio]
  have h4eq : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4eq]
  have hpos : 1 + (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Fact (i), second half: `ϑ(Σ_m) ≤ 2^m + 1` for all `m ≥ 1`, via an explicit orthonormal
representation whose Gram matrix is `I + (s+1)⁻¹ A(Σ_m)`. -/
theorem symplectic_theta_le {m : ℕ} (hm : 1 ≤ m) :
    lovaszTheta (symplecticGraph m) ≤ sympC m := by
  classical
  have : Nonempty (SymplecticVert m) := symplecticVert_nonempty hm
  let V := SymplecticVert m
  let s : ℝ := (2 : ℝ) ^ (m - 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ^ 2 = (4 : ℝ) ^ (m - 1) := by
    dsimp [s]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2m : (2 : ℝ) ^ m = 2 * s := by
    dsimp [s]; conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have h4m : (4 : ℝ) ^ m = 4 * s ^ 2 := by
    rw [hs2]; conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have hn : (Fintype.card V : ℝ) = 4 * s ^ 2 - 1 := by
    rw [card_symplecticVert, sympN, Nat.cast_sub (Nat.one_le_pow m 4 (by norm_num))]
    push_cast
    rw [h4m]
  let c_val : ℝ := 2 * s + 1
  have hc_pos : 0 < c_val := by dsimp [c_val]; positivity
  let A := sympComplAdjMat m
  let δ (x y : V) : ℝ := if x = y then 1 else 0
  have hδsum (x : V) (f : V → ℝ) : ∑ z : V, δ x z * f z = f x := by
    simp [δ]
  have hArow (x : V) : ∑ z : V, A x z = 2 * s ^ 2 := by
    rw [hs2]
    simpa [A] using sympComplAdjMat_row hm x
  have hAsq (x y : V) : ∑ z : V, A x z * A y z = s ^ 2 * δ x y + s ^ 2 := by
    have h := sympComplAdjMat_two_walks hm x y
    rw [← hs2] at h
    by_cases hxy : x = y
    · simp [A, δ, hxy] at h ⊢; linarith
    · simp [A, δ, hxy] at h ⊢; linarith
  have hAsym (x y : V) : A x y = A y x := by
    simp [A, sympComplAdjMat, symplecticForm_comm]
  -- Define Q x y := δ x y - A x y / s + 1 / c_val. Then Q^2 = 2 * Q!
  let Q (x y : V) : ℝ := δ x y - A x y / s + 1 / c_val
  have hQrow (x : V) : ∑ z : V, Q x z = 1 - 2 * s + (4 * s ^ 2 - 1) / c_val := by
    simp only [Q, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hArow]
    have hδ1 : ∑ z : V, δ x z = 1 := by simp [δ]
    rw [hδ1]
    field_simp [hs.ne', hc_pos.ne']
  have hQrow_zero (x : V) : ∑ z : V, Q x z = 0 := by
    rw [hQrow]
    dsimp [c_val]
    have hc' : 2 * s + 1 ≠ 0 := by positivity
    field_simp [hc']
    ring
  have hQsq (x y : V) : ∑ z : V, Q x z * Q y z = 2 * Q x y := by
    have hexp : ∀ z : V, Q x z * Q y z =
        δ x z * δ y z - δ x z * (A y z / s) - δ y z * (A x z / s) +
        (A x z * A y z) / s ^ 2 + (1 / c_val) * Q x z + (1 / c_val) * Q y z -
        1 / c_val ^ 2 := by
      intro z
      dsimp [Q]
      ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, hQrow_zero, mul_zero, add_zero, hδsum, hAsq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    rw [hAsym y x]
    have hδxy : δ y x = δ x y := by
      by_cases h : x = y
      · simp [δ, h]
      · simp [δ, h, Ne.symm h]
    rw [hδxy]
    dsimp [Q, c_val]
    have hc' : 2 * s + 1 ≠ 0 := by positivity
    field_simp [hs.ne', hc']
    ring
  -- Let B x y := sqrt(s / (2 * (s + 1))) * Q x y.
  let α : ℝ := Real.sqrt (s / (2 * (s + 1)))
  have hα_sq : α ^ 2 = s / (2 * (s + 1)) := Real.sq_sqrt (by positivity)
  let B (x y : V) : ℝ := α * Q x y
  let e := Fintype.equivFin V
  let u (x : V) : Fin (Fintype.card V + 1) → ℝ :=
    Fin.cons (Real.sqrt (1 / c_val)) (fun i => B x (e.symm i))
  let ch : Fin (Fintype.card V + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have hgram (x y : V) :
      ∑ i, u x i * u y i =
        1 / c_val + (s / (s + 1)) * Q x y := by
    dsimp [u]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← pow_two, Real.sq_sqrt (by positivity)]
    have he : (∑ i, B x (e.symm i) * B y (e.symm i)) = ∑ z : V, B x z * B y z :=
      e.symm.sum_comp (fun z => B x z * B y z)
    rw [he]
    have hB : ∑ z : V, B x z * B y z = α ^ 2 * ∑ z : V, Q x z * Q y z := by
      simp only [B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hB, hQsq, hα_sq]
    have hs1 : s + 1 ≠ 0 := by positivity
    field_simp [hs1]
  have hval_eq : (sympC m : ℝ) = c_val := by
    dsimp [sympC, c_val]
    push_cast
    rw [h2m]
  rw [hval_eq]
  refine csInf_le (lovaszTheta_set_bddBelow (symplecticGraph m)) ⟨_, u, ch, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    have hx := hgram x x
    have hAxx : A x x = 0 := by simp [A, sympComplAdjMat, symplecticForm_self]
    have hδxx : δ x x = 1 := by simp [δ]
    simp only [pow_two, hx, Q, hδxx, hAxx, zero_div, sub_zero]
    dsimp [c_val]
    field_simp [hc_pos.ne', (show s + 1 ≠ 0 by positivity)]
    ring
  · intro x y hne hna
    have hAxy : A x y = 1 := by
      have h1 : symplecticForm m x.1 y.1 = 1 :=
        (symplecticGraph_compl_adj_iff m x y).1 ⟨hne, hna⟩
      simp [A, sympComplAdjMat, h1]
    have hδxy : δ x y = 0 := by simp [δ, hne]
    rw [hgram x y]
    simp only [Q, hδxy, hAxy, zero_sub]
    dsimp [c_val]
    field_simp [hs.ne', hc_pos.ne', (show s + 1 ≠ 0 by positivity)]
    ring
  · simp [ch, Fin.sum_univ_succ]
  · intro x
    have hcx : ∑ i, ch i * u x i = Real.sqrt (1 / c_val) := by
      simp [ch, u, Fin.sum_univ_succ]
    rw [hcx, Real.sq_sqrt (by positivity)]
    refine ⟨(Real.sqrt_pos.2 (by positivity)).ne', ?_⟩
    rw [one_div, one_div, inv_inv]

/-- Fact (ii): `Θ(Σ_m) ≤ 2m + 1` via the rank-`(2m+1)` fitting matrix `1 + ω(u, v)` over `𝔽_2`. -/
theorem symplectic_capacity_le_b (m : ℕ) :
    shannonCapacity (symplecticGraph m) ≤ sympB m := by
  let K := Unit ⊕ (Fin m ⊕ Fin m)
  let L : Matrix (SymplecticVert m) K (ZMod 2) :=
    fun u => Sum.elim (fun _ => 1) (Sum.elim u.1.1 u.1.2)
  let R : Matrix K (SymplecticVert m) (ZMod 2) :=
    fun i v => Sum.elim (fun _ => 1) (Sum.elim v.1.2 v.1.1) i
  have hLR : ∀ u v : SymplecticVert m, (L * R) u v = 1 + symplecticForm m u.1 v.1 := by
    intro u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp [L, R, symplecticForm, Finset.sum_add_distrib]
  have hfit : MatrixFits (symplecticGraph m) (L * R) := by
    constructor
    · intro u
      rw [hLR, symplecticForm_self, add_zero]
      exact one_ne_zero
    · intro u v hne hna
      have h1 : symplecticForm m u.1 v.1 = 1 :=
        (symplecticGraph_compl_adj_iff m u v).1 ⟨hne, hna⟩
      rw [hLR, h1]
      decide
  have hcard : Fintype.card K = sympB m := by
    simp only [K, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, sympB]
    omega
  simpa only [hcard] using capacity_le_of_fitting_factor hfit

/-- Explicit `2m + 1` vectors in `𝔽_2^{2m}` with pairwise symplectic pairing `1`. -/
def symplecticCliqueVec (m : ℕ) : Unit ⊕ (Fin m ⊕ Fin m) → SymplecticVec m
  | Sum.inl () => (fun _ => 1, fun _ => 1)
  | Sum.inr (Sum.inl t) => (fun r => if r ≤ t then 1 else 0, fun r => if r < t then 1 else 0)
  | Sum.inr (Sum.inr t) => (fun r => if r < t then 1 else 0, fun r => if r ≤ t then 1 else 0)

lemma symplecticCliqueVec_ne_zero {m : ℕ} (hm : 1 ≤ m) (i : Unit ⊕ (Fin m ⊕ Fin m)) :
    symplecticCliqueVec m i ≠ 0 := by
  rcases i with ⟨⟩ | (t | t)
  · intro h
    exact one_ne_zero (congrFun (congrArg Prod.fst h) ⟨0, hm⟩)
  · intro h
    have h1 := congrFun (congrArg Prod.fst h) t
    simp [symplecticCliqueVec] at h1
  · intro h
    have h1 := congrFun (congrArg Prod.snd h) t
    simp [symplecticCliqueVec] at h1

lemma symplecticCliqueVec_pairing {m : ℕ} {i j : Unit ⊕ (Fin m ⊕ Fin m)} (hij : i ≠ j) :
    symplecticForm m (symplecticCliqueVec m i) (symplecticCliqueVec m j) = 1 := by
  have hsum_single (t : Fin m) :
      ∀ (f : Fin m → ZMod 2), (∀ r, f r = if r = t then 1 else 0) → ∑ r : Fin m, f r = 1 := by
    intro f hf
    simp [hf]
  rcases i with ⟨⟩ | (t | t) <;> rcases j with ⟨⟩ | (s | s)
  · exact (hij rfl).elim
  · refine hsum_single s _ fun r => ?_
    simp only [symplecticCliqueVec]
    by_cases hlt : r < s
    · have hle : r ≤ s := hlt.le
      simp [hlt, hle, hlt.ne, zmod2_add_self]
    · by_cases heq : r = s
      · subst heq; simp
      · have hle : ¬ r ≤ s := fun h => hlt (lt_of_le_of_ne h heq)
        simp [hlt, hle, heq]
  · refine hsum_single s _ fun r => ?_
    simp only [symplecticCliqueVec]
    by_cases hlt : r < s
    · have hle : r ≤ s := hlt.le
      simp [hlt, hle, hlt.ne, zmod2_add_self]
    · by_cases heq : r = s
      · subst heq; simp
      · have hle : ¬ r ≤ s := fun h => hlt (lt_of_le_of_ne h heq)
        simp [hlt, hle, heq]
  · rw [symplecticForm_comm]
    refine hsum_single t _ fun r => ?_
    simp only [symplecticCliqueVec]
    by_cases hlt : r < t
    · have hle : r ≤ t := hlt.le
      simp [hlt, hle, hlt.ne, zmod2_add_self]
    · by_cases heq : r = t
      · subst heq; simp
      · have hle : ¬ r ≤ t := fun h => hlt (lt_of_le_of_ne h heq)
        simp [hlt, hle, heq]
  · have hne : t ≠ s := fun h => hij (by rw [h])
    rcases lt_or_gt_of_ne hne with hts | hst
    · refine hsum_single t _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < t
      · have h1 : r ≤ t := hlt.le
        have h2 : r < s := hlt.trans hts
        have h3 : r ≤ s := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = t
        · subst heq; simp [hts, hts.le]
        · have h1 : ¬ r ≤ t := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
    · rw [symplecticForm_comm]
      refine hsum_single s _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < s
      · have h1 : r ≤ s := hlt.le
        have h2 : r < t := hlt.trans hst
        have h3 : r ≤ t := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = s
        · subst heq; simp [hst, hst.le]
        · have h1 : ¬ r ≤ s := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
  · rcases lt_trichotomy t s with hts | rfl | hst
    · refine hsum_single t _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < t
      · have h1 : r ≤ t := hlt.le
        have h2 : r < s := hlt.trans hts
        have h3 : r ≤ s := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = t
        · subst heq; simp [hts, hts.le]
        · have h1 : ¬ r ≤ t := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
    · refine hsum_single t _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < t
      · have h1 : r ≤ t := hlt.le
        simp [hlt, h1, hlt.ne, zmod2_add_self]
      · by_cases heq : r = t
        · subst heq; simp
        · have h1 : ¬ r ≤ t := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
    · refine hsum_single s _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < s
      · have h1 : r ≤ s := hlt.le
        have h2 : r < t := hlt.trans hst
        have h3 : r ≤ t := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = s
        · subst heq; simp [hst, hst.le]
        · have h1 : ¬ r ≤ s := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
  · rw [symplecticForm_comm]
    refine hsum_single t _ fun r => ?_
    simp only [symplecticCliqueVec]
    by_cases hlt : r < t
    · have hle : r ≤ t := hlt.le
      simp [hlt, hle, hlt.ne, zmod2_add_self]
    · by_cases heq : r = t
      · subst heq; simp
      · have hle : ¬ r ≤ t := fun h => hlt (lt_of_le_of_ne h heq)
        simp [hlt, hle, heq]
  · rw [symplecticForm_comm]
    rcases lt_trichotomy s t with hst | rfl | hts
    · refine hsum_single s _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < s
      · have h1 : r ≤ s := hlt.le
        have h2 : r < t := hlt.trans hst
        have h3 : r ≤ t := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = s
        · subst heq; simp [hst, hst.le]
        · have h1 : ¬ r ≤ s := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
    · refine hsum_single s _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < s
      · have h1 : r ≤ s := hlt.le
        simp [hlt, h1, hlt.ne, zmod2_add_self]
      · by_cases heq : r = s
        · subst heq; simp
        · have h1 : ¬ r ≤ s := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
    · refine hsum_single t _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < t
      · have h1 : r ≤ t := hlt.le
        have h2 : r < s := hlt.trans hts
        have h3 : r ≤ s := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = t
        · subst heq; simp [hts, hts.le]
        · have h1 : ¬ r ≤ t := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
  · have hne : t ≠ s := fun h => hij (by rw [h])
    rcases lt_or_gt_of_ne hne with hts | hst
    · refine hsum_single t _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < t
      · have h1 : r ≤ t := hlt.le
        have h2 : r < s := hlt.trans hts
        have h3 : r ≤ s := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = t
        · subst heq; simp [hts, hts.le]
        · have h1 : ¬ r ≤ t := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]
    · rw [symplecticForm_comm]
      refine hsum_single s _ fun r => ?_
      simp only [symplecticCliqueVec]
      by_cases hlt : r < s
      · have h1 : r ≤ s := hlt.le
        have h2 : r < t := hlt.trans hst
        have h3 : r ≤ t := h2.le
        simp [hlt, h1, h2, h3, hlt.ne, zmod2_add_self]
      · by_cases heq : r = s
        · subst heq; simp [hst, hst.le]
        · have h1 : ¬ r ≤ s := fun h => hlt (lt_of_le_of_ne h heq)
          simp [hlt, h1, heq]

/-- Fact (iii): `Σ_mᶜ` has a clique (equivalently, `Σ_m` has an independent set) of size `2m + 1`. -/
theorem symplectic_compl_clique {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : Finset (SymplecticVert m),
      C.card = sympB m ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (symplecticGraph m)ᶜ.Adj u v := by
  classical
  let f : Unit ⊕ (Fin m ⊕ Fin m) → SymplecticVert m :=
    fun i => ⟨symplecticCliqueVec m i, symplecticCliqueVec_ne_zero hm i⟩
  have hfinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have h1 := symplecticCliqueVec_pairing hij
    have h0 : symplecticForm m (f i).1 (f j).1 = 0 := by
      rw [h]; exact symplecticForm_self m _
    exact one_ne_zero (h1.symm.trans h0)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, sympB]
    omega
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h => huv (by rw [h])
    exact (symplecticGraph_compl_adj_iff m _ _).2 (symplecticCliqueVec_pairing hij)

/-- Fact (iii), independent set form: `2m + 1 ≤ α(Σ_m)`. -/
theorem symplectic_indep_ge_b {m : ℕ} (hm : 1 ≤ m) :
    sympB m ≤ indepNumber (symplecticGraph m) := by
  obtain ⟨C, hcard, hcl⟩ := symplectic_compl_clique hm
  rw [← hcard]
  refine card_le_indepNumber fun u hu v hv ha => ?_
  exact (hcl u hu v hv ha.1).2 ha

/-- Fact (iv), first half: `2^m - 1 ≤ α(Σ_mᶜ)` via the isotropic subspace `{(x, 0) | x ≠ 0}`. -/
theorem symplectic_compl_indep_ge_a (m : ℕ) :
    sympA m ≤ indepNumber (symplecticGraph m)ᶜ := by
  classical
  let Iso := { x : Fin m → ZMod 2 // x ≠ 0 }
  let f : Iso → SymplecticVert m :=
    fun x => ⟨(x.1, 0), fun h => x.2 (congrArg Prod.fst h)⟩
  have hfinj : Function.Injective f := fun x y h =>
    Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  have hcard : Fintype.card Iso = sympA m := by
    have h := Fintype.card_subtype_compl (fun x : Fin m → ZMod 2 => x = 0)
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_unique] at h
    exact h
  rw [← hcard, ← Finset.card_univ (α := Iso), ← Finset.card_image_of_injective _ hfinj]
  refine card_le_indepNumber fun u hu v hv ha => ?_
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
  have h1 := (symplecticGraph_compl_adj_iff m _ _).1 ha
  simp [f, symplecticForm] at h1

/-- Fact (iv), second half: `4^m - 1 ≤ α(Σ_mᶜ ⊠ Σ_m)` via the diagonal. -/
theorem symplectic_prod_indep_ge_n (m : ℕ) :
    sympN m ≤ indepNumber (strongProd (symplecticGraph m)ᶜ (symplecticGraph m)) := by
  classical
  let diag : SymplecticVert m → SymplecticVert m × SymplecticVert m := fun x => (x, x)
  have hdiag : Function.Injective diag := fun _ _ h => congrArg Prod.fst h
  rw [← card_symplecticVert m, ← Finset.card_univ, ← Finset.card_image_of_injective _ hdiag]
  refine card_le_indepNumber fun p hp q hq ha => ?_
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
  have huv : u ≠ v := fun h => ha.1 (by rw [h])
  have h1 := ha.2.1.resolve_left huv
  have h2 := ha.2.2.resolve_left huv
  exact h1.2 h2

/-- Exact individual capacity of `Σ_m`: `Θ(Σ_m) = 2m + 1`. -/
theorem symplectic_capacity_eq {m : ℕ} (hm : 1 ≤ m) :
    shannonCapacity (symplecticGraph m) = sympB m :=
  le_antisymm (symplectic_capacity_le_b m)
    ((Nat.cast_le.mpr (symplectic_indep_ge_b hm)).trans (le_shannonCapacity _))

/-- Exact individual capacity of `Σ_mᶜ`: `Θ(Σ_mᶜ) = 2^m - 1`. -/
theorem symplectic_compl_capacity_eq {m : ℕ} (hm : 1 ≤ m) :
    shannonCapacity (symplecticGraph m)ᶜ = sympA m :=
  le_antisymm ((shannonCapacity_le_lovaszTheta _).trans (symplectic_compl_theta_le hm))
    ((Nat.cast_le.mpr (symplectic_compl_indep_ge_a m)).trans (le_shannonCapacity _))

/-- Symplectic transvection `T_w(x) = x + ω(x, w) • w` on `𝔽_2^{2m}`. -/
def symplecticTransvectionVec {m : ℕ} (w x : SymplecticVec m) : SymplecticVec m :=
  x + symplecticForm m x w • w

lemma symplecticTransvectionVec_preserves {m : ℕ} (w x y : SymplecticVec m) :
    symplecticForm m (symplecticTransvectionVec w x) (symplecticTransvectionVec w y) =
      symplecticForm m x y := by
  simp only [symplecticTransvectionVec, symplecticForm_add_left, symplecticForm_add_right,
    symplecticForm_smul_left, symplecticForm_smul_right, symplecticForm_self, mul_zero, add_zero]
  rw [symplecticForm_comm m w y]
  have h0 : symplecticForm m x w * symplecticForm m y w +
      symplecticForm m x w * symplecticForm m y w = 0 := zmod2_add_self _
  calc symplecticForm m x y + symplecticForm m x w * symplecticForm m y w +
        symplecticForm m y w * symplecticForm m x w
      = symplecticForm m x y + (symplecticForm m x w * symplecticForm m y w +
        symplecticForm m x w * symplecticForm m y w) := by ring
    _ = symplecticForm m x y := by rw [h0, add_zero]

lemma symplecticTransvectionVec_involutive {m : ℕ} (w x : SymplecticVec m) :
    symplecticTransvectionVec w (symplecticTransvectionVec w x) = x := by
  simp only [symplecticTransvectionVec, symplecticForm_add_left, symplecticForm_smul_left,
    symplecticForm_self, mul_zero, add_zero, add_assoc]
  rw [symplecticVec_add_self, add_zero]

/-- Symplectic transvection as a graph automorphism of `Σ_mᶜ`. -/
def symplecticTransvection {m : ℕ} (w : SymplecticVec m) :
    (symplecticGraph m)ᶜ ≃g (symplecticGraph m)ᶜ := by
  have hne : ∀ x : SymplecticVert m, symplecticTransvectionVec w x.1 ≠ 0 := by
    intro x h0
    have h := congrArg (symplecticTransvectionVec w) h0
    rw [symplecticTransvectionVec_involutive] at h
    simp [symplecticTransvectionVec, symplecticForm_zero_left] at h
    exact x.2 h
  let f : SymplecticVert m → SymplecticVert m :=
    fun x => ⟨symplecticTransvectionVec w x.1, hne x⟩
  let e : SymplecticVert m ≃ SymplecticVert m :=
    ⟨f, f, fun x => Subtype.ext (symplecticTransvectionVec_involutive w x.1),
      fun x => Subtype.ext (symplecticTransvectionVec_involutive w x.1)⟩
  refine ⟨e, fun {x y} => ?_⟩
  simp only [symplecticGraph_compl_adj_iff]
  change symplecticForm m (symplecticTransvectionVec w x.1) (symplecticTransvectionVec w y.1) = 1 ↔ _
  rw [symplecticTransvectionVec_preserves]

/-- Vertex-transitivity of `Σ_mᶜ` for all `m ≥ 1` via at most two symplectic transvections. -/
theorem symplectic_compl_vertex_transitive {m : ℕ} (hm : 1 ≤ m) (u v : SymplecticVert m) :
    ∃ f : (symplecticGraph m)ᶜ ≃g (symplecticGraph m)ᶜ, f u = v := by
  by_cases huv : u = v
  · subst huv; exact ⟨SimpleGraph.Iso.refl, rfl⟩
  cases hpair : symplecticForm m u.1 v.1 |> zmod2_eq_zero_or_one with
  | inr h1 =>
    refine ⟨symplecticTransvection (u.1 + v.1), Subtype.ext ?_⟩
    change u.1 + symplecticForm m u.1 (u.1 + v.1) • (u.1 + v.1) = v.1
    rw [symplecticForm_add_right, symplecticForm_self, zero_add, h1, one_smul,
      ← add_assoc, symplecticVec_add_self, zero_add]
  | inl h0 =>
    have hpos : 0 < (Finset.univ.filter (fun w : SymplecticVert m =>
        symplecticForm m u.1 w.1 = 1 ∧ symplecticForm m v.1 w.1 = 1)).card := by
      rw [card_symplecticForm_pair_eq_one hm huv]
      positivity
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    let f₁ := symplecticTransvection (u.1 + z.1)
    let f₂ := symplecticTransvection (z.1 + v.1)
    refine ⟨f₁.trans f₂, Subtype.ext ?_⟩
    have hf₁ : f₁ u = z := Subtype.ext (by
      change u.1 + symplecticForm m u.1 (u.1 + z.1) • (u.1 + z.1) = z.1
      rw [symplecticForm_add_right, symplecticForm_self, zero_add, hz.1, one_smul,
        ← add_assoc, symplecticVec_add_self, zero_add])
    have hf₂ : f₂ z = v := Subtype.ext (by
      change z.1 + symplecticForm m z.1 (z.1 + v.1) • (z.1 + v.1) = v.1
      rw [symplecticForm_add_right, symplecticForm_self, zero_add, symplecticForm_comm, hz.2,
        one_smul, ← add_assoc, symplecticVec_add_self, zero_add])
    change (f₂ (f₁ u)).1 = v.1
    rw [hf₁, hf₂]

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
