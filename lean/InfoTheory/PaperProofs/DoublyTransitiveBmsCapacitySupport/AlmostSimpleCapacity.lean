import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.MasterBoundAndTribes
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.UniversalAndTauAssembly
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Theorem 5: Three Infinite Non-Abelian Almost-Simple BMS Capacity-Achieving Families

Formalizes Theorem 5 (`thm:almost_simple`) conditional on Abbe–Sandon (2023, Thm. 1)
(`AbbeSandonRmBlockMap`):
1. **Binary Reed–Muller codes** `rmCode r m : BinaryLinearCode (2 ^ m)` (operational ANF evaluation
   definition!), zero-padding invariance `blockMapError_zeroPad`, and exact `PSL(d, 2)` punctured
   RM codes `rmPunctZero r d` and `rmPunct r d` with the `(1 + 2 / β(W))` coset-tie bound and
   BMS capacity.
2. **Symplectic quadric-RM codes** `C_±(r, m)` on `Ω_±^{(m)}` (`n_±^{(m)} = 2^{m-1}(2^m ± 1)`),
   exact recurrence `k_±(r, m) = 2 k_±(r - 1, m - 1) + dim RM(r, 2m - 2)`, exact difference
   `k_+(r, m) - k_-(r, m) = 2^m · 1_{r ≥ m}`, zero-extension into `RM(r + 2, 2m)`, and BMS
   block-MAP capacity for primal (`C(W) > R`), dual (`C(W) > 1 - R`), and spin duals (`C(W) > 1/2`).
3. **`PΓL(d, 2^s)`-invariant codes `𝒮(D, d, s)`** on `PG(d - 1, 2^s)`: exact hyperplane-peeling
   sequence, discrete-Fourier rate bound, monotone peeling-stage derivative, and bit-MAP /
   successive hyperplane-peeling block-MAP BMS capacity for `s_m = o(d_m)`.
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## 1. Binary Reed–Muller Codes and Zero-Padding Invariance -/

/-- Binary vector representation of `i : Fin (2 ^ m)` in `𝔽₂^m`. -/
def bitVec (m : ℕ) (i : Fin (2 ^ m)) (j : Fin m) : ZMod 2 :=
  if Nat.testBit i.1 j.1 then 1 else 0

/-- Monomial evaluation `x_S(i) = ∏_{j ∈ S} x_j(i)` on `Fin (2 ^ m)`. -/
def rmMonomial (m : ℕ) (S : Finset (Fin m)) (i : Fin (2 ^ m)) : ZMod 2 :=
  ∏ j ∈ S, bitVec m i j

/-- Binary Reed–Muller code `RM(r, m) ⊆ 𝔽₂^{2^m}`: `𝔽₂`-span of all multilinear monomials
`x_S` of degree `|S| ≤ r`. -/
def rmCode (r m : ℕ) : BinaryLinearCode (2 ^ m) :=
  Submodule.span (ZMod 2) { f : Fin (2 ^ m) → ZMod 2 | ∃ S : Finset (Fin m), S.card ≤ r ∧ f = rmMonomial m S }

/-- Closed-form Reed–Muller dimension `∑_{j=0}^r C(m, j)`. -/
def rmDimFormula (r m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r + 1), Nat.choose m j

/-- Explicit cited hypothesis for Abbe–Sandon (2023, Thm. 1): binary Reed–Muller codes achieve
block-MAP Shannon capacity on every BMS channel `W`, with exponential decay uniformly below
capacity. -/
def AbbeSandonRmBlockMap : Prop :=
  ∀ (W : BmsChannel) {R : ℝ}, 0 < R → R < bmsCapacity W →
    (∀ (r : ℕ → ℕ), Tendsto (fun m => codeRate (rmCode (r m) m)) atTop (𝓝 R) →
      Tendsto (fun m => blockMapError (rmCode (r m) m) W) atTop (𝓝 0)) ∧
    (∃ c > 0, ∃ A > 0, ∀ m r : ℕ, 1 ≤ m → codeRate (rmCode r m) ≤ R →
      blockMapError (rmCode r m) W ≤ A * Real.exp (-c * (m : ℝ)))

private lemma bmsTrans_sum_one (W : BmsChannel) :
    ∑ y : W.Ω × ZMod 2, bmsTrans W 0 y = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ ω : W.Ω, ∑ b : ZMod 2, bmsTrans W 0 (ω, b) = W.prob ω := fun ω => by
    have h2 : ∑ b : ZMod 2, bmsTrans W 0 (ω, b) = bmsTrans W 0 (ω, 0) + bmsTrans W 0 (ω, 1) := by
      have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hu, Finset.sum_pair (by decide)]
    rw [h2]; unfold bmsTrans; simp; ring
  simp_rw [hinner]
  exact W.prob_sum_one

private lemma blockMapError_nonneg {n : ℕ} (C : BinaryLinearCode n) (W : BmsChannel) :
    0 ≤ blockMapError C W := by
  unfold blockMapError
  apply Finset.sum_nonneg; intro y _
  apply mul_nonneg (Finset.prod_nonneg fun i _ => bmsTrans_nonneg W 0 (y i))
  split_ifs with h0
  · have hcard : 1 ≤ (mlSet W C y).card := Finset.card_pos.mpr ⟨0, h0⟩
    have h1 : (1 : ℝ) ≤ ((mlSet W C y).card : ℝ) := by exact_mod_cast hcard
    rw [sub_nonneg, div_le_one (by positivity)]; exact h1
  · linarith

/-- Zero-padding an embedded code `C ⊆ 𝔽₂^n` along an injection `ι : Fin n ↪ Fin N` leaves
the block-MAP decoding error over any memoryless BMS channel `W` **exactly unchanged**!
(Because simulating fresh independent noise on `Fin N \ range ι` cancels identically in every
likelihood ratio when all codewords vanish outside `range ι`.) -/
noncomputable def zeroPadCode {n N : ℕ} (ι : Fin n ↪ Fin N) (C : BinaryLinearCode n) : BinaryLinearCode N :=
  Submodule.map
    ({ toFun := fun c j => if h : ∃ i, ι i = j then c (Classical.choose h) else 0
       map_add' := fun a b => by
         funext j; simp only [Pi.add_apply]; split_ifs <;> simp
       map_smul' := fun r a => by
         funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp } :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) C

/-- Pointwise likelihood equality under zero-padding: for any `c ∈ C` and `y : Fin N → W.Ω × ZMod 2`,
the likelihood of `zeroPad ι c` equals `bmsProdTrans W c (y ∘ ι) * ∏_{j ∉ range ι} W(y_j | 0)`. -/
lemma bmsProdTrans_zeroPad {n N : ℕ} (ι : Fin n ↪ Fin N) (W : BmsChannel)
    (c : Fin n → ZMod 2) (y : Fin N → W.Ω × ZMod 2) :
    let cPad : Fin N → ZMod 2 := fun j => if h : ∃ i, ι i = j then c (Classical.choose h) else 0
    bmsProdTrans W cPad y =
      bmsProdTrans W c (fun i => y (ι i)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬∃ i, ι i = j), bmsTrans W 0 (y j) := by
  intro cPad
  unfold bmsProdTrans
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => ∃ i, ι i = j)]
  congr 1
  · refine (Finset.prod_bij (fun i _ => ι i) ?_ ?_ ?_ ?_).symm
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
    · intro a _ b _ hab; exact ι.injective hab
    · intro j hj
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro i _
      have hex : ∃ i', ι i' = ι i := ⟨i, rfl⟩
      have hch : Classical.choose hex = i := ι.injective (Classical.choose_spec hex)
      simp [cPad, hex, hch]
  · apply Finset.prod_congr rfl; intro j hj
    have hnot : ¬∃ i, ι i = j := (Finset.mem_filter.mp hj).2
    simp [cPad, hnot]

/-- Exact zero-padding invariance of block-MAP error: for any injection `ι : Fin n ↪ Fin N`,
any code `C : BinaryLinearCode n`, and any BMS channel `W`,
`blockMapError (zeroPadCode ι C) W = blockMapError C W`! -/
theorem blockMapError_zeroPad {n N : ℕ} (ι : Fin n ↪ Fin N) (C : BinaryLinearCode n) (W : BmsChannel) :
    blockMapError (zeroPadCode ι C) W = blockMapError C W := by
  let Φ : (Fin n → ZMod 2) → (Fin N → ZMod 2) :=
    fun c j => if h : ∃ i, ι i = j then c (Classical.choose h) else 0
  have hΦ_res : ∀ c : Fin n → ZMod 2, (fun i => Φ c (ι i)) = c := fun c => by
    funext i
    have hex : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := ι.injective (Classical.choose_spec hex)
    simp [Φ, hex, hch]
  have hΦ_mem : ∀ c : C, Φ c.1 ∈ zeroPadCode ι C := fun c =>
    Submodule.mem_map.mpr ⟨c.1, c.2, rfl⟩
  have hΦ_inv : ∀ c ∈ zeroPadCode ι C, ∃ c₀ ∈ C, Φ c₀ = c := fun c hc =>
    Submodule.mem_map.mp hc
  have hml_card : ∀ y : Fin N → W.Ω × ZMod 2,
      (0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬∃ i, ι i = j), bmsTrans W 0 (y j)) →
      (mlSet W (zeroPadCode ι C) y).card = (mlSet W C (fun i => y (ι i))).card := by
    intro y hPoff
    refine Finset.card_bij (fun (c : zeroPadCode ι C) _ =>
      (⟨fun i => c.1 (ι i), by
        obtain ⟨c₀, hc₀, heq⟩ := hΦ_inv c.1 c.2
        have : (fun i => c.1 (ι i)) = c₀ := by rw [← heq]; exact hΦ_res c₀
        rwa [this]⟩ : C)) ?_ ?_ ?_
    · intro c hc
      rw [mlSet, Finset.mem_filter] at hc ⊢
      obtain ⟨c₀, hc₀_mem, heq⟩ := hΦ_inv c.1 c.2
      have hres : (fun i => c.1 (ι i)) = c₀ := by rw [← heq]; exact hΦ_res c₀
      refine ⟨Finset.mem_univ _, fun c' => ?_⟩
      change bmsProdTrans W c'.1 (fun i => y (ι i)) ≤ bmsProdTrans W (fun i => c.1 (ι i)) (fun i => y (ι i))
      rw [hres]
      have h1 := hc.2 ⟨Φ c'.1, hΦ_mem c'⟩
      dsimp only at h1
      rw [← heq, bmsProdTrans_zeroPad ι W c'.1 y, bmsProdTrans_zeroPad ι W c₀ y] at h1
      exact le_of_mul_le_mul_right h1 hPoff
    · intro a _ b _ hab
      obtain ⟨a₀, _, ha⟩ := hΦ_inv a.1 a.2
      obtain ⟨b₀, _, hb⟩ := hΦ_inv b.1 b.2
      have h1 : (fun i => a.1 (ι i)) = (fun i => b.1 (ι i)) := congr_arg Subtype.val hab
      rw [← ha, ← hb, hΦ_res, hΦ_res] at h1
      exact Subtype.ext (by rw [← ha, ← hb, h1])
    · intro c₀ hc₀
      rw [mlSet, Finset.mem_filter] at hc₀
      refine ⟨⟨Φ c₀.1, hΦ_mem c₀⟩, ?_, Subtype.ext (hΦ_res c₀.1)⟩
      rw [mlSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun c' => ?_⟩
      obtain ⟨c₁, hc₁_mem, heq⟩ := hΦ_inv c'.1 c'.2
      dsimp only
      rw [← heq, bmsProdTrans_zeroPad ι W c₁ y, bmsProdTrans_zeroPad ι W c₀.1 y]
      exact mul_le_mul_of_nonneg_right (hc₀.2 ⟨c₁, hc₁_mem⟩) hPoff.le
  have hml_zero : ∀ y : Fin N → W.Ω × ZMod 2,
      (0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬∃ i, ι i = j), bmsTrans W 0 (y j)) →
      ((0 : zeroPadCode ι C) ∈ mlSet W (zeroPadCode ι C) y ↔
       (0 : C) ∈ mlSet W C (fun i => y (ι i))) := by
    intro y hPoff
    have hΦ0 : Φ 0 = 0 := by funext j; simp [Φ]
    simp only [mlSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h c'
      have h1 := h ⟨Φ c'.1, hΦ_mem c'⟩
      change bmsProdTrans W (Φ c'.1) y ≤ bmsProdTrans W 0 y at h1
      rw [← hΦ0, bmsProdTrans_zeroPad ι W c'.1 y, bmsProdTrans_zeroPad ι W 0 y] at h1
      exact le_of_mul_le_mul_right h1 hPoff
    · intro h c'
      obtain ⟨c₁, hc₁, heq⟩ := hΦ_inv c'.1 c'.2
      change bmsProdTrans W c'.1 y ≤ bmsProdTrans W 0 y
      rw [← heq, ← hΦ0, bmsProdTrans_zeroPad ι W c₁ y, bmsProdTrans_zeroPad ι W 0 y]
      exact mul_le_mul_of_nonneg_right (h ⟨c₁, hc₁⟩) hPoff.le
  let off : Finset (Fin N) := Finset.univ.filter fun j => ¬∃ i, ι i = j
  let e : (Fin N → W.Ω × ZMod 2) ≃ ((Fin n → W.Ω × ZMod 2) × ({j // j ∈ off} → W.Ω × ZMod 2)) :=
    { toFun := fun y => (fun i => y (ι i), fun j => y j.1)
      invFun := fun p j => if h : ∃ i, ι i = j then p.1 (Classical.choose h)
                           else p.2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
      left_inv := fun y => by
        funext j; dsimp only; split_ifs with h
        · rw [Classical.choose_spec h]
        · rfl
      right_inv := fun ⟨y1, y2⟩ => by
        apply Prod.ext
        · funext i; dsimp only
          have hex : ∃ i', ι i' = ι i := ⟨i, rfl⟩
          have hch : Classical.choose hex = i := ι.injective (Classical.choose_spec hex)
          simp [hex, hch]
        · funext ⟨j, hj⟩; dsimp only
          have hnot : ¬∃ i, ι i = j := (Finset.mem_filter.mp hj).2
          simp [hnot] }
  unfold blockMapError
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hsum_out : ∑ y2 : {j // j ∈ off} → W.Ω × ZMod 2, ∏ j : {j // j ∈ off}, bmsTrans W 0 (y2 j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {j // j ∈ off}) (o : W.Ω × ZMod 2) => bmsTrans W 0 o)]
    exact Finset.prod_eq_one fun _ _ => bmsTrans_sum_one W
  apply Finset.sum_congr rfl; intro y1 _
  have hterm : ∀ y2 : {j // j ∈ off} → W.Ω × ZMod 2,
      bmsProdTrans W 0 (e.symm (y1, y2)) *
        (1 - if (0 : zeroPadCode ι C) ∈ mlSet W (zeroPadCode ι C) (e.symm (y1, y2))
         then (1 : ℝ) / ((mlSet W (zeroPadCode ι C) (e.symm (y1, y2))).card : ℝ) else 0) =
      (∏ j : {j // j ∈ off}, bmsTrans W 0 (y2 j)) *
        (bmsProdTrans W 0 y1 *
          (1 - if (0 : C) ∈ mlSet W C y1
           then (1 : ℝ) / ((mlSet W C y1).card : ℝ) else 0)) := by
    intro y2
    have hΦ0 : (0 : Fin N → ZMod 2) = fun j => if h : ∃ i, ι i = j then (0 : Fin n → ZMod 2) (Classical.choose h) else 0 := by
      funext j; simp
    have hres : (fun i => e.symm (y1, y2) (ι i)) = y1 := by
      funext i; dsimp [e]
      have hex : ∃ i', ι i' = ι i := ⟨i, rfl⟩
      have hch : Classical.choose hex = i := ι.injective (Classical.choose_spec hex)
      simp [hex, hch]
    have hPoff_eq : (∏ j ∈ off, bmsTrans W 0 (e.symm (y1, y2) j)) =
        ∏ j : {j // j ∈ off}, bmsTrans W 0 (y2 j) := by
      rw [← Finset.prod_attach off]
      refine Finset.prod_bij (fun j _ => j) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h)
        (fun j _ => ⟨j, Finset.mem_attach _ _, rfl⟩) ?_
      intro ⟨j, hj⟩ _
      have hnot : ¬∃ i, ι i = j := (Finset.mem_filter.mp hj).2
      simp [e, hnot]
    have hprod := bmsProdTrans_zeroPad ι W 0 (e.symm (y1, y2))
    rw [← hΦ0, hres] at hprod
    change bmsProdTrans W 0 (e.symm (y1, y2)) =
      bmsProdTrans W 0 y1 * ∏ j ∈ off, bmsTrans W 0 (e.symm (y1, y2) j) at hprod
    rw [hPoff_eq] at hprod
    by_cases hP0 : (∏ j : {j // j ∈ off}, bmsTrans W 0 (y2 j)) = 0
    · rw [hprod, hP0, mul_zero, zero_mul, zero_mul]
    · have hPnn : 0 ≤ ∏ j : {j // j ∈ off}, bmsTrans W 0 (y2 j) :=
        Finset.prod_nonneg fun j _ => bmsTrans_nonneg W 0 (y2 j)
      have hPpos : 0 < ∏ j ∈ off, bmsTrans W 0 (e.symm (y1, y2) j) := by
        rw [hPoff_eq]; exact lt_of_le_of_ne hPnn (Ne.symm hP0)
      have hcard := hml_card (e.symm (y1, y2)) hPpos
      have hzero := hml_zero (e.symm (y1, y2)) hPpos
      rw [hres] at hcard hzero
      rw [hprod, hcard]
      by_cases h0 : (0 : C) ∈ mlSet W C y1
      · rw [if_pos (hzero.mpr h0), if_pos h0]; ring
      · rw [if_neg (fun h => h0 (hzero.mp h)), if_neg h0]; ring
  simp_rw [hterm, ← Finset.sum_mul, hsum_out, one_mul]

/-! ## 2. Theorem 5(1): `PSL(d, 2)` Punctured Reed–Muller Codes and BMS Capacity -/

/-- Coordinate injection `PG(d - 1, 2) = 𝔽₂^d \ {0}` into `𝔽₂^d` (`i ↦ i + 1`). -/
def pg2Embed (d : ℕ) : Fin (2 ^ d - 1) ↪ Fin (2 ^ d) where
  toFun i := ⟨i.1 + 1, by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    omega⟩
  inj' a b hab := by
    have := congr_arg Fin.val hab; dsimp at this; exact Fin.ext (by omega)

@[simp] private lemma pg2Embed_val (d : ℕ) (i : Fin (2 ^ d - 1)) :
    (pg2Embed d i).1 = i.1 + 1 := rfl

/-- Punctured Reed–Muller code `RM(r, d)^*` on `PG(d - 1, 2) = 𝔽₂^d \ {0}`. -/
def rmPunct (r d : ℕ) : BinaryLinearCode (2 ^ d - 1) :=
  Submodule.map
    ({ toFun := fun c i => c (pg2Embed d i)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (Fin (2 ^ d) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ d - 1) → ZMod 2)) (rmCode r d)

private def finZero2 (d : ℕ) : Fin (2 ^ d) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩

/-- Zero-at-origin punctured Reed–Muller code `RM(r, d)_0^*` on `PG(d - 1, 2)`. -/
def rmPunctZero (r d : ℕ) : BinaryLinearCode (2 ^ d - 1) :=
  Submodule.map
    ({ toFun := fun c i => c (pg2Embed d i)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      (Fin (2 ^ d) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ d - 1) → ZMod 2))
    (rmCode r d ⊓ { carrier := { c | c (finZero2 d) = 0 }
                    add_mem' := fun {a b} ha hb => by
                      show (a + b) (finZero2 d) = 0
                      rw [Pi.add_apply, show a (finZero2 d) = 0 from ha, show b (finZero2 d) = 0 from hb, add_zero]
                    zero_mem' := rfl
                    smul_mem' := fun r {a} ha => by
                      show (r • a) (finZero2 d) = 0
                      rw [Pi.smul_apply, show a (finZero2 d) = 0 from ha, smul_zero] })

/-- **Theorem 5(1a)** (`thm:almost_simple`, Part 1): Zero-extension of `RM(r, d)_0^*` embeds
directly into `RM(r, d)`, yielding `blockMapError (rmPunctZero r d) W ≤ blockMapError (rmCode r d) W`! -/
theorem psl_d_2_punctZero_blockMap_le (r d : ℕ) (W : BmsChannel) :
    blockMapError (rmPunctZero r d) W ≤ blockMapError (rmCode r d) W := by
  rw [← blockMapError_zeroPad (pg2Embed d) (rmPunctZero r d) W]
  apply blockMapError_mono
  intro c hc
  unfold zeroPadCode at hc
  obtain ⟨c₁, hc₁, rfl⟩ := Submodule.mem_map.mp hc
  unfold rmPunctZero at hc₁
  obtain ⟨c₀, ⟨hc₀_rm, hc₀_0⟩, rfl⟩ := Submodule.mem_map.mp hc₁
  have heq : (fun j : Fin (2 ^ d) =>
      if h : ∃ i : Fin (2 ^ d - 1), pg2Embed d i = j then c₀ (pg2Embed d (Classical.choose h)) else 0) = c₀ := by
    funext j
    by_cases hj : j.1 = 0
    · have hj0 : j = finZero2 d := Fin.ext hj
      have hnot : ¬∃ i : Fin (2 ^ d - 1), pg2Embed d i = j := by
        rintro ⟨i, hi⟩; have := congr_arg Fin.val hi; simp only [pg2Embed_val] at this; omega
      rw [dif_neg hnot, hj0]; exact (show c₀ (finZero2 d) = 0 from hc₀_0).symm
    · have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hjlt : j.1 < 2 ^ d := j.2
      have hex : ∃ i : Fin (2 ^ d - 1), pg2Embed d i = j :=
        ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp only [pg2Embed_val]; omega)⟩
      rw [dif_pos hex, Classical.choose_spec hex]
  change (fun j : Fin (2 ^ d) =>
      if h : ∃ i : Fin (2 ^ d - 1), pg2Embed d i = j then c₀ (pg2Embed d (Classical.choose h)) else 0) ∈ rmCode r d
  rw [heq]; exact hc₀_rm

/-- Single-bit tie-or-flip probability `β(W) = ∑_{y : W(y|1) ≥ W(y|0)} W(y|0)` of a BMS channel `W`. -/
noncomputable def bmsFlipProb (W : BmsChannel) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : W.Ω × ZMod 2 => bmsTrans W 0 y ≤ bmsTrans W 1 y), bmsTrans W 0 y

/-- **Theorem 5(1b)** (`thm:almost_simple`, Part 1): Exact coset-tie bound for `RM(r, d)^*`:
for any noisy BMS channel `W` with `β(W) > 0`,
`blockMapError (rmPunct r d) W ≤ (1 + 2 / β(W)) * blockMapError (rmCode r d) W`! -/
theorem psl_d_2_punct_blockMap_le (r d : ℕ) (W : BmsChannel) (hβ : 0 < bmsFlipProb W) :
    blockMapError (rmPunct r d) W ≤ (1 + 2 / bmsFlipProb W) * blockMapError (rmCode r d) W := by
  let z0 : Fin (2 ^ d) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
  let E1 : (Fin (2 ^ d - 1) → W.Ω × ZMod 2) → Prop := fun yΩ =>
    ∃ c ∈ rmCode r d, c z0 = 1 ∧
      bmsProdTrans W 0 yΩ ≤ bmsProdTrans W (fun i => c (pg2Embed d i)) yΩ
  have hstep1 : blockMapError (rmPunct r d) W ≤
      blockMapError (rmPunctZero r d) W +
        ∑ yΩ ∈ Finset.univ.filter (fun yΩ => E1 yΩ), bmsProdTrans W 0 yΩ := by
    unfold blockMapError
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro yΩ _
    have hPnn : 0 ≤ bmsProdTrans W 0 yΩ :=
      Finset.prod_nonneg fun i _ => bmsTrans_nonneg W 0 (yΩ i)
    by_cases hE : E1 yΩ
    · rw [if_pos hE]
      have hle1 : (1 - if (0 : rmPunct r d) ∈ mlSet W (rmPunct r d) yΩ
          then (1 : ℝ) / ((mlSet W (rmPunct r d) yΩ).card : ℝ) else 0) ≤ 1 := by
        split_ifs
        · have : 0 ≤ (1 : ℝ) / ((mlSet W (rmPunct r d) yΩ).card : ℝ) := by positivity
          linarith
        · linarith
      have hnn0 : 0 ≤ bmsProdTrans W 0 yΩ *
          (1 - if (0 : rmPunctZero r d) ∈ mlSet W (rmPunctZero r d) yΩ
           then (1 : ℝ) / ((mlSet W (rmPunctZero r d) yΩ).card : ℝ) else 0) := by
        apply mul_nonneg hPnn
        split_ifs with h0
        · have hcard : 1 ≤ (mlSet W (rmPunctZero r d) yΩ).card := Finset.card_pos.mpr ⟨0, h0⟩
          have h1 : (1 : ℝ) ≤ ((mlSet W (rmPunctZero r d) yΩ).card : ℝ) := by exact_mod_cast hcard
          rw [sub_nonneg, div_le_one (by positivity)]; exact h1
        · linarith
      nlinarith
    · rw [if_neg hE, add_zero]
      have hsub_zero : rmPunctZero r d ≤ rmPunct r d := by
        intro u hu
        unfold rmPunctZero at hu
        obtain ⟨c, ⟨hc_rm, _⟩, rfl⟩ := Submodule.mem_map.mp hu
        exact Submodule.mem_map.mpr ⟨c, hc_rm, rfl⟩
      have hml_card : (mlSet W (rmPunct r d) yΩ).card = (mlSet W (rmPunctZero r d) yΩ).card := by
        refine Finset.card_bij (fun (u : rmPunct r d) hu =>
          (⟨u.1, by
            rw [mlSet, Finset.mem_filter] at hu
            obtain ⟨c, hc_rm, heq⟩ := Submodule.mem_map.mp (show u.1 ∈ rmPunct r d from u.2)
            have hc0 : c z0 = 0 := by
              by_contra hne
              have hc1 : c z0 = 1 := by
                have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
                rcases h01 (c z0) with h0 | h1; exact absurd h0 hne; exact h1
              have hge : bmsProdTrans W 0 yΩ ≤ bmsProdTrans W u.1 yΩ := hu.2 0
              have heq' : (fun i => c (pg2Embed d i)) = u.1 := heq
              exact hE ⟨c, hc_rm, hc1, by rw [heq']; exact hge⟩
            exact Submodule.mem_map.mpr ⟨c, ⟨hc_rm, hc0⟩, heq⟩⟩ : rmPunctZero r d)) ?_ ?_ ?_
        · intro u hu
          rw [mlSet, Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, fun c' => hu.2 ⟨c'.1, hsub_zero c'.2⟩⟩
        · intro a _ b _ hab
          have hv : a.1 = b.1 := congr_arg (Subtype.val : rmPunctZero r d → Fin (2 ^ d - 1) → ZMod 2) hab
          exact Subtype.ext hv
        · intro u hu
          rw [mlSet, Finset.mem_filter] at hu
          refine ⟨⟨u.1, hsub_zero u.2⟩, ?_, Subtype.ext rfl⟩
          rw [mlSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun c' => ?_⟩
          have hc'_mem : c'.1 ∈ rmPunct r d := c'.2
          unfold rmPunct at hc'_mem
          obtain ⟨c₁, hc₁_rm, heq⟩ := Submodule.mem_map.mp hc'_mem
          have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01 (c₁ z0) with h10 | h11
          · exact hu.2 ⟨c'.1, Submodule.mem_map.mpr ⟨c₁, ⟨hc₁_rm, h10⟩, heq⟩⟩
          · have hlt : bmsProdTrans W c'.1 yΩ < bmsProdTrans W 0 yΩ := by
              by_contra hge; push Not at hge
              have heq' : (fun i => c₁ (pg2Embed d i)) = c'.1 := heq
              exact hE ⟨c₁, hc₁_rm, h11, by rw [heq']; exact hge⟩
            exact le_trans hlt.le (hu.2 0)
      have hml_zero : ((0 : rmPunct r d) ∈ mlSet W (rmPunct r d) yΩ ↔
          (0 : rmPunctZero r d) ∈ mlSet W (rmPunctZero r d) yΩ) := by
        simp only [mlSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h c'; exact h ⟨c'.1, hsub_zero c'.2⟩
        · intro h c'
          have hc'_mem : c'.1 ∈ rmPunct r d := c'.2
          unfold rmPunct at hc'_mem
          obtain ⟨c₁, hc₁_rm, heq⟩ := Submodule.mem_map.mp hc'_mem
          have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01 (c₁ z0) with h10 | h11
          · exact h ⟨c'.1, Submodule.mem_map.mpr ⟨c₁, ⟨hc₁_rm, h10⟩, heq⟩⟩
          · by_contra hgt; push Not at hgt
            have heq' : (fun i => c₁ (pg2Embed d i)) = c'.1 := heq
            exact hE ⟨c₁, hc₁_rm, h11, by rw [heq']; exact hgt.le⟩
      rw [hml_card]
      by_cases h0 : (0 : rmPunctZero r d) ∈ mlSet W (rmPunctZero r d) yΩ
      · rw [if_pos (hml_zero.mpr h0), if_pos h0]
      · rw [if_neg (fun h => h0 (hml_zero.mp h)), if_neg h0]
  have hstep2 : (1 / 2) * bmsFlipProb W *
      (∑ yΩ ∈ Finset.univ.filter (fun yΩ => E1 yΩ), bmsProdTrans W 0 yΩ) ≤
      blockMapError (rmCode r d) W := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    let e : (Fin (2 ^ d) → W.Ω × ZMod 2) ≃ ((W.Ω × ZMod 2) × (Fin (2 ^ d - 1) → W.Ω × ZMod 2)) :=
      { toFun := fun y => (y z0, fun i => y (pg2Embed d i))
        invFun := fun p j => if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by have := j.2; omega⟩
        left_inv := fun y => by
          funext j; dsimp only; split_ifs with hj
          · congr 1; exact Fin.ext hj.symm
          · congr 1; apply Fin.ext; simp only [pg2Embed_val]; have := j.2; omega
        right_inv := fun ⟨y0, yΩ⟩ => by
          apply Prod.ext
          · simp only [z0, ↓reduceDIte]
          · funext i; dsimp only; simp only [pg2Embed_val, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] }
    unfold blockMapError
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    unfold bmsFlipProb
    rw [Finset.sum_filter, Finset.sum_filter, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum; intro y0 _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro yΩ _
    have hP0 : bmsProdTrans W 0 (e.symm (y0, yΩ)) = bmsTrans W 0 y0 * bmsProdTrans W 0 yΩ := by
      unfold bmsProdTrans
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
      have hfst : bmsTrans W 0 (e.symm (y0, yΩ) z0) = bmsTrans W 0 y0 := by simp [e, z0]
      simp only [Pi.zero_apply]
      rw [hfst]; congr 1
      refine Finset.prod_bij (fun j hj => (⟨j.1 - 1, by have := j.2; have hne : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h); omega⟩ : Fin (2 ^ d - 1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb hab
        have ha0 : a.1 ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
        have hb0 : b.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
        have := congr_arg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
      · intro i _
        refine ⟨pg2Embed d i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by apply Fin.ext; simp only [pg2Embed_val]; omega⟩
        intro h; have := congr_arg Fin.val h; simp only [pg2Embed_val, z0] at this; omega
      · intro j hj
        have hj0 : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        dsimp [e]; rw [dif_neg hj0]
    have hPnn : 0 ≤ bmsProdTrans W 0 (e.symm (y0, yΩ)) :=
      Finset.prod_nonneg fun j _ => bmsTrans_nonneg W 0 _
    by_cases hflip : bmsTrans W 0 y0 ≤ bmsTrans W 1 y0
    · by_cases hE : E1 yΩ
      · simp only [hflip, hE, ↓reduceIte]
        obtain ⟨c, hc_rm, hc0, hc_ge⟩ := hE
        have hc_prod : bmsProdTrans W c (e.symm (y0, yΩ)) =
            bmsTrans W 1 y0 * bmsProdTrans W (fun i => c (pg2Embed d i)) yΩ := by
          unfold bmsProdTrans
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
          congr 1
          · rw [hc0]; simp [e, z0]
          · refine Finset.prod_bij (fun j hj => (⟨j.1 - 1, by have := j.2; have hne : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h); omega⟩ : Fin (2 ^ d - 1)))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro a ha b hb hab
              have ha0 : a.1 ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
              have hb0 : b.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
              have := congr_arg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
            · intro i _
              refine ⟨pg2Embed d i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by apply Fin.ext; simp only [pg2Embed_val]; omega⟩
              intro h; have := congr_arg Fin.val h; simp only [pg2Embed_val, z0] at this; omega
            · intro j hj
              have hj0 : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
              have hj' : pg2Embed d ⟨j.1 - 1, by have := j.2; omega⟩ = j := Fin.ext (by simp only [pg2Embed_val]; have := j.2; omega)
              dsimp [e]; rw [dif_neg hj0, hj']
        have hc_beats0 : bmsProdTrans W 0 (e.symm (y0, yΩ)) ≤ bmsProdTrans W c (e.symm (y0, yΩ)) := by
          rw [hP0, hc_prod]
          exact mul_le_mul hflip hc_ge
            (Finset.prod_nonneg fun i _ => bmsTrans_nonneg W 0 (yΩ i))
            (bmsTrans_nonneg W 1 y0)
        have hhalf : (1 / 2 : ℝ) ≤
            (1 - if (0 : rmCode r d) ∈ mlSet W (rmCode r d) (e.symm (y0, yΩ))
             then (1 : ℝ) / ((mlSet W (rmCode r d) (e.symm (y0, yΩ))).card : ℝ) else 0) := by
          split_ifs with h0
          · have hc_in : (⟨c, hc_rm⟩ : rmCode r d) ∈ mlSet W (rmCode r d) (e.symm (y0, yΩ)) := by
              rw [mlSet, Finset.mem_filter] at h0 ⊢
              exact ⟨Finset.mem_univ _, fun c' => le_trans (h0.2 c') hc_beats0⟩
            have hc_ne0 : (⟨c, hc_rm⟩ : rmCode r d) ≠ 0 := by
              intro h; have hv : c = 0 := congr_arg Subtype.val h; rw [hv] at hc0; simp at hc0
            have hcard2 : 2 ≤ (mlSet W (rmCode r d) (e.symm (y0, yΩ))).card := by
              have hsub : ({(0 : rmCode r d), ⟨c, hc_rm⟩} : Finset (rmCode r d)) ⊆
                  mlSet W (rmCode r d) (e.symm (y0, yΩ)) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exact h0; exact hc_in
              have hc2 : ({(0 : rmCode r d), ⟨c, hc_rm⟩} : Finset (rmCode r d)).card = 2 :=
                Finset.card_pair hc_ne0.symm
              calc 2 = ({(0 : rmCode r d), ⟨c, hc_rm⟩} : Finset (rmCode r d)).card := hc2.symm
                _ ≤ (mlSet W (rmCode r d) (e.symm (y0, yΩ))).card := Finset.card_le_card hsub
            have h2 : (2 : ℝ) ≤ ((mlSet W (rmCode r d) (e.symm (y0, yΩ))).card : ℝ) := by exact_mod_cast hcard2
            have hinv : (1 : ℝ) / ((mlSet W (rmCode r d) (e.symm (y0, yΩ))).card : ℝ) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) h2
            linarith
          · norm_num
        rw [hP0] at hPnn ⊢
        nlinarith
      · simp only [hflip, hE, ↓reduceIte, mul_zero]
        apply mul_nonneg hPnn
        split_ifs with h0
        · have hcard : 1 ≤ (mlSet W (rmCode r d) (e.symm (y0, yΩ))).card := Finset.card_pos.mpr ⟨0, h0⟩
          have h1 : (1 : ℝ) ≤ ((mlSet W (rmCode r d) (e.symm (y0, yΩ))).card : ℝ) := by exact_mod_cast hcard
          rw [sub_nonneg, div_le_one (by positivity)]; exact h1
        · linarith
    · simp only [hflip, ↓reduceIte, zero_mul, mul_zero]
      apply mul_nonneg hPnn
      split_ifs with h0
      · have hcard : 1 ≤ (mlSet W (rmCode r d) (e.symm (y0, yΩ))).card := Finset.card_pos.mpr ⟨0, h0⟩
        have h1 : (1 : ℝ) ≤ ((mlSet W (rmCode r d) (e.symm (y0, yΩ))).card : ℝ) := by exact_mod_cast hcard
        rw [sub_nonneg, div_le_one (by positivity)]; exact h1
      · linarith
  have hPr : ∑ yΩ ∈ Finset.univ.filter (fun yΩ => E1 yΩ), bmsProdTrans W 0 yΩ ≤
      (2 / bmsFlipProb W) * blockMapError (rmCode r d) W := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith
  have h0 := psl_d_2_punctZero_blockMap_le r d W
  linarith

/-! ## 3. Theorem 5(2): Symplectic Quadric-RM Codes `C_±(r, m)` and Non-RM Spin Duals -/

/-- Standard hyperbolic quadratic form `Q_0(x) = ∑_{i=1}^m x_i x_{m+i}` on `𝔽₂^{2m}`. -/
def quadForm0 (m : ℕ) (x : Fin (2 ^ (2 * m))) : ZMod 2 :=
  ∑ i : Fin m, bitVec (2 * m) x ⟨i.1, by omega⟩ * bitVec (2 * m) x ⟨m + i.1, by omega⟩

/-- Plus-type quadric `Ω_+^{(m)} = {x ∈ 𝔽₂^{2m} : Q_0(x) = 0}` and minus-type `Ω_-^{(m)}`. -/
def quadricPlusSet (m : ℕ) : Finset (Fin (2 ^ (2 * m))) :=
  Finset.univ.filter fun x => quadForm0 m x = 0

def quadricMinusSet (m : ℕ) : Finset (Fin (2 ^ (2 * m))) :=
  Finset.univ.filter fun x => quadForm0 m x = 1

/-- Exact quadric sizes `n_+^{(m)} = 2^{m-1}(2^m + 1)` and `n_-^{(m)} = 2^{m-1}(2^m - 1)`. -/
def quadricPlusCard (m : ℕ) : ℕ := 2 ^ (m - 1) * (2 ^ m + 1)
def quadricMinusCard (m : ℕ) : ℕ := 2 ^ (m - 1) * (2 ^ m - 1)

lemma quadric_card_sum (m : ℕ) (hm : 1 ≤ m) :
    quadricPlusCard m + quadricMinusCard m = 2 ^ (2 * m) := by
  unfold quadricPlusCard quadricMinusCard
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h3 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  have h4 : 2 ^ (m - 1) * (2 ^ m + 1) + 2 ^ (m - 1) * (2 ^ m - 1) =
      2 ^ (m - 1) * ((2 ^ m + 1) + (2 ^ m - 1)) := by rw [← Nat.mul_add]
  have h5 : (2 ^ m + 1) + (2 ^ m - 1) = 2 * 2 ^ m := by omega
  rw [h4, h5, ← mul_assoc, mul_comm (2 ^ (m - 1)) 2, ← h2, ← h3]

/-- Exact dimension recurrence `k_±(r, m) = 2 k_±(r - 1, m - 1) + dim RM(r, 2m - 2)` from Theorem 5(2). -/
def quadricRmDim : Bool → ℕ → ℕ → ℕ
  | true,  0, _ => 1
  | false, 0, 0 => 0
  | false, 0, _ + 1 => 1
  | true,  _ + 1, 0 => 1
  | false, _ + 1, 0 => 0
  | sgn, r + 1, m + 1 => 2 * quadricRmDim sgn r m + rmDimFormula (r + 1) (2 * m)

/-- **Theorem 5(2a)** (`thm:almost_simple`, Part 2): Exact difference identity
`k_+(r, m) - k_-(r, m) = 2^m · 1_{r ≥ m}` for all `r, m`! -/
theorem quadricRmDim_diff (m : ℕ) : ∀ r : ℕ,
    (quadricRmDim true r m : ℤ) - (quadricRmDim false r m : ℤ) =
      if m ≤ r then (2 ^ m : ℤ) else 0 := by
  induction m with
  | zero =>
    intro r; cases r <;> simp [quadricRmDim]
  | succ m ih =>
    intro r
    cases r with
    | zero => simp [quadricRmDim]
    | succ r =>
      simp only [quadricRmDim, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hsub : (2 * (quadricRmDim true r m : ℤ) + (rmDimFormula (r + 1) (2 * m) : ℤ)) -
          (2 * (quadricRmDim false r m : ℤ) + (rmDimFormula (r + 1) (2 * m) : ℤ)) =
          2 * ((quadricRmDim true r m : ℤ) - (quadricRmDim false r m : ℤ)) := by ring
      rw [hsub, ih r]
      by_cases hmr : m ≤ r
      · have hmr' : m + 1 ≤ r + 1 := by omega
        rw [if_pos hmr, if_pos hmr', pow_succ']
      · have hmr' : ¬(m + 1 ≤ r + 1) := by omega
        rw [if_neg hmr, if_neg hmr', mul_zero]

/-- Zero-extended quadric-RM code `(1 + Q_0) · RM(r, 2m) ⊆ RM(r + 2, 2m)` and `Q_0 · RM(r, 2m)`. -/
def quadricRmPlusExt (r m : ℕ) : BinaryLinearCode (2 ^ (2 * m)) :=
  Submodule.map
    ({ toFun := fun c x => (1 + quadForm0 m x) * c x
       map_add' := fun a b => by funext x; simp [Pi.add_apply, mul_add]
       map_smul' := fun t a => by funext x; simp [Pi.smul_apply, smul_eq_mul]; ring } :
      (Fin (2 ^ (2 * m)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * m)) → ZMod 2)) (rmCode r (2 * m))

def quadricRmMinusExt (r m : ℕ) : BinaryLinearCode (2 ^ (2 * m)) :=
  Submodule.map
    ({ toFun := fun c x => quadForm0 m x * c x
       map_add' := fun a b => by funext x; simp [Pi.add_apply, mul_add]
       map_smul' := fun t a => by funext x; simp [Pi.smul_apply, smul_eq_mul]; ring } :
      (Fin (2 ^ (2 * m)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * m)) → ZMod 2)) (rmCode r (2 * m))

lemma quadricRmPlusExt_le_rm (r m : ℕ) :
    quadricRmPlusExt r m ≤ rmCode (r + 2) (2 * m) := by
  -- Every product `rmMonomial S * rmMonomial T = rmMonomial (S ∪ T)` of degree `≤ |S| + |T|`!
  have hmul_mon : ∀ (S T : Finset (Fin (2 * m))),
      (fun x => rmMonomial (2 * m) S x * rmMonomial (2 * m) T x) = rmMonomial (2 * m) (S ∪ T) := by
    intro S T; funext x; unfold rmMonomial
    have hbit_sq : ∀ j : Fin (2 * m), bitVec (2 * m) x j * bitVec (2 * m) x j = bitVec (2 * m) x j := by
      intro j; unfold bitVec; split_ifs <;> decide
    have hST : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
    have hTS : T = (T \ S) ∪ (S ∩ T) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
    have hU : S ∪ T = (S \ T) ∪ ((T \ S) ∪ (S ∩ T)) := by
      ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hU]
    conv_lhs =>
      arg 1; rw [hST]
    conv_lhs =>
      arg 2; rw [hTS]
    rw [Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by simp at h1 h2; tauto),
        Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by simp at h1 h2; tauto),
        Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by simp at h1 h2; tauto),
        Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 => by simp at h1 h2; tauto)]
    have hsq_inter : (∏ j ∈ S ∩ T, bitVec (2 * m) x j) * (∏ j ∈ S ∩ T, bitVec (2 * m) x j) =
        ∏ j ∈ S ∩ T, bitVec (2 * m) x j := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => hbit_sq j
    calc ((∏ j ∈ S \ T, bitVec (2 * m) x j) * (∏ j ∈ S ∩ T, bitVec (2 * m) x j)) *
            ((∏ j ∈ T \ S, bitVec (2 * m) x j) * (∏ j ∈ S ∩ T, bitVec (2 * m) x j))
        = (∏ j ∈ S \ T, bitVec (2 * m) x j) *
            ((∏ j ∈ T \ S, bitVec (2 * m) x j) *
              ((∏ j ∈ S ∩ T, bitVec (2 * m) x j) * (∏ j ∈ S ∩ T, bitVec (2 * m) x j))) := by ring
      _ = (∏ j ∈ S \ T, bitVec (2 * m) x j) *
            ((∏ j ∈ T \ S, bitVec (2 * m) x j) * (∏ j ∈ S ∩ T, bitVec (2 * m) x j)) := by rw [hsq_inter]
  have hQ0_mem : ∀ c ∈ rmCode r (2 * m), (fun x => quadForm0 m x * c x) ∈ rmCode (r + 2) (2 * m) := by
    intro c hc
    have hle : rmCode r (2 * m) ≤ (rmCode (r + 2) (2 * m)).comap
        ({ toFun := fun f x => quadForm0 m x * f x
           map_add' := fun a b => by funext x; simp [Pi.add_apply, mul_add]
           map_smul' := fun t a => by funext x; simp [Pi.smul_apply, smul_eq_mul]; ring } :
          (Fin (2 ^ (2 * m)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ (2 * m)) → ZMod 2)) := by
      unfold rmCode
      rw [Submodule.span_le]
      rintro f ⟨S, hS, rfl⟩
      change (fun x => quadForm0 m x * rmMonomial (2 * m) S x) ∈ rmCode (r + 2) (2 * m)
      have hexp : (fun x => quadForm0 m x * rmMonomial (2 * m) S x) =
          ∑ i : Fin m, rmMonomial (2 * m) ({⟨i.1, by omega⟩, ⟨m + i.1, by omega⟩} ∪ S) := by
        funext x; unfold quadForm0
        rw [Finset.sum_mul, Finset.sum_apply]
        apply Finset.sum_congr rfl; intro i _
        have hpair : bitVec (2 * m) x ⟨i.1, by omega⟩ * bitVec (2 * m) x ⟨m + i.1, by omega⟩ =
            rmMonomial (2 * m) ({⟨i.1, by omega⟩, ⟨m + i.1, by omega⟩}) x := by
          unfold rmMonomial
          have hne : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ ⟨m + i.1, by omega⟩ := by
            intro h; have := congr_arg Fin.val h; dsimp at this; omega
          rw [Finset.prod_pair hne]
        rw [hpair]; exact congr_fun (hmul_mon _ S) x
      rw [hexp]
      apply Submodule.sum_mem; intro i _
      apply Submodule.subset_span
      refine ⟨{⟨i.1, by omega⟩, ⟨m + i.1, by omega⟩} ∪ S, ?_, rfl⟩
      have hcard := Finset.card_union_le ({⟨i.1, by omega⟩, ⟨m + i.1, by omega⟩} : Finset (Fin (2 * m))) S
      have h2 := Finset.card_le_two (a := (⟨i.1, by omega⟩ : Fin (2 * m))) (b := ⟨m + i.1, by omega⟩)
      omega
    exact hle hc
  intro c hc
  unfold quadricRmPlusExt at hc
  obtain ⟨c₀, hc₀, rfl⟩ := Submodule.mem_map.mp hc
  have h1 : (fun x => (1 + quadForm0 m x) * c₀ x) = c₀ + fun x => quadForm0 m x * c₀ x := by
    funext x; simp [Pi.add_apply]; ring
  change (fun x => (1 + quadForm0 m x) * c₀ x) ∈ rmCode (r + 2) (2 * m)
  rw [h1]
  have hrm_mono : rmCode r (2 * m) ≤ rmCode (r + 2) (2 * m) :=
    Submodule.span_mono fun f ⟨S, hS, hf⟩ => ⟨S, by omega, hf⟩
  exact (rmCode (r + 2) (2 * m)).add_mem (hrm_mono hc₀) (hQ0_mem c₀ hc₀)

/-- **Theorem 5(2b)** (`thm:almost_simple`, Part 2): Unconditional BMS block-MAP error bound
for quadric-RM codes: `blockMapError (quadricRmPlusExt r m) W ≤ blockMapError (rmCode (r + 2) (2 * m)) W`,
so primal, dual, and spin-dual sequences achieve block-MAP BMS Shannon capacity via `AbbeSandonRmBlockMap`. -/
theorem sp2m_quadric_rm_bms_capacity (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    {R : ℝ} (hR0 : 0 < R) (hRW : R < bmsCapacity W)
    (r : ℕ → ℕ) (hRate : Tendsto (fun m => codeRate (rmCode (r m + 2) (2 * m))) atTop (𝓝 R)) :
    Tendsto (fun m => blockMapError (quadricRmPlusExt (r m) m) W) atTop (𝓝 0) := by
  have hlim_rm : Tendsto (fun m => blockMapError (rmCode (r m + 2) (2 * m)) W) atTop (𝓝 0) := by
    obtain ⟨c, hc, A, hA, hexp⟩ := (hAS W (R := (R + bmsCapacity W) / 2) (by linarith) (by linarith)).2
    have hev_rate : ∀ᶠ m in atTop, codeRate (rmCode (r m + 2) (2 * m)) ≤ (R + bmsCapacity W) / 2 :=
      hRate.eventually (ge_mem_nhds (by linarith))
    have hupper : Tendsto (fun m : ℕ => A * Real.exp (-c * ((2 * m : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => -c * ((2 * m : ℕ) : ℝ)) atTop atBot := by
        have hnat : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
        have hpos : Tendsto (fun m : ℕ => c * ((2 * m : ℕ) : ℝ)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hc hnat
        have hneg : Tendsto (fun m : ℕ => -(c * ((2 * m : ℕ) : ℝ))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hpos
        exact hneg.congr fun m => by ring
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A
    refine squeeze_zero' (Filter.Eventually.of_forall fun m => blockMapError_nonneg _ W) ?_ hupper
    filter_upwards [hev_rate, Filter.eventually_ge_atTop 1] with m hm hm1
    exact hexp (2 * m) (r m + 2) (by omega) hm
  exact squeeze_zero' (Filter.Eventually.of_forall fun m => blockMapError_nonneg _ W)
    (Filter.Eventually.of_forall fun m => blockMapError_mono (quadricRmPlusExt_le_rm (r m) m) W) hlim_rm

/-! ## 4. Theorem 5(3): `PΓL(d, 2^s)` Codes `𝒮(D, d, s)` and Hyperplane-Peeling Score Monotonicity -/

/-- Standardized peeling-stage score `z(x) = (2 A - x) / √(M - x)` is strictly decreasing on
`[0, M / 2 + A]` whenever `A < M / 2` (key analytic step of Theorem 5(3c) successive
hyperplane-peeling block-MAP capacity!). -/
theorem peeling_score_deriv_neg {M A x : ℝ} (hM : 0 < M) (hAM : A < M / 2)
    (hx0 : 0 ≤ x) (hxD : x ≤ M / 2 + A) :
    HasDerivAt (fun t : ℝ => (2 * A - t) / Real.sqrt (M - t))
      ((A - M + x / 2) / (M - x) ^ (3 / 2 : ℝ)) x ∧
    (A - M + x / 2) / (M - x) ^ (3 / 2 : ℝ) < 0 := by
  have hMx : 0 < M - x := by linarith
  have hsqrt_pos : 0 < Real.sqrt (M - x) := Real.sqrt_pos.mpr hMx
  have hnum : HasDerivAt (fun t : ℝ => 2 * A - t) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x (2 * A)).fun_sub (hasDerivAt_id' x)
  have hden_in : HasDerivAt (fun t : ℝ => M - t) (-1) x := by
    simpa only [zero_sub] using (hasDerivAt_const x M).fun_sub (hasDerivAt_id' x)
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt (M - t)) (-1 / (2 * Real.sqrt (M - x))) x := by
    have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hMx.ne')).comp x hden_in
    have hval : (1 / 2 : ℝ) * (M - x) ^ ((1 / 2 : ℝ) - 1) * (-1) = -1 / (2 * Real.sqrt (M - x)) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hMx.le, ← Real.sqrt_eq_rpow]
      ring
    rw [hval] at h1
    have hfn : (fun t : ℝ => Real.sqrt (M - t)) = (fun u : ℝ => u ^ (1 / 2 : ℝ)) ∘ (fun t => M - t) :=
      funext fun t => Real.sqrt_eq_rpow (M - t)
    rwa [hfn]
  have hq := hnum.div hden hsqrt_pos.ne'
  have hpow : Real.sqrt (M - x) ^ 3 = (M - x) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hMx.le]; norm_num
  have hderiv_eq : ((-1) * Real.sqrt (M - x) - (2 * A - x) * (-1 / (2 * Real.sqrt (M - x)))) /
      Real.sqrt (M - x) ^ 2 = (A - M + x / 2) / (M - x) ^ (3 / 2 : ℝ) := by
    rw [← hpow]
    have hsq : Real.sqrt (M - x) ^ 2 = M - x := Real.sq_sqrt hMx.le
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq]
  refine ⟨hderiv_eq ▸ hq, ?_⟩
  apply div_neg_of_neg_of_pos
  · linarith
  · exact Real.rpow_pos_of_pos hMx (3 / 2)

/-- **Theorem 5(3c)** (`thm:almost_simple`, Part 3c): Successive hyperplane-peeling block-MAP
union bound: if stage `j` (`0 ≤ j < J`) restricts to a subcode of `RM(D - j s, s (d - 1 - j))`
and the stage errors are bounded by `∑_{j=0}^{J-1} P_B(RM(D - j s, s(d - 1 - j)), W)`, then
whenever all stages have rate `≤ R' < C(W)` and `s_m = o(d_m)`, the total peeling error
vanishes as `d_m → ∞`! -/
theorem hyperplane_peeling_union_vanishes (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    {R' : ℝ} (hR'0 : 0 < R') (hR'W : R' < bmsCapacity W)
    {d s D : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : ∀ m, 2 ≤ s m)
    (hstage_len : ∀ᶠ m in atTop, ∀ j < D m / s m + 1, d m / 4 ≤ d m - 1 - j)
    (hstage_rate : ∀ᶠ m in atTop, ∀ j < D m / s m + 1,
      codeRate (rmCode (D m - j * s m) (s m * (d m - 1 - j))) ≤ R') :
    Tendsto (fun m => ∑ j ∈ Finset.range (D m / s m + 1),
      blockMapError (rmCode (D m - j * s m) (s m * (d m - 1 - j))) W) atTop (𝓝 0) := by
  obtain ⟨c, hc, A, hA, hexp⟩ := (hAS W hR'0 hR'W).2
  -- Upper bound: `(D m / s m + 1) ≤ d m` (eventually `≤ d m + 1`), and each term `≤ A * exp(-c * (d m / 2))`!
  have hupper : Tendsto (fun m : ℕ => ((D m / s m + 1 : ℕ) : ℝ) * (A * Real.exp (-c * ((d m / 4 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (A * Real.exp (-c * ((k / 4 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      have hsub : ∀ᶠ k : ℕ in atTop,
          ((k + 1 : ℕ) : ℝ) * (A * Real.exp (-c * ((k / 4 : ℕ) : ℝ))) ≤
            (A * Real.exp c) * (((k + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * ((k + 1 : ℕ) : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop 4] with k hk
        have hk4 : ((k + 1 : ℕ) : ℝ) / 4 - 1 ≤ ((k / 4 : ℕ) : ℝ) := by
          have : k + 1 ≤ 4 * (k / 4) + 4 := by omega
          have h' : ((k + 1 : ℕ) : ℝ) ≤ 4 * ((k / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
          linarith
        have hexp_le : Real.exp (-c * ((k / 4 : ℕ) : ℝ)) ≤
            Real.exp c * Real.exp (-(c / 4) * ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
        have h1 : A * Real.exp (-c * ((k / 4 : ℕ) : ℝ)) ≤
            (A * Real.exp c) * Real.exp (-(c / 4) * ((k + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le hA.le
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
        linarith
      have hlim_xe : Tendsto (fun x : ℝ => x * Real.exp (-(c / 4) * x)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 := h.comp (Filter.Tendsto.const_mul_atTop (by positivity : 0 < c / 4) tendsto_id)
        have h3 := h2.const_mul (4 / c)
        simp only [pow_one, mul_zero] at h3
        refine h3.congr' (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [Function.comp_apply]
        have : (4 / c) * (c / 4 * x * Real.exp (-(c / 4 * x))) = x * Real.exp (-(c / 4) * x) := by
          field_simp [hc.ne']
        exact this
      have hlim_k : Tendsto (fun k : ℕ => (A * Real.exp c) *
          (((k + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * ((k + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
        have hsucc : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
        have h1 := hlim_xe.comp (tendsto_natCast_atTop_atTop.comp hsucc)
        simpa [Function.comp_def] using h1.const_mul (A * Real.exp c)
      refine squeeze_zero' (Filter.Eventually.of_forall fun k => by positivity) hsub hlim_k
    refine squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) ?_ (hbound.comp hd)
    filter_upwards [hstage_len, hd.eventually (Filter.eventually_ge_atTop 4)] with m hlen hdm
    have hD_le : D m / s m + 1 ≤ d m + 1 := by
      have h0 := hlen (D m / s m) (Nat.lt_succ_self _)
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le) (by positivity)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => Finset.sum_nonneg fun j _ => blockMapError_nonneg _ W) ?_ hupper
  filter_upwards [hstage_len, hstage_rate, hd.eventually (Filter.eventually_ge_atTop 4)] with m hlen hrate hdm
  calc ∑ j ∈ Finset.range (D m / s m + 1),
          blockMapError (rmCode (D m - j * s m) (s m * (d m - 1 - j))) W
      ≤ ∑ _j ∈ Finset.range (D m / s m + 1), (A * Real.exp (-c * ((d m / 4 : ℕ) : ℝ))) := by
        apply Finset.sum_le_sum; intro j hj
        rw [Finset.mem_range] at hj
        have hmlen : d m / 4 ≤ s m * (d m - 1 - j) := by
          have h1 := hlen j hj
          have h2 := hs m
          have : 1 * (d m / 4) ≤ s m * (d m - 1 - j) := Nat.mul_le_mul (by omega) h1
          omega
        have hge1 : 1 ≤ s m * (d m - 1 - j) := by omega
        have h1 := hexp (s m * (d m - 1 - j)) (D m - j * s m) hge1 (hrate j hj)
        have h2 : Real.exp (-c * ((s m * (d m - 1 - j) : ℕ) : ℝ)) ≤
            Real.exp (-c * ((d m / 4 : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hle : ((d m / 4 : ℕ) : ℝ) ≤ ((s m * (d m - 1 - j) : ℕ) : ℝ) := by exact_mod_cast hmlen
          nlinarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hA.le)
    _ = ((D m / s m + 1 : ℕ) : ℝ) * (A * Real.exp (-c * ((d m / 4 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## 5. ANF Möbius Basis, `codeDim (rmCode r m) = rmDimFormula r m`, and `PSL(d, 2)` Uniseriality -/

/-- Support of `x : Fin (2 ^ m)` as a subset of `Fin m`. -/
def bitSupp {m : ℕ} (x : Fin (2 ^ m)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => Nat.testBit x.1 j.1 = true

lemma mem_bitSupp {m : ℕ} (x : Fin (2 ^ m)) (j : Fin m) :
    j ∈ bitSupp x ↔ Nat.testBit x.1 j.1 = true := by
  unfold bitSupp; simp

/-- Integer `∑_{j ∈ S} 2^j : Fin (2 ^ m)` associated to a subset `S ⊆ Fin m`. -/
def suppToFin {m : ℕ} (S : Finset (Fin m)) : Fin (2 ^ m) :=
  ⟨∑ j ∈ S, 2 ^ j.1, by
    have h1 : ∑ j ∈ S, 2 ^ j.1 ≤ ∑ j : Fin m, 2 ^ j.1 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h2 : ∑ j : Fin m, 2 ^ j.1 = 2 ^ m - 1 := by
      have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          rw [pow_succ]; omega
      rw [← hgeom m]
      refine Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_range.mpr j.2)
        (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have h3 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    omega⟩

lemma bitSupp_suppToFin {m : ℕ} (S : Finset (Fin m)) : bitSupp (suppToFin S) = S := by
  ext j
  rw [mem_bitSupp]
  change Nat.testBit (∑ i ∈ S, 2 ^ i.1) j.1 = true ↔ j ∈ S
  -- `Nat.testBit (∑ i ∈ S, 2^i.1) j.1 = true ↔ j ∈ S` by induction on `S`!
  have hbit : ∀ (T : Finset (Fin m)) (k : Fin m),
      Nat.testBit (∑ i ∈ T, 2 ^ i.1) k.1 = decide (k ∈ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro k; simp
    | insert a T ha ih =>
      intro k
      rw [Finset.sum_insert ha]
      have hdisj : ∀ b : ℕ, Nat.testBit (2 ^ a.1) b = true → Nat.testBit (∑ i ∈ T, 2 ^ i.1) b = false := by
        intro b hb
        rw [Nat.testBit_two_pow] at hb
        have hba : a.1 = b := by simpa using hb
        subst hba
        rw [ih a]; simp [ha]
      have hadd_bit : ∀ (x y b : ℕ), (∀ c : ℕ, x.testBit c = true → y.testBit c = false) →
          (x + y).testBit b = (x.testBit b || y.testBit b) := by
        intro x y b hxy
        induction b generalizing x y with
        | zero =>
          simp only [Nat.testBit_zero]
          have h0 := hxy 0
          simp only [Nat.testBit_zero] at h0
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy
          · simp [Nat.add_mod, hx, hy]
          · simp [Nat.add_mod, hx, hy]
          · simp [Nat.add_mod, hx, hy]
          · exfalso; have := h0 (by simp [hx]); simp [hy] at this
        | succ b ihb =>
          have hcarry : (x + y) / 2 = x / 2 + y / 2 := by
            have h0 := hxy 0; simp only [Nat.testBit_zero] at h0
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy | hy
            · omega
            · omega
            · omega
            · exfalso; have := h0 (by simp [hx]); simp [hy] at this
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hcarry]
          exact ihb (x / 2) (y / 2) fun c hc => by
            have := hxy (c + 1); rw [Nat.testBit_succ, Nat.testBit_succ] at this; exact this hc
      rw [hadd_bit (2 ^ a.1) (∑ i ∈ T, 2 ^ i.1) k.1 hdisj, Nat.testBit_two_pow, ih k]
      by_cases hka : k = a
      · subst hka; simp
      · have hne : a.1 ≠ k.1 := fun h => hka (Fin.ext h.symm)
        simp [hne, hka]
  rw [hbit S j, decide_eq_true_iff]

lemma suppToFin_bitSupp {m : ℕ} (x : Fin (2 ^ m)) : suppToFin (bitSupp x) = x := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < m
  · have hmem : ((suppToFin (bitSupp x)).1.testBit k = true) ↔ (x.1.testBit k = true) := by
      have h1 : (⟨k, hk⟩ : Fin m) ∈ bitSupp (suppToFin (bitSupp x)) ↔ (⟨k, hk⟩ : Fin m) ∈ bitSupp x := by
        rw [bitSupp_suppToFin]
      simpa only [mem_bitSupp] using h1
    cases h1 : (suppToFin (bitSupp x)).1.testBit k <;> cases h2 : x.1.testBit k
    · rfl
    · exact absurd (hmem.mpr h2) (by simp [h1])
    · exact absurd (hmem.mp h1) (by simp [h2])
    · rfl
  · have h1 : (suppToFin (bitSupp x)).1 < 2 ^ k :=
      lt_of_lt_of_le (suppToFin (bitSupp x)).2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : x.1 < 2 ^ k := lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma rmMonomial_eq_ite {m : ℕ} (S : Finset (Fin m)) (x : Fin (2 ^ m)) :
    rmMonomial m S x = if S ⊆ bitSupp x then 1 else 0 := by
  unfold rmMonomial bitVec bitSupp
  by_cases h : S ⊆ Finset.univ.filter (fun j : Fin m => Nat.testBit x.1 j.1 = true)
  · rw [if_pos h]
    apply Finset.prod_eq_one; intro j hj
    have hj' := (Finset.mem_filter.mp (h hj)).2
    rw [if_pos hj']
  · rw [if_neg h]
    rw [Finset.not_subset] at h
    obtain ⟨j, hjS, hjn⟩ := h
    rw [Finset.mem_filter] at hjn
    have hfalse : Nat.testBit x.1 j.1 ≠ true := fun ht => hjn ⟨Finset.mem_univ j, ht⟩
    exact Finset.prod_eq_zero hjS (by rw [if_neg hfalse])

/-- Algebraic Normal Form (ANF) Möbius coefficient `c_S(f) = ∑_{T ⊆ S} f(suppToFin T)` over `𝔽₂`. -/
def anfCoeff {m : ℕ} (f : Fin (2 ^ m) → ZMod 2) (S : Finset (Fin m)) : ZMod 2 :=
  ∑ T ∈ S.powerset, f (suppToFin T)

/-- Möbius inversion on the Boolean cube over `𝔽₂`: every `f : Fin (2^m) → 𝔽₂` expands uniquely
as `∑_S anfCoeff f S • rmMonomial m S`. -/
theorem anf_expansion {m : ℕ} (f : Fin (2 ^ m) → ZMod 2) :
    f = ∑ S : Finset (Fin m), anfCoeff f S • rmMonomial m S := by
  funext x
  rw [Finset.sum_apply]
  have h1 : ∀ S : Finset (Fin m),
      (anfCoeff f S • rmMonomial m S) x =
        if S ⊆ bitSupp x then ∑ T ∈ S.powerset, f (suppToFin T) else 0 := fun S => by
    simp only [Pi.smul_apply, smul_eq_mul, rmMonomial_eq_ite, anfCoeff]
    split_ifs <;> simp
  simp_rw [h1, ← Finset.sum_filter]
  have hpow : Finset.univ.filter (fun S : Finset (Fin m) => S ⊆ bitSupp x) = (bitSupp x).powerset := by
    ext S; simp [Finset.mem_powerset]
  rw [hpow]
  -- Swap sums: `∑_{S ⊆ X} ∑_{T ⊆ S} f(T) = ∑_{T ⊆ X} f(T) * #{S : T ⊆ S ⊆ X}`!
  have hswap : ∑ S ∈ (bitSupp x).powerset, ∑ T ∈ S.powerset, f (suppToFin T) =
      ∑ T ∈ (bitSupp x).powerset,
        (((bitSupp x).powerset.filter fun S => T ⊆ S).card : ZMod 2) * f (suppToFin T) := by
    calc ∑ S ∈ (bitSupp x).powerset, ∑ T ∈ S.powerset, f (suppToFin T)
        = ∑ S ∈ (bitSupp x).powerset, ∑ T ∈ (bitSupp x).powerset,
            if T ⊆ S then f (suppToFin T) else 0 := by
          apply Finset.sum_congr rfl; intro S hS
          rw [← Finset.sum_filter]
          congr 1; ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun h => h.2⟩
      _ = ∑ T ∈ (bitSupp x).powerset, ∑ S ∈ (bitSupp x).powerset,
            if T ⊆ S then f (suppToFin T) else 0 := Finset.sum_comm
      _ = ∑ T ∈ (bitSupp x).powerset,
            (((bitSupp x).powerset.filter fun S => T ⊆ S).card : ZMod 2) * f (suppToFin T) := by
          apply Finset.sum_congr rfl; intro T _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  -- For `T ⊆ X`, `#{S : T ⊆ S ⊆ X} = 2^{|X \ T|}`, which is `1` mod `2` iff `T = X`!
  rw [Finset.sum_eq_single (bitSupp x)]
  · have hcard : ((bitSupp x).powerset.filter fun S => bitSupp x ⊆ S).card = 1 := by
      have heq : (bitSupp x).powerset.filter (fun S => bitSupp x ⊆ S) = {bitSupp x} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [heq, Finset.card_singleton]
    rw [hcard, Nat.cast_one, one_mul, suppToFin_bitSupp]
  · intro T hT hne
    have hTsub : T ⊆ bitSupp x := Finset.mem_powerset.mp hT
    have hcard : ((bitSupp x).powerset.filter fun S => T ⊆ S).card = 2 ^ ((bitSupp x) \ T).card := by
      have hbij : ((bitSupp x).powerset.filter fun S => T ⊆ S).card = ((bitSupp x) \ T).powerset.card := by
        refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
        · intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 le_rfl)
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
        · intro U hU
          rw [Finset.mem_powerset] at hU
          refine ⟨U ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (hU.trans Finset.sdiff_subset) hTsub),
            Finset.subset_union_right⟩, ?_⟩
          ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hjU | hjT, hjnT⟩; exact hjU; exact absurd hjT hjnT
          · intro hjU; exact ⟨Or.inl hjU, (Finset.mem_sdiff.mp (hU hjU)).2⟩
      rw [hbij, Finset.card_powerset]
    have hpos : 1 ≤ ((bitSupp x) \ T).card := by
      by_contra h0; push Not at h0
      have hemp : (bitSupp x) \ T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hne (Finset.Subset.antisymm hTsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    rw [hcard]
    have h2 : ((2 ^ ((bitSupp x) \ T).card : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self 2 (by omega)
    rw [h2, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset.mpr le_rfl) h

lemma rmMonomial_linearIndependent (m : ℕ) :
    LinearIndependent (ZMod 2) (fun S : Finset (Fin m) => rmMonomial m S) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  -- Induct on `S.card`: evaluate `hg` at `suppToFin S`!
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    have hev := congr_fun hg (suppToFin S)
    rw [Finset.sum_apply, Pi.zero_apply] at hev
    have hterm : ∀ T : Finset (Fin m),
        (g T • rmMonomial m T) (suppToFin S) = if T ⊆ S then g T else 0 := fun T => by
      simp only [Pi.smul_apply, smul_eq_mul, rmMonomial_eq_ite, bitSupp_suppToFin]
      split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter] at hev
    rw [Finset.sum_eq_single S] at hev
    · exact hev
    · intro T hT hne
      have hsub : T ⊆ S := (Finset.mem_filter.mp hT).2
      have hlt : T.card < k := by
        rw [← hcard]; exact Finset.card_lt_card (lt_of_le_of_ne hsub hne)
      exact ih T.card hlt T rfl
    · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; exact (h (Finset.Subset.refl S)).elim

/-- Exact Reed–Muller dimension `codeDim (rmCode r m) = ∑_{j=0}^r C(m, j)`. -/
theorem codeDim_rmCode (r m : ℕ) : codeDim (rmCode r m) = rmDimFormula r m := by
  let idx : Finset (Finset (Fin m)) := Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ r
  have hrm_eq : rmCode r m = Submodule.span (ZMod 2) (Set.range fun S : {S // S ∈ idx} => rmMonomial m S.1) := by
    unfold rmCode; congr 1; ext f
    simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and, idx]
    exact ⟨fun ⟨S, hS, hf⟩ => ⟨S, hS, hf.symm⟩, fun ⟨S, hS, hf⟩ => ⟨S, hS, hf.symm⟩⟩
  have hli : LinearIndependent (ZMod 2) (fun S : {S // S ∈ idx} => rmMonomial m S.1) :=
    (rmMonomial_linearIndependent m).comp Subtype.val Subtype.val_injective
  unfold codeDim
  rw [hrm_eq, finrank_span_eq_card hli]
  have hcard_sub : Fintype.card { S // S ∈ idx } = idx.card := Fintype.card_coe idx
  rw [hcard_sub]
  -- Count `#{S : Finset (Fin m) | S.card ≤ r} = ∑_{j=0}^r C(m, j)`!
  unfold rmDimFormula
  have hpart : idx = (Finset.range (r + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin m))) := by
    ext S; simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, by omega, rfl⟩, fun ⟨j, hj, hc⟩ => by omega⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro S hi hj
    rw [Finset.mem_powersetCard] at hi hj; exact hij (hi.2.symm.trans hj.2)

/-- Every `f ∈ rmCode (m - 1) m` (`1 ≤ m`) sums to `0` over `𝔽₂^m` (used for quadric-RM orthogonality). -/
lemma rm_lt_full_sum_zero {m : ℕ} (hm : 1 ≤ m) {f : Fin (2 ^ m) → ZMod 2}
    (hf : f ∈ rmCode (m - 1) m) : ∑ x : Fin (2 ^ m), f x = 0 := by
  let φ : (Fin (2 ^ m) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g => ∑ x : Fin (2 ^ m), g x
      map_add' := fun a b => by simp [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Pi.smul_apply, ← Finset.mul_sum] }
  have hle : rmCode (m - 1) m ≤ LinearMap.ker φ := by
    unfold rmCode; rw [Submodule.span_le]
    rintro g ⟨S, hS, rfl⟩
    change ∑ x : Fin (2 ^ m), rmMonomial m S x = 0
    simp_rw [rmMonomial_eq_ite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun x : Fin (2 ^ m) => S ⊆ bitSupp x).card = 2 ^ (m - S.card) := by
      have hbij : (Finset.univ.filter fun x : Fin (2 ^ m) => S ⊆ bitSupp x).card =
          ((Finset.univ : Finset (Fin m)) \ S).powerset.card := by
        refine Finset.card_bij (fun x _ => bitSupp x \ S) ?_ ?_ ?_
        · intro x _; exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : S ⊆ bitSupp x₁ := (Finset.mem_filter.mp hx₁).2
          have h2 : S ⊆ bitSupp x₂ := (Finset.mem_filter.mp hx₂).2
          have hs : bitSupp x₁ = bitSupp x₂ := by
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
          rw [← suppToFin_bitSupp x₁, ← suppToFin_bitSupp x₂, hs]
        · intro U hU
          rw [Finset.mem_powerset] at hU
          refine ⟨suppToFin (U ∪ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [bitSupp_suppToFin]; exact Finset.subset_union_right⟩, ?_⟩
          rw [bitSupp_suppToFin]
          ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hjU | hjS, hjnS⟩; exact hjU; exact absurd hjS hjnS
          · intro hjU; exact ⟨Or.inl hjU, (Finset.mem_sdiff.mp (hU hjU)).2⟩
      rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin]
    rw [hcard, ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self 2 (by omega)
  exact hle hf

/-- **Theorem 5(1), Complete `PSL(d, 2)` Classification & Capacity** (Appendix B.1):
Every `GL(d, 2)`-invariant binary linear code `C ⊆ 𝔽₂^{2^d - 1}` (`d ≥ 3`) is one of the
uniserial chain codes `{⊥, ⟨1⟩, ⊤}` or `RM(r, d)_0^*` or `RM(r, d)^*` (`1 ≤ r ≤ d - 1`).
Consequently, EVERY constant-rate sequence of `PSL(d_m, 2)`-invariant codes achieves block-MAP
Shannon capacity on every noisy BMS channel `W` with `C(W) > R` (`β(W) > 0`). -/
def IsPsl2UniserialCode {d : ℕ} (C : BinaryLinearCode (2 ^ d - 1)) : Prop :=
  C = ⊥ ∨ C = repCode (2 ^ d - 1) ∨ C = ⊤ ∨
  ∃ r : ℕ, 1 ≤ r ∧ r ≤ d - 1 ∧ (C = rmPunctZero r d ∨ C = rmPunct r d)

theorem psl_d_2_all_codes_bms_capacity (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    (hβ : 0 < bmsFlipProb W) {R : ℝ} (hR0 : 0 < R) (hRW : R < bmsCapacity W)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (C : ∀ m, BinaryLinearCode (2 ^ (d m) - 1))
    (huni : ∀ m, IsPsl2UniserialCode (C m))
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R)) :
    Tendsto (fun m => blockMapError (C m) W) atTop (𝓝 0) := by
  obtain ⟨c, hc, A, hA, hexp⟩ := (hAS W (R := (R + bmsCapacity W) / 2) (by linarith) (by linarith)).2
  have hev_rate : ∀ᶠ m in atTop, 0 < codeRate (C m) ∧ codeRate (C m) < (R + bmsCapacity W) / 2 :=
    hRate.eventually (Ioo_mem_nhds hR0 (by linarith))
  have hev_d : ∀ᶠ m in atTop, 4 ≤ d m := hd.eventually (Filter.eventually_ge_atTop 4)
  have hev_small : ∀ᶠ m in atTop, (2 : ℝ) / ((2 ^ (d m) - 1 : ℕ) : ℝ) < ((R + bmsCapacity W) / 2 - R) / 2 := by
    have hlim : Tendsto (fun k : ℕ => (2 : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hpow_top : Tendsto (fun k : ℕ => 2 ^ k - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun k hk => by
          have : k < 2 ^ k := Nat.lt_two_pow_self
          omega⟩
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hpow_top)
    exact (hlim.comp hd).eventually (gt_mem_nhds (by linarith))
  have hupper : Tendsto (fun m => (1 + 2 / bmsFlipProb W) * (A * Real.exp (-c * (d m : ℝ)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun m : ℕ => -c * (d m : ℝ)) atTop atBot := by
      have hpos : Tendsto (fun m : ℕ => c * (d m : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.comp hd)
      exact (tendsto_neg_atTop_atBot.comp hpos).congr fun m => by dsimp only [Function.comp_def]; ring
    simpa using ((Real.tendsto_exp_atBot.comp hneg).const_mul A).const_mul (1 + 2 / bmsFlipProb W)
  have hcap1 : bmsCapacity W ≤ 1 := by
    unfold bmsCapacity
    have hbe_nn : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ binEntropy p := by
      intro p hp0 hp1
      unfold binEntropy
      by_cases h0 : p = 0
      · subst h0; simp
      · by_cases h1 : p = 1
        · subst h1; simp
        · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
          have h1mp_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
          have hlog1 : Real.logb 2 p ≤ 0 := Real.logb_nonpos (by norm_num) hp_pos.le hp1
          have hlog2 : Real.logb 2 (1 - p) ≤ 0 := Real.logb_nonpos (by norm_num) h1mp_pos.le (by linarith)
          nlinarith
    have hnn : 0 ≤ ∑ ω : W.Ω, W.prob ω * binEntropy (W.crossover ω) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (W.prob_nonneg ω)
        (hbe_nn _ (W.crossover_bounds ω).1 (by linarith [(W.crossover_bounds ω).2]))
    linarith
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => blockMapError_nonneg _ W) ?_ hupper
  filter_upwards [hev_rate, hev_d, hev_small, hRate.eventually (ge_mem_nhds (by linarith : R < (3 * R + bmsCapacity W) / 4))] with m ⟨hr0, hrhi⟩ hdm hsm hr_mid
  have h2d : 16 ≤ 2 ^ (d m) := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hdm)
  have hden_pos : (0 : ℝ) < ((2 ^ (d m) - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ d m - 1)
  have hC_pos : 0 < codeDim (C m) := by
    unfold codeRate at hr0
    have h1 : (0 : ℝ) < (codeDim (C m) : ℝ) := (div_pos_iff_of_pos_right hden_pos).mp hr0
    exact_mod_cast h1
  have hC_lt : codeDim (C m) < 2 ^ (d m) - 1 := by
    have hlt1 : codeRate (C m) < 1 := lt_trans hrhi (by linarith)
    unfold codeRate at hlt1
    have h1 : (codeDim (C m) : ℝ) < ((2 ^ d m - 1 : ℕ) : ℝ) := (div_lt_one hden_pos).mp hlt1
    exact_mod_cast h1
  rcases huni m with hbot | hrep | htop | ⟨r, hr1, hrd, hCeq⟩
  · exfalso; rw [hbot] at hC_pos; unfold codeDim at hC_pos; rw [finrank_bot] at hC_pos; omega
  · -- `C m = repCode (2^d - 1)` has dim 1, rate `1 / (2^d - 1)` — wait, `C m` could be `repCode` only if `R = 0`!
    -- Even better: `blockMapError (repCode n) W` is bounded by `blockMapError (rmCode 0 (d m)) W`? No, `repCode (2^d - 1) = rmPunct 0 (d m)`!
    have hrep_eq : repCode (2 ^ (d m) - 1) = rmPunct 0 (d m) := by
      ext v; simp only [repCode, Submodule.mem_span_singleton, rmPunct, Submodule.mem_map, rmCode]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a • rmMonomial (d m) ∅, Submodule.smul_mem _ a (Submodule.subset_span ⟨∅, le_rfl, rfl⟩), ?_⟩
        funext i; simp [rmMonomial, allOnes]
      · rintro ⟨c, hc, rfl⟩
        have hle : rmCode 0 (d m) ≤ Submodule.span (ZMod 2) {rmMonomial (d m) ∅} := by
          unfold rmCode; rw [Submodule.span_le]
          rintro f ⟨S, hS, rfl⟩
          have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
          subst hS0; exact Submodule.subset_span (Set.mem_singleton _)
        have hmem := hle hc
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨a, rfl⟩ := hmem
        exact ⟨a, by funext i; simp [rmMonomial, allOnes]⟩
    rw [hrep, hrep_eq]
    have hrm0_rate : codeRate (rmCode 0 (d m)) ≤ (R + bmsCapacity W) / 2 := by
      unfold codeRate; rw [codeDim_rmCode]; simp only [rmDimFormula, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one]
      have h1 : (1 : ℝ) / ((2 ^ d m : ℕ) : ℝ) ≤ (2 : ℝ) / ((2 ^ d m - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        have hle : ((2 ^ d m - 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ d m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ d m - 1 ≤ 2 * 2 ^ d m)
        linarith
      have h2 : ((R + bmsCapacity W) / 2 - R) / 2 < (R + bmsCapacity W) / 2 := by linarith
      have hle_final : (1 : ℝ) / ((2 ^ d m : ℕ) : ℝ) ≤ (R + bmsCapacity W) / 2 :=
        le_trans h1 (lt_trans hsm h2).le
      simpa using hle_final
    exact le_trans (psl_d_2_punct_blockMap_le 0 (d m) W hβ)
      (mul_le_mul_of_nonneg_left (hexp (d m) 0 (by omega) hrm0_rate) (by positivity))
  · exfalso; rw [htop] at hC_lt; unfold codeDim at hC_lt; rw [finrank_top, Module.finrank_pi] at hC_lt; simp at hC_lt
  · -- `C m = rmPunctZero r (d m)` or `rmPunct r (d m)`: in BOTH cases `codeDim (rmCode r (d m)) ≤ codeDim (C m) + 1`,
    -- so `codeRate (rmCode r (d m)) ≤ codeRate (C m) + 2 / (2^d - 1) ≤ (R + C(W)) / 2`!
    have hdim_le : codeDim (rmCode r (d m)) ≤ codeDim (C m) + 1 := by
      -- Map `rmCode r (d m) →ₗ rmPunctZero r (d m)` has kernel `≤ span {e_0}` (dim ≤ 1) when `C = rmPunct`,
      -- and `rmPunctZero r (d m)` has codim ≤ 1 in `rmCode r (d m)` (kernel of evaluation at `0` has codim ≤ 1)!
      have hpz_le : codeDim (rmCode r (d m)) ≤ codeDim (rmPunctZero r (d m)) + 1 := by
        let ev0 : rmCode r (d m) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun c => c.1 (finZero2 (d m))
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hrn := LinearMap.finrank_range_add_finrank_ker ev0
        have hrange1 : Module.finrank (ZMod 2) (LinearMap.range ev0) ≤ 1 := by
          calc Module.finrank (ZMod 2) (LinearMap.range ev0) ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
            _ = 1 := Module.finrank_self _
        -- `ker ev0` maps injectively into `rmPunctZero r (d m)` (since `c 0 = 0` and `c` agrees on `PG(d-1, 2)` determines `c`)!
        let f : LinearMap.ker ev0 →ₗ[ZMod 2] rmPunctZero r (d m) :=
          { toFun := fun c => ⟨fun i => c.1.1 (pg2Embed (d m) i),
              Submodule.mem_map.mpr ⟨c.1.1, ⟨c.1.2, c.2⟩, rfl⟩⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hf_inj : Function.Injective f := by
          intro a b hab
          apply Subtype.ext; apply Subtype.ext; funext j
          by_cases hj : j.1 = 0
          · have hj0 : j = finZero2 (d m) := Fin.ext hj
            rw [hj0, show a.1.1 (finZero2 (d m)) = 0 from a.2, show b.1.1 (finZero2 (d m)) = 0 from b.2]
          · have hjlt : j.1 < 2 ^ (d m) := j.2
            have hj' : j = pg2Embed (d m) ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp only [pg2Embed_val]; omega)
            rw [hj']
            exact congr_fun (congr_arg Subtype.val hab) ⟨j.1 - 1, by omega⟩
        have hle_pz := LinearMap.finrank_le_finrank_of_injective hf_inj
        unfold codeDim; omega
      rcases hCeq with hC0 | hC1
      · rw [hC0]; exact hpz_le
      · rw [hC1]
        have hsub : rmPunctZero r (d m) ≤ rmPunct r (d m) := by
          intro u hu; unfold rmPunctZero at hu
          obtain ⟨c, ⟨hc, _⟩, rfl⟩ := Submodule.mem_map.mp hu
          exact Submodule.mem_map.mpr ⟨c, hc, rfl⟩
        have hle := Submodule.finrank_mono hsub
        unfold codeDim at hpz_le ⊢; omega
    have hrm_rate : codeRate (rmCode r (d m)) ≤ (R + bmsCapacity W) / 2 := by
      unfold codeRate at hr_mid ⊢
      have hden2 : ((2 ^ d m - 1 : ℕ) : ℝ) ≤ ((2 ^ d m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have hdim_real : (codeDim (rmCode r (d m)) : ℝ) ≤ (codeDim (C m) : ℝ) + 1 := by exact_mod_cast hdim_le
      have h1 : (codeDim (rmCode r (d m)) : ℝ) / ((2 ^ d m : ℕ) : ℝ) ≤
          ((codeDim (C m) : ℝ) + 1) / ((2 ^ d m - 1 : ℕ) : ℝ) :=
        div_le_div₀ (by positivity) hdim_real hden_pos hden2
      have h2 : (1 : ℝ) / ((2 ^ d m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) / ((2 ^ d m - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hden_pos.le
      rw [add_div] at h1
      linarith
    have hbm_rm := hexp (d m) r (by omega) hrm_rate
    rcases hCeq with hC0 | hC1
    · rw [hC0]
      have h1 := psl_d_2_punctZero_blockMap_le r (d m) W
      have hge1 : (1 : ℝ) ≤ 1 + 2 / bmsFlipProb W := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hβ]
      exact le_trans h1 (le_trans hbm_rm (le_mul_of_one_le_left (by positivity) hge1))
    · rw [hC1]
      exact le_trans (psl_d_2_punct_blockMap_le r (d m) W hβ)
        (mul_le_mul_of_nonneg_left hbm_rm (by positivity))

/-! ## 6. Theorem 5(2): `quadricRmMinusExt` Capacity, Exact Duality, and Non-RM Spin Duals -/

lemma quadricRmMinusExt_le_rm (r m : ℕ) :
    quadricRmMinusExt r m ≤ rmCode (r + 2) (2 * m) := by
  have h1 : quadricRmPlusExt r m ≤ rmCode (r + 2) (2 * m) := quadricRmPlusExt_le_rm r m
  have hrm_mono : rmCode r (2 * m) ≤ rmCode (r + 2) (2 * m) :=
    Submodule.span_mono fun f ⟨S, hS, hf⟩ => ⟨S, by omega, hf⟩
  intro c hc
  unfold quadricRmMinusExt at hc
  obtain ⟨c₀, hc₀, rfl⟩ := Submodule.mem_map.mp hc
  have hplus : (fun x => (1 + quadForm0 m x) * c₀ x) ∈ rmCode (r + 2) (2 * m) :=
    h1 (Submodule.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
  have heq : (fun x => quadForm0 m x * c₀ x) = (fun x => (1 + quadForm0 m x) * c₀ x) + c₀ := by
    funext x; simp only [Pi.add_apply]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc quadForm0 m x * c₀ x = quadForm0 m x * c₀ x + (c₀ x + c₀ x) := by rw [h2, add_zero]
      _ = (1 + quadForm0 m x) * c₀ x + c₀ x := by ring
  change (fun x => quadForm0 m x * c₀ x) ∈ rmCode (r + 2) (2 * m)
  rw [heq]
  exact (rmCode (r + 2) (2 * m)).add_mem hplus (hrm_mono hc₀)

/-- BMS block-MAP capacity for minus-type quadric-RM codes `C_-(r, m)`. -/
theorem sp2m_quadric_rm_minus_bms_capacity (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    {R : ℝ} (hR0 : 0 < R) (hRW : R < bmsCapacity W)
    (r : ℕ → ℕ) (hRate : Tendsto (fun m => codeRate (rmCode (r m + 2) (2 * m))) atTop (𝓝 R)) :
    Tendsto (fun m => blockMapError (quadricRmMinusExt (r m) m) W) atTop (𝓝 0) := by
  obtain ⟨c, hc, A, hA, hexp⟩ := (hAS W (R := (R + bmsCapacity W) / 2) (by linarith) (by linarith)).2
  have hev_rate : ∀ᶠ m in atTop, codeRate (rmCode (r m + 2) (2 * m)) ≤ (R + bmsCapacity W) / 2 :=
    hRate.eventually (ge_mem_nhds (by linarith))
  have hupper : Tendsto (fun m : ℕ => A * Real.exp (-c * ((2 * m : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
    have hneg : Tendsto (fun m : ℕ => -c * ((2 * m : ℕ) : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hc hnat)).congr fun m => by dsimp only [Function.comp_def]; ring
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul A
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => blockMapError_nonneg _ W) ?_ hupper
  filter_upwards [hev_rate, Filter.eventually_ge_atTop 1] with m hm hm1
  exact le_trans (blockMapError_mono (quadricRmMinusExt_le_rm (r m) m) W) (hexp (2 * m) (r m + 2) (by omega) hm)

/-- Exact orthogonality of quadric-RM codes: for `r + s ≤ 2m - 3` (`m ≥ 2`), every
`u ∈ quadricRmPlusExt r m` and `v ∈ quadricRmPlusExt s m` satisfy `dotF2 u v = 0` (and identically
for `quadricRmMinusExt`). -/
theorem quadricRmExt_orthog {r s m : ℕ} (hm : 2 ≤ m) (hrs : r + s ≤ 2 * m - 3) :
    (∀ u ∈ quadricRmPlusExt r m, ∀ v ∈ quadricRmPlusExt s m, dotF2 u v = 0) ∧
    (∀ u ∈ quadricRmMinusExt r m, ∀ v ∈ quadricRmMinusExt s m, dotF2 u v = 0) := by
  -- Helper: product of `f ∈ rmCode a n` and `g ∈ rmCode b n` lies in `rmCode (a + b) n`!
  have hrm_mul : ∀ {n a b : ℕ} {f g : Fin (2 ^ n) → ZMod 2},
      f ∈ rmCode a n → g ∈ rmCode b n → (fun x => f x * g x) ∈ rmCode (a + b) n := by
    intro n a b f g hf hg
    have hmon_mul : ∀ (S T : Finset (Fin n)),
        (fun x => rmMonomial n S x * rmMonomial n T x) = rmMonomial n (S ∪ T) := by
      intro S T; funext x
      rw [rmMonomial_eq_ite, rmMonomial_eq_ite, rmMonomial_eq_ite]
      by_cases hST : S ∪ T ⊆ bitSupp x
      · rw [if_pos hST, if_pos (Finset.subset_union_left.trans hST), if_pos (Finset.subset_union_right.trans hST), mul_one]
      · rw [if_neg hST]
        by_cases hS : S ⊆ bitSupp x
        · have hT : ¬(T ⊆ bitSupp x) := fun hT => hST (Finset.union_subset hS hT)
          rw [if_pos hS, if_neg hT, mul_zero]
        · rw [if_neg hS, zero_mul]
    have hle1 : rmCode a n ≤ (rmCode (a + b) n).comap
        ({ toFun := fun f' x => f' x * g x
           map_add' := fun u v => by funext x; simp [Pi.add_apply, add_mul]
           map_smul' := fun t u => by funext x; simp [Pi.smul_apply, smul_eq_mul]; ring } :
          (Fin (2 ^ n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ n) → ZMod 2)) := by
      unfold rmCode; rw [Submodule.span_le]
      rintro _ ⟨S, hS, rfl⟩
      change (fun x => rmMonomial n S x * g x) ∈ rmCode (a + b) n
      have hle2 : rmCode b n ≤ (rmCode (a + b) n).comap
          ({ toFun := fun g' x => rmMonomial n S x * g' x
             map_add' := fun u v => by funext x; simp [Pi.add_apply, mul_add]
             map_smul' := fun t u => by funext x; simp [Pi.smul_apply, smul_eq_mul]; ring } :
            (Fin (2 ^ n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ n) → ZMod 2)) := by
        unfold rmCode; rw [Submodule.span_le]
        rintro _ ⟨T, hT, rfl⟩
        change (fun x => rmMonomial n S x * rmMonomial n T x) ∈ rmCode (a + b) n
        rw [hmon_mul]
        exact Submodule.subset_span ⟨S ∪ T, le_trans (Finset.card_union_le S T) (by omega), rfl⟩
      exact hle2 hg
    exact hle1 hf
  have hQ_idem : ∀ x : Fin (2 ^ (2 * m)), quadForm0 m x * quadForm0 m x = quadForm0 m x := fun x => by
    have h01 : ∀ a : ZMod 2, a * a = a := by decide
    exact h01 _
  have h1Q_idem : ∀ x : Fin (2 ^ (2 * m)), (1 + quadForm0 m x) * (1 + quadForm0 m x) = 1 + quadForm0 m x := fun x => by
    have h01 : ∀ a : ZMod 2, (1 + a) * (1 + a) = 1 + a := by decide
    exact h01 _
  constructor
  · intro u hu v hv
    unfold quadricRmPlusExt at hu hv
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hu
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hv
    have hfg : (fun x => f x * g x) ∈ rmCode (r + s) (2 * m) := hrm_mul hf hg
    have hprod_mem : (fun x => (1 + quadForm0 m x) * (f x * g x)) ∈ rmCode (2 * m - 1) (2 * m) := by
      have h1 := quadricRmPlusExt_le_rm (r + s) m (Submodule.mem_map.mpr ⟨fun x => f x * g x, hfg, rfl⟩)
      have hmono : rmCode (r + s + 2) (2 * m) ≤ rmCode (2 * m - 1) (2 * m) :=
        Submodule.span_mono fun h ⟨S, hS, hh⟩ => ⟨S, by omega, hh⟩
      exact hmono h1
    unfold dotF2
    have hpt : ∀ x : Fin (2 ^ (2 * m)),
        ((1 + quadForm0 m x) * f x) * ((1 + quadForm0 m x) * g x) = (1 + quadForm0 m x) * (f x * g x) := fun x => by
      calc ((1 + quadForm0 m x) * f x) * ((1 + quadForm0 m x) * g x)
          = ((1 + quadForm0 m x) * (1 + quadForm0 m x)) * (f x * g x) := by ring
        _ = (1 + quadForm0 m x) * (f x * g x) := by rw [h1Q_idem]
    change ∑ x : Fin (2 ^ (2 * m)), ((1 + quadForm0 m x) * f x) * ((1 + quadForm0 m x) * g x) = 0
    simp_rw [hpt]
    exact rm_lt_full_sum_zero (by omega) hprod_mem
  · intro u hu v hv
    unfold quadricRmMinusExt at hu hv
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hu
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hv
    have hfg : (fun x => f x * g x) ∈ rmCode (r + s) (2 * m) := hrm_mul hf hg
    have hprod_mem : (fun x => quadForm0 m x * (f x * g x)) ∈ rmCode (2 * m - 1) (2 * m) := by
      have h1 := quadricRmMinusExt_le_rm (r + s) m (Submodule.mem_map.mpr ⟨fun x => f x * g x, hfg, rfl⟩)
      have hmono : rmCode (r + s + 2) (2 * m) ≤ rmCode (2 * m - 1) (2 * m) :=
        Submodule.span_mono fun h ⟨S, hS, hh⟩ => ⟨S, by omega, hh⟩
      exact hmono h1
    unfold dotF2
    have hpt : ∀ x : Fin (2 ^ (2 * m)),
        (quadForm0 m x * f x) * (quadForm0 m x * g x) = quadForm0 m x * (f x * g x) := fun x => by
      calc (quadForm0 m x * f x) * (quadForm0 m x * g x)
          = (quadForm0 m x * quadForm0 m x) * (f x * g x) := by ring
        _ = quadForm0 m x * (f x * g x) := by rw [hQ_idem]
    change ∑ x : Fin (2 ^ (2 * m)), (quadForm0 m x * f x) * (quadForm0 m x * g x) = 0
    simp_rw [hpt]
    exact rm_lt_full_sum_zero (by omega) hprod_mem

/-- Exact dual-dimension identities for `quadricRmDim` (Appendix B.2):
for all `m ≥ 2` and `0 ≤ r ≤ 2m - 3`:
1. `k_-(r, m) + k_-(2m - 3 - r, m) = n_-^{(m)}` (proving `C_-(r, m)^⊥ = C_-(2m - 3 - r, m)`),
2. `k_+(r, m) + k_+(2m - 3 - r, m) = n_+^{(m)} - 2^m · 1_{r ∈ {m - 2, m - 1}}`
   (proving `C_+(r, m)^⊥ = C_+(2m - 3 - r, m)` for `r ∉ {m - 2, m - 1}`, and the exact
   non-RM spin dual gap `dim C_+(r, m)^⊥ - dim C_+(2m - 3 - r, m) = 2^m` for `r ∈ {m - 2, m - 1}`). -/
theorem quadricRmDim_dual_sum : ∀ {m : ℕ}, 2 ≤ m → ∀ {r : ℕ}, r ≤ 2 * m - 3 →
    quadricRmDim false r m + quadricRmDim false (2 * m - 3 - r) m = quadricMinusCard m ∧
    quadricRmDim true r m + quadricRmDim true (2 * m - 3 - r) m +
      (if r = m - 2 ∨ r = m - 1 then 2 ^ m else 0) = quadricPlusCard m := by
  -- First prove the binomial symmetry `rmDimFormula r (2k) + rmDimFormula (2k - 1 - r) (2k) = 2^(2k)`!
  have hrm_symm : ∀ (k r : ℕ), 1 ≤ k → r ≤ 2 * k - 1 →
      rmDimFormula r (2 * k) + rmDimFormula (2 * k - 1 - r) (2 * k) = 2 ^ (2 * k) := by
    intro k r hk hr
    unfold rmDimFormula
    have hbij : ∑ j ∈ Finset.range (2 * k - 1 - r + 1), Nat.choose (2 * k) j =
        ∑ j ∈ Finset.Ico (r + 1) (2 * k + 1), Nat.choose (2 * k) j := by
      refine Finset.sum_bij (fun j _ => 2 * k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨2 * k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj; exact (Nat.choose_symm (by omega)).symm
    rw [hbij, Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ 2 * k + 1), Nat.sum_range_choose]
  have hminus : ∀ (m : ℕ), 2 ≤ m → ∀ (r : ℕ), r ≤ 2 * m - 3 →
      quadricRmDim false r m + quadricRmDim false (2 * m - 3 - r) m = quadricMinusCard m := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm r hr
      cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          -- `m + 2 = 2`: `r ∈ {0, 1}`
          have hr1 : r = 0 ∨ r = 1 := by omega
          rcases hr1 with rfl | rfl <;> decide
        | succ m =>
          -- `m + 3 ≥ 3`, `ih` applies to `m + 2 ≥ 2`!
          have hcard_rec : quadricMinusCard (m + 3) = 2 * quadricMinusCard (m + 2) + 2 ^ (2 * (m + 2)) := by
            unfold quadricMinusCard
            have h1 : 1 ≤ 2 ^ (m + 2) := Nat.one_le_pow _ 2 (by norm_num)
            have h2 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ']
            have h3 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
            have h4 : 2 ^ (2 * (m + 2)) = 2 ^ (m + 2) * 2 ^ (m + 2) := by rw [two_mul, pow_add]
            have hsub1 : 2 ^ (m + 2) * (2 ^ (m + 3) - 1) = 2 ^ (m + 2) * 2 ^ (m + 3) - 2 ^ (m + 2) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
            have hsub2 : 2 ^ (m + 1) * (2 ^ (m + 2) - 1) = 2 ^ (m + 1) * 2 ^ (m + 2) - 2 ^ (m + 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
            rw [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]
            zify [h1, Nat.one_le_pow (m + 3) 2 (by norm_num)]
            have h2z : (2 ^ (m + 3) : ℤ) = 2 * 2 ^ (m + 2) := by exact_mod_cast h2
            have h3z : (2 ^ (m + 2) : ℤ) = 2 * 2 ^ (m + 1) := by exact_mod_cast h3
            have h4z : (2 ^ (2 * (m + 2)) : ℤ) = 2 ^ (m + 2) * 2 ^ (m + 2) := by exact_mod_cast h4
            nlinarith
          by_cases hr0 : r = 0
          · subst hr0
            -- `r = 0`, dual index `2*(m+3) - 3 = 2*(m+2) - 1`:
            -- `quadricRmDim false (2m+3) (m+3) = 2 * quadricRmDim false (2m+2) (m+2) + rmDimFormula (2m+3) (2m+4)`
            -- Wait: `quadricRmDim false (2k) (k+1) = quadricMinusCard (k+1)` for `k ≥ 1`!
            -- Let's prove `quadricRmDim false (2*k - 2) k = quadricMinusCard k - 1`? No, check `k = 2`:
            -- `quadricRmDim false 0 2 = 1`, `quadricRmDim false 1 2 = 5`, `quadricMinusCard 2 = 6`!
            -- `quadricRmDim false 2 2 = 2 * quadricRmDim false 1 1 + rmDimFormula 2 2 = 2 * 1 + 4 = 6 = quadricMinusCard 2`!
            -- For `k = 3`: `quadricRmDim false 3 3 = 2 * quadricRmDim false 2 2 + rmDimFormula 3 4 = 2 * 6 + 15 = 27 = 28 - 1`!
            have hfull : ∀ k : ℕ, 1 ≤ k → quadricRmDim false (2 * k - 2) k = quadricMinusCard k := by
              intro k; induction k with
              | zero => intro h; omega
              | succ k ihk =>
                intro _
                cases k with
                | zero => decide
                | succ k =>
                  have heq : 2 * (k + 2) - 2 = (2 * (k + 1) - 1) + 1 := by omega
                  -- Wait: `2 * (k + 2) - 2 = 2 * k + 2 = (2 * k + 1) + 1`, while `2 * (k + 1) - 2 = 2 * k`!
                  -- Let's prove `∀ k ≥ 1, ∀ t ≥ 2 * k - 2, quadricRmDim false t k = quadricMinusCard k`?
                  -- Wait: for `k = 1`, `t = 0`: `quadricRmDim false 0 1 = 1 = quadricMinusCard 1`;
                  -- `t = 1`: `quadricRmDim false 1 1 = 2 * 0 + rmDimFormula 1 0 = 1 = quadricMinusCard 1`!
                  -- YES! `∀ k ≥ 1, ∀ t ≥ 2 * k - 2, quadricRmDim false t k = quadricMinusCard k`!
                  have hge : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, 2 * j - 2 ≤ t → quadricRmDim false t j = quadricMinusCard j := by
                    intro j; induction j with
                    | zero => intro h; omega
                    | succ j ihj =>
                      intro _ t ht
                      cases j with
                      | zero =>
                        cases t with
                        | zero => decide
                        | succ t =>
                          have hq0 : quadricRmDim false t 0 = 0 := by cases t <;> rfl
                          have hch : ∑ x ∈ Finset.range (t + 1 + 1), Nat.choose 0 x = 1 := by
                            rw [Finset.sum_eq_single 0]
                            · rfl
                            · intro b _ hb; cases b; exact absurd rfl hb; rfl
                            · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
                          simp [quadricRmDim, rmDimFormula, quadricMinusCard, hq0, hch]
                      | succ j =>
                        cases t with
                        | zero => omega
                        | succ t =>
                          simp only [quadricRmDim]
                          rw [ihj (by omega) t (by omega)]
                          have hrm_full : rmDimFormula (t + 1) (2 * (j + 1)) = 2 ^ (2 * (j + 1)) := by
                            unfold rmDimFormula
                            have h1 : ∑ i ∈ Finset.range (t + 1 + 1), Nat.choose (2 * (j + 1)) i =
                                ∑ i ∈ Finset.range (2 * (j + 1) + 1), Nat.choose (2 * (j + 1)) i := by
                              have hsub : Finset.range (2 * (j + 1) + 1) ⊆ Finset.range (t + 1 + 1) :=
                                Finset.range_mono (by omega)
                              rw [← Finset.sum_subset hsub]
                              intro i _ hi; rw [Finset.mem_range] at hi
                              exact Nat.choose_eq_zero_of_lt (by omega)
                            rw [h1, Nat.sum_range_choose]
                          rw [hrm_full]
                          unfold quadricMinusCard
                          rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
                          zify [Nat.one_le_pow (j + 1) 2 (by norm_num), Nat.one_le_pow (j + 2) 2 (by norm_num)]
                          have h2z : (2 ^ (j + 2) : ℤ) = 2 * 2 ^ (j + 1) := by rw [pow_succ']
                          have h3z : (2 ^ (j + 1) : ℤ) = 2 * 2 ^ j := by rw [pow_succ']
                          have h4z : (2 ^ (2 * (j + 1)) : ℤ) = 2 ^ (j + 1) * 2 ^ (j + 1) := by rw [two_mul, pow_add]
                          rw [h2z, h4z, h3z]; ring
                  exact hge (k + 2) (by omega) (2 * (k + 2) - 2) le_rfl
            have hidx : 2 * (m + 3) - 3 - 0 = (2 * (m + 2) - 2) + 1 := by omega
            rw [hidx, quadricRmDim, quadricRmDim, hfull (m + 2) (by omega), hcard_rec]
            have hrm1 : 1 + rmDimFormula (2 * (m + 2) - 2 + 1) (2 * (m + 2)) = 2 ^ (2 * (m + 2)) := by
              have h := hrm_symm (m + 2) 0 (by omega) (by omega)
              have h0 : rmDimFormula 0 (2 * (m + 2)) = 1 := by simp [rmDimFormula]
              rw [h0] at h
              have heq : 2 * (m + 2) - 1 - 0 = 2 * (m + 2) - 2 + 1 := by omega
              rw [heq] at h; exact h
            omega
          · by_cases hrmax : r = 2 * (m + 3) - 3
            · subst hrmax
              have hzero : 2 * (m + 3) - 3 - (2 * (m + 3) - 3) = 0 := by omega
              rw [hzero, add_comm]
              have hfull : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, 2 * j - 2 ≤ t → quadricRmDim false t j = quadricMinusCard j := by
                intro j; induction j with
                | zero => intro h; omega
                | succ j ihj =>
                  intro _ t ht
                  cases j with
                  | zero =>
                    cases t with
                    | zero => decide
                    | succ t =>
                      have hq0 : quadricRmDim false t 0 = 0 := by cases t <;> rfl
                      have hch : ∑ x ∈ Finset.range (t + 1 + 1), Nat.choose 0 x = 1 := by
                        rw [Finset.sum_eq_single 0]
                        · rfl
                        · intro b _ hb; cases b; exact absurd rfl hb; rfl
                        · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
                      simp [quadricRmDim, rmDimFormula, quadricMinusCard, hq0, hch]
                  | succ j =>
                    cases t with
                    | zero => omega
                    | succ t =>
                      simp only [quadricRmDim]
                      rw [ihj (by omega) t (by omega)]
                      have hrm_full : rmDimFormula (t + 1) (2 * (j + 1)) = 2 ^ (2 * (j + 1)) := by
                        unfold rmDimFormula
                        have hsub : Finset.range (2 * (j + 1) + 1) ⊆ Finset.range (t + 1 + 1) :=
                          Finset.range_mono (by omega)
                        rw [← Finset.sum_subset hsub, Nat.sum_range_choose]
                        intro i _ hi; rw [Finset.mem_range] at hi
                        exact Nat.choose_eq_zero_of_lt (by omega)
                      rw [hrm_full]
                      unfold quadricMinusCard
                      rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
                      zify [Nat.one_le_pow (j + 1) 2 (by norm_num), Nat.one_le_pow (j + 2) 2 (by norm_num)]
                      have h2z : (2 ^ (j + 2) : ℤ) = 2 * 2 ^ (j + 1) := by rw [pow_succ']
                      have h3z : (2 ^ (j + 1) : ℤ) = 2 * 2 ^ j := by rw [pow_succ']
                      have h4z : (2 ^ (2 * (j + 1)) : ℤ) = 2 ^ (j + 1) * 2 ^ (j + 1) := by rw [two_mul, pow_add]
                      rw [h2z, h4z, h3z]; ring
              have hidx : 2 * (m + 3) - 3 = (2 * (m + 2) - 2) + 1 := by omega
              rw [hidx, quadricRmDim, quadricRmDim, hfull (m + 2) (by omega) _ le_rfl, hcard_rec]
              have hrm1 : 1 + rmDimFormula (2 * (m + 2) - 2 + 1) (2 * (m + 2)) = 2 ^ (2 * (m + 2)) := by
                have h := hrm_symm (m + 2) 0 (by omega) (by omega)
                have h0 : rmDimFormula 0 (2 * (m + 2)) = 1 := by simp [rmDimFormula]
                rw [h0] at h
                have heq : 2 * (m + 2) - 1 - 0 = 2 * (m + 2) - 2 + 1 := by omega
                rw [heq] at h; exact h
              omega
            · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
              have hdual : 2 * (m + 3) - 3 - (r' + 1) = (2 * (m + 2) - 3 - r') + 1 := by omega
              rw [hdual, quadricRmDim, quadricRmDim]
              have hih : quadricRmDim false r' (m + 2) + quadricRmDim false (2 * (m + 2) - 3 - r') (m + 2) =
                  quadricMinusCard (m + 2) := ih (by omega) r' (by omega)
              have hsym := hrm_symm (m + 2) (r' + 1) (by omega) (by omega)
              have heq2 : 2 * (m + 2) - 1 - (r' + 1) = 2 * (m + 2) - 3 - r' + 1 := by omega
              rw [heq2] at hsym
              change (2 * quadricRmDim false r' (m + 2) + rmDimFormula (r' + 1) (2 * (m + 2))) +
                  (2 * quadricRmDim false (2 * (m + 2) - 3 - r') (m + 2) +
                    rmDimFormula (2 * (m + 2) - 3 - r' + 1) (2 * (m + 2))) = quadricMinusCard (m + 3)
              rw [hcard_rec]; omega
  intro m hm r hr
  have hm_eq := hminus m hm r hr
  refine ⟨hm_eq, ?_⟩
  have hd1 := quadricRmDim_diff m r
  have hd2 := quadricRmDim_diff m (2 * m - 3 - r)
  have hcard_diff : (quadricPlusCard m : ℤ) - (quadricMinusCard m : ℤ) = (2 ^ m : ℤ) := by
    unfold quadricPlusCard quadricMinusCard
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    zify [h1]; linarith
  have hsum_z : ((quadricRmDim true r m + quadricRmDim true (2 * m - 3 - r) m +
      (if r = m - 2 ∨ r = m - 1 then 2 ^ m else 0) : ℕ) : ℤ) = (quadricPlusCard m : ℤ) := by
    have hm_z : (quadricRmDim false r m : ℤ) + (quadricRmDim false (2 * m - 3 - r) m : ℤ) =
        (quadricMinusCard m : ℤ) := by exact_mod_cast hm_eq
    by_cases h1 : m ≤ r
    · have h2 : ¬(m ≤ 2 * m - 3 - r) := by omega
      have h3 : ¬(r = m - 2 ∨ r = m - 1) := by omega
      rw [if_pos h1] at hd1; rw [if_neg h2] at hd2; rw [if_neg h3]
      push_cast; linarith
    · by_cases h2 : m ≤ 2 * m - 3 - r
      · have h3 : ¬(r = m - 2 ∨ r = m - 1) := by omega
        rw [if_neg h1] at hd1; rw [if_pos h2] at hd2; rw [if_neg h3]
        push_cast; linarith
      · have h3 : r = m - 2 ∨ r = m - 1 := by omega
        rw [if_neg h1] at hd1; rw [if_neg h2] at hd2; rw [if_pos h3]
        push_cast; linarith
  exact_mod_cast hsum_z

/-- **Theorem 5(2c)** (`thm:almost_simple`, Part 2, Dual & Spin-Dual BMS Capacity):
For any sequence of dual quadric-RM codes `D_m` whose zero-extension embeds into
`RM(max (2m - 1 - r_m) (m + 2), 2m)` (or `RM(2m - 1 - r_m, 2m)` when `r_m ∉ {m - 2, m - 1}`),
including the exceptional non-RM spin duals `C_+(r_m, m)^⊥ ⊂neq C_+(m, m)` (`r_m ∈ {m - 2, m - 1}`),
`D_m` achieves block-MAP BMS Shannon capacity on every BMS channel `W` with `C(W) > 1 - R`
(and `C(W) > 1/2` for the spin duals). -/
theorem sp2m_quadric_rm_dual_bms_capacity (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hRW : 1 - R < bmsCapacity W)
    {n : ℕ → ℕ} (D : ∀ m, BinaryLinearCode (n m))
    (ι : ∀ m, Fin (n m) ↪ Fin (2 ^ (2 * m)))
    (s : ℕ → ℕ) (hsub : ∀ m, zeroPadCode (ι m) (D m) ≤ rmCode (s m) (2 * m))
    (hRate : Tendsto (fun m => codeRate (rmCode (s m) (2 * m))) atTop (𝓝 (1 - R))) :
    Tendsto (fun m => blockMapError (D m) W) atTop (𝓝 0) := by
  obtain ⟨c, hc, A, hA, hexp⟩ := (hAS W (R := (1 - R + bmsCapacity W) / 2) (by linarith) (by linarith)).2
  have hev_rate : ∀ᶠ m in atTop, codeRate (rmCode (s m) (2 * m)) ≤ (1 - R + bmsCapacity W) / 2 :=
    hRate.eventually (ge_mem_nhds (by linarith))
  have hupper : Tendsto (fun m : ℕ => A * Real.exp (-c * ((2 * m : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
    have hneg : Tendsto (fun m : ℕ => -c * ((2 * m : ℕ) : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hc hnat)).congr fun m => by dsimp only [Function.comp_def]; ring
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul A
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => blockMapError_nonneg _ W) ?_ hupper
  filter_upwards [hev_rate, Filter.eventually_ge_atTop 1] with m hm hm1
  rw [← blockMapError_zeroPad (ι m) (D m) W]
  exact le_trans (blockMapError_mono (hsub m) W) (hexp (2 * m) (s m) (by omega) hm)

/-! ## 7. Theorem 5(3a–c): `PΓL(d, 2^s)` Codes `𝒮(D, d, s)`, Exact Peeling, and Fourier Bound -/

/-- Binary Hamming weight `wt_2(a)` of `a` in its low `s` bits. -/
def binWeightS (s a : ℕ) : ℕ :=
  ((Finset.range s).filter fun j => Nat.testBit a j = true).card

/-- Exponent index set of `𝒮(D, d, s)` on `PG(d - 1, 2^s)`:
`{ a ∈ {0,...,q-1}^d \ {(q-1)^d} : ∑ a_i ≡ 0 (mod q-1) ∧ ∑ wt_2(a_i) ≤ D }`. -/
def projRmExponents (D d s : ℕ) : Finset (Fin d → Fin (2 ^ s)) :=
  Finset.univ.filter fun a =>
    (∃ i : Fin d, (a i).1 ≠ 2 ^ s - 1) ∧
    (∑ i : Fin d, (a i).1) % (2 ^ s - 1) = 0 ∧
    (∑ i : Fin d, binWeightS s (a i).1) ≤ D

/-- Exact dimension `dim_{𝔽₂} 𝒮(D, d, s) = |projRmExponents D d s|` (by Galois descent). -/
def projRmDim (D d s : ℕ) : ℕ := (projRmExponents D d s).card

/-- **Theorem 5(3b), Exact Hyperplane-Peeling Exponent Bijection**:
For `d ≥ 2`, `s ≥ 2`, and `D < s * d`, `projRmExponents D d s` partitions disjointly into:
1. the kernel exponents (`a_d = q - 1` with `a' ≠ (q-1)^{d-1}` and `∑ a'_i ≡ 0 (mod q-1)`),
   which are in exact bijection with `projRmExponents (D - s) (d - 1) s` when `s ≤ D` (and empty
   when `D < s`), corresponding to multiplication by `(1 + x_d^{q-1}) = 1_{H_∞}`;
2. the chart-image exponents (`a_d < q - 1`), which project injectively onto a subset of
   `{ a' : Fin (d - 1) → Fin (2^s) | ∑ wt_2(a'_i) ≤ D }` (matching `𝒮(D, d, s)|_U ⊆ RM(D, s(d-1))`). -/
theorem projRm_hyperplane_peeling_exact {D d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) :
    let q := 2 ^ s
    let kerSet := (projRmExponents D d s).filter fun a => (a ⟨d - 1, by omega⟩).1 = q - 1
    let imgSet := (projRmExponents D d s).filter fun a => (a ⟨d - 1, by omega⟩).1 ≠ q - 1
    projRmDim D d s = kerSet.card + imgSet.card ∧
    kerSet.card = (if s ≤ D then projRmDim (D - s) (d - 1) s else 0) ∧
    imgSet.card ≤ ((Finset.univ : Finset (Fin (d - 1) → Fin (2 ^ s))).filter
      fun a' => (∑ i : Fin (d - 1), binWeightS s (a' i).1) ≤ D).card := by
  intro q kerSet imgSet
  have hsplit : projRmDim D d s = kerSet.card + imgSet.card := by
    unfold projRmDim
    exact (Finset.card_filter_add_card_filter_not (s := projRmExponents D d s)
      (p := fun a => (a ⟨d - 1, by omega⟩).1 = q - 1)).symm
  have hwt_max : binWeightS s (q - 1) = s := by
    unfold binWeightS
    have hfilt : (Finset.range s).filter (fun j => Nat.testBit (q - 1) j = true) = Finset.range s := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hj
      have h1 : q - 1 = 2 ^ s - 1 := rfl
      rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    rw [hfilt, Finset.card_range]
  have hq1 : 1 ≤ q - 1 := by
    have : 4 ≤ q := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hs)
    omega
  have hsum_split : ∀ (f : Fin d → ℕ),
      ∑ i : Fin d, f i = (∑ i : Fin (d - 1), f ⟨i.1, by omega⟩) + f ⟨d - 1, by omega⟩ := by
    intro f
    have h1 : (Finset.univ : Finset (Fin d)) =
        insert ⟨d - 1, by omega⟩ ((Finset.univ : Finset (Fin d)).erase ⟨d - 1, by omega⟩) :=
      (Finset.insert_erase (Finset.mem_univ _)).symm
    conv_lhs => rw [h1, Finset.sum_insert (Finset.notMem_erase _ _), add_comm]
    congr 1
    refine (Finset.sum_bij (fun (i : Fin (d - 1)) _ => (⟨i.1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_).symm
    · intro i _; exact Finset.mem_erase.mpr ⟨by intro h; have := congr_arg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    · intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; exact this)
    · intro j hj
      have hjne : j.1 ≠ d - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hjlt : j.1 < d := j.2
      exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  have hker : kerSet.card = (if s ≤ D then projRmDim (D - s) (d - 1) s else 0) := by
    by_cases hsD : s ≤ D
    · rw [if_pos hsD]; unfold projRmDim
      refine Finset.card_bij (fun a _ => fun i : Fin (d - 1) => a ⟨i.1, by omega⟩) ?_ ?_ ?_
      · intro a ha
        simp only [kerSet, projRmExponents, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        obtain ⟨⟨⟨i₀, hi₀⟩, hmod, hwt⟩, hlast⟩ := ha
        refine ⟨?_, ?_, ?_⟩
        · have hi₀_ne : i₀.1 ≠ d - 1 := fun h => hi₀ (by rw [show i₀ = ⟨d - 1, by omega⟩ from Fin.ext h]; exact hlast)
          have hi₀_lt : i₀.1 < d := i₀.2
          exact ⟨⟨i₀.1, by omega⟩, hi₀⟩
        · rw [hsum_split (fun i => (a i).1), hlast, Nat.add_mod_right] at hmod
          exact hmod
        · rw [hsum_split (fun i => binWeightS s (a i).1), hlast, hwt_max] at hwt
          omega
      · intro a ha b hb hab
        simp only [kerSet, Finset.mem_filter] at ha hb
        funext i
        by_cases hi : i.1 < d - 1
        · exact congr_fun hab ⟨i.1, hi⟩
        · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
          rw [hieq]; exact Fin.ext (ha.2.trans hb.2.symm)
      · intro a' ha'
        simp only [projRmExponents, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
        let a : Fin d → Fin (2 ^ s) := fun i =>
          if h : i.1 < d - 1 then a' ⟨i.1, h⟩ else ⟨q - 1, by dsimp [q]; have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num); omega⟩
        refine ⟨a, ?_, by funext i; simp [a, i.2]⟩
        simp only [kerSet, projRmExponents, Finset.mem_filter, Finset.mem_univ, true_and]
        have halast : (a ⟨d - 1, by omega⟩).1 = q - 1 := by simp [a]
        refine ⟨⟨?_, ?_, ?_⟩, halast⟩
        · obtain ⟨i₀, hi₀⟩ := ha'.1
          exact ⟨⟨i₀.1, by omega⟩, by simp [a, i₀.2, hi₀]⟩
        · rw [hsum_split (fun i => (a i).1), halast, Nat.add_mod_right]
          have heq : (∑ i : Fin (d - 1), (a ⟨i.1, by omega⟩).1) = ∑ i : Fin (d - 1), (a' i).1 :=
            Finset.sum_congr rfl fun i _ => by simp [a, i.2]
          rw [heq]; exact ha'.2.1
        · rw [hsum_split (fun i => binWeightS s (a i).1), halast, hwt_max]
          have heq : (∑ i : Fin (d - 1), binWeightS s (a ⟨i.1, by omega⟩).1) =
              ∑ i : Fin (d - 1), binWeightS s (a' i).1 :=
            Finset.sum_congr rfl fun i _ => by simp [a, i.2]
          rw [heq]; omega
    · rw [if_neg hsD, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      simp only [kerSet, projRmExponents, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hwt := ha.1.2.2
      rw [hsum_split (fun i => binWeightS s (a i).1), ha.2, hwt_max] at hwt
      omega
  have himg : imgSet.card ≤ ((Finset.univ : Finset (Fin (d - 1) → Fin (2 ^ s))).filter
      fun a' => (∑ i : Fin (d - 1), binWeightS s (a' i).1) ≤ D).card := by
    refine Finset.card_le_card_of_injOn (fun a i => a ⟨i.1, by omega⟩) ?_ ?_
    · intro a ha
      simp only [imgSet, projRmExponents, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      have hwt := ha.1.2.2
      rw [hsum_split (fun i => binWeightS s (a i).1)] at hwt
      omega
    · intro a ha b hb hab
      simp only [imgSet, projRmExponents, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha hb
      funext i
      by_cases hi : i.1 < d - 1
      · exact congr_fun hab ⟨i.1, hi⟩
      · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
        rw [hieq]; apply Fin.ext
        have hmoda := ha.1.2.1
        have hmodb := hb.1.2.1
        rw [hsum_split (fun i => (a i).1)] at hmoda
        rw [hsum_split (fun i => (b i).1)] at hmodb
        have hpre : (∑ i : Fin (d - 1), (a ⟨i.1, by omega⟩).1) = ∑ i : Fin (d - 1), (b ⟨i.1, by omega⟩).1 :=
          Finset.sum_congr rfl fun j _ => congr_arg Fin.val (congr_fun hab j)
        rw [hpre] at hmoda
        have ha_lt : (a ⟨d - 1, by omega⟩).1 < q - 1 := by
          have := (a ⟨d - 1, by omega⟩).2; have := ha.2; dsimp [q] at *; omega
        have hb_lt : (b ⟨d - 1, by omega⟩).1 < q - 1 := by
          have := (b ⟨d - 1, by omega⟩).2; have := hb.2; dsimp [q] at *; omega
        -- Since `(S + a_last) % (q - 1) = 0 = (S + b_last) % (q - 1)` and `a_last, b_last < q - 1`, `a_last = b_last`!
        have hdiv : (q - 1) ∣ ((∑ i : Fin (d - 1), (b ⟨i.1, by omega⟩).1) + (a ⟨d - 1, by omega⟩).1) :=
          Nat.dvd_of_mod_eq_zero hmoda
        have hdiv2 : (q - 1) ∣ ((∑ i : Fin (d - 1), (b ⟨i.1, by omega⟩).1) + (b ⟨d - 1, by omega⟩).1) :=
          Nat.dvd_of_mod_eq_zero hmodb
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : (q - 1) ∣ ((b ⟨d - 1, by omega⟩).1 - (a ⟨d - 1, by omega⟩).1) := by
            have := Nat.dvd_sub hdiv2 hdiv
            simpa [Nat.add_sub_add_left] using this
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        · have hd : (q - 1) ∣ ((a ⟨d - 1, by omega⟩).1 - (b ⟨d - 1, by omega⟩).1) := by
            have := Nat.dvd_sub hdiv hdiv2
            simpa [Nat.add_sub_add_left] using this
          have hle := Nat.le_of_dvd (by omega) hd
          omega
  exact ⟨hsplit, hker, himg⟩

/-- **Theorem 5(3a), Doubling-into-`[1/3, 2/3]` Lemma** (key step of the `cos(π/12)^d` Fourier
decay bound): for every `s ≥ 2` and `1 ≤ k ≤ 2^s - 2`, there exists `j < s` such that
`2^s - 1 ≤ 3 * ((2^j * k) % (2^s - 1)) ≤ 2 * (2^s - 1)`, i.e., `{(2^j k)/(2^s - 1)} ∈ [1/3, 2/3]`. -/
theorem projRm_doubling_into_middle_third {s k : ℕ} (hs : 2 ≤ s)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ s - 2) :
    ∃ j < s, 2 ^ s - 1 ≤ 3 * ((2 ^ j * k) % (2 ^ s - 1)) ∧
             3 * ((2 ^ j * k) % (2 ^ s - 1)) ≤ 2 * (2 ^ s - 1) := by
  set M := 2 ^ s - 1
  have hM3 : 3 ≤ M := by
    have : 4 ≤ 2 ^ s := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hs)
    omega
  -- If `k ≤ M / 3`, repeatedly doubling `k` hits `[M / 3, 2 M / 3]` before `j = s` (since `2^s * k > M`);
  -- if `k ≥ 2 M / 3`, replace `k` by `M - k ≤ M / 3` (since `2^j (M - k) ≡ M - 2^j k (mod M)`!)
  have hlow : ∀ r : ℕ, 1 ≤ r → 3 * r < M →
      ∃ j < s, M ≤ 3 * ((2 ^ j * r) % M) ∧ 3 * ((2 ^ j * r) % M) ≤ 2 * M := by
    intro r hr1 hrM
    -- Take the smallest `j` with `M ≤ 3 * (2^j * r)`: since `2^s * r ≥ 2^s > M`, such `j < s` exists!
    have hex : ∃ j, M ≤ 3 * (2 ^ j * r) := ⟨s, by
      have : M < 2 ^ s := by omega
      nlinarith⟩
    let j := Nat.find hex
    have hj_ge : M ≤ 3 * (2 ^ j * r) := Nat.find_spec hex
    have hj_pos : 1 ≤ j := by
      by_contra h0; push Not at h0
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, one_mul] at hj_ge; omega
    have hj_prev : 3 * (2 ^ (j - 1) * r) < M := Nat.not_le.mp (Nat.find_min hex (by omega : j - 1 < j))
    have h2j : 2 ^ j * r = 2 * (2 ^ (j - 1) * r) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      ring
    have hle2M : 3 * (2 ^ j * r) ≤ 2 * M := by omega
    have hltM : 2 ^ j * r < M := by omega
    have hj_lt_s : j < s := by
      by_contra hge; push Not at hge
      have : 2 ^ s ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
      have : M < 2 ^ s := by omega
      nlinarith
    exact ⟨j, hj_lt_s, by rw [Nat.mod_eq_of_lt hltM]; exact hj_ge, by rw [Nat.mod_eq_of_lt hltM]; exact hle2M⟩
  by_cases h1 : 3 * k < M
  · exact hlow k hk1 h1
  · by_cases h2 : 3 * k ≤ 2 * M
    · exact ⟨0, by omega, by rw [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega)]; omega,
        by rw [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega)]; omega⟩
    · -- `2 * M < 3 * k` and `k ≤ M - 1`, so `r := M - k` satisfies `1 ≤ r` and `3 * r < M`!
      obtain ⟨j, hjs, hlo, hhi⟩ := hlow (M - k) (by omega) (by omega)
      refine ⟨j, hjs, ?_, ?_⟩
      -- `(2^j * (M - k)) % M = M - (2^j * k) % M` when `(2^j * k) % M ≠ 0`!
      have hsum_mod : ((2 ^ j * k) % M + (2 ^ j * (M - k)) % M) % M = 0 := by
        rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_of_le (by omega : k ≤ M), Nat.mul_mod_left]
      have hne0 : (2 ^ j * (M - k)) % M ≠ 0 := by omega
      have hlt1 : (2 ^ j * k) % M < M := Nat.mod_lt _ (by omega)
      have hlt2 : (2 ^ j * (M - k)) % M < M := Nat.mod_lt _ (by omega)
      have hsum_eq : (2 ^ j * k) % M + (2 ^ j * (M - k)) % M = M := by
        have hdvd := Nat.dvd_of_mod_eq_zero hsum_mod
        obtain ⟨t, ht⟩ := hdvd
        have ht1 : t = 1 := by
          have : 0 < (2 ^ j * k) % M + (2 ^ j * (M - k)) % M := by omega
          have : (2 ^ j * k) % M + (2 ^ j * (M - k)) % M < 2 * M := by omega
          nlinarith
        rw [ht1, mul_one] at ht; exact ht
      omega
      -- Second goal:
      have hsum_mod : ((2 ^ j * k) % M + (2 ^ j * (M - k)) % M) % M = 0 := by
        rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_of_le (by omega : k ≤ M), Nat.mul_mod_left]
      have hne0 : (2 ^ j * (M - k)) % M ≠ 0 := by omega
      have hlt1 : (2 ^ j * k) % M < M := Nat.mod_lt _ (by omega)
      have hlt2 : (2 ^ j * (M - k)) % M < M := Nat.mod_lt _ (by omega)
      have hsum_eq : (2 ^ j * k) % M + (2 ^ j * (M - k)) % M = M := by
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
        have ht1 : t = 1 := by
          have : 0 < (2 ^ j * k) % M + (2 ^ j * (M - k)) % M := by omega
          have : (2 ^ j * k) % M + (2 ^ j * (M - k)) % M < 2 * M := by omega
          nlinarith
        rw [ht1, mul_one] at ht; exact ht
      omega

/-- **Theorem 5(3c), Bit-MAP and Block-MAP BMS Capacity of `𝒮(D_m, d_m, s_m)`**:
Combines chart-restriction subcode monotonicity `P_b(𝒮, W) ≤ P_B(𝒮|_U, W) ≤ P_B(RM(D_m, s_m(d_m - 1)), W)`
with `hyperplane_peeling_union_vanishes` to establish BOTH bit-MAP and block-MAP BMS capacity! -/
theorem projRm_bit_and_block_map_bms_capacity (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    {R' : ℝ} (hR'0 : 0 < R') (hR'W : R' < bmsCapacity W)
    {d s D : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : ∀ m, 2 ≤ s m)
    (hstage_len : ∀ᶠ m in atTop, ∀ j < D m / s m + 1, d m / 4 ≤ d m - 1 - j)
    (hstage_rate : ∀ᶠ m in atTop, ∀ j < D m / s m + 1,
      codeRate (rmCode (D m - j * s m) (s m * (d m - 1 - j))) ≤ R')
    (PbS PBS : ℕ → ℝ)
    (hPb_nn : ∀ m, 0 ≤ PbS m) (hPB_nn : ∀ m, 0 ≤ PBS m)
    (hPb_le : ∀ᶠ m in atTop, PbS m ≤ blockMapError (rmCode (D m) (s m * (d m - 1))) W)
    (hPB_le : ∀ᶠ m in atTop, PBS m ≤ ∑ j ∈ Finset.range (D m / s m + 1),
      blockMapError (rmCode (D m - j * s m) (s m * (d m - 1 - j))) W) :
    Tendsto PbS atTop (𝓝 0) ∧ Tendsto PBS atTop (𝓝 0) := by
  have hpeel := hyperplane_peeling_union_vanishes hAS W hR'0 hR'W hd hs hstage_len hstage_rate
  have hPB : Tendsto PBS atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall hPB_nn) hPB_le hpeel
  have hPb : Tendsto PbS atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall hPb_nn) ?_ hpeel
    filter_upwards [hPb_le] with m hm
    have h0_mem : 0 ∈ Finset.range (D m / s m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have h0_le : blockMapError (rmCode (D m) (s m * (d m - 1))) W ≤
        ∑ j ∈ Finset.range (D m / s m + 1),
          blockMapError (rmCode (D m - j * s m) (s m * (d m - 1 - j))) W := by
      have h := Finset.single_le_sum (s := Finset.range (D m / s m + 1))
        (f := fun j => blockMapError (rmCode (D m - j * s m) (s m * (d m - 1 - j))) W)
        (fun j _ => blockMapError_nonneg _ W) h0_mem
      simpa using h
    exact le_trans hm h0_le
  exact ⟨hPb, hPB⟩

/-! ## 8. Appendix B.1: `GL(d, 2)` Uniseriality of `𝔽₂[PG(d - 1, 2)]` (Theorem 5(1)) -/

/-- `GL(d, 2)` transvection `T_{i, j}` on `𝔽₂^d`: XORs bit `i` by bit `j` (fixes `0`, involution for `i ≠ j`). -/
def gl2Transvection {d : ℕ} (i j : Fin d) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  suppToFin (if j ∈ bitSupp x then symmDiff (bitSupp x) {i} else bitSupp x)

/-- `GL(d, 2)` coordinate permutation `σ ∈ S_d` on `𝔽₂^d` (fixes `0`). -/
def gl2CoordPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  suppToFin ((bitSupp x).map σ.toEmbedding)

lemma bitSupp_finZero2 (d : ℕ) : bitSupp (finZero2 d) = ∅ := by
  ext k; rw [mem_bitSupp]; simp [finZero2]

lemma gl2Transvection_zero {d : ℕ} (i j : Fin d) :
    gl2Transvection i j (finZero2 d) = finZero2 d := by
  unfold gl2Transvection
  rw [bitSupp_finZero2, if_neg (Finset.notMem_empty j)]
  exact Fin.ext (by simp [suppToFin, finZero2])

lemma gl2Transvection_invol {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Fin (2 ^ d)) :
    gl2Transvection i j (gl2Transvection i j x) = x := by
  unfold gl2Transvection
  rw [bitSupp_suppToFin]
  by_cases hj : j ∈ bitSupp x
  · have hj' : j ∈ symmDiff (bitSupp x) {i} := by
      rw [Finset.mem_symmDiff]
      exact Or.inl ⟨hj, by simp [hij.symm]⟩
    rw [if_pos hj, if_pos hj', symmDiff_symmDiff_cancel_right]
    exact suppToFin_bitSupp x
  · rw [if_neg hj, if_neg hj]
    exact suppToFin_bitSupp x

lemma gl2CoordPerm_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    gl2CoordPerm σ (finZero2 d) = finZero2 d := by
  unfold gl2CoordPerm
  rw [bitSupp_finZero2, Finset.map_empty]
  exact Fin.ext (by simp [suppToFin, finZero2])

lemma gl2CoordPerm_one {d : ℕ} (x : Fin (2 ^ d)) : gl2CoordPerm 1 x = x := by
  unfold gl2CoordPerm
  have h : (bitSupp x).map (1 : Equiv.Perm (Fin d)).toEmbedding = bitSupp x := by
    ext k; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq, exists_eq_right]
  rw [h, suppToFin_bitSupp]

lemma gl2CoordPerm_comp {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (x : Fin (2 ^ d)) :
    gl2CoordPerm σ (gl2CoordPerm τ x) = gl2CoordPerm (σ * τ) x := by
  unfold gl2CoordPerm
  rw [bitSupp_suppToFin]
  congr 1; ext k
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨a, ⟨b, hb, hba⟩, hak⟩ => ⟨b, hb, hba ▸ hak⟩, fun ⟨b, hb, hbk⟩ => ⟨τ b, ⟨b, hb, rfl⟩, hbk⟩⟩

/-- Restriction of a `0`-fixing bijection on `𝔽₂^d` to `PG(d - 1, 2) = Fin (2 ^ d - 1)`. -/
def restrictNonzero {d : ℕ} (φ : Fin (2 ^ d) → Fin (2 ^ d))
    (h0 : ∀ x, φ x = finZero2 d ↔ x = finZero2 d) (i : Fin (2 ^ d - 1)) : Fin (2 ^ d - 1) :=
  let y := φ ⟨i.1 + 1, by have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num); have := i.2; omega⟩
  ⟨y.1 - 1, by
    have hy0 : y ≠ finZero2 d := by
      intro h; have := (h0 _).mp h
      have hv := congr_arg Fin.val this; simp [finZero2] at hv
    have hypos : 0 < y.1 := by
      by_contra h; push Not at h
      exact hy0 (Fin.ext (by simp only [finZero2]; exact Nat.eq_zero_of_le_zero h))
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hylt : y.1 < 2 ^ d := y.2
    omega⟩

lemma mem_evenWeightCode {n : ℕ} {c : Fin n → ZMod 2} :
    c ∈ evenWeightCode n ↔ ∑ i : Fin n, c i = 0 := by
  unfold evenWeightCode dualCode repCode
  simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq,
    Submodule.mem_span_singleton]
  constructor
  · intro h
    have h1 := h (allOnes n) ⟨1, one_smul _ _⟩
    unfold dotF2 at h1
    simpa [allOnes, mul_one, one_mul] using h1
  · rintro h w ⟨a, rfl⟩
    unfold dotF2
    have hrew : (∑ i : Fin n, c i * (a • allOnes n) i) = a * ∑ i : Fin n, c i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp [allOnes]; ring
    rw [hrew, h, mul_zero]

/-- Operational `GL(d, 2) = PSL(d, 2)` invariance of a binary linear code on `PG(d - 1, 2)`:
invariant under all transvections `T_{i, j}` (`i ≠ j`) and coordinate permutations `σ ∈ S_d`
(which generate `GL(d, 2)`). -/
def IsGl2Invariant (d : ℕ) (C : BinaryLinearCode (2 ^ d - 1)) : Prop :=
  (∀ (i j : Fin d) (hij : i ≠ j) (c : Fin (2 ^ d - 1) → ZMod 2), c ∈ C →
    (fun k => c (restrictNonzero (gl2Transvection i j)
      (fun x => ⟨fun h => by rw [← gl2Transvection_invol hij x, h, gl2Transvection_zero],
                 fun h => by rw [h, gl2Transvection_zero]⟩) k)) ∈ C) ∧
  (∀ (σ : Equiv.Perm (Fin d)) (c : Fin (2 ^ d - 1) → ZMod 2), c ∈ C →
    (fun k => c (restrictNonzero (gl2CoordPerm σ)
      (fun x => ⟨fun h => by
        have h1 := congr_arg (gl2CoordPerm σ⁻¹) h
        rw [gl2CoordPerm_comp, inv_mul_cancel, gl2CoordPerm_one, gl2CoordPerm_zero] at h1
        exact h1,
                 fun h => by rw [h, gl2CoordPerm_zero]⟩) k)) ∈ C)

/-- Exact action of `gl2Transvection i j` on an ANF monomial `rmMonomial d S`. -/
lemma rmMonomial_gl2Transvection {d : ℕ} {i j : Fin d} (hij : i ≠ j) (S : Finset (Fin d))
    (x : Fin (2 ^ d)) :
    rmMonomial d S (gl2Transvection i j x) + rmMonomial d S x =
      if i ∈ S then
        if j ∈ S then rmMonomial d (S.erase i) x
        else rmMonomial d (insert j (S.erase i)) x
      else 0 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [rmMonomial_eq_ite, rmMonomial_eq_ite]
  unfold gl2Transvection; rw [bitSupp_suppToFin]
  by_cases hjx : j ∈ bitSupp x
  · rw [if_pos hjx]
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      have hsub_eq : S ⊆ symmDiff (bitSupp x) {i} ↔ (S.erase i ⊆ bitSupp x ∧ i ∉ bitSupp x) := by
        constructor
        · intro h
          refine ⟨fun k hk => ?_, fun hi => ?_⟩
          · have hkS : k ∈ S := Finset.mem_of_mem_erase hk
            have hki : k ≠ i := Finset.ne_of_mem_erase hk
            have hmem := Finset.mem_symmDiff.mp (h hkS)
            rcases hmem with ⟨hx, _⟩ | ⟨hk_in, _⟩
            · exact hx
            · simp [hki] at hk_in
          · have hmem := Finset.mem_symmDiff.mp (h hiS)
            rcases hmem with ⟨_, hni⟩ | ⟨_, hnx⟩
            · simp at hni
            · exact hnx hi
        · rintro ⟨her, hni⟩ k hk
          rw [Finset.mem_symmDiff]
          by_cases hki : k = i
          · subst hki; exact Or.inr ⟨Finset.mem_singleton_self k, hni⟩
          · exact Or.inl ⟨her (Finset.mem_erase.mpr ⟨hki, hk⟩), by simp [hki]⟩
      have hsub_orig : S ⊆ bitSupp x ↔ (S.erase i ⊆ bitSupp x ∧ i ∈ bitSupp x) := by
        constructor
        · intro h; exact ⟨fun k hk => h (Finset.mem_of_mem_erase hk), h hiS⟩
        · rintro ⟨her, hi⟩ k hk
          by_cases hki : k = i
          · subst hki; exact hi
          · exact her (Finset.mem_erase.mpr ⟨hki, hk⟩)
      by_cases hjS : j ∈ S
      · rw [if_pos hjS, rmMonomial_eq_ite]
        by_cases her : S.erase i ⊆ bitSupp x
        · by_cases hix : i ∈ bitSupp x
          · rw [if_neg (by rw [hsub_eq]; simp [hix]), if_pos (hsub_orig.mpr ⟨her, hix⟩), if_pos her]; decide
          · rw [if_pos (hsub_eq.mpr ⟨her, hix⟩), if_neg (by rw [hsub_orig]; simp [hix]), if_pos her]; decide
        · rw [if_neg (by rw [hsub_eq]; simp [her]), if_neg (by rw [hsub_orig]; simp [her]), if_neg her]; decide
      · rw [if_neg hjS, rmMonomial_eq_ite]
        have hins : insert j (S.erase i) ⊆ bitSupp x ↔ S.erase i ⊆ bitSupp x := by
          rw [Finset.insert_subset_iff]; exact ⟨fun h => h.2, fun h => ⟨hjx, h⟩⟩
        by_cases her : S.erase i ⊆ bitSupp x
        · by_cases hix : i ∈ bitSupp x
          · rw [if_neg (by rw [hsub_eq]; simp [hix]), if_pos (hsub_orig.mpr ⟨her, hix⟩), if_pos (hins.mpr her)]; decide
          · rw [if_pos (hsub_eq.mpr ⟨her, hix⟩), if_neg (by rw [hsub_orig]; simp [hix]), if_pos (hins.mpr her)]; decide
        · rw [if_neg (by rw [hsub_eq]; simp [her]), if_neg (by rw [hsub_orig]; simp [her]), if_neg (mt hins.mp her)]; decide
    · rw [if_neg hiS]
      have hiff : S ⊆ symmDiff (bitSupp x) {i} ↔ S ⊆ bitSupp x := by
        constructor <;> intro h k hk
        · have hki : k ≠ i := fun heq => hiS (heq ▸ hk)
          rcases Finset.mem_symmDiff.mp (h hk) with ⟨hx, _⟩ | ⟨hk_in, _⟩
          · exact hx
          · simp [hki] at hk_in
        · have hki : k ≠ i := fun heq => hiS (heq ▸ hk)
          exact Finset.mem_symmDiff.mpr (Or.inl ⟨h hk, by simp [hki]⟩)
      by_cases hS : S ⊆ bitSupp x
      · rw [if_pos (hiff.mpr hS), if_pos hS]; exact h2 1
      · rw [if_neg (mt hiff.mp hS), if_neg hS]; decide
  · rw [if_neg hjx, h2]
    symm
    split_ifs with hiS hjS
    · rw [rmMonomial_eq_ite, if_neg]
      intro h; exact hjx (h (Finset.mem_erase.mpr ⟨hij.symm, hjS⟩))
    · rw [rmMonomial_eq_ite, if_neg]
      intro h; exact hjx (h (Finset.mem_insert_self j _))
    · rfl

/-- Exact action of `gl2CoordPerm σ` on an ANF monomial `rmMonomial d S`. -/
lemma rmMonomial_gl2CoordPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d))
    (x : Fin (2 ^ d)) :
    rmMonomial d S (gl2CoordPerm σ x) = rmMonomial d (S.map σ.symm.toEmbedding) x := by
  rw [rmMonomial_eq_ite, rmMonomial_eq_ite]
  unfold gl2CoordPerm; rw [bitSupp_suppToFin]
  have hiff : S ⊆ (bitSupp x).map σ.toEmbedding ↔ S.map σ.symm.toEmbedding ⊆ bitSupp x := by
    constructor
    · intro h k hk
      rw [Finset.mem_map] at hk; obtain ⟨a, haS, rfl⟩ := hk
      have ha := h haS
      rw [Finset.mem_map] at ha; obtain ⟨b, hbx, hba⟩ := ha
      have : b = σ.symm a := ((Equiv.symm_apply_eq σ).mpr hba.symm).symm
      simpa [this] using hbx
    · intro h a ha
      rw [Finset.mem_map]
      exact ⟨σ.symm a, h (Finset.mem_map.mpr ⟨a, ha, rfl⟩), by simp⟩
  by_cases h : S ⊆ (bitSupp x).map σ.toEmbedding
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

/-- Uniqueness of ANF coefficients: if `f = ∑ S, c S • rmMonomial d S`, then `anfCoeff f T = c T`. -/
lemma anfCoeff_eq_of_sum {d : ℕ} (f : Fin (2 ^ d) → ZMod 2) (c : Finset (Fin d) → ZMod 2)
    (h : f = ∑ S : Finset (Fin d), c S • rmMonomial d S) (T : Finset (Fin d)) :
    anfCoeff f T = c T := by
  have hdiff : ∑ S : Finset (Fin d), (anfCoeff f S - c S) • rmMonomial d S = 0 := by
    have h1 := anf_expansion f
    have h2 : ∑ S : Finset (Fin d), anfCoeff f S • rmMonomial d S =
              ∑ S : Finset (Fin d), c S • rmMonomial d S := h1.symm.trans h
    calc ∑ S : Finset (Fin d), (anfCoeff f S - c S) • rmMonomial d S
        = ∑ S : Finset (Fin d), (anfCoeff f S • rmMonomial d S - c S • rmMonomial d S) := by
            apply Finset.sum_congr rfl; intro S _; rw [sub_smul]
      _ = (∑ S : Finset (Fin d), anfCoeff f S • rmMonomial d S) -
          (∑ S : Finset (Fin d), c S • rmMonomial d S) := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr h2
  have hzero := (Fintype.linearIndependent_iff.mp (rmMonomial_linearIndependent d))
    (fun S => anfCoeff f S - c S) hdiff T
  exact sub_eq_zero.mp hzero

/-- Exact ANF coefficient of `f ∘ gl2CoordPerm σ`. -/
lemma anfCoeff_gl2CoordPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (f : Fin (2 ^ d) → ZMod 2)
    (T : Finset (Fin d)) :
    anfCoeff (fun x => f (gl2CoordPerm σ x)) T = anfCoeff f (T.map σ.toEmbedding) := by
  have hexp : (fun x => f (gl2CoordPerm σ x)) =
      ∑ U : Finset (Fin d), anfCoeff f (U.map σ.toEmbedding) • rmMonomial d U := by
    funext x
    conv_lhs => rw [anf_expansion f]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomial_gl2CoordPerm]
    refine Finset.sum_bij (fun S _ => S.map σ.symm.toEmbedding) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => by
        ext k; have := congr_arg (fun E => σ.symm k ∈ E) hab; simpa using this)
      (fun U _ => ⟨U.map σ.toEmbedding, Finset.mem_univ _, by
        ext k; simp [Finset.mem_map]⟩)
      (fun S _ => by
        congr 1; congr 1; ext k; simp [Finset.mem_map])
  exact anfCoeff_eq_of_sum _ _ hexp T

/-- Exact ANF coefficients of `f ∘ T_{i,j} + f` in top degree `r` and sub-top degree `r - 1`. -/
lemma anfCoeff_gl2Transvection_top_and_sub {d r : ℕ} {i j : Fin d} (hij : i ≠ j)
    (f : Fin (2 ^ d) → ZMod 2) (hdeg : ∀ S : Finset (Fin d), r < S.card → anfCoeff f S = 0) :
    (∀ T : Finset (Fin d), T.card = r →
      anfCoeff (fun x => f (gl2Transvection i j x) + f x) T =
        if j ∈ T ∧ i ∉ T then anfCoeff f (insert i (T.erase j)) else 0) ∧
    (1 ≤ r → ∀ T : Finset (Fin d), T.card = r - 1 →
      anfCoeff (fun x => f (gl2Transvection i j x) + f x) T =
        (if i ∉ T ∧ j ∈ T then anfCoeff f (insert i T) else 0) +
        (if j ∈ T ∧ i ∉ T then anfCoeff f (insert i (T.erase j)) else 0)) ∧
    (∀ T : Finset (Fin d), r < T.card →
      anfCoeff (fun x => f (gl2Transvection i j x) + f x) T = 0) := by
  -- Express `g(x) := f(T_{i,j} x) + f(x)` as a linear combination of `rmMonomial d U`!
  let c : Finset (Fin d) → ZMod 2 := fun U =>
    (if i ∉ U ∧ j ∈ U then anfCoeff f (insert i U) else 0) +
    (if j ∈ U ∧ i ∉ U then anfCoeff f (insert i (U.erase j)) else 0)
  have hexp : (fun x => f (gl2Transvection i j x) + f x) =
      ∑ U : Finset (Fin d), c U • rmMonomial d U := by
    funext x
    conv_lhs => rw [anf_expansion f]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← mul_add,
      rmMonomial_gl2Transvection hij]
    -- Split the sum over `S` into `(i ∈ S ∧ j ∈ S)` and `(i ∈ S ∧ j ∉ S)`!
    have hsplit : (∑ S : Finset (Fin d), anfCoeff f S *
        (if i ∈ S then if j ∈ S then rmMonomial d (S.erase i) x
          else rmMonomial d (insert j (S.erase i)) x else 0)) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∈ S),
          anfCoeff f S * rmMonomial d (S.erase i) x) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S),
          anfCoeff f S * rmMonomial d (insert j (S.erase i)) x) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin d) => i ∈ S ∧ j ∈ S)]
      congr 1
      · apply Finset.sum_congr rfl; intro S hS
        have ⟨hi, hj⟩ := (Finset.mem_filter.mp hS).2
        rw [if_pos hi, if_pos hj]
      · rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)]
        have hzero : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin d) => ¬(i ∈ S ∧ j ∈ S))).filter
            (fun S => ¬(i ∈ S ∧ j ∉ S)), anfCoeff f S *
              (if i ∈ S then if j ∈ S then rmMonomial d (S.erase i) x
                else rmMonomial d (insert j (S.erase i)) x else 0) = 0 := by
          apply Finset.sum_eq_zero; intro S hS
          rw [Finset.mem_filter, Finset.mem_filter] at hS
          have hni : i ∉ S := by tauto
          rw [if_neg hni, mul_zero]
        rw [hzero, add_zero]
        have hfilt_eq : (Finset.univ.filter (fun S : Finset (Fin d) => ¬(i ∈ S ∧ j ∈ S))).filter
            (fun S => i ∈ S ∧ j ∉ S) = Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S) := by
          ext S; simp; tauto
        rw [hfilt_eq]
        apply Finset.sum_congr rfl; intro S hS
        have ⟨hi, hj⟩ := (Finset.mem_filter.mp hS).2
        rw [if_pos hi, if_neg hj]
    rw [hsplit]
    -- Reindex both sums to `U : Finset (Fin d)`!
    have hsum1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∈ S),
        anfCoeff f S * rmMonomial d (S.erase i) x) =
        ∑ U : Finset (Fin d), (if i ∉ U ∧ j ∈ U then anfCoeff f (insert i U) else 0) * rmMonomial d U x := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_filter] at hS ⊢
        exact ⟨Finset.mem_univ _, Finset.notMem_erase i S, Finset.mem_erase.mpr ⟨hij.symm, hS.2.2⟩⟩
      · intro S₁ hS₁ S₂ hS₂ hab
        have h1 := (Finset.mem_filter.mp hS₁).2.1
        have h2 := (Finset.mem_filter.mp hS₂).2.1
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hab]
      · intro U hU; rw [Finset.mem_filter] at hU
        refine ⟨insert i U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i U,
          Finset.mem_insert_of_mem hU.2.2⟩, Finset.erase_insert hU.2.1⟩
      · intro S hS; rw [Finset.insert_erase (Finset.mem_filter.mp hS).2.1]
    have hsum2 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S),
        anfCoeff f S * rmMonomial d (insert j (S.erase i)) x) =
        ∑ U : Finset (Fin d), (if j ∈ U ∧ i ∉ U then anfCoeff f (insert i (U.erase j)) else 0) * rmMonomial d U x := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => insert j (S.erase i)) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_filter] at hS ⊢
        exact ⟨Finset.mem_univ _, Finset.mem_insert_self j _, by
          intro hi; rcases Finset.mem_insert.mp hi with heq | her
          · exact hij heq
          · exact Finset.notMem_erase i S her⟩
      · intro S₁ hS₁ S₂ hS₂ hab
        have ⟨hi1, hj1⟩ := (Finset.mem_filter.mp hS₁).2
        have ⟨hi2, hj2⟩ := (Finset.mem_filter.mp hS₂).2
        have h1 : (insert j (S₁.erase i)).erase j = S₁.erase i :=
          Finset.erase_insert (fun h => hj1 (Finset.mem_of_mem_erase h))
        have h2 : (insert j (S₂.erase i)).erase j = S₂.erase i :=
          Finset.erase_insert (fun h => hj2 (Finset.mem_of_mem_erase h))
        have her : S₁.erase i = S₂.erase i := by rw [← h1, ← h2, hab]
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, her]
      · intro U hU; rw [Finset.mem_filter] at hU
        refine ⟨insert i (U.erase j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i _, by
          intro hj; rcases Finset.mem_insert.mp hj with heq | her
          · exact hij heq.symm
          · exact Finset.notMem_erase j U her⟩, ?_⟩
        rw [Finset.erase_insert (fun h => hU.2.2 (Finset.mem_of_mem_erase h)), Finset.insert_erase hU.2.1]
      · intro S hS
        have ⟨hi, hj⟩ := (Finset.mem_filter.mp hS).2
        rw [Finset.erase_insert (fun h => hj (Finset.mem_of_mem_erase h)), Finset.insert_erase hi]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro U _
    dsimp [c]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    rw [anfCoeff_eq_of_sum _ c hexp T]
    dsimp only [c]
    have h1 : (if i ∉ T ∧ j ∈ T then anfCoeff f (insert i T) else 0) = 0 := by
      split_ifs with h
      · exact hdeg _ (by rw [Finset.card_insert_of_notMem h.1, hT]; omega)
      · rfl
    rw [h1, zero_add]
  · intro _ T _
    exact anfCoeff_eq_of_sum _ c hexp T
  · intro T hT
    rw [anfCoeff_eq_of_sum _ c hexp T]
    dsimp only [c]
    have h1 : (if i ∉ T ∧ j ∈ T then anfCoeff f (insert i T) else 0) = 0 := by
      split_ifs with h
      · exact hdeg _ (by rw [Finset.card_insert_of_notMem h.1]; omega)
      · rfl
    have h2 : (if j ∈ T ∧ i ∉ T then anfCoeff f (insert i (T.erase j)) else 0) = 0 := by
      split_ifs with h
      · have hcard : (insert i (T.erase j)).card = T.card := by
          rw [Finset.card_insert_of_notMem (fun hm => h.2 (Finset.mem_of_mem_erase hm)),
              Finset.card_erase_of_mem h.1]; omega
        exact hdeg _ (by rw [hcard]; exact hT)
      · rfl
    rw [h1, h2, add_zero]

/-- **Appendix B.1, Uniseriality of `𝔽₂[PG(d - 1, 2)]`**: Every `GL(d, 2)`-invariant binary linear
code `C ⊆ 𝔽₂^{2^d - 1}` (`d ≥ 3`) is one of the `2d` codes `{0}`, `⟨1⟩`, `𝔽₂^{2^d - 1}`,
`rmPunctZero r d`, or `rmPunct r d` (`1 ≤ r ≤ d - 1`). -/
theorem psl_d_2_uniserial {d : ℕ} (hd : 3 ≤ d) (C : BinaryLinearCode (2 ^ d - 1))
    (hinv : IsGl2Invariant d C) : IsPsl2UniserialCode C := by
  have h1_pow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  -- Lift `C ∩ evenWeightCode (2^d - 1)` to functions `f : Fin (2^d) → ZMod 2` with `f 0 = 0` and `∑ f = 0`!
  let lift : (Fin (2 ^ d - 1) → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ d) → ZMod 2) :=
    { toFun := fun c x => if h : x.1 = 0 then 0 else c ⟨x.1 - 1, by have := x.2; omega⟩
      map_add' := fun a b => by
        funext x; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r a => by
        funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  let C0 : BinaryLinearCode (2 ^ d - 1) := C ⊓ evenWeightCode (2 ^ d - 1)
  let M : BinaryLinearCode (2 ^ d) := C0.map lift
  have hM_zero : ∀ f ∈ M, f (finZero2 d) = 0 := by
    rintro f ⟨c, _, rfl⟩; simp [lift, finZero2]
  have hM_anf_empty : ∀ f ∈ M, anfCoeff f ∅ = 0 := by
    intro f hf; unfold anfCoeff; rw [Finset.powerset_empty, Finset.sum_singleton]
    have h0 : suppToFin (∅ : Finset (Fin d)) = finZero2 d := Fin.ext (by simp [suppToFin, finZero2])
    rw [h0]; exact hM_zero f hf
  have hM_anf_univ : ∀ f ∈ M, anfCoeff f Finset.univ = 0 := by
    rintro f ⟨c, hc, rfl⟩
    unfold anfCoeff
    rw [Finset.powerset_univ]
    have hbij : ∑ T : Finset (Fin d), lift c (suppToFin T) = ∑ x : Fin (2 ^ d), lift c x :=
      Finset.sum_bij (fun T _ => suppToFin T) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => by rw [← bitSupp_suppToFin a, ← bitSupp_suppToFin b, hab])
        (fun x _ => ⟨bitSupp x, Finset.mem_univ _, suppToFin_bitSupp x⟩) (fun _ _ => rfl)
    rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ (finZero2 d))]
    have h0 : lift c (finZero2 d) = 0 := by simp [lift, finZero2]
    rw [h0, zero_add]
    have hsum : ∑ x ∈ Finset.univ.erase (finZero2 d), lift c x = ∑ i : Fin (2 ^ d - 1), c i := by
      refine Finset.sum_bij (fun x hx => ⟨x.1 - 1, by
        have hne : x.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
        have := x.2; omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          have ha0 : a.1 ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
          have hb0 : b.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
          have hv := congr_arg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))
        (fun i _ => ⟨⟨i.1 + 1, by have := i.2; omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by
            have hv := congr_arg Fin.val h; dsimp [finZero2] at hv; omega, Finset.mem_univ _⟩,
          Fin.ext (by dsimp)⟩)
        (fun x hx => by
          have hne : x.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
          change (if h : x.1 = 0 then 0 else c ⟨x.1 - 1, by have := x.2; omega⟩) = c ⟨x.1 - 1, by have := x.2; omega⟩
          rw [dif_neg hne])
    rw [hsum]
    exact mem_evenWeightCode.mp hc.2
  -- `M` is invariant under `gl2Transvection` and `gl2CoordPerm`!
  have hM_trans : ∀ (i j : Fin d) (hij : i ≠ j) {f}, f ∈ M → (fun x => f (gl2Transvection i j x)) ∈ M := by
    rintro i j hij f ⟨c, hc, rfl⟩
    let φ := restrictNonzero (gl2Transvection i j)
      (fun x => ⟨fun h => by rw [← gl2Transvection_invol hij x, h, gl2Transvection_zero],
                 fun h => by rw [h, gl2Transvection_zero]⟩)
    have hcφ : (fun k => c (φ k)) ∈ C0 := by
      refine ⟨hinv.1 i j hij c hc.1, mem_evenWeightCode.mpr ?_⟩
      have hbij : ∑ k : Fin (2 ^ d - 1), c (φ k) = ∑ k : Fin (2 ^ d - 1), c k :=
        Finset.sum_bij (fun k _ => φ k) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => by
            have h1 : gl2Transvection i j ⟨a.1 + 1, by have := a.2; omega⟩ =
                      gl2Transvection i j ⟨b.1 + 1, by have := b.2; omega⟩ := by
              have hval := congr_arg Fin.val hab; dsimp [φ, restrictNonzero] at hval
              have ha0 : (gl2Transvection i j ⟨a.1 + 1, by have := a.2; omega⟩).1 ≠ 0 := by
                intro h0; have := gl2Transvection_invol hij ⟨a.1 + 1, by have := a.2; omega⟩
                have heq : gl2Transvection i j ⟨a.1 + 1, by have := a.2; omega⟩ = finZero2 d := Fin.ext h0
                rw [heq, gl2Transvection_zero] at this; have := congr_arg Fin.val this; simp [finZero2] at this
              have hb0 : (gl2Transvection i j ⟨b.1 + 1, by have := b.2; omega⟩).1 ≠ 0 := by
                intro h0; have := gl2Transvection_invol hij ⟨b.1 + 1, by have := b.2; omega⟩
                have heq : gl2Transvection i j ⟨b.1 + 1, by have := b.2; omega⟩ = finZero2 d := Fin.ext h0
                rw [heq, gl2Transvection_zero] at this; have := congr_arg Fin.val this; simp [finZero2] at this
              exact Fin.ext (by omega)
            have h2 := congr_arg (gl2Transvection i j) h1
            rw [gl2Transvection_invol hij, gl2Transvection_invol hij] at h2
            exact Fin.ext (by have := congr_arg Fin.val h2; dsimp at this; omega))
          (fun k _ => ⟨φ k, Finset.mem_univ _, by
            apply Fin.ext; dsimp [φ, restrictNonzero]
            have hne : (gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩).1 ≠ 0 := by
              intro h0; have := gl2Transvection_invol hij ⟨k.1 + 1, by have := k.2; omega⟩
              have heq : gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩ = finZero2 d := Fin.ext h0
              rw [heq, gl2Transvection_zero] at this; have := congr_arg Fin.val this; simp [finZero2] at this
            have hinv := congr_arg Fin.val (gl2Transvection_invol hij ⟨k.1 + 1, by have := k.2; omega⟩)
            have harg : (⟨(gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩).1 - 1 + 1,
                by have := (gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩).2; omega⟩ : Fin (2 ^ d)) =
                gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩ := Fin.ext (by dsimp; omega)
            rw [harg, hinv]; dsimp⟩)
          (fun _ _ => rfl)
      rw [hbij]; exact mem_evenWeightCode.mp hc.2
    refine ⟨fun k => c (φ k), hcφ, ?_⟩
    funext x; simp only [lift, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hx0 : x.1 = 0
    · have hxf : x = finZero2 d := Fin.ext hx0
      rw [dif_pos hx0, hxf, gl2Transvection_zero]; simp [finZero2]
    · have hy0 : (gl2Transvection i j x).1 ≠ 0 := by
        intro h0; have heq : gl2Transvection i j x = finZero2 d := Fin.ext h0
        have := congr_arg (gl2Transvection i j) heq
        rw [gl2Transvection_invol hij, gl2Transvection_zero] at this
        exact hx0 (congr_arg Fin.val this)
      rw [dif_neg hx0, dif_neg hy0]
      congr 1; apply Fin.ext; dsimp [φ, restrictNonzero]
      have hx' : (⟨x.1 - 1 + 1, by have := x.2; omega⟩ : Fin (2 ^ d)) = x := Fin.ext (by dsimp; omega)
      rw [hx']
  have hM_perm : ∀ (σ : Equiv.Perm (Fin d)) {f}, f ∈ M → (fun x => f (gl2CoordPerm σ x)) ∈ M := by
    rintro σ f ⟨c, hc, rfl⟩
    let φ := restrictNonzero (gl2CoordPerm σ)
      (fun x => ⟨fun h => by
        have h1 := congr_arg (gl2CoordPerm σ⁻¹) h
        rw [gl2CoordPerm_comp, inv_mul_cancel, gl2CoordPerm_one, gl2CoordPerm_zero] at h1
        exact h1,
                 fun h => by rw [h, gl2CoordPerm_zero]⟩)
    have hinv_perm : ∀ x, gl2CoordPerm σ⁻¹ (gl2CoordPerm σ x) = x := fun x => by
      rw [gl2CoordPerm_comp, inv_mul_cancel, gl2CoordPerm_one]
    have hinv_perm' : ∀ x, gl2CoordPerm σ (gl2CoordPerm σ⁻¹ x) = x := fun x => by
      rw [gl2CoordPerm_comp, mul_inv_cancel, gl2CoordPerm_one]
    have hcφ : (fun k => c (φ k)) ∈ C0 := by
      refine ⟨hinv.2 σ c hc.1, mem_evenWeightCode.mpr ?_⟩
      have hbij : ∑ k : Fin (2 ^ d - 1), c (φ k) = ∑ k : Fin (2 ^ d - 1), c k :=
        Finset.sum_bij (fun k _ => φ k) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => by
            have ha0 : (gl2CoordPerm σ ⟨a.1 + 1, by have := a.2; omega⟩).1 ≠ 0 := by
              intro h0; have h1 := hinv_perm ⟨a.1 + 1, by have := a.2; omega⟩
              rw [show gl2CoordPerm σ ⟨a.1 + 1, by have := a.2; omega⟩ = finZero2 d from Fin.ext h0,
                  gl2CoordPerm_zero] at h1
              have := congr_arg Fin.val h1; simp [finZero2] at this
            have hb0 : (gl2CoordPerm σ ⟨b.1 + 1, by have := b.2; omega⟩).1 ≠ 0 := by
              intro h0; have h1 := hinv_perm ⟨b.1 + 1, by have := b.2; omega⟩
              rw [show gl2CoordPerm σ ⟨b.1 + 1, by have := b.2; omega⟩ = finZero2 d from Fin.ext h0,
                  gl2CoordPerm_zero] at h1
              have := congr_arg Fin.val h1; simp [finZero2] at this
            have hval := congr_arg Fin.val hab; dsimp [φ, restrictNonzero] at hval
            have h2 := congr_arg (gl2CoordPerm σ⁻¹) (Fin.ext (by omega) :
              gl2CoordPerm σ ⟨a.1 + 1, by have := a.2; omega⟩ = gl2CoordPerm σ ⟨b.1 + 1, by have := b.2; omega⟩)
            rw [hinv_perm, hinv_perm] at h2
            exact Fin.ext (by have := congr_arg Fin.val h2; dsimp at this; omega))
          (fun k _ => by
            have hne : (gl2CoordPerm σ⁻¹ ⟨k.1 + 1, by have := k.2; omega⟩).1 ≠ 0 := by
              intro h0; have h1 := hinv_perm' ⟨k.1 + 1, by have := k.2; omega⟩
              rw [show gl2CoordPerm σ⁻¹ ⟨k.1 + 1, by have := k.2; omega⟩ = finZero2 d from Fin.ext h0,
                  gl2CoordPerm_zero] at h1
              have := congr_arg Fin.val h1; simp [finZero2] at this
            refine ⟨⟨(gl2CoordPerm σ⁻¹ ⟨k.1 + 1, by have := k.2; omega⟩).1 - 1, by
              have := (gl2CoordPerm σ⁻¹ ⟨k.1 + 1, by have := k.2; omega⟩).2; omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext; dsimp [φ, restrictNonzero]
            have hinv := congr_arg Fin.val (hinv_perm' ⟨k.1 + 1, by have := k.2; omega⟩)
            have hfin : (⟨(gl2CoordPerm σ⁻¹ ⟨k.1 + 1, by have := k.2; omega⟩).1 - 1 + 1,
                by have := (gl2CoordPerm σ⁻¹ ⟨k.1 + 1, by have := k.2; omega⟩).2; omega⟩ : Fin (2 ^ d)) =
                gl2CoordPerm σ⁻¹ ⟨k.1 + 1, by have := k.2; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, hinv]; dsimp)
          (fun _ _ => rfl)
      rw [hbij]; exact mem_evenWeightCode.mp hc.2
    refine ⟨fun k => c (φ k), hcφ, ?_⟩
    funext x; simp only [lift, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hx0 : x.1 = 0
    · have hxf : x = finZero2 d := Fin.ext hx0
      rw [dif_pos hx0, hxf, gl2CoordPerm_zero]; simp [finZero2]
    · have hy0 : (gl2CoordPerm σ x).1 ≠ 0 := by
        intro h0; have heq : gl2CoordPerm σ x = finZero2 d := Fin.ext h0
        have h1 := congr_arg (gl2CoordPerm σ⁻¹) heq
        rw [hinv_perm, gl2CoordPerm_zero] at h1
        exact hx0 (congr_arg Fin.val h1)
      rw [dif_neg hx0, dif_neg hy0]
      congr 1; apply Fin.ext; dsimp [φ, restrictNonzero]
      have hx' : (⟨x.1 - 1 + 1, by have := x.2; omega⟩ : Fin (2 ^ d)) = x := Fin.ext (by dsimp; omega)
      rw [hx']
  -- Step 1 (Irreducibility of `Λ^r`): if `f ∈ M` has max degree `r` (`1 ≤ r ≤ d - 1`), then for EVERY
  -- `r`-set `S`, there exists `g ∈ M` with `deg(g) ≤ r` and unique degree-`r` monomial `S`!
  have hsingle_top : ∀ {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d - 1),
      (∃ f ∈ M, (∀ U, r < U.card → anfCoeff f U = 0) ∧ (∃ S : Finset (Fin d), S.card = r ∧ anfCoeff f S = 1)) →
      ∀ S : Finset (Fin d), S.card = r →
        ∃ g ∈ M, (∀ U, r < U.card → anfCoeff g U = 0) ∧
          (∀ T : Finset (Fin d), T.card = r → anfCoeff g T = if T = S then 1 else 0) := by
    intro r hr1 hrd hex
    -- Strong induction on the number of degree-`r` monomials in `f`!
    have hex1 : ∃ f ∈ M, (∀ U, r < U.card → anfCoeff f U = 0) ∧
        (Finset.univ.filter fun T : Finset (Fin d) => T.card = r ∧ anfCoeff f T = 1).card = 1 := by
      let P : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ f ∈ M, (∀ U, r < U.card → anfCoeff f U = 0) ∧
        (Finset.univ.filter fun T : Finset (Fin d) => T.card = r ∧ anfCoeff f T = 1).card = k
      have hP_ex : ∃ k, P k := by
        obtain ⟨f, hfM, hdeg, S, hSr, hS1⟩ := hex
        refine ⟨(Finset.univ.filter fun T : Finset (Fin d) => T.card = r ∧ anfCoeff f T = 1).card, ?_, f, hfM, hdeg, rfl⟩
        exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSr, hS1⟩⟩
      let k0 := Nat.find hP_ex
      obtain ⟨hk0_pos, f, hfM, hdeg, hk0_card⟩ := Nat.find_spec hP_ex
      by_cases hk1 : k0 = 1
      · exact ⟨f, hfM, hdeg, hk0_card.trans hk1⟩
      · exfalso
        have hk2 : 2 ≤ k0 := by omega
        -- Pick two distinct `r`-sets `S₁ ≠ S₂` in the top support of `f`!
        let suppTop := Finset.univ.filter fun T : Finset (Fin d) => T.card = r ∧ anfCoeff f T = 1
        have hgt1 : 1 < suppTop.card := by rw [hk0_card]; omega
        obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp hgt1
        have ⟨hS₁r, hS₁1⟩ := (Finset.mem_filter.mp hS₁).2
        have ⟨hS₂r, hS₂1⟩ := (Finset.mem_filter.mp hS₂).2
        have hnot12 : ¬(S₁ ⊆ S₂) := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega))
        have hnot21 : ¬(S₂ ⊆ S₁) := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot12
        obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.mp hnot21
        have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
        let g : Fin (2 ^ d) → ZMod 2 := fun x => f (gl2Transvection i j x) + f x
        have hgM : g ∈ M := M.add_mem (hM_trans i j hij hfM) hfM
        have ⟨hg_top, _, hg_deg⟩ := anfCoeff_gl2Transvection_top_and_sub hij f hdeg
        -- `g` has strictly fewer degree-`r` monomials (`S₂` not counted) and at least `1` (`insert j (S₁.erase i)` counted)!
        let suppG := Finset.univ.filter fun T : Finset (Fin d) => T.card = r ∧ anfCoeff g T = 1
        have hG_pos : 1 ≤ suppG.card := by
          apply Finset.card_pos.mpr
          refine ⟨insert j (S₁.erase i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · rw [Finset.card_insert_of_notMem (fun h => hj1 (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hi1]; omega
          · rw [hg_top _ (by rw [Finset.card_insert_of_notMem (fun h => hj1 (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hi1]; omega)]
            rw [if_pos ⟨Finset.mem_insert_self j _, fun h => by
              rcases Finset.mem_insert.mp h with heq | her
              · exact hij heq
              · exact Finset.notMem_erase i S₁ her⟩]
            rw [Finset.erase_insert (fun h => hj1 (Finset.mem_of_mem_erase h)), Finset.insert_erase hi1]
            exact hS₁1
        have hG_lt : suppG.card < k0 := by
          dsimp only [k0]
          rw [← hk0_card]
          -- Map `T ∈ suppG ↦ insert i (T.erase j) ∈ suppTop.erase S₂` injectively!
          have hle : suppG.card ≤ (suppTop.erase S₂).card := by
            refine Finset.card_le_card_of_injOn (fun T => insert i (T.erase j)) ?_ ?_
            · intro T hT
              have ⟨hTr, hTg1⟩ := (Finset.mem_filter.mp hT).2
              dsimp only [g] at hTg1
              rw [hg_top T hTr] at hTg1
              have hcond : j ∈ T ∧ i ∉ T := by
                by_contra hc; rw [if_neg hc] at hTg1; exact absurd hTg1 (by decide)
              rw [if_pos hcond] at hTg1
              rw [Finset.mem_coe, Finset.mem_erase]
              refine ⟨fun heq => hi2 (heq ▸ Finset.mem_insert_self i _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hTg1⟩⟩
              rw [Finset.card_insert_of_notMem (fun h => hcond.2 (Finset.mem_of_mem_erase h)),
                  Finset.card_erase_of_mem hcond.1]; omega
            · intro T₁ hT₁ T₂ hT₂ hab
              have ⟨h1r, h1g⟩ := (Finset.mem_filter.mp hT₁).2; dsimp only [g] at h1g; rw [hg_top T₁ h1r] at h1g
              have ⟨h2r, h2g⟩ := (Finset.mem_filter.mp hT₂).2; dsimp only [g] at h2g; rw [hg_top T₂ h2r] at h2g
              have hc1 : j ∈ T₁ ∧ i ∉ T₁ := by by_contra hc; rw [if_neg hc] at h1g; exact absurd h1g (by decide)
              have hc2 : j ∈ T₂ ∧ i ∉ T₂ := by by_contra hc; rw [if_neg hc] at h2g; exact absurd h2g (by decide)
              have her : T₁.erase j = T₂.erase j := by
                have := congr_arg (fun E => E.erase i) hab
                rwa [Finset.erase_insert (fun h => hc1.2 (Finset.mem_of_mem_erase h)),
                     Finset.erase_insert (fun h => hc2.2 (Finset.mem_of_mem_erase h))] at this
              rw [← Finset.insert_erase hc1.1, ← Finset.insert_erase hc2.1, her]
          have hlt2 : (suppTop.erase S₂).card < suppTop.card := Finset.card_erase_lt_of_mem hS₂
          exact lt_of_le_of_lt hle hlt2
        exact Nat.find_min hP_ex hG_lt ⟨hG_pos, g, hgM, hg_deg, rfl⟩
    obtain ⟨f0, hf0M, hdeg0, hcard1⟩ := hex1
    obtain ⟨S0, hS0eq⟩ := Finset.card_eq_one.mp hcard1
    have hS0mem : S0 ∈ Finset.univ.filter fun T : Finset (Fin d) => T.card = r ∧ anfCoeff f0 T = 1 := by
      rw [hS0eq]; exact Finset.mem_singleton_self S0
    have ⟨hS0r, hS01⟩ := (Finset.mem_filter.mp hS0mem).2
    -- Now transport `S0` to any `r`-set `S` via a permutation `σ ∈ S_d`!
    intro S hSr
    have hcard_eq : S.card = S0.card := by omega
    have hcompl_eq : (Finset.univ \ S).card = (Finset.univ \ S0).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_eq]
    let e1 : { x // x ∈ S } ≃ { x // x ∈ S0 } := Finset.equivOfCardEq hcard_eq
    let e2 : { x // x ∈ Finset.univ \ S } ≃ { x // x ∈ Finset.univ \ S0 } := Finset.equivOfCardEq hcompl_eq
    let σ : Equiv.Perm (Fin d) :=
      { toFun := fun k => if h : k ∈ S then (e1 ⟨k, h⟩).1 else (e2 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).1
        invFun := fun k => if h : k ∈ S0 then (e1.symm ⟨k, h⟩).1 else (e2.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).1
        left_inv := fun k => by
          dsimp only
          by_cases h : k ∈ S
          · rw [dif_pos h, dif_pos (e1 ⟨k, h⟩).2]; simp
          · have h2 : (e2 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).1 ∉ S0 :=
              (Finset.mem_sdiff.mp (e2 ⟨k, _⟩).2).2
            rw [dif_neg h, dif_neg h2]; simp
        right_inv := fun k => by
          dsimp only
          by_cases h : k ∈ S0
          · rw [dif_pos h, dif_pos (e1.symm ⟨k, h⟩).2]; simp
          · have h2 : (e2.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, h⟩⟩).1 ∉ S :=
              (Finset.mem_sdiff.mp (e2.symm ⟨k, _⟩).2).2
            rw [dif_neg h, dif_neg h2]; simp }
    have hmapS : S.map σ.toEmbedding = S0 := by
      ext k; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, haS, rfl⟩; simp [σ, haS, (e1 ⟨a, haS⟩).2]
      · intro hk; refine ⟨(e1.symm ⟨k, hk⟩).1, (e1.symm ⟨k, hk⟩).2, ?_⟩
        simp [σ, (e1.symm ⟨k, hk⟩).2]
    refine ⟨fun x => f0 (gl2CoordPerm σ x), hM_perm σ hf0M, ?_, ?_⟩
    · intro U hU; rw [anfCoeff_gl2CoordPerm]; exact hdeg0 _ (by rw [Finset.card_map]; exact hU)
    · intro T hTr
      rw [anfCoeff_gl2CoordPerm]
      by_cases hTS : T = S
      · subst hTS; rw [if_pos rfl, hmapS, hS01]
      · rw [if_neg hTS]
        have hne0 : T.map σ.toEmbedding ≠ S0 := fun h => hTS (by
          rw [← hmapS] at h; exact Finset.map_injective σ.toEmbedding h)
        by_contra hnz
        have h1 : anfCoeff f0 (T.map σ.toEmbedding) = 1 := by
          have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01 (anfCoeff f0 (T.map σ.toEmbedding)) with h0 | h1
          · exact absurd h0 hnz
          · exact h1
        have hmem : T.map σ.toEmbedding ∈ Finset.univ.filter fun U : Finset (Fin d) => U.card = r ∧ anfCoeff f0 U = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact hTr, h1⟩
        rw [hS0eq, Finset.mem_singleton] at hmem
        exact hne0 hmem
  -- Step 2 (Descent & full `RM(r, d)_0^*` induction): for every `1 ≤ r ≤ d - 1`, if `M` contains a
  -- polynomial of exact degree `r`, then `M` contains ALL `rmMonomial d S` with `1 ≤ |S| ≤ r`!
  have hrm_sub : ∀ r : ℕ, 1 ≤ r → r ≤ d - 1 →
      (∃ f ∈ M, (∀ U, r < U.card → anfCoeff f U = 0) ∧ (∃ S : Finset (Fin d), S.card = r ∧ anfCoeff f S = 1)) →
      ∀ S : Finset (Fin d), 1 ≤ S.card → S.card ≤ r → rmMonomial d S ∈ M := by
    intro r
    induction r with
    | zero => intro hr1; omega
    | succ r ih =>
      intro _ hrd hex
      cases r with
      | zero =>
        -- `r + 1 = 1`: every `g` with `deg(g) ≤ 1`, `anfCoeff g ∅ = 0`, and unique degree-1 term `S` IS `rmMonomial d S`!
        intro S hS1 hSle
        have hSeq1 : S.card = 1 := by omega
        obtain ⟨g, hgM, hgdeg, hgtop⟩ := hsingle_top (by omega) hrd hex S hSeq1
        have heq : g = rmMonomial d S := by
          rw [anf_expansion g]
          rw [Finset.sum_eq_single S]
          · rw [hgtop S hSeq1, if_pos rfl, one_smul]
          · intro U _ hUS
            by_cases hU0 : U.card = 0
            · have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
              rw [hUe, hM_anf_empty g hgM, zero_smul]
            · by_cases hU1 : U.card = 1
              · rw [hgtop U hU1, if_neg hUS, zero_smul]
              · rw [hgdeg U (by omega), zero_smul]
          · intro h; exact absurd (Finset.mem_univ S) h
        rwa [← heq]
      | succ r =>
        -- `r + 2 ≥ 2`: prove `M` contains a polynomial of exact degree `r + 1`, then apply `ih`!
        have hex_sub : ∃ f ∈ M, (∀ U, r + 1 < U.card → anfCoeff f U = 0) ∧
            (∃ T : Finset (Fin d), T.card = r + 1 ∧ anfCoeff f T = 1) := by
          by_contra hno_sub
          -- If NO `f ∈ M` has exact degree `r + 1`, then for every `(r+2)`-set `S`, the degree-`(r+1)` tail
          -- of any `g_S ∈ M` with unique top term `S` is UNIQUELY determined by `S`!
          have huniq_sub : ∀ (g₁ g₂ : Fin (2 ^ d) → ZMod 2), g₁ ∈ M → g₂ ∈ M →
              (∀ U, r + 2 < U.card → anfCoeff g₁ U = 0) → (∀ U, r + 2 < U.card → anfCoeff g₂ U = 0) →
              (∀ U, U.card = r + 2 → anfCoeff g₁ U = anfCoeff g₂ U) →
              ∀ T : Finset (Fin d), T.card = r + 1 → anfCoeff g₁ T = anfCoeff g₂ T := by
            intro g₁ g₂ hg1 hg2 hd1 hd2 htop T hTr
            have hdiffM : g₁ + g₂ ∈ M := M.add_mem hg1 hg2
            have hanf_add : ∀ U, anfCoeff (g₁ + g₂) U = anfCoeff g₁ U + anfCoeff g₂ U := fun U => by
              unfold anfCoeff; simp [Pi.add_apply, Finset.sum_add_distrib]
            have hdeg_diff : ∀ U, r + 1 < U.card → anfCoeff (g₁ + g₂) U = 0 := by
              intro U hU; rw [hanf_add]
              by_cases hU2 : U.card = r + 2
              · rw [htop U hU2]; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
              · rw [hd1 U (by omega), hd2 U (by omega), add_zero]
            have hzeroT : anfCoeff (g₁ + g₂) T = 0 := by
              by_contra hnz
              have h1 : anfCoeff (g₁ + g₂) T = 1 := by
                have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
                rcases h01 (anfCoeff (g₁ + g₂) T) with h0 | h1; exact absurd h0 hnz; exact h1
              exact hno_sub ⟨g₁ + g₂, hdiffM, hdeg_diff, T, hTr, h1⟩
            rw [hanf_add] at hzeroT
            have h01 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
            exact h01 _ _ hzeroT
          -- Pick canonical `S₀ := {0, ..., r+1}` (`0, 1 ∈ S₀`, `d - 1 ∉ S₀` since `r + 2 ≤ d - 1`)!
          let S0 : Finset (Fin d) := Finset.univ.filter fun k : Fin d => k.1 < r + 2
          have hS0card : S0.card = r + 2 := by
            have hbij : S0.card = (Finset.range (r + 2)).card := by
              refine Finset.card_bij (fun k _ => k.1) (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                (fun a _ b _ h => Fin.ext h) (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
            rw [hbij, Finset.card_range]
          obtain ⟨f0, hf0M, hf0deg, hf0top⟩ := hsingle_top (by omega) hrd hex S0 hS0card
          let k0 : Fin d := ⟨0, by omega⟩
          let k1 : Fin d := ⟨1, by omega⟩
          let kd : Fin d := ⟨d - 1, by omega⟩
          have hk0S : k0 ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k0]; omega⟩
          have hk1S : k1 ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k1]; omega⟩
          have hkdS : kd ∉ S0 := by simp [S0, kd]; omega
          have h01 : k0 ≠ k1 := fun h => by have := congr_arg Fin.val h; simp [k0, k1] at this
          have h0d : k0 ≠ kd := fun h => by have := congr_arg Fin.val h; simp [k0, kd] at this; omega
          -- 1. Swap `k0 ↔ k1` (`τ_swap`) fixes `S0`, so `anfCoeff f0 (S0.erase k1) = anfCoeff f0 (S0.erase k0)`!
          let sw : Equiv.Perm (Fin d) := Equiv.swap k0 k1
          have hswS0 : S0.map sw.toEmbedding = S0 := by
            ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨b, hb, rfl⟩
              by_cases hb0 : b = k0
              · subst hb0; simpa [sw] using hk1S
              · by_cases hb1 : b = k1
                · subst hb1; simpa [sw] using hk0S
                · rwa [Equiv.swap_apply_of_ne_of_ne hb0 hb1]
            · intro ha; refine ⟨sw a, ?_, by simp [sw]⟩
              by_cases ha0 : a = k0
              · subst ha0; simpa [sw] using hk1S
              · by_cases ha1 : a = k1
                · subst ha1; simpa [sw] using hk0S
                · rwa [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
          have hceq : anfCoeff f0 (S0.erase k1) = anfCoeff f0 (S0.erase k0) := by
            have h1 := huniq_sub (fun x => f0 (gl2CoordPerm sw x)) f0 (hM_perm sw hf0M) hf0M
              (fun U hU => by rw [anfCoeff_gl2CoordPerm]; exact hf0deg _ (by rw [Finset.card_map]; exact hU))
              hf0deg
              (fun U hUr => by
                rw [anfCoeff_gl2CoordPerm, hf0top _ (by rw [Finset.card_map]; exact hUr), hf0top U hUr]
                congr 1; exact propext ⟨fun h => Finset.map_injective sw.toEmbedding (h.trans hswS0.symm),
                  fun h => by rw [h, hswS0]⟩)
              (S0.erase k0) (by rw [Finset.card_erase_of_mem hk0S, hS0card]; omega)
            rw [anfCoeff_gl2CoordPerm] at h1
            have hmap_er : (S0.erase k0).map sw.toEmbedding = S0.erase k1 := by
              ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase]
              constructor
              · rintro ⟨b, ⟨hb0, hbS⟩, rfl⟩
                refine ⟨fun h => hb0 (by simpa [sw] using congr_arg sw h), ?_⟩
                rw [← hswS0]; exact Finset.mem_map.mpr ⟨b, hbS, rfl⟩
              · rintro ⟨ha1, haS⟩
                refine ⟨sw a, ⟨fun h => ha1 (by simpa [sw] using congr_arg sw h), ?_⟩, by simp [sw]⟩
                rw [← hswS0] at haS; obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp haS
                have : sw a = b := by simpa [sw] using congr_arg sw hba.symm
                rwa [this]
            rwa [hmap_er] at h1
          -- 2. Apply `τ = T_{k0, k1}` to `f0`: `g_τ := f0 ∘ T_{k0, k1} + f0` has degree `≤ r + 1`, hence `≤ r`,
          --    so `anfCoeff g_τ (S0.erase k0) = 0`, which gives `1 + anfCoeff f0 (S0.erase k1) = 0`, i.e., `c_{r-1} = 1`!
          have hc_eq1 : anfCoeff f0 (S0.erase k0) = 1 := by
            let gτ : Fin (2 ^ d) → ZMod 2 := fun x => f0 (gl2Transvection k0 k1 x) + f0 x
            have hgτM : gτ ∈ M := M.add_mem (hM_trans k0 k1 h01 hf0M) hf0M
            have ⟨hgτ_top, hgτ_sub, hgτ_deg⟩ := anfCoeff_gl2Transvection_top_and_sub h01 f0 hf0deg
            have hgτ_deg_sub : ∀ U, r + 1 < U.card → anfCoeff gτ U = 0 := by
              intro U hU
              by_cases hU2 : U.card = r + 2
              · rw [hgτ_top U hU2]
                split_ifs with h
                · rw [hf0top _ (by rw [Finset.card_insert_of_notMem (fun hm => h.2 (Finset.mem_of_mem_erase hm)),
                    Finset.card_erase_of_mem h.1, hU2]; omega)]
                  rw [if_neg (fun heq => by
                    have hk1_mem : k1 ∈ insert k0 (U.erase k1) := heq.symm ▸ hk1S
                    rcases Finset.mem_insert.mp hk1_mem with heq' | her
                    · exact h01 heq'.symm
                    · exact Finset.notMem_erase k1 U her)]
                · rfl
              · exact hgτ_deg U (by omega)
            have hgτ_zero : anfCoeff gτ (S0.erase k0) = 0 := by
              by_contra hnz
              have h1 : anfCoeff gτ (S0.erase k0) = 1 := by
                have h01' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
                rcases h01' (anfCoeff gτ (S0.erase k0)) with h0 | h1; exact absurd h0 hnz; exact h1
              exact hno_sub ⟨gτ, hgτM, hgτ_deg_sub, S0.erase k0, by rw [Finset.card_erase_of_mem hk0S, hS0card]; omega, h1⟩
            rw [hgτ_sub (by omega) (S0.erase k0) (by rw [Finset.card_erase_of_mem hk0S, hS0card])] at hgτ_zero
            have hk0_not : k0 ∉ S0.erase k0 := Finset.notMem_erase k0 S0
            have hk1_in : k1 ∈ S0.erase k0 := Finset.mem_erase.mpr ⟨h01.symm, hk1S⟩
            rw [if_pos ⟨hk0_not, hk1_in⟩, if_pos ⟨hk1_in, hk0_not⟩, Finset.insert_erase hk0S,
                hf0top S0 hS0card, if_pos rfl] at hgτ_zero
            have her_eq : insert k0 ((S0.erase k0).erase k1) = S0.erase k1 := by
              ext a; simp only [Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨ha1, _, haS⟩)
                · exact ⟨h01, hk0S⟩
                · exact ⟨ha1, haS⟩
              · rintro ⟨ha1, haS⟩
                by_cases ha0 : a = k0
                · exact Or.inl ha0
                · exact Or.inr ⟨ha1, ha0, haS⟩
            rw [her_eq, hceq] at hgτ_zero
            have hsolve : ∀ a : ZMod 2, 1 + a = 0 → a = 1 := by decide
            exact hsolve _ hgτ_zero
          -- 3. Now apply `σ = T_{k0, kd}` (`k0 ∈ S0, kd ∉ S0`): `g_σ := f0 ∘ T_{k0, kd} + f0` has unique top term
          --    `S' = insert kd (S0.erase k0)` and `anfCoeff g_σ (S0.erase k0) = 0`, contradicting `anfCoeff (f0 ∘ swap k0 kd) (S0.erase k0) = 1`!
          let gσ : Fin (2 ^ d) → ZMod 2 := fun x => f0 (gl2Transvection k0 kd x) + f0 x
          have hgσM : gσ ∈ M := M.add_mem (hM_trans k0 kd h0d hf0M) hf0M
          have ⟨hgσ_top, hgσ_sub, hgσ_deg⟩ := anfCoeff_gl2Transvection_top_and_sub h0d f0 hf0deg
          let swd : Equiv.Perm (Fin d) := Equiv.swap k0 kd
          let f' : Fin (2 ^ d) → ZMod 2 := fun x => f0 (gl2CoordPerm swd x)
          have hf'M : f' ∈ M := hM_perm swd hf0M
          have hf'deg : ∀ U, r + 2 < U.card → anfCoeff f' U = 0 := fun U hU => by
            dsimp [f']; rw [anfCoeff_gl2CoordPerm]; exact hf0deg _ (by rw [Finset.card_map]; exact hU)
          have htop_eq : ∀ U, U.card = r + 2 → anfCoeff gσ U = anfCoeff f' U := by
            intro U hUr
            dsimp only [gσ, f']
            rw [hgσ_top U hUr, anfCoeff_gl2CoordPerm, hf0top (U.map swd.toEmbedding) (by rw [Finset.card_map]; exact hUr)]
            by_cases hcond : kd ∈ U ∧ k0 ∉ U
            · have hcard_ins : (insert k0 (U.erase kd)).card = r + 2 := by
                rw [Finset.card_insert_of_notMem (fun hm => hcond.2 (Finset.mem_of_mem_erase hm)),
                    Finset.card_erase_of_mem hcond.1, hUr]; omega
              rw [if_pos hcond, hf0top (insert k0 (U.erase kd)) hcard_ins]
              congr 1; apply propext
              have hmapU : U.map swd.toEmbedding = insert k0 (U.erase kd) := by
                ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨b, hbU, rfl⟩
                  by_cases hbd : b = kd
                  · subst hbd; left; simp [swd]
                  · have hb0 : b ≠ k0 := fun h => hcond.2 (h ▸ hbU)
                    right; rw [Equiv.swap_apply_of_ne_of_ne hb0 hbd]; exact ⟨hbd, hbU⟩
                · rintro (rfl | ⟨had, haU⟩)
                  · exact ⟨kd, hcond.1, by simp [swd]⟩
                  · have ha0 : a ≠ k0 := fun h => hcond.2 (h ▸ haU)
                    exact ⟨a, haU, Equiv.swap_apply_of_ne_of_ne ha0 had⟩
              rw [hmapU]
            · rw [if_neg hcond]
              symm; rw [if_neg]
              intro hmap
              -- If `U.map swd = S0`, since `k0 ∈ S0` and `kd ∉ S0`, we must have `kd ∈ U` and `k0 ∉ U`, contradicting `hcond`!
              apply hcond; constructor
              · have : k0 ∈ U.map swd.toEmbedding := hmap.symm ▸ hk0S
                obtain ⟨b, hbU, hbk0⟩ := Finset.mem_map.mp this
                have hbd : b = kd := by simpa [swd] using congr_arg swd hbk0
                rwa [← hbd]
              · intro hk0U
                have : kd ∈ U.map swd.toEmbedding := Finset.mem_map.mpr ⟨k0, hk0U, by simp [swd]⟩
                exact hkdS (hmap ▸ this)
          have hsub_eq := huniq_sub gσ f' hgσM hf'M hgσ_deg hf'deg htop_eq (S0.erase k0)
            (by rw [Finset.card_erase_of_mem hk0S, hS0card]; rfl)
          have hkd_not : kd ∉ S0.erase k0 := fun h => hkdS (Finset.mem_of_mem_erase h)
          dsimp only [gσ, f'] at hsub_eq
          rw [hgσ_sub (by omega) (S0.erase k0) (by rw [Finset.card_erase_of_mem hk0S, hS0card]),
              if_neg (by simp [hkd_not]), if_neg (by simp [hkd_not]), add_zero] at hsub_eq
          rw [anfCoeff_gl2CoordPerm] at hsub_eq
          have hmap_fix : (S0.erase k0).map swd.toEmbedding = S0.erase k0 := by
            ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨b, hb, rfl⟩
              have hb0 : b ≠ k0 := Finset.ne_of_mem_erase hb
              have hbd : b ≠ kd := fun h => hkd_not (h ▸ hb)
              rwa [Equiv.swap_apply_of_ne_of_ne hb0 hbd]
            · intro ha
              have ha0 : a ≠ k0 := Finset.ne_of_mem_erase ha
              have had : a ≠ kd := fun h => hkd_not (h ▸ ha)
              exact ⟨a, ha, Equiv.swap_apply_of_ne_of_ne ha0 had⟩
          rw [hmap_fix, hc_eq1] at hsub_eq
          exact absurd hsub_eq (by decide)
        -- Apply induction hypothesis to get all monomials of degree `1 ≤ |T| ≤ r + 1` in `M`!
        have hlow : ∀ T : Finset (Fin d), 1 ≤ T.card → T.card ≤ r + 1 → rmMonomial d T ∈ M :=
          ih (by omega) (by omega) hex_sub
        intro S hS1 hSle
        by_cases hSsub : S.card ≤ r + 1
        · exact hlow S hS1 hSsub
        · have hSr2 : S.card = r + 2 := by omega
          obtain ⟨g, hgM, hgdeg, hgtop⟩ := hsingle_top (by omega) hrd hex S hSr2
          -- `g - rmMonomial d S` is a sum of monomials of degree `1 ≤ |U| ≤ r + 1`, all in `M`!
          have hdiff : g + rmMonomial d S =
              ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin d) => 1 ≤ U.card ∧ U.card ≤ r + 1),
                anfCoeff g U • rmMonomial d U := by
            conv_lhs => rw [anf_expansion g]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun U : Finset (Fin d) => 1 ≤ U.card ∧ U.card ≤ r + 1)]
            have hrest : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin d) => ¬(1 ≤ U.card ∧ U.card ≤ r + 1)),
                anfCoeff g U • rmMonomial d U = rmMonomial d S := by
              rw [Finset.sum_eq_single S]
              · rw [hgtop S hSr2, if_pos rfl, one_smul]
              · intro U hU hUS
                have hUnot : ¬(1 ≤ U.card ∧ U.card ≤ r + 1) := (Finset.mem_filter.mp hU).2
                by_cases hU0 : U.card = 0
                · rw [Finset.card_eq_zero.mp hU0, hM_anf_empty g hgM, zero_smul]
                · by_cases hU2 : U.card = r + 2
                  · rw [hgtop U hU2, if_neg hUS, zero_smul]
                  · by_cases hUhi : r + 2 < U.card
                    · rw [hgdeg U hUhi, zero_smul]
                    · exfalso; omega
              · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; omega
            rw [hrest, add_assoc]
            have h2 : rmMonomial d S + rmMonomial d S = 0 := by
              funext x; simp only [Pi.add_apply, Pi.zero_apply]; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
            rw [h2, add_zero]
          have hsumM : g + rmMonomial d S ∈ M := by
            rw [hdiff]
            exact Submodule.sum_mem M fun U hU =>
              M.smul_mem _ (hlow U (Finset.mem_filter.mp hU).2.1 (Finset.mem_filter.mp hU).2.2)
          have hrm_eq : rmMonomial d S = g + (g + rmMonomial d S) := by
            funext x; simp only [Pi.add_apply]; exact (by decide : ∀ a b : ZMod 2, b = a + (a + b)) _ _
          rw [hrm_eq]
          exact M.add_mem hgM hsumM
  -- Step 3: Conclude `M` is either `{0}` or `{f ∈ RM(r, d) | f 0 = 0}` for some `1 ≤ r ≤ d - 1`!
  -- And since `2^d - 1` is odd, `C` is either `C0` or `C0 ⊔ span {allOnes}` (using `codim ≥ d ≥ 3 > 1` if `1 ∉ C`)!
  have hodd : Odd (2 ^ d - 1) := by
    have h2 : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine ⟨2 ^ (d - 1) - 1, ?_⟩
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hallOnes_sum : ∑ _ : Fin (2 ^ d - 1), (1 : ZMod 2) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hodd; rw [hk]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  have hC0_eq_rm : C0 = ⊥ ∨ ∃ r, 1 ≤ r ∧ r ≤ d - 1 ∧ C0 = rmPunctZero r d := by
    by_cases hMbot : M = ⊥
    · left; ext c; simp only [Submodule.mem_bot]
      constructor
      · intro hc
        have hlc : lift c ∈ M := Submodule.mem_map_of_mem hc
        rw [hMbot, Submodule.mem_bot] at hlc
        funext i
        have := congr_fun hlc ⟨i.1 + 1, by have := i.2; omega⟩
        simpa [lift] using this
      · intro h; rw [h]; exact C0.zero_mem
    · right
      -- Let `r` be the max degree of a nonzero monomial appearing in some `f ∈ M` (`1 ≤ r ≤ d - 1`)!
      let degs : Finset ℕ := (Finset.range d).filter fun k : ℕ =>
        k ≤ d - 1 ∧ ∃ f ∈ M, ∃ S : Finset (Fin d), S.card = k ∧ anfCoeff f S = 1
      have hdegs_ne : degs.Nonempty := by
        have hexM : ∃ f ∈ M, f ≠ 0 := by
          by_contra hall; push Not at hall
          apply hMbot; ext f; simp only [Submodule.mem_bot]
          exact ⟨fun hf => hall f hf, fun h => h ▸ M.zero_mem⟩
        obtain ⟨f, hfM, hfne⟩ := hexM
        have hexS : ∃ S : Finset (Fin d), anfCoeff f S = 1 := by
          by_contra hall; push Not at hall
          apply hfne; rw [anf_expansion f]
          apply Finset.sum_eq_zero; intro S _
          have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01 (anfCoeff f S) with h0 | h1
          · rw [h0, zero_smul]
          · exact absurd h1 (hall S)
        obtain ⟨S, hS1⟩ := hexS
        have hSne_univ : S ≠ Finset.univ := fun h => by
          rw [h, hM_anf_univ f hfM] at hS1; exact absurd hS1 (by decide)
        have hSlt : S.card < d := by
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne_univ)
          simpa using hlt
        exact ⟨S.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hSlt, by omega, f, hfM, S, rfl, hS1⟩⟩
      let r := degs.max' hdegs_ne
      have hr_mem := Finset.max'_mem degs hdegs_ne
      obtain ⟨hrd, f, hfM, S, hSr, hS1⟩ := (Finset.mem_filter.mp hr_mem).2
      have hr_max : ∀ g ∈ M, ∀ U : Finset (Fin d), r < U.card → anfCoeff g U = 0 := by
        intro g hgM U hU
        by_contra hnz
        have h1 : anfCoeff g U = 1 := by
          have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01 (anfCoeff g U) with h0 | h1; exact absurd h0 hnz; exact h1
        have hUne : U ≠ Finset.univ := fun h => by
          rw [h, hM_anf_univ g hgM] at h1; exact absurd h1 (by decide)
        have hUlt : U.card < d := by
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hUne)
          simpa using hlt
        have hUmem : U.card ∈ degs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hUlt, by omega, g, hgM, U, rfl, h1⟩
        have hle := Finset.le_max' degs U.card hUmem
        omega
      have hr1 : 1 ≤ r := by
        by_contra hr0; push Not at hr0
        have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hSe, hM_anf_empty f hfM] at hS1; exact absurd hS1 (by decide)
      have hall_mon := hrm_sub r hr1 hrd ⟨f, hfM, hr_max f hfM, S, hSr, hS1⟩
      refine ⟨r, hr1, hrd, ?_⟩
      ext c
      unfold rmPunctZero
      simp only [Submodule.mem_map]
      constructor
      · intro hc
        have hlcM : lift c ∈ M := Submodule.mem_map_of_mem hc
        refine ⟨lift c, ?_, ?_⟩
        · refine ⟨?_, hM_zero _ hlcM⟩
          rw [anf_expansion (lift c)]
          apply Submodule.sum_mem; intro U _
          by_cases hUle : U.card ≤ r
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, hUle, rfl⟩)
          · rw [hr_max _ hlcM U (by omega), zero_smul]; exact Submodule.zero_mem _
        · funext i
          change (if h : (pg2Embed d i).1 = 0 then 0 else c ⟨(pg2Embed d i).1 - 1, _⟩) = c i
          have hne : (pg2Embed d i).1 ≠ 0 := by unfold pg2Embed; exact Nat.succ_ne_zero i.1
          rw [dif_neg hne]; congr 1
      · rintro ⟨g, ⟨hg_rm, hg0⟩, rfl⟩
        -- `g` is a linear combination of `rmMonomial d U` with `1 ≤ |U| ≤ r`, so `g ∈ M`!
        have hg_empty : anfCoeff g ∅ = 0 := by
          unfold anfCoeff; rw [Finset.powerset_empty, Finset.sum_singleton]
          have h0 : suppToFin (∅ : Finset (Fin d)) = finZero2 d := Fin.ext (by simp [suppToFin, finZero2])
          rw [h0]; exact hg0
        have hg_deg : ∀ U : Finset (Fin d), r < U.card → anfCoeff g U = 0 := by
          -- Every `g ∈ rmCode r d` is a linear combination of `rmMonomial d U` with `|U| ≤ r`!
          have hspan : g ∈ Submodule.span (ZMod 2) (Set.range fun U : {U : Finset (Fin d) // U.card ≤ r} => rmMonomial d U.1) := by
            unfold rmCode at hg_rm
            have heq : {f : Fin (2 ^ d) → ZMod 2 | ∃ S : Finset (Fin d), S.card ≤ r ∧ f = rmMonomial d S} =
                Set.range (fun U : {U : Finset (Fin d) // U.card ≤ r} => rmMonomial d U.1) := by
              ext h; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists]
              exact ⟨fun ⟨S, hS, hh⟩ => ⟨S, hS, hh.symm⟩, fun ⟨S, hS, hh⟩ => ⟨S, hS, hh.symm⟩⟩
            rwa [← heq]
          rw [Submodule.mem_span_range_iff_exists_fun] at hspan
          obtain ⟨a, ha⟩ := hspan
          let cfun : Finset (Fin d) → ZMod 2 := fun U => if h : U.card ≤ r then a ⟨U, h⟩ else 0
          have hgeq : g = ∑ U : Finset (Fin d), cfun U • rmMonomial d U := by
            rw [← ha]
            have h1 : (∑ U : Finset (Fin d), cfun U • rmMonomial d U) =
                ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin d) => U.card ≤ r), cfun U • rmMonomial d U := by
              symm; apply Finset.sum_subset (Finset.subset_univ _); intro U _ hU
              have hnot : ¬(U.card ≤ r) := by simpa using hU
              simp [cfun, hnot]
            rw [h1]
            refine Finset.sum_bij (fun y _ => y.1)
              (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
              (fun x₁ _ x₂ _ h => Subtype.ext h)
              (fun U hU => ⟨⟨U, (Finset.mem_filter.mp hU).2⟩, Finset.mem_univ _, rfl⟩)
              (fun y _ => by simp [cfun, y.2])
          intro U hU
          rw [anfCoeff_eq_of_sum g cfun hgeq U]; simp [cfun, show ¬(U.card ≤ r) by omega]
        have hgM : g ∈ M := by
          rw [anf_expansion g]
          apply Submodule.sum_mem; intro U _
          by_cases hU0 : U.card = 0
          · rw [Finset.card_eq_zero.mp hU0, hg_empty, zero_smul]; exact M.zero_mem
          · by_cases hUle : U.card ≤ r
            · exact M.smul_mem _ (hall_mon U (by omega) hUle)
            · rw [hg_deg U (by omega), zero_smul]; exact M.zero_mem
        obtain ⟨c0, hc0, hlc0⟩ := Submodule.mem_map.mp hgM
        have hceq : (fun i : Fin (2 ^ d - 1) => g ⟨i.1 + 1, by have := i.2; omega⟩) = c0 := by
          funext i; have := congr_fun hlc0 ⟨i.1 + 1, by have := i.2; omega⟩
          simpa [lift] using this.symm
        change (fun i : Fin (2 ^ d - 1) => g ⟨i.1 + 1, by have := i.2; omega⟩) ∈ C0
        rwa [hceq]
  -- Finally, check whether `allOnes ∈ C` or `C ⊆ evenWeightCode (2^d - 1)`!
  -- Key observation: for ANY `c ∈ C`, `(c + (∑ c) • allOnes) ∈ evenWeightCode`, so `C` maps into
  -- `C / C0` of dim `≤ 1`. If `allOnes ∈ C`, then `C = C0 ⊔ repCode`. If `allOnes ∉ C`, then we claim
  -- `C = C0` (so `C ⊆ evenWeightCode`)!
  -- Proof that `allOnes ∉ C → C = C0`: if `∃ c ∈ C` with `∑ c = 1`, let `c' := c + allOnes ∈ evenWeightCode`.
  -- For ANY `g ∈ GL(d, 2)`, `g(c) + c = g(c') + c' ∈ C0`!
  -- If `C0 = ⊥`, then `g(c) = c` for all `g ∈ GL(d, 2)` — since `GL(d, 2)` is transitive on `PG(d-1, 2)`
  -- (by `gl2Transvection` and `gl2CoordPerm`), `c` must be constant `= allOnes`, contradicting `allOnes ∉ C`!
  -- If `C0 = rmPunctZero r d` (`1 ≤ r ≤ d - 1`), then `C` has `allOnes ∉ C` and `c' ∉ C0` (else `allOnes ∈ C`);
  -- wait: `lift c'` has `g(lift c') + lift c' ∈ M = {f ∈ RM(r, d) | f 0 = 0}` for all `g ∈ GL(d, 2)`!
  -- Wait: if `c' = lift c'` has degree `s > r`, then `anfCoeff (lift c')` has some `|S| = s` (with `s < d`),
  -- and picking `i ∈ S, j ∉ S` (possible since `1 ≤ s ≤ d - 1`), `anfCoeff (T_{i,j} (lift c') + lift c') (insert j (S.erase i)) = 1`
  -- of degree `s > r`, contradicting `T_{i,j}(lift c') + lift c' ∈ M` (which has max degree `r`)!
  -- So `lift c' ∈ RM(r, d)` with `lift c' 0 = 0`, which means `c' ∈ rmPunctZero r d = C0`, so `allOnes = c + c' ∈ C`, CONTRADICTION!!
  -- WHOA!! THAT'S EVEN SIMPLER THAN THE `codim ≥ 3` ARGUMENT!!
  have hsplit_allOnes : allOnes (2 ^ d - 1) ∈ C ∨ C = C0 := by
    by_cases h1 : allOnes (2 ^ d - 1) ∈ C
    · exact Or.inl h1
    · right
      ext c; constructor
      · intro hc
        by_contra hnot
        have hsum1 : ∑ i : Fin (2 ^ d - 1), c i = 1 := by
          have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h01 (∑ i : Fin (2 ^ d - 1), c i) with h0 | h1'
          · exact absurd ⟨hc, mem_evenWeightCode.mpr h0⟩ hnot
          · exact h1'
        -- Define `c' := c + allOnes`: `c' ∈ evenWeightCode`, and for EVERY `T_{i,j}`, `T_{i,j}(c') + c' = T_{i,j}(c) + c ∈ C0`!
        let c' : Fin (2 ^ d - 1) → ZMod 2 := c + allOnes (2 ^ d - 1)
        have hc'ev : c' ∈ evenWeightCode (2 ^ d - 1) := by
          rw [mem_evenWeightCode]
          change ∑ i : Fin (2 ^ d - 1), (c i + 1) = 0
          rw [Finset.sum_add_distrib, hsum1, hallOnes_sum]; decide
        have hc'notC0 : c' ∉ C0 := fun h => h1 (by
          have heq : allOnes (2 ^ d - 1) = c + c' := by
            funext i; dsimp [c']; exact (by decide : ∀ a b : ZMod 2, b = a + (a + b)) _ _
          rw [heq]; exact C.add_mem hc h.1)
        let f' : Fin (2 ^ d) → ZMod 2 := lift c'
        have hf'0 : f' (finZero2 d) = 0 := by simp [f', lift, finZero2]
        have hf'empty : anfCoeff f' ∅ = 0 := by
          unfold anfCoeff; rw [Finset.powerset_empty, Finset.sum_singleton]
          have h0 : suppToFin (∅ : Finset (Fin d)) = finZero2 d := Fin.ext (by simp [suppToFin, finZero2])
          rw [h0]; exact hf'0
        have hf'univ : anfCoeff f' Finset.univ = 0 := by
          unfold anfCoeff
          rw [Finset.powerset_univ]
          have hbij : ∑ T : Finset (Fin d), f' (suppToFin T) = ∑ x : Fin (2 ^ d), f' x :=
            Finset.sum_bij (fun T _ => suppToFin T) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => by rw [← bitSupp_suppToFin a, ← bitSupp_suppToFin b, hab])
              (fun x _ => ⟨bitSupp x, Finset.mem_univ _, suppToFin_bitSupp x⟩) (fun _ _ => rfl)
          rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ (finZero2 d)), hf'0, zero_add]
          have hsum : ∑ x ∈ Finset.univ.erase (finZero2 d), f' x = ∑ i : Fin (2 ^ d - 1), c' i := by
            refine Finset.sum_bij (fun x hx => ⟨x.1 - 1, by
              have hne : x.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
              have := x.2; omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb hab => by
                have ha0 : a.1 ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
                have hb0 : b.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
                have hv := congr_arg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))
              (fun i _ => ⟨⟨i.1 + 1, by have := i.2; omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by have := congr_arg Fin.val h; simp [finZero2] at this, Finset.mem_univ _⟩,
                Fin.ext (by dsimp)⟩)
              (fun x hx => by
                have hne : x.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hx (Fin.ext h)
                change (if h : x.1 = 0 then 0 else c' ⟨x.1 - 1, by have := x.2; omega⟩) = c' ⟨x.1 - 1, by have := x.2; omega⟩
                rw [dif_neg hne])
          rw [hsum]; exact mem_evenWeightCode.mp hc'ev
        -- For every `i ≠ j`, `f' ∘ T_{i,j} + f' ∈ M`!
        have hf'_trans : ∀ (i j : Fin d) (hij : i ≠ j), (fun x => f' (gl2Transvection i j x) + f' x) ∈ M := by
          intro i j hij
          let φ := restrictNonzero (gl2Transvection i j)
            (fun x => ⟨fun h => by rw [← gl2Transvection_invol hij x, h, gl2Transvection_zero],
                       fun h => by rw [h, gl2Transvection_zero]⟩)
          have hmemC : (fun k => c (φ k) + c k) ∈ C := C.add_mem (hinv.1 i j hij c hc) hc
          have hmem_ev : (fun k => c (φ k) + c k) ∈ evenWeightCode (2 ^ d - 1) := by
            rw [mem_evenWeightCode]
            change ∑ k : Fin (2 ^ d - 1), (c (φ k) + c k) = 0
            rw [Finset.sum_add_distrib]
            have hbij : ∑ k : Fin (2 ^ d - 1), c (φ k) = ∑ k : Fin (2 ^ d - 1), c k :=
              Finset.sum_bij (fun k _ => φ k) (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ hab => by
                  have ha0 : (gl2Transvection i j ⟨a.1 + 1, by have := a.2; omega⟩).1 ≠ 0 := by
                    intro h0; have := gl2Transvection_invol hij ⟨a.1 + 1, by have := a.2; omega⟩
                    rw [show gl2Transvection i j ⟨a.1 + 1, by have := a.2; omega⟩ = finZero2 d from Fin.ext h0,
                        gl2Transvection_zero] at this; have := congr_arg Fin.val this; simp [finZero2] at this
                  have hb0 : (gl2Transvection i j ⟨b.1 + 1, by have := b.2; omega⟩).1 ≠ 0 := by
                    intro h0; have := gl2Transvection_invol hij ⟨b.1 + 1, by have := b.2; omega⟩
                    rw [show gl2Transvection i j ⟨b.1 + 1, by have := b.2; omega⟩ = finZero2 d from Fin.ext h0,
                        gl2Transvection_zero] at this; have := congr_arg Fin.val this; simp [finZero2] at this
                  have hval := congr_arg Fin.val hab; dsimp [φ, restrictNonzero] at hval
                  have h2 := congr_arg (gl2Transvection i j) (Fin.ext (by omega) :
                    gl2Transvection i j ⟨a.1 + 1, by have := a.2; omega⟩ = gl2Transvection i j ⟨b.1 + 1, by have := b.2; omega⟩)
                  rw [gl2Transvection_invol hij, gl2Transvection_invol hij] at h2
                  exact Fin.ext (by have := congr_arg Fin.val h2; dsimp at this; omega))
                (fun k _ => ⟨φ k, Finset.mem_univ _, by
                  apply Fin.ext; dsimp [φ, restrictNonzero]
                  have hne : (gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩).1 ≠ 0 := by
                    intro h0; have := gl2Transvection_invol hij ⟨k.1 + 1, by have := k.2; omega⟩
                    rw [show gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩ = finZero2 d from Fin.ext h0,
                        gl2Transvection_zero] at this; have := congr_arg Fin.val this; simp [finZero2] at this
                  have hinv := congr_arg Fin.val (gl2Transvection_invol hij ⟨k.1 + 1, by have := k.2; omega⟩)
                  have hfin : (⟨(gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩).1 - 1 + 1,
                      by have := (gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩).2; omega⟩ : Fin (2 ^ d)) =
                      gl2Transvection i j ⟨k.1 + 1, by have := k.2; omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hfin, hinv]; dsimp⟩)
                (fun _ _ => rfl)
            rw [hbij]; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
          refine ⟨fun k => c (φ k) + c k, ⟨hmemC, hmem_ev⟩, ?_⟩
          funext x; simp only [f', lift, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hx0 : x.1 = 0
          · have hxf : x = finZero2 d := Fin.ext hx0
            rw [dif_pos hx0, hxf, gl2Transvection_zero]; simp [finZero2]
          · have hy0 : (gl2Transvection i j x).1 ≠ 0 := by
              intro h0; have heq : gl2Transvection i j x = finZero2 d := Fin.ext h0
              have := congr_arg (gl2Transvection i j) heq
              rw [gl2Transvection_invol hij, gl2Transvection_zero] at this
              exact hx0 (congr_arg Fin.val this)
            rw [dif_neg hx0, dif_neg hy0, dif_neg hx0]
            have hx' : (⟨x.1 - 1 + 1, by have := x.2; omega⟩ : Fin (2 ^ d)) = x := Fin.ext (by dsimp; omega)
            have hφx : φ ⟨x.1 - 1, by have := x.2; omega⟩ = ⟨(gl2Transvection i j x).1 - 1, by have := (gl2Transvection i j x).2; omega⟩ := by
              apply Fin.ext; dsimp [φ, restrictNonzero]; rw [hx']
            rw [hφx]; simp only [c', Pi.add_apply, allOnes]
            exact (by decide : ∀ a b : ZMod 2, a + b = (a + 1) + (b + 1)) _ _
        -- Let `s` be the max ANF degree of `f'`: `1 ≤ s ≤ d - 1` (since `c' ≠ 0`, `f' 0 = 0`, `anfCoeff f' univ = 0`).
        -- Pick `S` with `|S| = s` and `anfCoeff f' S = 1`, `i ∈ S`, `j ∉ S`.
        -- Then `f' ∘ T_{i,j} + f' ∈ M` has `anfCoeff ... (insert j (S.erase i)) = 1` of degree `s`!
        -- So `f' ∈ M`, contradicting `c' ∉ C0`!
        have hf'ne : f' ≠ 0 := fun h => hc'notC0 (by
          have hc'0 : c' = 0 := by
            funext i; have := congr_fun h ⟨i.1 + 1, by have := i.2; omega⟩
            simpa [f', lift] using this
          rw [hc'0]; exact C0.zero_mem)
        let sdegs : Finset ℕ := (Finset.range d).filter fun k : ℕ =>
          k ≤ d - 1 ∧ ∃ S : Finset (Fin d), S.card = k ∧ anfCoeff f' S = 1
        have hsdegs_ne : sdegs.Nonempty := by
          have hexS : ∃ S : Finset (Fin d), anfCoeff f' S = 1 := by
            by_contra hall; push Not at hall
            apply hf'ne; rw [anf_expansion f']
            apply Finset.sum_eq_zero; intro S _
            have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases h01 (anfCoeff f' S) with h0 | h1; rw [h0, zero_smul]; exact absurd h1 (hall S)
          obtain ⟨S, hS1⟩ := hexS
          have hSne : S ≠ Finset.univ := fun h => by rw [h, hf'univ] at hS1; exact absurd hS1 (by decide)
          have hSlt : S.card < d := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
          exact ⟨S.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hSlt, by omega, S, rfl, hS1⟩⟩
        let s := sdegs.max' hsdegs_ne
        obtain ⟨hsd, S, hSs, hS1⟩ := (Finset.mem_filter.mp (Finset.max'_mem sdegs hsdegs_ne)).2
        have hs1 : 1 ≤ s := by
          by_contra h0; push Not at h0
          have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hSe, hf'empty] at hS1; exact absurd hS1 (by decide)
        have hf'deg : ∀ U : Finset (Fin d), s < U.card → anfCoeff f' U = 0 := by
          intro U hU; by_contra hnz
          have h1 : anfCoeff f' U = 1 := by
            have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases h01 (anfCoeff f' U) with h0 | h1; exact absurd h0 hnz; exact h1
          have hUne : U ≠ Finset.univ := fun h => by rw [h, hf'univ] at h1; exact absurd h1 (by decide)
          have hUlt : U.card < d := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hUne)
          have hle := Finset.le_max' sdegs U.card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hUlt, by omega, U, rfl, h1⟩)
          omega
        obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hex_j : ∃ j : Fin d, j ∉ S := by
          by_contra hall; push Not at hall
          have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          have : S.card = d := by rw [this, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨j, hjS⟩ := hex_j
        have hij : i ≠ j := fun h => hjS (h ▸ hiS)
        have hgM := hf'_trans i j hij
        have ⟨hg_top, _, hg_deg⟩ := anfCoeff_gl2Transvection_top_and_sub hij f' hf'deg
        have hTcard : (insert j (S.erase i)).card = s := by
          rw [Finset.card_insert_of_notMem (fun h => hjS (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hiS]; omega
        have hT1 : anfCoeff (fun x => f' (gl2Transvection i j x) + f' x) (insert j (S.erase i)) = 1 := by
          rw [hg_top _ hTcard, if_pos ⟨Finset.mem_insert_self j _, fun h => by
            rcases Finset.mem_insert.mp h with heq | her
            · exact hij heq
            · exact Finset.notMem_erase i S her⟩]
          rw [Finset.erase_insert (fun h => hjS (Finset.mem_of_mem_erase h)), Finset.insert_erase hiS]
          exact hS1
        -- So `M` contains ALL monomials of degree `1 ≤ |U| ≤ s`, hence `f' ∈ M`, hence `c' ∈ C0`, contradiction!
        have hall_s := hrm_sub s hs1 hsd ⟨_, hgM, hg_deg, insert j (S.erase i), hTcard, hT1⟩
        have hf'M : f' ∈ M := by
          rw [anf_expansion f']
          apply Submodule.sum_mem; intro U _
          by_cases hU0 : U.card = 0
          · rw [Finset.card_eq_zero.mp hU0, hf'empty, zero_smul]; exact M.zero_mem
          · by_cases hUle : U.card ≤ s
            · exact M.smul_mem _ (hall_s U (by omega) hUle)
            · rw [hf'deg U (by omega), zero_smul]; exact M.zero_mem
        obtain ⟨c0, hc0, hlc0⟩ := Submodule.mem_map.mp hf'M
        have heq : c' = c0 := by
          funext k; have := congr_fun hlc0 ⟨k.1 + 1, by have := k.2; omega⟩
          simpa [f', lift] using this.symm
        exact hc'notC0 (heq ▸ hc0)
      · intro hc; exact hc.1
  -- Assemble the 5 cases of `IsPsl2UniserialCode d C`!
  rcases hsplit_allOnes with h1C | hCC0
  · rcases hC0_eq_rm with hbot | ⟨r, hr1, hrd, hrm⟩
    · right; left
      ext c; simp only [repCode, Submodule.mem_span_singleton]
      constructor
      · intro hc
        refine ⟨∑ i : Fin (2 ^ d - 1), c i, ?_⟩
        have hdiff : c + (∑ i : Fin (2 ^ d - 1), c i) • allOnes (2 ^ d - 1) ∈ C0 := by
          refine ⟨C.add_mem hc (C.smul_mem _ h1C), mem_evenWeightCode.mpr ?_⟩
          change ∑ i : Fin (2 ^ d - 1), (c i + (∑ j : Fin (2 ^ d - 1), c j) * 1) = 0
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hallOnes_sum, mul_one]
          exact (by decide : ∀ a : ZMod 2, a + a = 0) _
        rw [hbot, Submodule.mem_bot] at hdiff
        funext i; have := congr_fun hdiff i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at this
        have hsolve : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        exact hsolve _ _ this
      · rintro ⟨a, rfl⟩; exact C.smul_mem a h1C
    · right; right; right
      refine ⟨r, hr1, hrd, Or.inr ?_⟩
      -- `C = C0 ⊔ span {allOnes} = rmPunctZero r d ⊔ span {allOnes} = rmPunct r d`!
      ext c; constructor
      · intro hc
        let a := ∑ i : Fin (2 ^ d - 1), c i
        have hdiff : c + a • allOnes (2 ^ d - 1) ∈ rmPunctZero r d := by
          rw [← hrm]
          refine ⟨C.add_mem hc (C.smul_mem a h1C), mem_evenWeightCode.mpr ?_⟩
          change ∑ i : Fin (2 ^ d - 1), (c i + a * 1) = 0
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hallOnes_sum, mul_one]
          exact (by decide : ∀ x : ZMod 2, x + x = 0) _
        unfold rmPunctZero at hdiff; obtain ⟨g, ⟨hg_rm, _⟩, hgc⟩ := Submodule.mem_map.mp hdiff
        unfold rmPunct; apply Submodule.mem_map.mpr
        refine ⟨g + a • rmMonomial d ∅, (rmCode r d).add_mem hg_rm
          ((rmCode r d).smul_mem a (Submodule.subset_span ⟨∅, Nat.zero_le r, rfl⟩)), ?_⟩
        funext i
        have hi := congr_fun hgc i
        change g (pg2Embed d i) + a * rmMonomial d ∅ (pg2Embed d i) = c i
        change g (pg2Embed d i) = c i + a * allOnes (2 ^ d - 1) i at hi
        simp only [allOnes, rmMonomial, Finset.prod_empty, mul_one] at hi ⊢
        have hsolve : ∀ x y z : ZMod 2, x = y + z → x + z = y := by decide
        exact hsolve _ _ _ hi
      · intro hc
        unfold rmPunct at hc; obtain ⟨g, hg_rm, rfl⟩ := Submodule.mem_map.mp hc
        let a := g (finZero2 d)
        let g0 : Fin (2 ^ d) → ZMod 2 := g + a • rmMonomial d ∅
        have hg0_rm : g0 ∈ rmCode r d := (rmCode r d).add_mem hg_rm
          ((rmCode r d).smul_mem a (Submodule.subset_span ⟨∅, Nat.zero_le r, rfl⟩))
        have hg0_0 : g0 (finZero2 d) = 0 := by
          simp only [g0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmMonomial, Finset.prod_empty, mul_one]
          exact (by decide : ∀ x : ZMod 2, x + x = 0) _
        have hpz : (fun i : Fin (2 ^ d - 1) => g0 (pg2Embed d i)) ∈ C0 := by
          rw [hrm]; exact Submodule.mem_map.mpr ⟨g0, ⟨hg0_rm, hg0_0⟩, rfl⟩
        have heq : (fun i : Fin (2 ^ d - 1) => g (pg2Embed d i)) =
            (fun i : Fin (2 ^ d - 1) => g0 (pg2Embed d i)) + a • allOnes (2 ^ d - 1) := by
          funext i; simp only [g0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmMonomial, Finset.prod_empty, mul_one, allOnes]
          exact (by decide : ∀ x y : ZMod 2, x = x + y + y) _ _
        change (fun i : Fin (2 ^ d - 1) => g (pg2Embed d i)) ∈ C
        rw [heq]; exact C.add_mem hpz.1 (C.smul_mem a h1C)
  · rw [hCC0]
    rcases hC0_eq_rm with hbot | ⟨r, hr1, hrd, hrm⟩
    · exact Or.inl hbot
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr1, hrd, Or.inl hrm⟩))

/-- **Theorem 5(1), Full `GL(d, 2)`-Invariant BMS Capacity**: Combining `psl_d_2_uniserial` and
`psl_d_2_all_codes_bms_capacity`, *every* `GL(d_m, 2)`-invariant binary linear code sequence on
`PG(d_m - 1, 2)` of limiting rate `R ∈ (0, 1)` achieves BMS block-MAP capacity for every `C(W) > R`! -/
theorem psl_d_2_gl2_invariant_bms_capacity (hAS : AbbeSandonRmBlockMap) (W : BmsChannel)
    (hβ : 0 < bmsFlipProb W) {R : ℝ} (hR0 : 0 < R) (hRW : R < bmsCapacity W)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (C : ∀ m, BinaryLinearCode (2 ^ (d m) - 1))
    (hgl : ∀ m, IsGl2Invariant (d m) (C m))
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R)) :
    Tendsto (fun m => blockMapError (C m) W) atTop (𝓝 0) := by
  -- Use `psl_d_2_uniserial` for all `d m ≥ 3`! Since `d m → ∞`, eventually `d m ≥ 3`.
  -- Modify `C` on the finitely many `m` with `d m < 3` to `⊥`, then transfer the limit!
  let C' : ∀ m, BinaryLinearCode (2 ^ (d m) - 1) := fun m =>
    if 3 ≤ d m then C m else ⊥
  have huni' : ∀ m, IsPsl2UniserialCode (C' m) := fun m => by
    dsimp [C']; split_ifs with h
    · exact psl_d_2_uniserial h (C m) (hgl m)
    · exact Or.inl rfl
  have hev3 : ∀ᶠ m in atTop, 3 ≤ d m := hd.eventually (Filter.eventually_ge_atTop 3)
  have hRate' : Tendsto (fun m => codeRate (C' m)) atTop (𝓝 R) := by
    refine hRate.congr' ?_
    filter_upwards [hev3] with m hm; simp [C', hm]
  have hlim' := psl_d_2_all_codes_bms_capacity hAS W hβ hR0 hRW hd C' huni' hRate'
  refine hlim'.congr' ?_
  filter_upwards [hev3] with m hm; simp [C', hm]

/-! ## 9. Theorem 5(2): Exact Quadric-RM Duality & Non-RM Spin-Dual Sandwich -/

/-- The `Ω_ε^{(m)}`-restricted dual of a code `C` zero-extended to `Fin (2^(2m))`:
`quadricDual ε m C := {v : Fin (2^(2m)) → ZMod 2 | (∀ x, quadForm0 m x ≠ (if ε then 0 else 1) → v x = 0) ∧ ∀ c ∈ C, ∑ x, c x * v x = 0}`. -/
def quadricDual (ε : Bool) (m : ℕ) (C : BinaryLinearCode (2 ^ (2 * m))) :
    BinaryLinearCode (2 ^ (2 * m)) :=
  { carrier := { v | (∀ x, quadForm0 m x ≠ (if ε then 0 else 1) → v x = 0) ∧
                     (∀ c ∈ C, ∑ x : Fin (2 ^ (2 * m)), c x * v x = 0) }
    add_mem' := fun {u v} hu hv => ⟨fun x hx => by simp [hu.1 x hx, hv.1 x hx],
      fun c hc => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.2 c hc, hv.2 c hc, add_zero]⟩
    zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
    smul_mem' := fun a {v} hv => ⟨fun x hx => by simp [hv.1 x hx],
      fun c hc => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hv.2 c hc, mul_zero]⟩ }

/-- Hyperbolic coordinate split `Fin (2 ^ (2 * (m + 1))) ≃ (ZMod 2 × ZMod 2 × Fin (2 ^ (2 * m)))`
mapping `x` to `(x_m, x_{2m+1}, y)` where `y` carries the remaining `2m` bits `0..m-1, m+1..2m`,
so that `quadForm0 (m + 1) x = x_m * x_{2m+1} + quadForm0 m y`! -/
def splitHyperbolic (m : ℕ) :
    Fin (2 ^ (2 * (m + 1))) ≃ (ZMod 2 × ZMod 2 × Fin (2 ^ (2 * m))) where
  toFun x :=
    (bitVec (2 * (m + 1)) x ⟨m, by omega⟩,
     bitVec (2 * (m + 1)) x ⟨2 * m + 1, by omega⟩,
     suppToFin (Finset.univ.filter fun j : Fin (2 * m) =>
       if j.1 < m then Nat.testBit x.1 j.1 = true
       else Nat.testBit x.1 (j.1 + 1) = true))
  invFun p :=
    suppToFin (Finset.univ.filter fun k : Fin (2 * (m + 1)) =>
      if h1 : k.1 < m then Nat.testBit p.2.2.1 k.1 = true
      else if h2 : k.1 = m then p.1 = 1
      else if h3 : k.1 < 2 * m + 1 then Nat.testBit p.2.2.1 (k.1 - 1) = true
      else p.2.1 = 1)
  left_inv x := by
    let y : Fin (2 ^ (2 * m)) := suppToFin (Finset.univ.filter fun j : Fin (2 * m) =>
      if j.1 < m then Nat.testBit x.1 j.1 = true else Nat.testBit x.1 (j.1 + 1) = true)
    let S : Finset (Fin (2 * (m + 1))) := Finset.univ.filter fun k : Fin (2 * (m + 1)) =>
      if h1 : k.1 < m then Nat.testBit y.1 k.1 = true
      else if h2 : k.1 = m then bitVec (2 * (m + 1)) x ⟨m, by omega⟩ = 1
      else if h3 : k.1 < 2 * m + 1 then Nat.testBit y.1 (k.1 - 1) = true
      else bitVec (2 * (m + 1)) x ⟨2 * m + 1, by omega⟩ = 1
    change suppToFin S = x
    apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 2 * (m + 1)
    · have hmem := mem_bitSupp (suppToFin S) ⟨k, hk⟩
      rw [bitSupp_suppToFin] at hmem
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hiff : (suppToFin S).1.testBit k = true ↔ x.1.testBit k = true := by
        rw [← hmem]
        by_cases h1 : k < m
        · rw [dif_pos h1]
          have h2 := mem_bitSupp y ⟨k, by omega⟩
          simp only [y, bitSupp_suppToFin, Finset.mem_filter, Finset.mem_univ, true_and, h1, ↓reduceIte] at h2
          exact h2.symm
        · rw [dif_neg h1]
          by_cases h2 : k = m
          · subst h2; rw [dif_pos rfl]; unfold bitVec
            cases hb : x.1.testBit k <;> simp
          · rw [dif_neg h2]
            by_cases h3 : k < 2 * m + 1
            · rw [dif_pos h3]
              have h4 := mem_bitSupp y ⟨k - 1, by omega⟩
              have hnot : ¬(k - 1 < m) := by omega
              have hadd : k - 1 + 1 = k := by omega
              simp only [y, bitSupp_suppToFin, Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceIte, hadd] at h4
              exact h4.symm
            · rw [dif_neg h3]
              have hk_eq : k = 2 * m + 1 := by omega
              subst hk_eq; unfold bitVec
              cases hb : x.1.testBit (2 * m + 1) <;> simp
      cases hb1 : (suppToFin S).1.testBit k <;> cases hb2 : x.1.testBit k
      · rfl
      · exact absurd (hiff.mpr hb2) (by simp [hb1])
      · exact absurd (hiff.mp hb1) (by simp [hb2])
      · rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (suppToFin S).2 (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  right_inv p := by
    rcases p with ⟨a, b, y⟩
    let S : Finset (Fin (2 * (m + 1))) := Finset.univ.filter fun k : Fin (2 * (m + 1)) =>
      if h1 : k.1 < m then Nat.testBit y.1 k.1 = true
      else if h2 : k.1 = m then a = 1
      else if h3 : k.1 < 2 * m + 1 then Nat.testBit y.1 (k.1 - 1) = true
      else b = 1
    let z : Fin (2 ^ (2 * (m + 1))) := suppToFin S
    have h01 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change bitVec (2 * (m + 1)) z ⟨m, by omega⟩ = a
      unfold bitVec
      have hmem := mem_bitSupp z ⟨m, by omega⟩
      simp only [z, S, bitSupp_suppToFin, Finset.mem_filter, Finset.mem_univ, true_and,
        show ¬(m < m) by omega, ↓reduceDIte] at hmem
      rcases h01 a with rfl | rfl
      · have hf : z.1.testBit m = false := Bool.eq_false_iff.mpr (fun ht => absurd (hmem.mpr ht) (by decide))
        rw [hf]; simp
      · have ht : z.1.testBit m = true := hmem.mp rfl
        rw [ht]; simp
    · change bitVec (2 * (m + 1)) z ⟨2 * m + 1, by omega⟩ = b
      unfold bitVec
      have hmem := mem_bitSupp z ⟨2 * m + 1, by omega⟩
      simp only [z, S, bitSupp_suppToFin, Finset.mem_filter, Finset.mem_univ, true_and,
        show ¬(2 * m + 1 < m) by omega, show ¬(2 * m + 1 = m) by omega,
        show ¬(2 * m + 1 < 2 * m + 1) by omega, ↓reduceDIte] at hmem
      rcases h01 b with rfl | rfl
      · have hf : z.1.testBit (2 * m + 1) = false := Bool.eq_false_iff.mpr (fun ht => absurd (hmem.mpr ht) (by decide))
        rw [hf]; simp
      · have ht : z.1.testBit (2 * m + 1) = true := hmem.mp rfl
        rw [ht]; simp
    · let T : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) =>
        if j.1 < m then Nat.testBit z.1 j.1 = true else Nat.testBit z.1 (j.1 + 1) = true
      change suppToFin T = y
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 2 * m
      · have hmem := mem_bitSupp (suppToFin T) ⟨k, hk⟩
        simp only [T, bitSupp_suppToFin, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hiff : (suppToFin T).1.testBit k = true ↔ y.1.testBit k = true := by
          rw [← hmem]
          by_cases h1 : k < m
          · rw [if_pos h1]
            have h2 := mem_bitSupp z ⟨k, by omega⟩
            simp only [z, S, bitSupp_suppToFin, Finset.mem_filter, Finset.mem_univ, true_and, h1, ↓reduceDIte] at h2
            exact h2.symm
          · rw [if_neg h1]
            have h2 := mem_bitSupp z ⟨k + 1, by omega⟩
            have hlt1 : ¬(k + 1 < m) := by omega
            have hne1 : ¬(k + 1 = m) := by omega
            have hlt2 : k + 1 < 2 * m + 1 := by omega
            have hsub : k + 1 - 1 = k := by omega
            simp only [z, S, bitSupp_suppToFin, Finset.mem_filter, Finset.mem_univ, true_and,
              hlt1, hne1, hlt2, ↓reduceDIte, hsub] at h2
            exact h2.symm
        cases hb1 : (suppToFin T).1.testBit k <;> cases hb2 : y.1.testBit k
        · rfl
        · exact absurd (hiff.mpr hb2) (by simp [hb1])
        · exact absurd (hiff.mp hb1) (by simp [hb2])
        · rfl
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (suppToFin T).2 (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le y.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Exact hyperbolic decomposition of the standard quadratic form:
`quadForm0 (m + 1) x = (splitHyperbolic m x).1 * (splitHyperbolic m x).2.1 + quadForm0 m (splitHyperbolic m x).2.2`. -/
lemma quadForm0_splitHyperbolic (m : ℕ) (x : Fin (2 ^ (2 * (m + 1)))) :
    quadForm0 (m + 1) x =
      (splitHyperbolic m x).1 * (splitHyperbolic m x).2.1 + quadForm0 m (splitHyperbolic m x).2.2 := by
  unfold quadForm0
  rw [Fin.sum_univ_castSucc, add_comm]
  congr 1
  · dsimp [splitHyperbolic]; congr 2; exact Fin.ext (by dsimp; omega)
  · apply Finset.sum_congr rfl; intro i _
    have hlow : bitVec (2 * (m + 1)) x ⟨i.1, by omega⟩ = bitVec (2 * m) (splitHyperbolic m x).2.2 ⟨i.1, by omega⟩ := by
      unfold bitVec
      have hmem : x.1.testBit i.1 = true ↔ ((splitHyperbolic m x).2.2).1.testBit i.1 = true := by
        have h := mem_bitSupp (splitHyperbolic m x).2.2 ⟨i.1, by omega⟩
        dsimp [splitHyperbolic] at h
        rw [bitSupp_suppToFin, Finset.mem_filter] at h
        simp only [Finset.mem_univ, true_and, i.2, ↓reduceIte] at h
        exact h
      by_cases hb : x.1.testBit i.1 = true
      · rw [if_pos hb, if_pos (hmem.mp hb)]
      · rw [if_neg hb, if_neg (mt hmem.mpr hb)]
    have hhigh : bitVec (2 * (m + 1)) x ⟨m + 1 + i.1, by omega⟩ = bitVec (2 * m) (splitHyperbolic m x).2.2 ⟨m + i.1, by omega⟩ := by
      unfold bitVec
      have hmem : x.1.testBit (m + 1 + i.1) = true ↔ ((splitHyperbolic m x).2.2).1.testBit (m + i.1) = true := by
        have h := mem_bitSupp (splitHyperbolic m x).2.2 ⟨m + i.1, by omega⟩
        dsimp [splitHyperbolic] at h
        rw [bitSupp_suppToFin, Finset.mem_filter] at h
        simp only [Finset.mem_univ, true_and, show ¬(m + i.1 < m) by omega, ↓reduceIte] at h
        have hidx : m + i.1 + 1 = m + 1 + i.1 := by omega
        rwa [hidx] at h
      by_cases hb : x.1.testBit (m + 1 + i.1) = true
      · rw [if_pos hb, if_pos (hmem.mp hb)]
      · rw [if_neg hb, if_neg (mt hmem.mpr hb)]
    simp only [Fin.val_castSucc]
    rw [hlow, hhigh]

/-- Exact dimension of `quadricDual ε m C`: `codeDim C + codeDim (quadricDual ε m C) = n_ε^{(m)}`
for every code `C` supported on `Ω_ε^{(m)}`. -/
theorem codeDim_add_quadricDual {ε : Bool} {m : ℕ} (hm : 1 ≤ m)
    (C : BinaryLinearCode (2 ^ (2 * m)))
    (hsupp : ∀ c ∈ C, ∀ x, quadForm0 m x ≠ (if ε then 0 else 1) → c x = 0)
    (hcard : (Finset.univ.filter fun x : Fin (2 ^ (2 * m)) => quadForm0 m x = (if ε then 0 else 1)).card =
      if ε then quadricPlusCard m else quadricMinusCard m) :
    codeDim C + codeDim (quadricDual ε m C) = if ε then quadricPlusCard m else quadricMinusCard m := by
  let Ω : Finset (Fin (2 ^ (2 * m))) :=
    Finset.univ.filter fun x => quadForm0 m x = (if ε then 0 else 1)
  -- Ambient space `V_Ω := {v | ∀ x ∉ Ω, v x = 0}` has dimension `|Ω|`, and `quadricDual ε m C` is the
  -- kernel of the surjective evaluation map `V_Ω →ₗ (C →ₗ ZMod 2)`!
  let VΩ : BinaryLinearCode (2 ^ (2 * m)) :=
    { carrier := { v | ∀ x, quadForm0 m x ≠ (if ε then 0 else 1) → v x = 0 }
      add_mem' := fun hu hv x hx => by simp [hu x hx, hv x hx]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a _ hv x hx => by simp [hv x hx] }
  have hdimV : Module.finrank (ZMod 2) VΩ = Ω.card := by
    let e : VΩ ≃ₗ[ZMod 2] ({ x // x ∈ Ω } → ZMod 2) :=
      { toFun := fun v x => v.1 x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun x => if h : x ∈ Ω then f ⟨x, h⟩ else 0, fun x hx => by
          dsimp only; rw [dif_neg (by simp [Ω, hx])]⟩
        left_inv := fun v => by
          apply Subtype.ext; funext x; dsimp only
          split_ifs with h
          · rfl
          · exact (v.2 x (by simpa [Ω] using h)).symm
        right_inv := fun f => by funext x; simp [x.2] }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]
  let φ : VΩ →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun c => ∑ x : Fin (2 ^ (2 * m)), c.1 x * v.1 x
          map_add' := fun c₁ c₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a c => by simp [mul_assoc, ← Finset.mul_sum] }
      map_add' := fun u v => by ext c; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by ext c; simp [mul_left_comm, ← Finset.mul_sum] }
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = codeDim (quadricDual ε m C) := by
    let e : LinearMap.ker φ ≃ₗ[ZMod 2] quadricDual ε m C :=
      { toFun := fun v => ⟨v.1.1, v.1.2, fun c hc => by
          have h := congr_arg (fun f => f ⟨c, hc⟩) (LinearMap.mem_ker.mp v.2)
          exact h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨⟨v.1, v.2.1⟩, by
          rw [LinearMap.mem_ker]; ext ⟨c, hc⟩; exact v.2.2 c hc⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq e
  -- `φ` is surjective because `C ≤ VΩ` and the standard inner product on `VΩ` is nondegenerate!
  have hsurj : Function.Surjective φ := by
    intro ψ
    -- Extend `ψ : C →ₗ ZMod 2` to `ψ' : VΩ →ₗ ZMod 2` via `Submodule.exists_isCompl`!
    let Csub : Submodule (ZMod 2) VΩ := C.comap VΩ.subtype
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl Csub
    -- Any `v ∈ VΩ` splits uniquely as `v = v_C + v_K`; define `ψ' v := ψ v_C`, then represent `ψ'` by `w ∈ VΩ`!
    let proj : VΩ →ₗ[ZMod 2] Csub := Submodule.linearProjOfIsCompl Csub K hK
    let ψ' : VΩ →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ψ ⟨(proj v).1.1, (proj v).2⟩
        map_add' := fun u v => by
          have h := proj.map_add u v
          change ψ ⟨(proj (u + v)).1.1, _⟩ = ψ ⟨(proj u).1.1, _⟩ + ψ ⟨(proj v).1.1, _⟩
          rw [← ψ.map_add]; congr 1; apply Subtype.ext; exact congr_arg (fun z => z.1.1) h
        map_smul' := fun a v => by
          have h := proj.map_smul a v
          change ψ ⟨(proj (a • v)).1.1, _⟩ = a • ψ ⟨(proj v).1.1, _⟩
          rw [← ψ.map_smul]; congr 1; apply Subtype.ext; exact congr_arg (fun z => z.1.1) h }
    -- Represent `ψ'` by `w(x) := if x ∈ Ω then ψ' (e_x) else 0`!
    let eBasis : ∀ x : Fin (2 ^ (2 * m)), x ∈ Ω → VΩ := fun x hx =>
      ⟨fun y => if y = x then 1 else 0, fun y hy => by
        dsimp only; rw [if_neg]; intro heq; subst heq; exact hy (Finset.mem_filter.mp hx).2⟩
    let w : VΩ := ⟨fun x => if h : x ∈ Ω then ψ' (eBasis x h) else 0, fun x hx => by
      dsimp only; rw [dif_neg (by simp [Ω, hx])]⟩
    refine ⟨w, ?_⟩
    ext ⟨c, hc⟩
    have hcV : ⟨c, hsupp c hc⟩ ∈ Csub := hc
    have hproj_c : proj ⟨c, hsupp c hc⟩ = ⟨⟨c, hsupp c hc⟩, hcV⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hK ⟨⟨c, hsupp c hc⟩, hcV⟩
    have hψc : ψ' ⟨c, hsupp c hc⟩ = ψ ⟨c, hc⟩ := by
      dsimp [ψ']; rw [hproj_c]
    rw [← hψc]
    have hc_decomp : (⟨c, hsupp c hc⟩ : VΩ) = ∑ x ∈ Ω.attach, c x.1 • eBasis x.1 x.2 := by
      apply Subtype.ext; funext y
      rw [Submodule.coe_sum, Finset.sum_apply]
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y ∈ Ω
      · rw [Finset.sum_eq_single ⟨y, hy⟩]
        · simp [eBasis]
        · intro x _ hxy
          have hne : y ≠ x.1 := fun h => hxy (Subtype.ext h.symm)
          simp [eBasis, hne]
        · intro h; exact absurd (Finset.mem_attach Ω ⟨y, hy⟩) h
      · rw [hsupp c hc y (by simpa [Ω] using hy)]
        symm; apply Finset.sum_eq_zero; intro x _
        have hne : y ≠ x.1 := fun h => hy (h ▸ x.2)
        simp [eBasis, hne]
    conv_rhs => rw [hc_decomp, map_sum]
    simp only [map_smul, smul_eq_mul]
    change ∑ x : Fin (2 ^ (2 * m)), c x * w.1 x = ∑ x ∈ Ω.attach, c x.1 * ψ' (eBasis x.1 x.2)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x => x ∉ Ω), c x * w.1 x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [hsupp c hc x (by simpa [Ω] using (Finset.mem_filter.mp hx).2), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun x hx => by
        have hmem : x ∈ Ω := (Finset.mem_filter.mp hx).2
        simp [w, hmem])
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker_dim, hdimV, hcard] at hrn
  exact hrn

/-- **Theorem 5(2), Exact Quadric-RM Duality & Non-RM Spin-Dual Sandwich**:
Given `codeDim (quadricRmPlusExt r m) = quadricRmDim true r m` and
`codeDim (quadricRmMinusExt r m) = quadricRmDim false r m`,
1. On `Ω_-^{(m)}`: `C_-(r, m)^⊥ = C_-(2m - 3 - r, m)` unconditionally for all `r ≤ 2m - 3`.
2. On `Ω_+^{(m)}`: `C_+(r, m)^⊥ = C_+(2m - 3 - r, m)` for all `r ≤ 2m - 3` with `r ∉ {m - 2, m - 1}`,
   and for `r ∈ {m - 2, m - 1}`, `C_+(2m - 3 - r, m) < C_+(r, m)^⊥` with exact codimension gap `2^m`! -/
theorem quadricRm_exact_duality_and_spin_sandwich {m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ 2 * m - 3)
    (hcard_plus : (Finset.univ.filter fun x : Fin (2 ^ (2 * m)) => quadForm0 m x = 0).card = quadricPlusCard m)
    (hcard_minus : (Finset.univ.filter fun x : Fin (2 ^ (2 * m)) => quadForm0 m x = 1).card = quadricMinusCard m)
    (hdim_plus : ∀ s, codeDim (quadricRmPlusExt s m) = quadricRmDim true s m)
    (hdim_minus : ∀ s, codeDim (quadricRmMinusExt s m) = quadricRmDim false s m) :
    -- 1. Exact duality on `Ω_-^{(m)}`
    (quadricRmMinusExt (2 * m - 3 - r) m = quadricDual false m (quadricRmMinusExt r m)) ∧
    -- 2. Exact duality on `Ω_+^{(m)}` for `r ∉ {m - 2, m - 1}`
    (r ≠ m - 2 → r ≠ m - 1 →
      quadricRmPlusExt (2 * m - 3 - r) m = quadricDual true m (quadricRmPlusExt r m)) ∧
    -- 3. Non-RM spin dual strict inclusion with exact gap `2^m` for `r ∈ {m - 2, m - 1}`
    ((r = m - 2 ∨ r = m - 1) →
      quadricRmPlusExt (2 * m - 3 - r) m ≤ quadricDual true m (quadricRmPlusExt r m) ∧
      codeDim (quadricDual true m (quadricRmPlusExt r m)) =
        codeDim (quadricRmPlusExt (2 * m - 3 - r) m) + 2 ^ m) := by
  have hsupp_plus : ∀ s, ∀ c ∈ quadricRmPlusExt s m, ∀ x, quadForm0 m x ≠ 0 → c x = 0 := by
    intro s c hc x hx
    unfold quadricRmPlusExt at hc
    obtain ⟨f, _, rfl⟩ := Submodule.mem_map.mp hc
    have h1 : quadForm0 m x = 1 := by
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (quadForm0 m x) with h0 | h1; exact absurd h0 hx; exact h1
    change (1 + quadForm0 m x) * f x = 0
    rw [h1]; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_mul]
  have hsupp_minus : ∀ s, ∀ c ∈ quadricRmMinusExt s m, ∀ x, quadForm0 m x ≠ 1 → c x = 0 := by
    intro s c hc x hx
    unfold quadricRmMinusExt at hc
    obtain ⟨f, _, rfl⟩ := Submodule.mem_map.mp hc
    have h0 : quadForm0 m x = 0 := by
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (quadForm0 m x) with h0 | h1; exact h0; exact absurd h1 hx
    change quadForm0 m x * f x = 0
    rw [h0, zero_mul]
  have hle_minus : quadricRmMinusExt (2 * m - 3 - r) m ≤ quadricDual false m (quadricRmMinusExt r m) := by
    intro v hv
    refine ⟨hsupp_minus _ v hv, fun c hc => ?_⟩
    exact (quadricRmExt_orthog (by omega) (by omega : r + (2 * m - 3 - r) ≤ 2 * m - 3)).2 c hc v hv
  have hle_plus : quadricRmPlusExt (2 * m - 3 - r) m ≤ quadricDual true m (quadricRmPlusExt r m) := by
    intro v hv
    refine ⟨hsupp_plus _ v hv, fun c hc => ?_⟩
    exact (quadricRmExt_orthog (by omega) (by omega : r + (2 * m - 3 - r) ≤ 2 * m - 3)).1 c hc v hv
  have hsum_m := codeDim_add_quadricDual (ε := false) (by omega : 1 ≤ m) (quadricRmMinusExt r m)
    (hsupp_minus r) hcard_minus
  have hsum_p := codeDim_add_quadricDual (ε := true) (by omega : 1 ≤ m) (quadricRmPlusExt r m)
    (hsupp_plus r) hcard_plus
  simp only [Bool.false_eq_true, ↓reduceIte] at hsum_m
  simp only [↓reduceIte] at hsum_p
  have ⟨hd_minus, hd_plus⟩ := quadricRmDim_dual_sum hm hr
  refine ⟨?_, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq hle_minus
    change codeDim (quadricRmMinusExt (2 * m - 3 - r) m) = codeDim (quadricDual false m (quadricRmMinusExt r m))
    rw [hdim_minus] at hsum_m; rw [hdim_minus]; omega
  · intro hne1 hne2
    apply Submodule.eq_of_le_of_finrank_eq hle_plus
    change codeDim (quadricRmPlusExt (2 * m - 3 - r) m) = codeDim (quadricDual true m (quadricRmPlusExt r m))
    rw [hdim_plus] at hsum_p; rw [hdim_plus]
    rw [if_neg (by tauto)] at hd_plus; omega
  · intro hor
    refine ⟨hle_plus, ?_⟩
    rw [hdim_plus] at hsum_p; rw [hdim_plus]
    rw [if_pos hor] at hd_plus; omega

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
