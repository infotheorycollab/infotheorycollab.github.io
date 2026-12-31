import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Heralded network coding: a catalyst-free sphere code for `H_m`

For the network `HNet m` (`K_{2,m}` with demand `E₀₁^{⊗(m-1)} ⊗ D_V(q)`) we build a 0/1 heralded
restriction without catalyst from a level set `S` of the squared norm on the box
`{0, …, L-1}^n ⊂ ℤ^n` (pigeonhole: `|S| (1 + n (L-1)²) ≥ L^n`).

Messages: private `a_1, …, a_{m-1} ∈ S`, `a_m := -∑ a_i`, common `z ∈ S`.  Wire labels
`u_j = a_j + 2z` (hub `0` to middle `j`) and `w_j = a_j + z` (hub `1` to middle `j`).
Hub `0` accepts iff its labels are the `u`-labels of some message tuple, hub `1` likewise for the
`w`-labels, and middle `j` accepts iff `u_j - w_j ∈ S`.  On a locally accepted assignment
`∑_j (u_j - w_j) = 2m z - m z'`, so `2m z = ∑_j ζ_j + m z'` with all points on one sphere, and the
variance identity forces `ζ_j = z' = z`; hence the accepted assignments are exactly the
encodings.  Rate: `log q / log D → 1`.

Main results: `hnet_construction`, `hnet_achievable`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.Sphere

open InfoTheory InfoTheory.PaperProofs.HeraldedNetworkCoding

/-! ### Generic 0/1 heralded restrictions from local decoders -/

section Generic

variable (N : Net) {q D : ℕ}

theorem restrictMsg_inj (hcov : ∀ i, ∃ v, v ∈ N.sees i) {μ μ' : Fin N.a → Fin q}
    (h : ∀ v, N.restrictMsg μ v = N.restrictMsg μ' v) : μ = μ' := by
  funext i
  obtain ⟨v, hv⟩ := hcov i
  exact congrFun (h v) ⟨i, hv⟩

theorem eq_of_localIn {t t' : Fin N.b → Fin D} {v : Fin N.nv}
    (h : N.localIn t v = N.localIn t' v) (e : Fin N.b) (he : N.src e = v ∨ N.dst e = v) :
    t e = t' e :=
  congrFun h (Subtype.mk e he : N.Inc v)

/-- A catalyst-free 0/1 heralded restriction from local decoders: `dec v` reads only the
wires at `v`, accepts (`some`) the encodings with the right local output, and every globally
accepted wire assignment is an encoding. -/
theorem heralded_of_decoders (enc : (Fin N.a → Fin q) → (Fin N.b → Fin D))
    (dec : ∀ v, (Fin N.b → Fin D) → Option (N.Out q v))
    (hloc : ∀ v t t', N.localIn t v = N.localIn t' v → dec v t = dec v t')
    (hcov : ∀ i, ∃ v, v ∈ N.sees i)
    (hsound : ∀ μ v, dec v (enc μ) = some (N.restrictMsg μ v))
    (hcomplete : ∀ t, (∀ v, (dec v t).isSome) → ∃ μ, t = enc μ) :
    ∃ H : N.Heralded q D 1, N.ZeroOneHeralded H := by
  classical
  refine ⟨{ M := fun v x τ _ => if ∃ t, N.localIn t v = τ ∧ dec v t = some x then 1 else 0,
            nonneg := fun v x τ s => by split_ifs <;> norm_num,
            eq := fun x => ?_ }, fun v x τ s => by dsimp only; split_ifs <;> simp⟩
  have hM : ∀ (t : Fin N.b → Fin D) v,
      (if ∃ t', N.localIn t' v = N.localIn t v ∧ dec v t' = some (x v) then (1:ℝ) else 0) =
      if dec v t = some (x v) then 1 else 0 := by
    intro t v
    by_cases h : dec v t = some (x v)
    · rw [if_pos h, if_pos ⟨t, rfl, h⟩]
    · rw [if_neg h, if_neg]
      rintro ⟨t', h1, h2⟩
      exact h (by rw [← hloc v t' t h1]; exact h2)
  simp only [Fin.sum_univ_one, hM, Finset.prod_boole]
  unfold Net.demand
  by_cases hc : N.Consistent q x
  · rw [if_pos hc]
    obtain ⟨μ, hμ⟩ := hc
    have hx : x = fun v => N.restrictMsg μ v := funext fun v => funext fun i => hμ v i
    rw [Finset.sum_eq_single (enc μ)]
    · rw [if_pos]; intro v _; rw [hsound, hx]
    · intro t _ hne
      rw [if_neg]
      intro hb
      obtain ⟨μ', rfl⟩ := hcomplete t (fun v => by rw [hb v (mem_univ _)]; rfl)
      apply hne
      have : μ' = μ := restrictMsg_inj N hcov (fun v => by
        have := hb v (mem_univ _); rw [hsound, hx] at this; exact Option.some_injective _ this)
      rw [this]
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg hc]; symm
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    intro hb
    obtain ⟨μ', rfl⟩ := hcomplete t (fun v => by rw [hb v (mem_univ _)]; rfl)
    exact hc ⟨μ', fun v i => by
      have := hb v (mem_univ _); rw [hsound] at this
      rw [← Option.some_injective _ this]; rfl⟩

/-- Decoder from a relation: accept iff some global message tuple fits, output its local
view. -/
noncomputable def decOf (v : Fin N.nv) (P : (Fin N.a → Fin q) → Prop) : Option (N.Out q v) := by
  classical exact if h : ∃ μ, P μ then some (N.restrictMsg (Classical.choose h) v) else none

/-- Relational form of `heralded_of_decoders`: vertex `v` accepts the wire assignment `t` iff
`R v t μ` for some message tuple `μ`, where `R v t` depends only on the wires at `v`, and the
local view of `μ` at `v` is determined by `R v (enc μ)`. -/
theorem heralded_of_relations (enc : (Fin N.a → Fin q) → (Fin N.b → Fin D))
    (R : ∀ v : Fin N.nv, (Fin N.b → Fin D) → (Fin N.a → Fin q) → Prop)
    (hloc : ∀ v t t', N.localIn t v = N.localIn t' v → ∀ μ, (R v t μ ↔ R v t' μ))
    (hcov : ∀ i, ∃ v, v ∈ N.sees i)
    (hR : ∀ μ v, R v (enc μ) μ)
    (huniq : ∀ μ μ' v, R v (enc μ) μ' → N.restrictMsg μ' v = N.restrictMsg μ v)
    (hcomplete : ∀ t, (∀ v, ∃ μ, R v t μ) → ∃ μ, t = enc μ) :
    ∃ H : N.Heralded q D 1, N.ZeroOneHeralded H := by
  classical
  refine heralded_of_decoders N enc (fun v t => decOf N v (R v t)) ?_ hcov ?_ ?_
  · intro v t t' h
    have : R v t = R v t' := funext fun μ => propext (hloc v t t' h μ)
    simp only [this]
  · intro μ v
    have hex : ∃ μ', R v (enc μ) μ' := ⟨μ, hR μ v⟩
    show decOf N v (R v (enc μ)) = _
    unfold decOf
    rw [dif_pos hex, huniq μ _ v (Classical.choose_spec hex)]
  · intro t ht
    apply hcomplete t
    intro v
    have := ht v
    change (decOf N v (R v t)).isSome = true at this
    unfold decOf at this
    by_contra hne
    rw [dif_neg hne] at this
    exact absurd this (by simp)

end Generic

/-! ### The variance identity -/

/-- If points `x i` and `y` of `ℤ^n` all have squared norm `N0` and the positive weights `c`
satisfy `∑ c_i x_i = (∑ c_i) y`, then every `x i = y`. -/
theorem variance_eq {ι : Type*} [Fintype ι] {n : ℕ} (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (x : ι → Fin n → ℤ) (y : Fin n → ℤ) (N0 : ℤ) (hx : ∀ i, ∑ k, x i k ^ 2 = N0)
    (hy : ∑ k, y k ^ 2 = N0) (hs : ∀ k, ∑ i, c i * x i k = (∑ i, c i) * y k) :
    ∀ i, x i = y := by
  have h1 : ∀ i, c i * ∑ k, (x i k - y k) ^ 2 =
      2 * (c i * N0) - 2 * ∑ k, y k * (c i * x i k) := by
    intro i
    have e : ∑ k, (x i k - y k) ^ 2 =
        ∑ k, x i k ^ 2 + ∑ k, y k ^ 2 - 2 * ∑ k, y k * x i k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have e2 : ∑ k, y k * (c i * x i k) = c i * ∑ k, y k * x i k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e, hx i, hy, e2]; ring
  have h2 : ∑ i, ∑ k, y k * (c i * x i k) = (∑ i, c i) * N0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hs]
    rw [← hy, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have key : ∑ i, c i * ∑ k, (x i k - y k) ^ 2 = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_mul, h2]
    ring
  have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ c i * ∑ k, (x i k - y k) ^ 2 := fun i _ =>
    mul_nonneg (hc i).le (Finset.sum_nonneg fun k _ => sq_nonneg _)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 key i (mem_univ _)
  have hi' : ∑ k, (x i k - y k) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hi with h | h
    · exact absurd h (hc i).ne'
    · exact h
  funext k
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg (x i k - y k))).1 hi' k (mem_univ _)
  have h4 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h3
  linarith

/-! ### Encoding integer vectors of a box as wire labels -/

section Box

variable {n : ℕ}

/-- Decode a wire label in `Fin (W^n)` as an integer vector with offset `c`. -/
def vecOf (W c : ℕ) (d : Fin (W ^ n)) : Fin n → ℤ :=
  fun k => ((finFunctionFinEquiv.symm d k : ℕ) : ℤ) - c

/-- Encode an integer vector of the box `[-c, W - c)^n` as a wire label. -/
def boxEnc (W c : ℕ) (hW : 0 < W) (y : Fin n → ℤ) : Fin (W ^ n) :=
  finFunctionFinEquiv (fun k => ⟨(y k + c).toNat % W, Nat.mod_lt _ hW⟩)

theorem vecOf_injective (W c : ℕ) : Function.Injective (vecOf (n := n) W c) := by
  intro d d' h
  apply finFunctionFinEquiv.symm.injective
  funext k
  have := congrFun h k
  simp only [vecOf, sub_left_inj, Nat.cast_inj] at this
  exact Fin.ext this

theorem vecOf_boxEnc (W c : ℕ) (hW : 0 < W) (y : Fin n → ℤ)
    (hy : ∀ k, 0 ≤ y k + c ∧ y k + c < W) : vecOf W c (boxEnc W c hW y) = y := by
  funext k
  simp only [vecOf, boxEnc, Equiv.symm_apply_apply]
  have h1 := (hy k).1
  have h2 : (y k + c).toNat < W := by have := (hy k).2; omega
  rw [Nat.mod_eq_of_lt h2, Int.toNat_of_nonneg h1]
  ring

end Box

/-! ### The `H_m` construction (with `m + 1` middle vertices) -/

section HNetCon

variable {m n q : ℕ} (sv : Fin q → Fin n → ℤ)

/-- Sum of the private vectors `a_1 + ⋯ + a_m`. -/
def privSum (μ : Fin (m + 1) → Fin q) : Fin n → ℤ := fun k => ∑ j : Fin m, sv (μ j.castSucc) k

/-- The vectors `a_j`: the private ones for `j < m`, and `a_{m+1} = -∑ a_j`. -/
def avec (μ : Fin (m + 1) → Fin q) (j : Fin (m + 1)) : Fin n → ℤ :=
  fun k => if j.val < m then sv (μ j) k else - privSum sv μ k

/-- The common vector `z`. -/
def zvec (μ : Fin (m + 1) → Fin q) : Fin n → ℤ := sv (μ (Fin.last m))

theorem sum_avec (μ : Fin (m + 1) → Fin q) (k : Fin n) : ∑ j, avec sv μ j k = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [avec, privSum]

/-- The edge `u_j` from hub `0` to middle vertex `j`. -/
def uE (j : Fin (m + 1)) : Fin (2 * (m + 1)) := ⟨j.val, by omega⟩
/-- The edge `w_j` from hub `1` to middle vertex `j`. -/
def wE (j : Fin (m + 1)) : Fin (2 * (m + 1)) := ⟨m + 1 + j.val, by omega⟩

theorem src_uE (j : Fin (m + 1)) : k2mSrc (m + 1) (uE j) = 0 := by
  unfold k2mSrc uE; simp; omega

theorem src_wE (j : Fin (m + 1)) : k2mSrc (m + 1) (wE j) = 1 := by
  unfold k2mSrc wE; simp; omega

theorem dst_uE (j : Fin (m + 1)) : (k2mDst (m + 1) (uE j)).val = j.val + 2 := by
  unfold k2mDst uE; simp [Nat.mod_eq_of_lt j.isLt]

theorem dst_wE (j : Fin (m + 1)) : (k2mDst (m + 1) (wE j)).val = j.val + 2 := by
  unfold k2mDst wE; simp [Nat.mod_eq_of_lt j.isLt]

variable (L : ℕ)

/-- Wire labels decoded as vectors (box width `(m+4)L`, offset `mL`). -/
def V (d : Fin (((m + 4) * L) ^ n)) : Fin n → ℤ := vecOf ((m + 4) * L) (m * L) d

/-- The encoding of a message tuple: `u_j = a_j + 2z`, `w_j = a_j + z`. -/
def encH (hL : 0 < L) (μ : Fin (m + 1) → Fin q) :
    Fin (2 * (m + 1)) → Fin (((m + 4) * L) ^ n) := fun e =>
  if h : e.val < m + 1 then
    boxEnc ((m + 4) * L) (m * L) (Nat.mul_pos (by omega) hL)
      (fun k => avec sv μ ⟨e.val, h⟩ k + 2 * zvec sv μ k)
  else
    boxEnc ((m + 4) * L) (m * L) (Nat.mul_pos (by omega) hL)
      (fun k => avec sv μ ⟨e.val - (m + 1), by omega⟩ k + zvec sv μ k)

/-- The local acceptance relations. -/
def Rel (v : Fin (m + 1 + 2)) (t : Fin (2 * (m + 1)) → Fin (((m + 4) * L) ^ n))
    (μ : Fin (m + 1) → Fin q) : Prop :=
  if v.val = 0 then ∀ j k, V L (t (uE j)) k = avec sv μ j k + 2 * zvec sv μ k
  else if v.val = 1 then ∀ j k, V L (t (wE j)) k = avec sv μ j k + zvec sv μ k
  else ∀ k, V L (t (uE ⟨v.val - 2, by have := v.isLt; omega⟩)) k -
      V L (t (wE ⟨v.val - 2, by have := v.isLt; omega⟩)) k = zvec sv μ k

theorem rel_zero (t : Fin (2 * (m + 1)) → Fin (((m + 4) * L) ^ n)) (μ : Fin (m + 1) → Fin q) :
    Rel sv L 0 t μ ↔ ∀ j k, V L (t (uE j)) k = avec sv μ j k + 2 * zvec sv μ k := by
  simp [Rel]

theorem rel_one (t : Fin (2 * (m + 1)) → Fin (((m + 4) * L) ^ n)) (μ : Fin (m + 1) → Fin q) :
    Rel sv L 1 t μ ↔ ∀ j k, V L (t (wE j)) k = avec sv μ j k + zvec sv μ k := by
  simp [Rel]

theorem rel_mid (j : Fin (m + 1)) (t : Fin (2 * (m + 1)) → Fin (((m + 4) * L) ^ n))
    (μ : Fin (m + 1) → Fin q) :
    Rel sv L ⟨j.val + 2, by omega⟩ t μ ↔
      ∀ k, V L (t (uE j)) k - V L (t (wE j)) k = zvec sv μ k := by
  have h0 : ¬ (j.val + 2 = 0) := by omega
  have h1 : ¬ (j.val + 2 = 1) := by omega
  simp [Rel, h0, h1]

/-! ### Completing the `H_m` construction and rate 1 (Theorem 3) -/

/-- Pigeonhole sphere set in `{0, …, L-1}^n` of equal squared Euclidean norm. -/
theorem exists_sphere (n L : ℕ) (hL : 2 ≤ L) :
    ∃ (q : ℕ) (sv : Fin q → Fin n → ℤ) (R2 : ℤ),
      L ^ n ≤ q * (1 + n * (L - 1) ^ 2) ∧
      Function.Injective sv ∧
      (∀ i k, 0 ≤ sv i k ∧ sv i k < L) ∧
      (∀ i, ∑ k : Fin n, (sv i k) ^ 2 = R2) := by
  classical
  let M := 1 + n * (L - 1) ^ 2
  let f : (Fin n → Fin L) → Fin M := fun x =>
    ⟨∑ k : Fin n, (x k : ℕ) ^ 2, by
      have hsum : ∑ k : Fin n, (x k : ℕ) ^ 2 ≤ ∑ _k : Fin n, (L - 1) ^ 2 :=
        Finset.sum_le_sum fun k _ => Nat.pow_le_pow_left (by have := (x k).isLt; omega) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega⟩
  -- Sum of fiber cardinalities equals L^n, so some fiber has M * card ≥ L^n
  have hsum_fib : ∑ r : Fin M, (univ.filter fun x : Fin n → Fin L => f x = r).card = L ^ n := by
    rw [← Finset.card_biUnion]
    · have huniv : (univ : Finset (Fin M)).biUnion (fun r => univ.filter fun x : Fin n → Fin L => f x = r) = univ := by
        ext x; simp
      rw [huniv, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  have hex : ∃ r : Fin M, L ^ n ≤ (univ.filter fun x : Fin n → Fin L => f x = r).card * M := by
    by_contra h
    push_neg at h
    have hlt : ∑ r : Fin M, (univ.filter fun x : Fin n → Fin L => f x = r).card * M <
        ∑ _r : Fin M, L ^ n :=
      Finset.sum_lt_sum_of_nonempty (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) (fun r _ => h r)
    rw [← Finset.sum_mul, hsum_fib, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨r, hr⟩ := hex
  let S : Finset (Fin n → Fin L) := univ.filter fun x => f x = r
  refine ⟨S.card, fun i k => ((S.equivFin.symm i).1 k : ℤ), (r.val : ℤ), hr, ?_, ?_, ?_⟩
  · intro i₁ i₂ heq
    apply S.equivFin.symm.injective
    apply Subtype.ext
    funext k
    have := congrFun heq k
    exact Fin.ext (Int.ofNat.inj this)
  · intro i k
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 ((S.equivFin.symm i).1 k).isLt⟩
  · intro i
    have hmem := (mem_filter.1 (S.equivFin.symm i).2).2
    have hval : ∑ k : Fin n, (((S.equivFin.symm i).1 k : ℕ) ^ 2) = r.val := congrArg Fin.val hmem
    have : ∑ k : Fin n, (((S.equivFin.symm i).1 k : ℤ) ^ 2) =
        ((∑ k : Fin n, (((S.equivFin.symm i).1 k : ℕ) ^ 2) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [this, hval]

/-- Helper: `encH` stays inside the box `[0, (m+4)*L)` when shifted by `m*L`. -/
private theorem encH_V_u {m n q L : ℕ} (sv : Fin q → Fin n → ℤ) (hL : 0 < L)
    (hb : ∀ i k, 0 ≤ sv i k ∧ sv i k < L) (μ : Fin (m + 1) → Fin q) (j : Fin (m + 1)) (k : Fin n) :
    V L (encH sv L hL μ (uE j)) k = avec sv μ j k + 2 * zvec sv μ k := by
  unfold V encH uE
  rw [dif_pos j.isLt]
  have hy : ∀ k', 0 ≤ (avec sv μ j k' + 2 * zvec sv μ k') + (m * L : ℕ) ∧
      (avec sv μ j k' + 2 * zvec sv μ k') + (m * L : ℕ) < ((m + 4) * L : ℕ) := by
    intro k'
    have hz := hb (μ (Fin.last m)) k'
    have ha : -(m : ℤ) * L ≤ avec sv μ j k' ∧ avec sv μ j k' < L := by
      unfold avec
      split_ifs with hj
      · have := hb (μ j) k'
        have hm0 : (0 : ℤ) ≤ (m : ℤ) * L := by positivity
        exact ⟨by linarith, this.2⟩
      · unfold privSum
        have hlo : (0 : ℤ) ≤ ∑ i : Fin m, sv (μ i.castSucc) k' :=
          Finset.sum_nonneg fun i _ => (hb _ k').1
        have hhi : ∑ i : Fin m, sv (μ i.castSucc) k' ≤ ∑ _i : Fin m, (L : ℤ) :=
          Finset.sum_le_sum fun i _ => (hb _ k').2.le
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hhi
        have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
        exact ⟨by linarith, by linarith⟩
    unfold zvec
    push_cast
    constructor <;> nlinarith
  exact congrFun (vecOf_boxEnc ((m + 4) * L) (m * L) (Nat.mul_pos (by omega) hL) _ hy) k

private theorem encH_V_w {m n q L : ℕ} (sv : Fin q → Fin n → ℤ) (hL : 0 < L)
    (hb : ∀ i k, 0 ≤ sv i k ∧ sv i k < L) (μ : Fin (m + 1) → Fin q) (j : Fin (m + 1)) (k : Fin n) :
    V L (encH sv L hL μ (wE j)) k = avec sv μ j k + zvec sv μ k := by
  unfold V encH wE
  have hnot : ¬ (m + 1 + j.val < m + 1) := by omega
  rw [dif_neg hnot]
  have hidx : (⟨m + 1 + j.val - (m + 1), by have := j.isLt; omega⟩ : Fin (m + 1)) = j :=
    Fin.ext (by simp)
  simp_rw [hidx]
  have hy : ∀ k', 0 ≤ (avec sv μ j k' + zvec sv μ k') + (m * L : ℕ) ∧
      (avec sv μ j k' + zvec sv μ k') + (m * L : ℕ) < ((m + 4) * L : ℕ) := by
    intro k'
    have hz := hb (μ (Fin.last m)) k'
    have ha : -(m : ℤ) * L ≤ avec sv μ j k' ∧ avec sv μ j k' < L := by
      unfold avec
      split_ifs with hj
      · have := hb (μ j) k'
        have hm0 : (0 : ℤ) ≤ (m : ℤ) * L := by positivity
        exact ⟨by linarith, this.2⟩
      · unfold privSum
        have hlo : (0 : ℤ) ≤ ∑ i : Fin m, sv (μ i.castSucc) k' :=
          Finset.sum_nonneg fun i _ => (hb _ k').1
        have hhi : ∑ i : Fin m, sv (μ i.castSucc) k' ≤ ∑ _i : Fin m, (L : ℤ) :=
          Finset.sum_le_sum fun i _ => (hb _ k').2.le
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hhi
        have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
        exact ⟨by linarith, by linarith⟩
    unfold zvec
    push_cast
    constructor <;> nlinarith
  exact congrFun (vecOf_boxEnc ((m + 4) * L) (m * L) (Nat.mul_pos (by omega) hL) _ hy) k

/-- **Theorem 3 (Finite-block 0/1 heralded construction for `H_m`).**
For all `m ≥ 3`, `n ≥ 1`, and `L ≥ 2`, there is a 0/1 heralded restriction
`H_m(q) ≤ W_{K_{2,m}}(D, 1)` with `q (1 + n (L - 1)^2) ≥ L^n` and `D = ((m + 3) L)^n`. -/
theorem hnet_construction (m n L : ℕ) (hm : 3 ≤ m) (hL : 2 ≤ L) :
    ∃ (q : ℕ) (H : (HNet m).Heralded q (((m + 3) * L) ^ n) 1),
      L ^ n ≤ q * (1 + n * (L - 1) ^ 2) ∧ (HNet m).ZeroOneHeralded H := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hLpos : 0 < L := by omega
  obtain ⟨q, sv, R2, hq, hinj, hb, hnorm⟩ := exists_sphere n L hL
  have hD_eq : m' + 1 + 3 = m' + 4 := by omega
  rw [hD_eq]
  refine ⟨q, ?_⟩
  have hrel : ∃ H : (HNet (m' + 1)).Heralded q (((m' + 4) * L) ^ n) 1,
      (HNet (m' + 1)).ZeroOneHeralded H := by
    refine heralded_of_relations (HNet (m' + 1)) (encH sv L hLpos) (Rel sv L) ?_ ?_ ?_ ?_ ?_
    · -- hloc
      intro v t t' hloc μ
      by_cases hv0 : v.val = 0
      · have hv : v = 0 := Fin.ext hv0; subst hv
        simp only [rel_zero]
        refine forall₂_congr fun j k => ?_
        have heq := eq_of_localIn (HNet (m' + 1)) hloc (uE j) (Or.inl (src_uE j))
        rw [heq]
      · by_cases hv1 : v.val = 1
        · have hv : v = 1 := Fin.ext hv1; subst hv
          simp only [rel_one]
          refine forall₂_congr fun j k => ?_
          have heq := eq_of_localIn (HNet (m' + 1)) hloc (wE j) (Or.inl (src_wE j))
          rw [heq]
        · let j : Fin (m' + 1) := ⟨v.val - 2, by have := v.isLt; dsimp [HNet] at *; omega⟩
          have hv : v = ⟨j.val + 2, by dsimp [HNet, j]; have := v.isLt; dsimp [HNet] at this; omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hv, rel_mid, rel_mid]
          have heq1 := eq_of_localIn (HNet (m' + 1)) hloc (uE j) (Or.inr (Fin.ext (by rw [dst_uE]; simp [hv])))
          have heq2 := eq_of_localIn (HNet (m' + 1)) hloc (wE j) (Or.inr (Fin.ext (by rw [dst_wE]; simp [hv])))
          rw [heq1, heq2]
    · -- hcov
      intro i
      refine ⟨0, ?_⟩
      simp only [HNet]; split_ifs <;> simp
    · -- hR
      intro μ v
      by_cases hv0 : v.val = 0
      · have hv : v = 0 := Fin.ext hv0; subst hv
        rw [rel_zero]; intro j k; exact encH_V_u sv hLpos hb μ j k
      · by_cases hv1 : v.val = 1
        · have hv : v = 1 := Fin.ext hv1; subst hv
          rw [rel_one]; intro j k; exact encH_V_w sv hLpos hb μ j k
        · let j : Fin (m' + 1) := ⟨v.val - 2, by have := v.isLt; dsimp [HNet] at *; omega⟩
          have hv : v = ⟨j.val + 2, by dsimp [HNet, j]; have := v.isLt; dsimp [HNet] at this; omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hv, rel_mid]; intro k
          rw [encH_V_u sv hLpos hb μ j k, encH_V_w sv hLpos hb μ j k]; ring
    · -- huniq
      intro μ μ' v hR
      by_cases hv0 : v.val = 0
      · have hv : v = 0 := Fin.ext hv0; subst hv
        rw [rel_zero] at hR
        have hsum : ∀ k, 2 * ((m' + 1 : ℕ) : ℤ) * zvec sv μ' k = 2 * ((m' + 1 : ℕ) : ℤ) * zvec sv μ k := by
          intro k
          have h1 : ∑ j : Fin (m' + 1), V L (encH sv L hLpos μ (uE j)) k =
              ∑ j : Fin (m' + 1), (avec sv μ' j k + 2 * zvec sv μ' k) :=
            Finset.sum_congr rfl fun j _ => hR j k
          have h2 : ∑ j : Fin (m' + 1), V L (encH sv L hLpos μ (uE j)) k =
              ∑ j : Fin (m' + 1), (avec sv μ j k + 2 * zvec sv μ k) :=
            Finset.sum_congr rfl fun j _ => encH_V_u sv hLpos hb μ j k
          rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_avec, sum_avec,
            zero_add, zero_add, Finset.sum_const, Finset.sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul] at h1
          linarith
        have hz : μ' (Fin.last m') = μ (Fin.last m') := hinj (funext fun k => by
          have := hsum k; have hm' : (0 : ℤ) < 2 * ((m' + 1 : ℕ) : ℤ) := by positivity
          exact mul_left_cancel₀ hm'.ne' this)
        funext ⟨i, _⟩
        dsimp [Net.restrictMsg]
        by_cases hi : i.val < m'
        · have h1 := hR i
          have h2 := encH_V_u sv hLpos hb μ i
          apply hinj; funext k
          have ha := h1 k; rw [h2 k] at ha
          simp only [avec, hi, ↓reduceIte, zvec, hz] at ha
          linarith
        · have hil : i = Fin.last m' := Fin.ext (by have := i.isLt; dsimp [HNet] at *; omega)
          subst hil; exact hz
      · by_cases hv1 : v.val = 1
        · have hv : v = 1 := Fin.ext hv1; subst hv
          rw [rel_one] at hR
          have hsum : ∀ k, ((m' + 1 : ℕ) : ℤ) * zvec sv μ' k = ((m' + 1 : ℕ) : ℤ) * zvec sv μ k := by
            intro k
            have h1 : ∑ j : Fin (m' + 1), V L (encH sv L hLpos μ (wE j)) k =
                ∑ j : Fin (m' + 1), (avec sv μ' j k + zvec sv μ' k) :=
              Finset.sum_congr rfl fun j _ => hR j k
            have h2 : ∑ j : Fin (m' + 1), V L (encH sv L hLpos μ (wE j)) k =
                ∑ j : Fin (m' + 1), (avec sv μ j k + zvec sv μ k) :=
              Finset.sum_congr rfl fun j _ => encH_V_w sv hLpos hb μ j k
            rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_avec, sum_avec,
              zero_add, zero_add, Finset.sum_const, Finset.sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul, nsmul_eq_mul] at h1
            linarith
          have hz : μ' (Fin.last m') = μ (Fin.last m') := hinj (funext fun k => by
            have := hsum k; have hm' : (0 : ℤ) < ((m' + 1 : ℕ) : ℤ) := by positivity
            exact mul_left_cancel₀ hm'.ne' this)
          funext ⟨i, _⟩
          dsimp [Net.restrictMsg]
          by_cases hi : i.val < m'
          · have h1 := hR i
            have h2 := encH_V_w sv hLpos hb μ i
            apply hinj; funext k
            have ha := h1 k; rw [h2 k] at ha
            simp only [avec, hi, ↓reduceIte, zvec, hz] at ha
            linarith
          · have hil : i = Fin.last m' := Fin.ext (by have := i.isLt; dsimp [HNet] at *; omega)
            subst hil; exact hz
        · let j : Fin (m' + 1) := ⟨v.val - 2, by have := v.isLt; dsimp [HNet] at *; omega⟩
          have hv : v = ⟨j.val + 2, by dsimp [HNet, j]; have := v.isLt; dsimp [HNet] at this; omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hv, rel_mid] at hR
          have hz : μ' (Fin.last m') = μ (Fin.last m') := hinj (funext fun k => by
            have h1 := hR k
            rw [encH_V_u sv hLpos hb μ j k, encH_V_w sv hLpos hb μ j k] at h1
            unfold zvec at h1; linarith)
          funext ⟨i, hi⟩
          have hil : i = Fin.last m' := by
            simp only [HNet] at hi
            split_ifs at hi with hlt
            · exfalso; simp only [mem_insert, mem_singleton] at hi
              rcases hi with h0 | h1
              · exact hv0 (by simpa using congrArg Fin.val h0)
              · exact hv1 (by simpa using congrArg Fin.val h1)
            · exact Fin.ext (by have := i.isLt; dsimp [HNet] at *; omega)
          subst hil; exact hz
    · -- hcomplete: variance identity forces all z's equal, hence t = encH μ₀
      intro t hacc
      obtain ⟨μ₀, hμ₀⟩ := hacc 0
      obtain ⟨μ₁, hμ₁⟩ := hacc 1
      rw [rel_zero] at hμ₀
      rw [rel_one] at hμ₁
      have hmid : ∀ j : Fin (m' + 1), ∃ μj : Fin (m' + 1) → Fin q, ∀ k, V L (t (uE j)) k - V L (t (wE j)) k = zvec sv μj k := by
        intro j
        obtain ⟨μj, hμj⟩ := hacc ⟨j.val + 2, by dsimp [HNet]; have := j.isLt; omega⟩
        exact ⟨μj, (rel_mid sv L j t μj).1 hμj⟩
      choose μm hμm using hmid
      -- Apply variance_eq to the (m'+1)+1 vectors: zvec μm j (weight 1) and zvec μ₁ (weight m'+1), center zvec μ₀
      let ι := Fin (m' + 1) ⊕ Unit
      let c : ι → ℤ := Sum.elim (fun _ => 1) (fun _ => (m' + 1 : ℕ))
      let xs : ι → Fin n → ℤ := Sum.elim (fun j => zvec sv (μm j)) (fun _ => zvec sv μ₁)
      have hbal : ∀ k : Fin n, ∑ i : ι, c i * xs i k = (∑ i : ι, c i) * zvec sv μ₀ k := by
        intro k
        simp only [ι, c, xs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          one_mul, Finset.sum_const, card_univ, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
        have hu : ∑ j : Fin (m' + 1), V L (t (uE j)) k = ((m' + 1 : ℕ) : ℤ) * (2 * zvec sv μ₀ k) := by
          rw [Finset.sum_congr rfl fun j _ => hμ₀ j k, Finset.sum_add_distrib, sum_avec, zero_add,
            Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hw : ∑ j : Fin (m' + 1), V L (t (wE j)) k = ((m' + 1 : ℕ) : ℤ) * zvec sv μ₁ k := by
          rw [Finset.sum_congr rfl fun j _ => hμ₁ j k, Finset.sum_add_distrib, sum_avec, zero_add,
            Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdiff : ∑ j : Fin (m' + 1), zvec sv (μm j) k =
            ∑ j : Fin (m' + 1), V L (t (uE j)) k - ∑ j : Fin (m' + 1), V L (t (wE j)) k := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => (hμm j k).symm
        push_cast at hu hw ⊢; linarith
      have heq_all := variance_eq c
        (fun i => by cases i <;> simp [c])
        xs (zvec sv μ₀) R2
        (fun i => by cases i <;> exact hnorm _)
        (hnorm _) hbal
      -- Hence zvec μm j = zvec μ₀ for all j, and zvec μ₁ = zvec μ₀
      have hz_mid : ∀ j, zvec sv (μm j) = zvec sv μ₀ := fun j => heq_all (Sum.inl j)
      refine ⟨μ₀, funext fun e => ?_⟩
      apply vecOf_injective ((m' + 4) * L) (m' * L)
      by_cases he : e.val < m' + 1
      · let j : Fin (m' + 1) := ⟨e.val, he⟩
        have heq : e = uE j := Fin.ext rfl
        rw [heq]; funext k
        exact (hμ₀ j k).trans (encH_V_u sv hLpos hb μ₀ j k).symm
      · let j : Fin (m' + 1) := ⟨e.val - (m' + 1), by have := e.isLt; dsimp [HNet] at *; omega⟩
        have heq : e = wE j := Fin.ext (by simp [wE, j]; omega)
        rw [heq]; funext k
        have h1 := hμ₀ j k
        have h2 := hμm j k
        have h3 := congrFun (hz_mid j) k
        have h4 := encH_V_w sv hLpos hb μ₀ j k
        show V L (t (wE j)) k = V L (encH sv L hLpos μ₀ (wE j)) k
        linarith
  obtain ⟨H, h01⟩ := hrel
  exact ⟨H, hq, h01⟩

/-- **Theorem 3 (Rate 1 for `H_m`).** Every rate below `1` is heralded-achievable for `H_m`
using 0/1 maps and `r = 1`. -/
theorem hnet_achievable (m : ℕ) (hm : 3 ≤ m) : (HNet m).HeraldedAchievable 1 := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · obtain ⟨q, H, hq, _⟩ := hnet_construction m 1 2 hm le_rfl
    have hD2 : 2 ≤ ((m + 3) * 2) ^ 1 := by simp
    have hq1 : 1 ≤ q := by
      by_contra h0; push_neg at h0
      have : q = 0 := by omega
      rw [this, zero_mul] at hq; norm_num at hq
    refine ⟨q, ((m + 3) * 2) ^ 1, 1, hD2, le_rfl, ⟨H⟩, ?_, ?_⟩
    · have hlogD : 0 ≤ log2 (((((m + 3) * 2) ^ 1 : ℕ) : ℝ)) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ((m + 3) * 2) ^ 1)))
          (Real.log_nonneg one_le_two)
      have hlogq : 0 ≤ log2 (q : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hq1)) (Real.log_nonneg one_le_two)
      nlinarith
    · simp only [Nat.cast_one, log2, Real.log_one, zero_div]
      exact mul_nonneg hε.le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ((m + 3) * 2) ^ 1)))
        (Real.log_nonneg one_le_two))
  · push_neg at hε1
    -- Choose L large enough that log(m+3) ≤ (ε/2) * log L
    let L : ℕ := max 2 ⌈Real.exp (2 * Real.log ((m + 3 : ℕ) : ℝ) / ε)⌉₊
    have hL2 : 2 ≤ L := le_max_left _ _
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hlogL_ge : 2 * Real.log ((m + 3 : ℕ) : ℝ) / ε ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    have hm3_ge : (1 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 3)
    have hlog_m3 : 0 ≤ Real.log ((m + 3 : ℕ) : ℝ) := Real.log_nonneg hm3_ge
    have hstep1 : Real.log ((m + 3 : ℕ) : ℝ) ≤ (ε / 2) * Real.log L := by
      have := (div_le_iff₀ hε).1 hlogL_ge
      linarith
    -- Choose n large enough that log(1 + n * (L-1)^2) ≤ (ε/2) * n * log L
    -- Use crude bound 1 + n * (L-1)^2 ≤ n * L^2 and log(n * L^2) ≤ 2 * √n + 2 * log L
    let C : ℝ := Real.log L
    have hCpos : 0 < C := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    let n : ℕ := max 1 ⌈(8 / (ε * C)) ^ 2 + 8 / ε⌉₊
    have hn1 : 1 ≤ n := le_max_left _ _
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge : (8 / (ε * C)) ^ 2 + 8 / ε ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    obtain ⟨q, H, hq, _⟩ := hnet_construction m n L hm hL2
    have hD2 : 2 ≤ ((m + 3) * L) ^ n := by
      have hbase : 2 ≤ (m + 3) * L := by nlinarith
      exact le_trans hbase (Nat.le_self_pow (by omega) _)
    refine ⟨q, ((m + 3) * L) ^ n, 1, hD2, le_rfl, ⟨H⟩, ?_, ?_⟩
    · -- Prove (1 - ε) * log D ≤ log q
      have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      unfold log2
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hlog2pos.le
      have hqpos : (0 : ℝ) < q := by
        by_contra h0; push_neg at h0
        have hq0 : q = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg q)
        rw [hq0, zero_mul] at hq
        have : 0 < L ^ n := pow_pos (by omega) n
        omega
      have hMpos : (0 : ℝ) < (1 + n * (L - 1) ^ 2 : ℕ) := by positivity
      have hq_real : (L : ℝ) ^ n ≤ (q : ℝ) * ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hq
      have hlog_qM : (n : ℝ) * Real.log L ≤ Real.log q + Real.log ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (pow_pos hLpos n) hq_real
        rw [Real.log_pow, Real.log_mul hqpos.ne' hMpos.ne'] at h1
        exact h1
      -- Bound log(1 + n*(L-1)^2) ≤ log(n * L^2) = log n + 2 log L
      have hM_le : ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ 2 := by
        have : 1 + n * (L - 1) ^ 2 ≤ n * L ^ 2 := by
          have hsq : (L - 1) ^ 2 + 1 ≤ L ^ 2 := by
            have : (L - 1) ^ 2 + 2 * (L - 1) + 1 = L ^ 2 := by
              zify [show 1 ≤ L by omega]; ring
            omega
          calc 1 + n * (L - 1) ^ 2 ≤ n * 1 + n * (L - 1) ^ 2 := by nlinarith
            _ = n * ((L - 1) ^ 2 + 1) := by ring
            _ ≤ n * L ^ 2 := Nat.mul_le_mul_left n hsq
        exact_mod_cast this
      have hlogM : Real.log ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) ≤ Real.log n + 2 * C := by
        have h1 := Real.log_le_log hMpos hM_le
        rw [Real.log_mul hnpos.ne' (pow_ne_zero 2 hLpos.ne'), Real.log_pow] at h1
        simpa [C] using h1
      -- Bound log n ≤ 2 * √n (since log(√n) ≤ √n - 1 ≤ √n)
      have hlogn : Real.log n ≤ 2 * Real.sqrt n := by
        have hsq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hnpos.le
        have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hnpos)
        have h2 : Real.log n = 2 * Real.log (Real.sqrt n) := by
          conv_lhs => rw [← hsq]
          rw [Real.log_pow]; ring
        linarith
      -- Show 2 * √n + 2 * C ≤ (ε / 2) * n * C
      have hsqrt_le : 2 * Real.sqrt n ≤ (ε / 4) * (n : ℝ) * C := by
        have hsq_ge : 8 / (ε * C) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by positivity) hnpos.le]
          have : (0 : ℝ) ≤ 8 / ε := by positivity
          linarith
        have h1 : 8 ≤ ε * C * Real.sqrt n := by
          have := (div_le_iff₀ (mul_pos hε hCpos)).1 hsq_ge
          linarith
        have h2 : 8 * Real.sqrt n ≤ ε * C * (Real.sqrt n * Real.sqrt n) := by nlinarith [Real.sqrt_nonneg n]
        rw [Real.mul_self_sqrt hnpos.le] at h2
        linarith
      have h2C_le : 2 * C ≤ (ε / 4) * (n : ℝ) * C := by
        have h1 : 8 / ε ≤ (n : ℝ) := by
          have : (0 : ℝ) ≤ (8 / (ε * C)) ^ 2 := by positivity
          linarith
        have h2 : 8 ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε).1 h1]
        nlinarith
      have hlogD : Real.log (((((m + 3) * L) ^ n : ℕ) : ℝ)) =
          (n : ℝ) * (Real.log ((m + 3 : ℕ) : ℝ) + C) := by
        push_cast
        rw [Real.log_pow, Real.log_mul (by positivity) hLpos.ne']
      rw [hlogD]
      -- Combine: (1 - ε) * n * (log(m+3) + C) ≤ (1 - ε/2) * n * C ≤ n * C - log M ≤ log q
      have hcomb1 : (1 - ε) * ((n : ℝ) * (Real.log ((m + 3 : ℕ) : ℝ) + C)) ≤
          (1 - ε / 2) * ((n : ℝ) * C) := by
        have : (1 - ε) * (Real.log ((m + 3 : ℕ) : ℝ) + C) ≤ (1 - ε / 2) * C := by
          nlinarith
        exact mul_le_mul_of_nonneg_left this hnpos.le |> fun h => by linarith
      nlinarith
    · simp only [Nat.cast_one, log2, Real.log_one, zero_div]
      exact mul_nonneg hε.le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ((m + 3) * L) ^ n)))
        (Real.log_nonneg one_le_two))

end HNetCon

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Sphere
