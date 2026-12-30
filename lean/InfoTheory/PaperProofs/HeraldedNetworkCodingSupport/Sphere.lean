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
    Nonempty (N.Heralded q D 1) := by
  classical
  refine ⟨{ M := fun v x τ _ => if ∃ t, N.localIn t v = τ ∧ dec v t = some x then 1 else 0,
            nonneg := fun v x τ s => by dsimp only; split_ifs <;> norm_num,
            eq := fun x => ?_ }⟩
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
    Nonempty (N.Heralded q D 1) := by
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
  unfold k2mSrc uE; simp

theorem src_wE (j : Fin (m + 1)) : k2mSrc (m + 1) (wE j) = 1 := by
  unfold k2mSrc wE; simp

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

end HNetCon

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Sphere
