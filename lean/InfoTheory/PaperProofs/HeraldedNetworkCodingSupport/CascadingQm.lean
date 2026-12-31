import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Sphere
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Ops
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.KTwoM
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Gibbs

/-!
# Exact heralded rate `2m / (3m - 2)` for `Q_m` via two-stage cascading spheres (Theorem 4)

For every `m ≥ 3`, we build:
1. The two-stage cascading Behrend-sphere 0/1 heralded restriction `Φ` with `m(m-2)` hub keys
   and `m` middle keys of alphabet `q` from `W_{K_{2,m}}(D_0^{m-1}, 1)`, where
   `D_0 = ((m + 3) L)^n` and `q (1 + n (L - 1)^2) ≥ L^n`.
2. The `m`-fold two-star 0/1 heralded restriction `Ψ_m` delivering `2m` middle keys of alphabet
   `q` from `W_{K_{2,m}}(D_0^m, 1)` (using `q ≤ L^n ≤ D_0`).
3. Rebalancing `Φ^{⊗ 2} ⊗ Ψ_m` via Lemma 3 (`Ops`) to obtain a 0/1 heralded restriction
   `Q_m(q^{2m}) ≤ W_{K_{2,m}}(D_0^{3m-2}, 1)`.
4. Taking `n, L → ∞` proves `(QNet m).HeraldedAchievable (2 * m / (3 * m - 2))` with 0/1 maps
   and `r = 1`, matching Proposition 2 (`qnet_decode`) and strictly exceeding `m / (2(m - 1))`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.CascadingQm

open InfoTheory InfoTheory.PaperProofs.HeraldedNetworkCoding
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Sphere
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Ops

/-! ### Index sets `I_j` of size `m - 2` inside `{0, …, m - 2}` -/

/-- `kIdx m j r` enumerates `I_j ⊆ {0, …, m - 2}` of size `m - 2`:
* for `j < m - 1`: `I_j = {0, …, m - 2} \ {j}`;
* for `j = m - 1`: `I_{m-1} = {0, …, m - 3}`. -/
def kIdx (m : ℕ) (j : Fin m) (r : Fin (m - 2)) : Fin (m - 1) :=
  if j.val + 1 < m then
    if r.val < j.val then ⟨r.val, by have := r.isLt; omega⟩
    else ⟨r.val + 1, by have := r.isLt; omega⟩
  else ⟨r.val, by have := r.isLt; omega⟩

lemma kIdx_lt_pred {m : ℕ} (j : Fin m) (r : Fin (m - 2)) : (kIdx m j r).val + 1 < m := by
  have := (kIdx m j r).isLt; omega

/-- Every `k ∈ {0, …, m - 2}` with `k ≠ j` lies in the image of `kIdx m j` (for `j < m - 1`). -/
lemma exists_kIdx_of_ne {m : ℕ} (j : Fin m) (hj : j.val + 1 < m) (k : Fin (m - 1))
    (hne : k.val ≠ j.val) : ∃ r : Fin (m - 2), kIdx m j r = k := by
  by_cases hlt : k.val < j.val
  · refine ⟨⟨k.val, by have := k.isLt; omega⟩, ?_⟩
    apply Fin.ext; simp [kIdx, hj, hlt]
  · refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
    apply Fin.ext
    have hge : ¬ (k.val - 1 < j.val) := by omega
    simp only [kIdx, hj, ↓reduceIte, hge]
    omega

/-- Every `k < m - 2` lies in the image of `kIdx m (m - 1)`. -/
lemma exists_kIdx_last {m : ℕ} (j : Fin m) (hj : ¬ (j.val + 1 < m)) (k : Fin (m - 1))
    (hk : k.val < m - 2) : ∃ r : Fin (m - 2), kIdx m j r = k := by
  refine ⟨⟨k.val, hk⟩, ?_⟩
  apply Fin.ext; simp [kIdx, hj]

/-! ### The cascading network `CascNet m` on `K_{2,m}` -/

/-- Network on `K_{2,m}` with `m * (m - 2)` hub keys (indices `0 .. m*(m-2)-1`) and
`m` middle keys (indices `m*(m-2) .. m*(m-2) + m - 1`: `Z_B` followed by `r_0, …, r_{m-2}`). -/
abbrev CascNet (m : ℕ) : Net where
  nv := m + 2
  b := 2 * m
  a := m * (m - 2) + m
  src := k2mSrc m
  dst := k2mDst m
  sees := fun i =>
    if i.val < m * (m - 2) then {0, 1} else univ.filter (fun v => 2 ≤ v.val)

section Cascading

variable {m n q L : ℕ}

/-- Message index for hub key `Z_A^{(j, r)}`. -/
def hubMsg (m : ℕ) (j : Fin m) (r : Fin (m - 2)) : Fin (m * (m - 2) + m) :=
  ⟨j.val * (m - 2) + r.val, by
    have hj := j.isLt; have hr := r.isLt
    have : j.val * (m - 2) + r.val < m * (m - 2) := by
      calc j.val * (m - 2) + r.val < j.val * (m - 2) + (m - 2) := by omega
        _ = (j.val + 1) * (m - 2) := by ring
        _ ≤ m * (m - 2) := Nat.mul_le_mul_right _ hj
    omega⟩

/-- Message index for base common key `Z_B`. -/
def zbMsg (m : ℕ) (hm : 3 ≤ m) : Fin (m * (m - 2) + m) :=
  ⟨m * (m - 2), by omega⟩

/-- Message index for middle key `r_k` (`k : Fin (m - 1)`). -/
def rkMsg (m : ℕ) (k : Fin (m - 1)) : Fin (m * (m - 2) + m) :=
  ⟨m * (m - 2) + 1 + k.val, by have := k.isLt; omega⟩

/-- Extract `Z_B` vector from global message `μ`. -/
def zbVec (hm : 3 ≤ m) (sv : Fin q → Fin n → ℤ) (μ : Fin (m * (m - 2) + m) → Fin q) : Fin n → ℤ :=
  sv (μ (zbMsg m hm))

/-- Extract `Z_A^{(j, r)}` vector from global message `μ`. -/
def zaVec (sv : Fin q → Fin n → ℤ) (μ : Fin (m * (m - 2) + m) → Fin q)
    (j : Fin m) (r : Fin (m - 2)) : Fin n → ℤ :=
  sv (μ (hubMsg m j r))

/-- Extract `r_j` vector (`j < m - 1` from `μ`, `j = m - 1` as `-∑_{k < m-1} r_k`). -/
def rVec (sv : Fin q → Fin n → ℤ) (μ : Fin (m * (m - 2) + m) → Fin q) (j : Fin m) : Fin n → ℤ :=
  fun coord =>
    if h : j.val < m - 1 then sv (μ (rkMsg m ⟨j.val, h⟩)) coord
    else - ∑ k : Fin (m - 1), sv (μ (rkMsg m k)) coord

private lemma sum_rVec (hm : 3 ≤ m) (sv : Fin q → Fin n → ℤ) (μ : Fin (m * (m - 2) + m) → Fin q)
    (coord : Fin n) : ∑ j : Fin m, rVec sv μ j coord = 0 := by
  have hm1 : m = (m - 1) + 1 := by omega
  have hsplit : ∑ j : Fin m, rVec sv μ j coord =
      (∑ k : Fin (m - 1), rVec sv μ ⟨k.val, by have := k.isLt; omega⟩ coord) +
      rVec sv μ ⟨m - 1, by omega⟩ coord := by
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm1.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    rfl
  rw [hsplit]
  have h1 : ∑ k : Fin (m - 1), rVec sv μ ⟨k.val, by have := k.isLt; omega⟩ coord =
      ∑ k : Fin (m - 1), sv (μ (rkMsg m k)) coord := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [rVec, k.isLt]
  have h2 : rVec sv μ ⟨m - 1, by omega⟩ coord = - ∑ k : Fin (m - 1), sv (μ (rkMsg m k)) coord := by
    simp [rVec]
  rw [h1, h2]; ring

/-- Wire alphabet per edge: `D_0^(m - 1)` where `D_0 = ((m + 3) * L)^n`. -/
abbrev D0 (m n L : ℕ) : ℕ := ((m + 3) * L) ^ n

/-- Decode a wire symbol in `Fin ((D0 m n L) ^ (m - 1))` into `m - 1` components in `Fin (D0 m n L)`. -/
def wireComp (m n L : ℕ) (d : Fin ((D0 m n L) ^ (m - 1))) : Fin (m - 1) → Fin (D0 m n L) :=
  (finFunctionFinEquiv (m := D0 m n L) (n := m - 1)).symm d

/-- Encode `m - 1` components in `Fin (D0 m n L)` into a wire symbol. -/
def wirePack (m n L : ℕ) (f : Fin (m - 1) → Fin (D0 m n L)) : Fin ((D0 m n L) ^ (m - 1)) :=
  (finFunctionFinEquiv (m := D0 m n L) (n := m - 1)) f

private lemma wireComp_wirePack (m n L : ℕ) (f : Fin (m - 1) → Fin (D0 m n L)) :
    wireComp m n L (wirePack m n L f) = f := by
  simp [wireComp, wirePack]

private lemma wireComp_injective (m n L : ℕ) : Function.Injective (wireComp m n L) :=
  (finFunctionFinEquiv (m := D0 m n L) (n := m - 1)).symm.injective

/-- Decode base-layer wire vector (offset `(m - 1) * L`). -/
def decBase (m n L : ℕ) (hm : 3 ≤ m) (d : Fin ((D0 m n L) ^ (m - 1))) : Fin n → ℤ :=
  vecOf ((m + 3) * L) ((m - 1) * L) (wireComp m n L d ⟨0, by omega⟩)

/-- Decode Layer-2 `u`-wire vector (offset `0`). -/
def decU2 (m n L : ℕ) (r : Fin (m - 2)) (d : Fin ((D0 m n L) ^ (m - 1))) : Fin n → ℤ :=
  vecOf ((m + 3) * L) 0 (wireComp m n L d ⟨r.val + 1, by have := r.isLt; omega⟩)

/-- Decode Layer-2 `w`-wire vector (offset `3 * L`). -/
def decW2 (m n L : ℕ) (r : Fin (m - 2)) (d : Fin ((D0 m n L) ^ (m - 1))) : Fin n → ℤ :=
  vecOf ((m + 3) * L) (3 * L) (wireComp m n L d ⟨r.val + 1, by have := r.isLt; omega⟩)

/-- Edge `u_j` from hub 0 to middle node `j`. -/
def uEdge (m : ℕ) (j : Fin m) : Fin (2 * m) := ⟨j.val, by have := j.isLt; omega⟩
/-- Edge `w_j` from hub 1 to middle node `j`. -/
def wEdge (m : ℕ) (j : Fin m) : Fin (2 * m) := ⟨m + j.val, by have := j.isLt; omega⟩

/-- Cascading encoding `encCasc`. -/
def encCasc (hm : 3 ≤ m) (hL : 0 < L) (sv : Fin q → Fin n → ℤ)
    (μ : Fin (m * (m - 2) + m) → Fin q) : Fin (2 * m) → Fin ((D0 m n L) ^ (m - 1)) := fun e =>
  if he : e.val < m then
    let j : Fin m := ⟨e.val, he⟩
    wirePack m n L fun idx =>
      if h0 : idx.val = 0 then
        boxEnc ((m + 3) * L) ((m - 1) * L) (Nat.mul_pos (by omega) hL)
          (fun c => rVec sv μ j c + 2 * zbVec hm sv μ c)
      else
        let r : Fin (m - 2) := ⟨idx.val - 1, by have := idx.isLt; omega⟩
        let k := kIdx m j r
        boxEnc ((m + 3) * L) 0 (Nat.mul_pos (by omega) hL)
          (fun c => sv (μ (rkMsg m k)) c + 2 * zaVec sv μ j r c + 2 * zbVec hm sv μ c)
  else
    let j : Fin m := ⟨e.val - m, by have := e.isLt; omega⟩
    wirePack m n L fun idx =>
      if h0 : idx.val = 0 then
        boxEnc ((m + 3) * L) ((m - 1) * L) (Nat.mul_pos (by omega) hL)
          (fun c => rVec sv μ j c + zbVec hm sv μ c)
      else
        let r : Fin (m - 2) := ⟨idx.val - 1, by have := idx.isLt; omega⟩
        let k := kIdx m j r
        boxEnc ((m + 3) * L) (3 * L) (Nat.mul_pos (by omega) hL)
          (fun c => - sv (μ (rkMsg m k)) c - zaVec sv μ j r c - zbVec hm sv μ c)

private lemma encCasc_uBase (hm : 3 ≤ m) (hL : 0 < L) (sv : Fin q → Fin n → ℤ)
    (hb : ∀ i c, 0 ≤ sv i c ∧ sv i c < L) (μ : Fin (m * (m - 2) + m) → Fin q)
    (j : Fin m) (c : Fin n) :
    decBase m n L hm (encCasc hm hL sv μ (uEdge m j)) c = rVec sv μ j c + 2 * zbVec hm sv μ c := by
  unfold decBase encCasc uEdge
  rw [dif_pos j.isLt, wireComp_wirePack]
  simp only [↓reduceDIte]
  refine congrFun (vecOf_boxEnc ((m + 3) * L) ((m - 1) * L) (Nat.mul_pos (by omega) hL) _ ?_) c
  intro c'
  have hz := hb (μ (zbMsg m hm)) c'
  have hr : -(((m - 1 : ℕ) : ℤ) * L) ≤ rVec sv μ j c' ∧ rVec sv μ j c' < L := by
    unfold rVec; split_ifs with hj
    · have := hb (μ (rkMsg m ⟨j.val, hj⟩)) c'; have h0 : (0 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) * L := by positivity
      exact ⟨by linarith, this.2⟩
    · have hlo : (0 : ℤ) ≤ ∑ k : Fin (m - 1), sv (μ (rkMsg m k)) c' :=
        Finset.sum_nonneg fun k _ => (hb _ c').1
      have hhi : ∑ k : Fin (m - 1), sv (μ (rkMsg m k)) c' ≤ ∑ _k : Fin (m - 1), (L : ℤ) :=
        Finset.sum_le_sum fun k _ => (hb _ c').2.le
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hhi
      have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
      exact ⟨by linarith, by linarith⟩
  have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  unfold zbVec
  push_cast [hsub] at hr ⊢
  constructor <;> nlinarith

private lemma encCasc_wBase (hm : 3 ≤ m) (hL : 0 < L) (sv : Fin q → Fin n → ℤ)
    (hb : ∀ i c, 0 ≤ sv i c ∧ sv i c < L) (μ : Fin (m * (m - 2) + m) → Fin q)
    (j : Fin m) (c : Fin n) :
    decBase m n L hm (encCasc hm hL sv μ (wEdge m j)) c = rVec sv μ j c + zbVec hm sv μ c := by
  unfold decBase encCasc wEdge
  have hnot : ¬ (m + j.val < m) := by omega
  rw [dif_neg hnot, wireComp_wirePack]
  simp only [↓reduceDIte]
  have hj_eq : (⟨m + j.val - m, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by simp)
  simp_rw [hj_eq]
  refine congrFun (vecOf_boxEnc ((m + 3) * L) ((m - 1) * L) (Nat.mul_pos (by omega) hL) _ ?_) c
  intro c'
  have hz := hb (μ (zbMsg m hm)) c'
  have hr : -(((m - 1 : ℕ) : ℤ) * L) ≤ rVec sv μ j c' ∧ rVec sv μ j c' < L := by
    unfold rVec; split_ifs with hj
    · have := hb (μ (rkMsg m ⟨j.val, hj⟩)) c'; have h0 : (0 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) * L := by positivity
      exact ⟨by linarith, this.2⟩
    · have hlo : (0 : ℤ) ≤ ∑ k : Fin (m - 1), sv (μ (rkMsg m k)) c' :=
        Finset.sum_nonneg fun k _ => (hb _ c').1
      have hhi : ∑ k : Fin (m - 1), sv (μ (rkMsg m k)) c' ≤ ∑ _k : Fin (m - 1), (L : ℤ) :=
        Finset.sum_le_sum fun k _ => (hb _ c').2.le
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hhi
      have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
      exact ⟨by linarith, by linarith⟩
  have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  unfold zbVec
  push_cast [hsub] at hr ⊢
  constructor <;> nlinarith

private lemma encCasc_u2 (hm : 3 ≤ m) (hL : 0 < L) (sv : Fin q → Fin n → ℤ)
    (hb : ∀ i c, 0 ≤ sv i c ∧ sv i c < L) (μ : Fin (m * (m - 2) + m) → Fin q)
    (j : Fin m) (r : Fin (m - 2)) (c : Fin n) :
    decU2 m n L r (encCasc hm hL sv μ (uEdge m j)) c =
      sv (μ (rkMsg m (kIdx m j r))) c + 2 * zaVec sv μ j r c + 2 * zbVec hm sv μ c := by
  unfold decU2 encCasc uEdge
  rw [dif_pos j.isLt, wireComp_wirePack]
  have hne : ¬ (r.val + 1 = 0) := by omega
  rw [dif_neg hne]
  have hr_eq : (⟨r.val + 1 - 1, by have := r.isLt; omega⟩ : Fin (m - 2)) = r := Fin.ext (by simp)
  simp_rw [hr_eq]
  refine congrFun (vecOf_boxEnc ((m + 3) * L) 0 (Nat.mul_pos (by omega) hL) _ ?_) c
  intro c'
  have h1 := hb (μ (rkMsg m (kIdx m j r))) c'
  have h2 := hb (μ (hubMsg m j r)) c'
  have h3 := hb (μ (zbMsg m hm)) c'
  have hm3 : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
  unfold zaVec zbVec
  push_cast
  constructor <;> nlinarith

private lemma encCasc_w2 (hm : 3 ≤ m) (hL : 0 < L) (sv : Fin q → Fin n → ℤ)
    (hb : ∀ i c, 0 ≤ sv i c ∧ sv i c < L) (μ : Fin (m * (m - 2) + m) → Fin q)
    (j : Fin m) (r : Fin (m - 2)) (c : Fin n) :
    decW2 m n L r (encCasc hm hL sv μ (wEdge m j)) c =
      - sv (μ (rkMsg m (kIdx m j r))) c - zaVec sv μ j r c - zbVec hm sv μ c := by
  unfold decW2 encCasc wEdge
  have hnot : ¬ (m + j.val < m) := by omega
  rw [dif_neg hnot, wireComp_wirePack]
  have hne : ¬ (r.val + 1 = 0) := by omega
  rw [dif_neg hne]
  have hj_eq : (⟨m + j.val - m, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by simp)
  have hr_eq : (⟨r.val + 1 - 1, by have := r.isLt; omega⟩ : Fin (m - 2)) = r := Fin.ext (by simp)
  simp_rw [hj_eq, hr_eq]
  refine congrFun (vecOf_boxEnc ((m + 3) * L) (3 * L) (Nat.mul_pos (by omega) hL) _ ?_) c
  intro c'
  have h1 := hb (μ (rkMsg m (kIdx m j r))) c'
  have h2 := hb (μ (hubMsg m j r)) c'
  have h3 := hb (μ (zbMsg m hm)) c'
  have hm3 : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
  unfold zaVec zbVec
  push_cast
  constructor <;> nlinarith

/-- Local acceptance relation for the cascading protocol `Φ`. -/
def RelCasc (hm : 3 ≤ m) (sv : Fin q → Fin n → ℤ) (L : ℕ)
    (v : Fin (m + 2)) (t : Fin (2 * m) → Fin ((D0 m n L) ^ (m - 1)))
    (μ : Fin (m * (m - 2) + m) → Fin q) : Prop :=
  if v.val = 0 then
    (∀ j c, decBase m n L hm (t (uEdge m j)) c = rVec sv μ j c + 2 * zbVec hm sv μ c) ∧
    (∀ j r c, decU2 m n L r (t (uEdge m j)) c =
      sv (μ (rkMsg m (kIdx m j r))) c + 2 * zaVec sv μ j r c + 2 * zbVec hm sv μ c)
  else if v.val = 1 then
    (∀ j c, decBase m n L hm (t (wEdge m j)) c = rVec sv μ j c + zbVec hm sv μ c) ∧
    (∀ j r c, decW2 m n L r (t (wEdge m j)) c =
      - sv (μ (rkMsg m (kIdx m j r))) c - zaVec sv μ j r c - zbVec hm sv μ c)
  else
    let j : Fin m := ⟨v.val - 2, by have := v.isLt; omega⟩
    (∀ c, decBase m n L hm (t (uEdge m j)) c - decBase m n L hm (t (wEdge m j)) c = zbVec hm sv μ c) ∧
    (∀ c, decBase m n L hm (t (wEdge m j)) c - zbVec hm sv μ c = rVec sv μ j c) ∧
    (∀ r c, decU2 m n L r (t (uEdge m j)) c + decW2 m n L r (t (wEdge m j)) c - zbVec hm sv μ c =
      zaVec sv μ j r c) ∧
    (∀ r c, decU2 m n L r (t (uEdge m j)) c - 2 * zaVec sv μ j r c - 2 * zbVec hm sv μ c =
      sv (μ (rkMsg m (kIdx m j r))) c)

/-- Stage 1 + Stage 2 cascading 0/1 heralded restriction `Φ` on `CascNet m`. -/
theorem casc_construction (m n L : ℕ) (hm : 3 ≤ m) (hL : 2 ≤ L) :
    ∃ (q : ℕ) (H : (CascNet m).Heralded q ((D0 m n L) ^ (m - 1)) 1),
      L ^ n ≤ q * (1 + n * (L - 1) ^ 2) ∧ q ≤ L ^ n ∧ (CascNet m).ZeroOneHeralded H := by
  have hLpos : 0 < L := by omega
  obtain ⟨q, sv, R2, hq, hinj, hb, hnorm⟩ := exists_sphere n L hL
  have hq_le : q ≤ L ^ n := by
    let f : Fin q → (Fin n → Fin L) := fun i c =>
      ⟨(sv i c).toNat, by have := hb i c; omega⟩
    have hf : Function.Injective f := fun i₁ i₂ h => hinj (funext fun c => by
      have hval : (sv i₁ c).toNat = (sv i₂ c).toNat := by
        simpa [f] using congrArg Fin.val (congrFun h c)
      have h1 := (hb i₁ c).1; have h2 := (hb i₂ c).1
      omega)
    have hcard := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_fin, Fintype.card_fun] using hcard
  refine ⟨q, ?_⟩
  have hrel : ∃ H : (CascNet m).Heralded q ((D0 m n L) ^ (m - 1)) 1,
      (CascNet m).ZeroOneHeralded H := by
    refine heralded_of_relations (CascNet m) (encCasc hm hLpos sv) (RelCasc hm sv L) ?_ ?_ ?_ ?_ ?_
    · -- hloc
      intro v t t' hloc μ
      by_cases hv0 : v.val = 0
      · have hv : v = 0 := Fin.ext hv0; subst hv
        simp only [RelCasc, Fin.val_zero, ↓reduceIte]
        have hu : ∀ j, t (uEdge m j) = t' (uEdge m j) := fun j =>
          eq_of_localIn (CascNet m) hloc (uEdge m j) (Or.inl (by simp [k2mSrc, uEdge, j.isLt]))
        simp_rw [hu]
      · by_cases hv1 : v.val = 1
        · have hv : v = 1 := Fin.ext hv1; subst hv
          simp only [RelCasc, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          have hw : ∀ j, t (wEdge m j) = t' (wEdge m j) := fun j =>
            eq_of_localIn (CascNet m) hloc (wEdge m j) (Or.inl (by simp [k2mSrc, wEdge]))
          simp_rw [hw]
        · let j : Fin m := ⟨v.val - 2, by have := v.isLt; dsimp [CascNet] at *; omega⟩
          have hv_dst : k2mDst m (uEdge m j) = v := Fin.ext (by
            simp [k2mDst, uEdge, j, Nat.mod_eq_of_lt j.isLt]; omega)
          have hw_dst : k2mDst m (wEdge m j) = v := Fin.ext (by
            simp [k2mDst, wEdge, j, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]; omega)
          have hu := eq_of_localIn (CascNet m) hloc (uEdge m j) (Or.inr hv_dst)
          have hw := eq_of_localIn (CascNet m) hloc (wEdge m j) (Or.inr hw_dst)
          simp only [RelCasc, hv0, hv1, ↓reduceIte]
          simp_rw [show (⟨v.val - 2, _⟩ : Fin m) = j from rfl, hu, hw]
    · -- hcov
      intro i
      dsimp [CascNet]
      by_cases hi : i.val < m * (m - 2)
      · exact ⟨0, by simp [hi]⟩
      · exact ⟨⟨2, by omega⟩, by simp [hi]⟩
    · -- hR
      intro μ v
      by_cases hv0 : v.val = 0
      · simp only [RelCasc, hv0, ↓reduceIte]
        exact ⟨fun j c => encCasc_uBase hm hLpos sv hb μ j c,
               fun j r c => encCasc_u2 hm hLpos sv hb μ j r c⟩
      · by_cases hv1 : v.val = 1
        · simp only [RelCasc, hv0, hv1, ↓reduceIte]
          exact ⟨fun j c => encCasc_wBase hm hLpos sv hb μ j c,
                 fun j r c => encCasc_w2 hm hLpos sv hb μ j r c⟩
        · simp only [RelCasc, hv0, hv1, ↓reduceIte]
          refine ⟨fun c => ?_, fun c => ?_, fun r c => ?_, fun r c => ?_⟩
          · rw [encCasc_uBase hm hLpos sv hb, encCasc_wBase hm hLpos sv hb]; ring
          · rw [encCasc_wBase hm hLpos sv hb]; ring
          · rw [encCasc_u2 hm hLpos sv hb, encCasc_w2 hm hLpos sv hb]; ring
          · rw [encCasc_u2 hm hLpos sv hb]; ring
    · -- huniq
      intro μ μ' v hR
      by_cases hv0 : v.val = 0
      · simp only [RelCasc, hv0, ↓reduceIte] at hR
        obtain ⟨hR1, hR2⟩ := hR
        -- Recover zbVec
        have hzb : zbVec hm sv μ' = zbVec hm sv μ := funext fun c => by
          have h1 : ∑ j : Fin m, decBase m n L hm (encCasc hm hLpos sv μ (uEdge m j)) c =
              ∑ j : Fin m, (rVec sv μ' j c + 2 * zbVec hm sv μ' c) :=
            Finset.sum_congr rfl fun j _ => hR1 j c
          have h2 : ∑ j : Fin m, decBase m n L hm (encCasc hm hLpos sv μ (uEdge m j)) c =
              ∑ j : Fin m, (rVec sv μ j c + 2 * zbVec hm sv μ c) :=
            Finset.sum_congr rfl fun j _ => encCasc_uBase hm hLpos sv hb μ j c
          rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_rVec hm, sum_rVec hm,
            zero_add, zero_add, Finset.sum_const, Finset.sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul] at h1
          have hm0 : (0 : ℤ) < 2 * (m : ℤ) := by positivity
          exact mul_left_cancel₀ hm0.ne' (by linarith)
        -- Recover r_k for k < m - 1
        have hrk : ∀ k : Fin (m - 1), sv (μ' (rkMsg m k)) = sv (μ (rkMsg m k)) := fun k => funext fun c => by
          let j : Fin m := ⟨k.val, by have := k.isLt; omega⟩
          have h1 := hR1 j c
          rw [encCasc_uBase hm hLpos sv hb μ j c, hzb] at h1
          simp only [rVec, j, k.isLt, ↓reduceDIte] at h1
          linarith
        -- Recover Z_A^{(j, r)}
        have hza : ∀ j r, μ' (hubMsg m j r) = μ (hubMsg m j r) := fun j r => hinj (funext fun c => by
          have h1 := hR2 j r c
          rw [encCasc_u2 hm hLpos sv hb μ j r c, hrk (kIdx m j r), hzb] at h1
          unfold zaVec at h1; linarith)
        funext ⟨i, hi⟩
        dsimp [Net.restrictMsg]
        have hilt : i.val < m * (m - 2) := by
          by_contra hge
          simp only [CascNet, hge, ↓reduceIte, mem_filter, mem_univ, true_and] at hi
          omega
        let j : Fin m := ⟨i.val / (m - 2), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hilt)⟩
        let r : Fin (m - 2) := ⟨i.val % (m - 2), Nat.mod_lt _ (by omega)⟩
        have hieq : i = hubMsg m j r := Fin.ext (by
          simp only [hubMsg, j, r]
          have hdm := Nat.div_add_mod i.val (m - 2)
          linarith [mul_comm (m - 2) (i.val / (m - 2))])
        rw [hieq]; exact hza j r
      · by_cases hv1 : v.val = 1
        · simp only [RelCasc, hv0, hv1, ↓reduceIte] at hR
          obtain ⟨hR1, hR2⟩ := hR
          have hzb : zbVec hm sv μ' = zbVec hm sv μ := funext fun c => by
            have h1 : ∑ j : Fin m, decBase m n L hm (encCasc hm hLpos sv μ (wEdge m j)) c =
                ∑ j : Fin m, (rVec sv μ' j c + zbVec hm sv μ' c) :=
              Finset.sum_congr rfl fun j _ => hR1 j c
            have h2 : ∑ j : Fin m, decBase m n L hm (encCasc hm hLpos sv μ (wEdge m j)) c =
                ∑ j : Fin m, (rVec sv μ j c + zbVec hm sv μ c) :=
              Finset.sum_congr rfl fun j _ => encCasc_wBase hm hLpos sv hb μ j c
            rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_rVec hm, sum_rVec hm,
              zero_add, zero_add, Finset.sum_const, Finset.sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul, nsmul_eq_mul] at h1
            have hm0 : (0 : ℤ) < (m : ℤ) := by positivity
            exact mul_left_cancel₀ hm0.ne' (by linarith)
          have hrk : ∀ k : Fin (m - 1), sv (μ' (rkMsg m k)) = sv (μ (rkMsg m k)) := fun k => funext fun c => by
            let j : Fin m := ⟨k.val, by have := k.isLt; omega⟩
            have h1 := hR1 j c
            rw [encCasc_wBase hm hLpos sv hb μ j c, hzb] at h1
            simp only [rVec, j, k.isLt, ↓reduceDIte] at h1
            linarith
          have hza : ∀ j r, μ' (hubMsg m j r) = μ (hubMsg m j r) := fun j r => hinj (funext fun c => by
            have h1 := hR2 j r c
            rw [encCasc_w2 hm hLpos sv hb μ j r c, hrk (kIdx m j r), hzb] at h1
            unfold zaVec at h1; linarith)
          funext ⟨i, hi⟩
          dsimp [Net.restrictMsg]
          have hilt : i.val < m * (m - 2) := by
            by_contra hge
            simp only [CascNet, hge, ↓reduceIte, mem_filter, mem_univ, true_and] at hi
            omega
          let j : Fin m := ⟨i.val / (m - 2), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hilt)⟩
          let r : Fin (m - 2) := ⟨i.val % (m - 2), Nat.mod_lt _ (by omega)⟩
          have hieq : i = hubMsg m j r := Fin.ext (by
            simp only [hubMsg, j, r]
            have hdm := Nat.div_add_mod i.val (m - 2)
            linarith [mul_comm (m - 2) (i.val / (m - 2))])
          rw [hieq]; exact hza j r
        · -- Middle node j = v - 2
          simp only [RelCasc, hv0, hv1, ↓reduceIte] at hR
          obtain ⟨hR1, hR2, hR3, hR4⟩ := hR
          let j : Fin m := ⟨v.val - 2, by have := v.isLt; dsimp [CascNet] at *; omega⟩
          have hzb : zbVec hm sv μ' = zbVec hm sv μ := funext fun c => by
            have h1 := hR1 c
            rw [encCasc_uBase hm hLpos sv hb, encCasc_wBase hm hLpos sv hb] at h1
            linarith
          have hzb_eq : μ' (zbMsg m hm) = μ (zbMsg m hm) := hinj hzb
          have hrj : rVec sv μ' j = rVec sv μ j := funext fun c => by
            have h1 := hR2 c
            rw [encCasc_wBase hm hLpos sv hb, hzb] at h1
            linarith
          have hza_j : ∀ r : Fin (m - 2), zaVec sv μ' j r = zaVec sv μ j r := fun r => funext fun c => by
            have h1 := hR3 r c
            rw [encCasc_u2 hm hLpos sv hb, encCasc_w2 hm hLpos sv hb, hzb] at h1
            linarith
          have hrk_img : ∀ r : Fin (m - 2), μ' (rkMsg m (kIdx m j r)) = μ (rkMsg m (kIdx m j r)) :=
            fun r => hinj (funext fun c => by
              have h1 := hR4 r c
              rw [encCasc_u2 hm hLpos sv hb, hza_j r, hzb] at h1
              linarith)
          -- Recover all r_k for k : Fin (m - 1)
          have hrk_all : ∀ k : Fin (m - 1), μ' (rkMsg m k) = μ (rkMsg m k) := by
            intro k
            by_cases hj : j.val + 1 < m
            · by_cases hkj : k.val = j.val
              · apply hinj; funext c
                have h1 := congrFun hrj c
                have hlt : j.val < m - 1 := by omega
                simp only [rVec, hlt, ↓reduceDIte] at h1
                have hk_eq : (⟨j.val, hlt⟩ : Fin (m - 1)) = k := Fin.ext hkj.symm
                rwa [hk_eq] at h1
              · obtain ⟨r, hr⟩ := exists_kIdx_of_ne j hj k hkj
                rw [← hr]; exact hrk_img r
            · by_cases hk : k.val < m - 2
              · obtain ⟨r, hr⟩ := exists_kIdx_last j hj k hk
                rw [← hr]; exact hrk_img r
              · -- k = m - 2 is recovered from r_{m-1} = -∑_{k' < m-1} r_{k'}
                have hklast : k = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; have := k.isLt; omega)
                apply hinj; funext c
                have h1 := congrFun hrj c
                have hnot : ¬ (j.val < m - 1) := by have := v.isLt; dsimp [CascNet] at *; omega
                simp only [rVec, hnot, ↓reduceDIte] at h1
                have hsum_eq : ∑ k' : Fin (m - 1), sv (μ' (rkMsg m k')) c =
                    ∑ k' : Fin (m - 1), sv (μ (rkMsg m k')) c := by linarith
                rw [← Finset.add_sum_erase _ _ (mem_univ k), ← Finset.add_sum_erase _ _ (mem_univ k)] at hsum_eq
                have hrest : ∑ k' ∈ univ.erase k, sv (μ' (rkMsg m k')) c =
                    ∑ k' ∈ univ.erase k, sv (μ (rkMsg m k')) c := by
                  refine Finset.sum_congr rfl fun k' hk' => ?_
                  have hkne : k' ≠ k := (mem_erase.1 hk').1
                  have hk'lt : k'.val < m - 2 := by
                    have := k'.isLt
                    have : k'.val ≠ m - 2 := fun h => hkne (Fin.ext (by rw [hklast]; exact h))
                    omega
                  obtain ⟨r, hr⟩ := exists_kIdx_last j hj k' hk'lt
                  rw [← hr, hrk_img r]
                linarith
          funext ⟨i, hi⟩
          dsimp [Net.restrictMsg]
          have hige : ¬ (i.val < m * (m - 2)) := by
            intro hilt
            simp only [CascNet, hilt, ↓reduceIte, mem_insert, mem_singleton] at hi
            rcases hi with h0 | h1
            · exact hv0 (by simpa using congrArg Fin.val h0)
            · exact hv1 (by simpa using congrArg Fin.val h1)
          by_cases hzb_i : i.val = m * (m - 2)
          · have : i = zbMsg m hm := Fin.ext hzb_i
            rw [this]; exact hzb_eq
          · let k : Fin (m - 1) := ⟨i.val - (m * (m - 2) + 1), by have := i.isLt; dsimp [CascNet] at *; omega⟩
            have : i = rkMsg m k := Fin.ext (by simp [rkMsg, k]; omega)
            rw [this]; exact hrk_all k
    · -- hcomplete: Stage 1 forcing + Stage 2 forcing
      intro t hacc
      obtain ⟨μ₀, hμ₀⟩ := hacc 0
      obtain ⟨μ₁, hμ₁⟩ := hacc 1
      simp only [RelCasc, Fin.val_zero, ↓reduceIte] at hμ₀
      simp only [RelCasc, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hμ₁
      have hmid : ∀ j : Fin m, ∃ μj : Fin (m * (m - 2) + m) → Fin q,
          (∀ c, decBase m n L hm (t (uEdge m j)) c - decBase m n L hm (t (wEdge m j)) c = zbVec hm sv μj c) ∧
          (∀ c, decBase m n L hm (t (wEdge m j)) c - zbVec hm sv μj c = rVec sv μj j c) ∧
          (∀ r c, decU2 m n L r (t (uEdge m j)) c + decW2 m n L r (t (wEdge m j)) c - zbVec hm sv μj c = zaVec sv μj j r c) ∧
          (∀ r c, decU2 m n L r (t (uEdge m j)) c - 2 * zaVec sv μj j r c - 2 * zbVec hm sv μj c = sv (μj (rkMsg m (kIdx m j r))) c) := by
        intro j
        obtain ⟨μj, hμj⟩ := hacc ⟨j.val + 2, by dsimp [CascNet]; have := j.isLt; omega⟩
        simp only [RelCasc, show j.val + 2 ≠ 0 by omega, show j.val + 2 ≠ 1 by omega, ↓reduceIte] at hμj
        have hj_eq : (⟨j.val + 2 - 2, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by simp)
        exact ⟨μj, by simpa [hj_eq] using hμj⟩
      choose μm hμm using hmid
      -- Stage 1 forcing: ∑_j z^{(j)} + m * z_1 = 2m * z_0 => z^{(j)} = z_1 = z_0
      let ι1 := Fin m ⊕ Unit
      let c1 : ι1 → ℤ := Sum.elim (fun _ => 1) (fun _ => (m : ℤ))
      let xs1 : ι1 → Fin n → ℤ := Sum.elim (fun j => zbVec hm sv (μm j)) (fun _ => zbVec hm sv μ₁)
      have hbal1 : ∀ c : Fin n, ∑ i : ι1, c1 i * xs1 i c = (∑ i : ι1, c1 i) * zbVec hm sv μ₀ c := by
        intro c
        simp only [ι1, c1, xs1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          one_mul, Finset.sum_const, card_univ, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
        have hu : ∑ j : Fin m, decBase m n L hm (t (uEdge m j)) c = (m : ℤ) * (2 * zbVec hm sv μ₀ c) := by
          rw [Finset.sum_congr rfl fun j _ => hμ₀.1 j c, Finset.sum_add_distrib, sum_rVec hm, zero_add,
            Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hw : ∑ j : Fin m, decBase m n L hm (t (wEdge m j)) c = (m : ℤ) * zbVec hm sv μ₁ c := by
          rw [Finset.sum_congr rfl fun j _ => hμ₁.1 j c, Finset.sum_add_distrib, sum_rVec hm, zero_add,
            Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdiff : ∑ j : Fin m, zbVec hm sv (μm j) c =
            ∑ j : Fin m, decBase m n L hm (t (uEdge m j)) c - ∑ j : Fin m, decBase m n L hm (t (wEdge m j)) c := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => (hμm j).1 c |>.symm
        push_cast at hu hw ⊢; linarith
      have hS1 := variance_eq c1 (fun i => by cases i <;> simp [c1]; omega) xs1 (zbVec hm sv μ₀) R2
        (fun i => by cases i <;> exact hnorm _) (hnorm _) hbal1
      have hz_mid : ∀ j, zbVec hm sv (μm j) = zbVec hm sv μ₀ := fun j => hS1 (Sum.inl j)
      have hz_1 : zbVec hm sv μ₁ = zbVec hm sv μ₀ := hS1 (Sum.inr ())
      -- Hence rVec μ₁ j = rVec μ₀ j for all j (from base layer)
      have hwBase_eq : ∀ j c, decBase m n L hm (t (wEdge m j)) c = rVec sv μ₀ j c + zbVec hm sv μ₀ c := by
        intro j c
        have h1 := hμ₀.1 j c
        have h2 := (hμm j).1 c
        have h3 := congrFun (hz_mid j) c
        linarith
      have hr_eq : ∀ j c, rVec sv μ₁ j c = rVec sv μ₀ j c := by
        intro j c
        have h1 := hμ₁.1 j c
        have h2 := hwBase_eq j c
        have h3 := congrFun hz_1 c
        linarith
      -- Stage 2 forcing: for each (j, r), a_{j,r}^{(m)} + a_{j,r}^{(1)} = 2 * a_{j,r}^{(0)}
      have hS2 : ∀ j r, zaVec sv (μm j) j r = zaVec sv μ₀ j r ∧ zaVec sv μ₁ j r = zaVec sv μ₀ j r := by
        intro j r
        let k := kIdx m j r
        let kj : Fin m := ⟨k.val, by have := k.isLt; omega⟩
        let c2 : Bool → ℤ := fun _ => 1
        let xs2 : Bool → Fin n → ℤ := fun b => if b then zaVec sv (μm j) j r else zaVec sv μ₁ j r
        have hbal2 : ∀ c : Fin n, ∑ b : Bool, c2 b * xs2 b c = (∑ b : Bool, c2 b) * zaVec sv μ₀ j r c := by
          intro c
          simp only [c2, xs2, Fintype.sum_bool, one_mul, ↓reduceIte, Bool.false_eq_true]
          have h0 := hμ₀.2 j r c
          have h1 := hμ₁.2 j r c
          have hm_ := (hμm j).2.2.1 r c
          have hzb_m := congrFun (hz_mid j) c
          have hzb_1 := congrFun hz_1 c
          have hr_k := hr_eq kj c
          simp only [rVec, kj, k.isLt, ↓reduceDIte] at hr_k
          linarith
        have heq2 := variance_eq c2 (fun _ => by simp [c2]) xs2 (zaVec sv μ₀ j r) R2
          (fun b => by cases b <;> exact hnorm _) (hnorm _) hbal2
        exact ⟨heq2 true, heq2 false⟩
      -- Therefore t = encCasc hm hLpos sv μ₀!
      refine ⟨μ₀, funext fun e => ?_⟩
      apply wireComp_injective m n L
      funext idx
      by_cases he : e.val < m
      · let j : Fin m := ⟨e.val, he⟩
        have heq : e = uEdge m j := Fin.ext rfl
        rw [heq]
        by_cases h0 : idx.val = 0
        · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]
          apply vecOf_injective ((m + 3) * L) ((m - 1) * L)
          funext c
          exact (hμ₀.1 j c).trans (encCasc_uBase hm hLpos sv hb μ₀ j c).symm
        · let r : Fin (m - 2) := ⟨idx.val - 1, by have := idx.isLt; omega⟩
          have hidx : idx = ⟨r.val + 1, by have := r.isLt; omega⟩ := Fin.ext (by simp [r]; omega)
          rw [hidx]
          apply vecOf_injective ((m + 3) * L) 0
          funext c
          exact (hμ₀.2 j r c).trans (encCasc_u2 hm hLpos sv hb μ₀ j r c).symm
      · let j : Fin m := ⟨e.val - m, by have := e.isLt; dsimp [CascNet] at *; omega⟩
        have heq : e = wEdge m j := Fin.ext (by simp [wEdge, j]; omega)
        rw [heq]
        by_cases h0 : idx.val = 0
        · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]
          apply vecOf_injective ((m + 3) * L) ((m - 1) * L)
          funext c
          exact (hwBase_eq j c).trans (encCasc_wBase hm hLpos sv hb μ₀ j c).symm
        · let r : Fin (m - 2) := ⟨idx.val - 1, by have := idx.isLt; omega⟩
          have hidx : idx = ⟨r.val + 1, by have := r.isLt; omega⟩ := Fin.ext (by simp [r]; omega)
          rw [hidx]
          apply vecOf_injective ((m + 3) * L) (3 * L)
          funext c
          have h1 := hμ₁.2 j r c
          have h2 := congrFun (hS2 j r).2 c
          have h3 := congrFun hz_1 c
          let k := kIdx m j r
          let kj : Fin m := ⟨k.val, by have := k.isLt; omega⟩
          have h4 := hr_eq kj c
          simp only [rVec, kj, k.isLt, ↓reduceDIte] at h4
          have h5 := encCasc_w2 hm hLpos sv hb μ₀ j r c
          show decW2 m n L r (t (wEdge m j)) c = decW2 m n L r (encCasc hm hLpos sv μ₀ (wEdge m j)) c
          linarith
  obtain ⟨H, h01⟩ := hrel
  exact ⟨H, hq, hq_le, h01⟩

/-! ### The `m`-fold two-star 0/1 protocol `Ψ_m` -/

/-- Network on `K_{2,m}` with `2 * m` middle keys (seen by all middle nodes). -/
abbrev TwoStarNet (m : ℕ) : Net where
  nv := m + 2
  b := 2 * m
  a := 2 * m
  src := k2mSrc m
  dst := k2mDst m
  sees := fun _ => univ.filter (fun v => 2 ≤ v.val)

/-- `m`-fold two-star 0/1 protocol: delivers `2m` middle keys of alphabet `q` from wire alphabet `q^m`.
Hub 0 sends the first `m` keys to all middle nodes; hub 1 sends the last `m` keys to all middle nodes. -/
theorem twoStar_construction (m q : ℕ) (hm : 3 ≤ m) :
    ∃ H : (TwoStarNet m).Heralded q (q ^ m) 1, (TwoStarNet m).ZeroOneHeralded H := by
  let enc : (Fin (2 * m) → Fin q) → (Fin (2 * m) → Fin (q ^ m)) := fun μ e =>
    if e.val < m then
      (finFunctionFinEquiv (m := q) (n := m)) (fun k : Fin m => μ ⟨k.val, by have := k.isLt; omega⟩)
    else
      (finFunctionFinEquiv (m := q) (n := m)) (fun k : Fin m => μ ⟨m + k.val, by have := k.isLt; omega⟩)
  let R : ∀ v : Fin (m + 2), (Fin (2 * m) → Fin (q ^ m)) → (Fin (2 * m) → Fin q) → Prop := fun v t μ =>
    if v.val = 0 then ∀ j : Fin m, t (uEdge m j) = enc μ (uEdge m j)
    else if v.val = 1 then ∀ j : Fin m, t (wEdge m j) = enc μ (wEdge m j)
    else
      let j : Fin m := ⟨v.val - 2, by have := v.isLt; omega⟩
      t (uEdge m j) = enc μ (uEdge m j) ∧ t (wEdge m j) = enc μ (wEdge m j)
  refine heralded_of_relations (TwoStarNet m) enc R ?_ ?_ ?_ ?_ ?_
  · -- hloc
    intro v t t' hloc μ
    by_cases hv0 : v.val = 0
    · simp only [R, hv0, ↓reduceIte]
      have hu : ∀ j, t (uEdge m j) = t' (uEdge m j) := fun j =>
        eq_of_localIn (TwoStarNet m) hloc (uEdge m j) (Or.inl (by
          have : v = 0 := Fin.ext hv0; rw [this]; simp [k2mSrc, uEdge, j.isLt]))
      simp_rw [hu]
    · by_cases hv1 : v.val = 1
      · have hv : v = 1 := Fin.ext hv1; subst hv
        simp only [R, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have hw : ∀ j, t (wEdge m j) = t' (wEdge m j) := fun j =>
          eq_of_localIn (TwoStarNet m) hloc (wEdge m j) (Or.inl (by simp [k2mSrc, wEdge]))
        simp_rw [hw]
      · let j : Fin m := ⟨v.val - 2, by have := v.isLt; dsimp [TwoStarNet] at *; omega⟩
        have hv_dst : k2mDst m (uEdge m j) = v := Fin.ext (by
          simp [k2mDst, uEdge, j, Nat.mod_eq_of_lt j.isLt]; omega)
        have hw_dst : k2mDst m (wEdge m j) = v := Fin.ext (by
          simp [k2mDst, wEdge, j, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]; omega)
        have hu := eq_of_localIn (TwoStarNet m) hloc (uEdge m j) (Or.inr hv_dst)
        have hw := eq_of_localIn (TwoStarNet m) hloc (wEdge m j) (Or.inr hw_dst)
        simp only [R, hv0, hv1, ↓reduceIte]
        simp_rw [show (⟨v.val - 2, _⟩ : Fin m) = j from rfl, hu, hw]
  · -- hcov
    intro i; dsimp [TwoStarNet]; exact ⟨⟨2, by omega⟩, by simp⟩
  · -- hR
    intro μ v
    by_cases hv0 : v.val = 0
    · simp [R, hv0]
    · by_cases hv1 : v.val = 1
      · simp [R, hv0, hv1]
      · simp [R, hv0, hv1]
  · -- huniq
    intro μ μ' v hR
    funext ⟨i, hi⟩
    dsimp [Net.restrictMsg]
    have hv2 : 2 ≤ v.val := by simpa [TwoStarNet] using hi
    have hv0 : v.val ≠ 0 := by omega
    have hv1 : v.val ≠ 1 := by omega
    simp only [R, hv0, hv1, ↓reduceIte] at hR
    have hv_lt : v.val - 2 < m := by have := v.isLt; dsimp [TwoStarNet] at *; omega
    by_cases hi_lt : i.val < m
    · have h1 := hR.1
      simp only [enc, uEdge, hv_lt, ↓reduceIte] at h1
      have h2 := (finFunctionFinEquiv (m := q) (n := m)).injective h1
      have h3 := congrFun h2 ⟨i.val, hi_lt⟩
      exact h3.symm
    · have h1 := hR.2
      have hnot : ¬ (m + (v.val - 2) < m) := by omega
      simp only [enc, wEdge, hnot, ↓reduceIte] at h1
      have h2 := (finFunctionFinEquiv (m := q) (n := m)).injective h1
      have h3 := congrFun h2 ⟨i.val - m, by have := i.isLt; dsimp [TwoStarNet] at *; omega⟩
      have hi_eq : (⟨m + (i.val - m), by have := i.isLt; dsimp [TwoStarNet] at *; omega⟩ : Fin (2 * m)) = i :=
        Fin.ext (by simp; omega)
      rw [hi_eq] at h3
      exact h3.symm
  · -- hcomplete
    intro t hacc
    obtain ⟨μ₀, hμ₀⟩ := hacc 0
    obtain ⟨μ₁, hμ₁⟩ := hacc 1
    simp only [R, Fin.val_zero, ↓reduceIte] at hμ₀
    simp only [R, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hμ₁
    let μ : Fin (2 * m) → Fin q := fun i =>
      if i.val < m then μ₀ i else μ₁ i
    refine ⟨μ, funext fun e => ?_⟩
    by_cases he : e.val < m
    · let j : Fin m := ⟨e.val, he⟩
      have heq : e = uEdge m j := Fin.ext rfl
      rw [heq, hμ₀ j]
      simp only [enc, uEdge, j.isLt, ↓reduceIte]
      congr 1; funext k; simp [μ, k.isLt]
    · let j : Fin m := ⟨e.val - m, by have := e.isLt; dsimp [TwoStarNet] at *; omega⟩
      have heq : e = wEdge m j := Fin.ext (by simp [wEdge, j]; omega)
      rw [heq, hμ₁ j]
      have hnot : ¬ (m + j.val < m) := by omega
      simp only [enc, wEdge, hnot, ↓reduceIte]
      congr 1; funext k; simp [μ, show ¬ (m + k.val < m) by omega]

/-! ### Rebalancing `Φ^{⊗ 2} ⊗ Ψ_m` into `Q_m(q^{2m}) ≤ W_{K_{2,m}}(D_0^{3m-2}, 1)` -/

/-- Combined finite-block 0/1 heralded restriction for `Q_m`:
`Q_m(q^{2m}) ≤ W_{K_{2,m}}(D_0^{3m-2}, 1)` with `D_0 = ((m + 3) L)^n` and `q(1 + n(L-1)^2) ≥ L^n`. -/
theorem qm_cascading_block (m n L : ℕ) (hm : 3 ≤ m) (hL : 2 ≤ L) :
    ∃ (q : ℕ) (H : (QNet m).Heralded (q ^ (2 * m)) ((D0 m n L) ^ (3 * m - 2)) 1),
      L ^ n ≤ q * (1 + n * (L - 1) ^ 2) ∧ (QNet m).ZeroOneHeralded H := by
  obtain ⟨q, HΦ, hq, hq_le, hΦ01⟩ := casc_construction m n L hm hL
  obtain ⟨HΨ, hΨ01⟩ := twoStar_construction m q hm
  -- Pad Ψ from q^m to (D0 m n L)^m
  have hq_le_D0 : q ≤ D0 m n L := by
    calc q ≤ L ^ n := hq_le
      _ ≤ ((m + 3) * L) ^ n := Nat.pow_le_pow_left (by nlinarith) n
  have hpow_le : q ^ m ≤ (D0 m n L) ^ m := Nat.pow_le_pow_left hq_le_D0 m
  let HΨ_pad := multiHeralded_pad hpow_le le_rfl (by dsimp [TwoStarNet]; omega) (ofHeralded HΨ)
  have hΨ_pad01 : MultiZeroOne HΨ_pad := multiHeralded_pad_zeroOne _ _ _ (ofHeralded_zeroOne hΨ01)
  -- Form Φ ⊗ Φ and then (Φ ⊗ Φ) ⊗ Ψ_pad
  let HΦ2 := multiHeralded_prod (ofHeralded HΦ) (ofHeralded HΦ)
  have hΦ2_01 : MultiZeroOne HΦ2 :=
    multiHeralded_prod_zeroOne (ofHeralded_zeroOne hΦ01) (ofHeralded_zeroOne hΦ01)
  let HAll := multiHeralded_prod HΦ2 HΨ_pad
  have hAll_01 : MultiZeroOne HAll := multiHeralded_prod_zeroOne hΦ2_01 hΨ_pad01
  -- Wire alphabet of HAll is D_0^(m-1) * D_0^(m-1) * D_0^m = D_0^(3m-2), catalyst is 1*1*1 = 1
  have hD_eq : (D0 m n L) ^ (m - 1) * (D0 m n L) ^ (m - 1) * (D0 m n L) ^ m = (D0 m n L) ^ (3 * m - 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hr_eq : (1 : ℕ) * 1 * 1 = 1 := by norm_num
  -- Direct product + regrouping of HΦ ⊗ HΦ ⊗ HΨ_pad into (QNet m).Heralded (q^(2m)) (D0^(3m-2)) 1
  have hD_eq : (D0 m n L) ^ (m - 1) * (D0 m n L) ^ (m - 1) * (D0 m n L) ^ m = (D0 m n L) ^ (3 * m - 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  let eWire : Fin ((D0 m n L) ^ (3 * m - 2)) ≃
      (Fin ((D0 m n L) ^ (m - 1)) × Fin ((D0 m n L) ^ (m - 1))) × Fin ((D0 m n L) ^ m) :=
    (finCongr hD_eq.symm).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)))
  -- Unpack a QNet m local output at v into local outputs of (HΦ, HΦ, HΨ_pad)
  let unpackHub (v : Fin (m + 2)) (x : (QNet m).Out (q ^ (2 * m)) v) (copy : Fin 2) :
      (CascNet m).Out q v := fun ⟨i, hi⟩ =>
    if hv : v.val < 2 then
      have hilt : i.val < m * (m - 2) := by
        by_contra hge
        simp only [CascNet, hge, ↓reduceIte, mem_filter, mem_univ, true_and] at hi
        omega
      let j : Fin m := ⟨i.val / (m - 2), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hilt)⟩
      let r : Fin (m - 2) := ⟨i.val % (m - 2), Nat.mod_lt _ (by omega)⟩
      let sym : Fin (q ^ (2 * m)) := x ⟨⟨r.val, by dsimp [QNet]; have := r.isLt; omega⟩, by
        simp only [QNet, show r.val + 2 < m by have := r.isLt; omega, ↓reduceIte, mem_insert, mem_singleton]
        rcases (by omega : v.val = 0 ∨ v.val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)⟩
      (finFunctionFinEquiv (m := q) (n := 2 * m)).symm sym
        ⟨copy.val * m + j.val, by have := copy.isLt; have := j.isLt; have : copy.val * m ≤ 1 * m := Nat.mul_le_mul_right m (by omega); omega⟩
    else
      have hige : ¬ (i.val < m * (m - 2)) := by
        intro hilt
        simp only [CascNet, hilt, ↓reduceIte, mem_insert, mem_singleton] at hi
        rcases hi with h0 | h1
        · exact hv (by rw [h0]; simp)
        · exact hv (by rw [h1]; simp)
      let idx : Fin m := ⟨i.val - m * (m - 2), by have := i.isLt; dsimp [CascNet] at *; omega⟩
      let sym : Fin (q ^ (2 * m)) := x ⟨⟨m - 2, by dsimp [QNet]; omega⟩, by
        simp only [QNet, show ¬ (m - 2 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]
        omega⟩
      (finFunctionFinEquiv (m := q) (n := 2 * m)).symm sym
        ⟨copy.val * m + idx.val, by have := copy.isLt; have := idx.isLt; have : copy.val * m ≤ 1 * m := Nat.mul_le_mul_right m (by omega); omega⟩
  let unpackPsi (v : Fin (m + 2)) (x : (QNet m).Out (q ^ (2 * m)) v) :
      MultiOut (TwoStarNet m) (fun _ => q) v := fun ⟨i, hi⟩ =>
    have hv2 : 2 ≤ v.val := by simpa [TwoStarNet] using hi
    let sym : Fin (q ^ (2 * m)) := x ⟨⟨m - 1, by dsimp [QNet]; omega⟩, by
      simp only [QNet, show ¬ (m - 1 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]
      exact hv2⟩
    (finFunctionFinEquiv (m := q) (n := 2 * m)).symm sym i
  -- Consistency equivalence
  have hcons_iff : ∀ x : (∀ v, (QNet m).Out (q ^ (2 * m)) v),
      (QNet m).Consistent (q ^ (2 * m)) x ↔
        (CascNet m).Consistent q (fun v => unpackHub v (x v) 0) ∧
        (CascNet m).Consistent q (fun v => unpackHub v (x v) 1) ∧
        MultiConsistent (TwoStarNet m) (fun _ => q) (fun v => unpackPsi v (x v)) := by
    intro x
    constructor
    · rintro ⟨μ, hμ⟩
      let μPhi (copy : Fin 2) : Fin (CascNet m).a → Fin q := fun i =>
        if hilt : i.val < m * (m - 2) then
          let j : Fin m := ⟨i.val / (m - 2), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hilt)⟩
          let r : Fin (m - 2) := ⟨i.val % (m - 2), Nat.mod_lt _ (by omega)⟩
          (finFunctionFinEquiv (m := q) (n := 2 * m)).symm (μ ⟨r.val, by dsimp [QNet]; have := r.isLt; omega⟩)
            ⟨copy.val * m + j.val, by have := copy.isLt; have := j.isLt; have : copy.val * m ≤ 1 * m := Nat.mul_le_mul_right m (by omega); omega⟩
        else
          let idx : Fin m := ⟨i.val - m * (m - 2), by have := i.isLt; dsimp [CascNet] at *; omega⟩
          (finFunctionFinEquiv (m := q) (n := 2 * m)).symm (μ ⟨m - 2, by dsimp [QNet]; omega⟩)
            ⟨copy.val * m + idx.val, by have := copy.isLt; have := idx.isLt; have : copy.val * m ≤ 1 * m := Nat.mul_le_mul_right m (by omega); omega⟩
      let μPsi : Fin (TwoStarNet m).a → Fin q := fun i =>
        (finFunctionFinEquiv (m := q) (n := 2 * m)).symm (μ ⟨m - 1, by dsimp [QNet]; omega⟩) i
      refine ⟨⟨μPhi 0, fun v ⟨i, hi⟩ => ?_⟩, ⟨μPhi 1, fun v ⟨i, hi⟩ => ?_⟩, ⟨μPsi, fun v ⟨i, hi⟩ => ?_⟩⟩
      · dsimp only [unpackHub, μPhi]
        by_cases hv : v.val < 2
        · have hilt : i.val < m * (m - 2) := by
            by_contra hge; simp only [CascNet, hge, ↓reduceIte, mem_filter, mem_univ, true_and] at hi; omega
          rw [dif_pos hv, dif_pos hilt]
          let r : Fin (m - 2) := ⟨i.val % (m - 2), Nat.mod_lt _ (by omega)⟩
          have hr_mem : v ∈ (QNet m).sees ⟨r.val, by dsimp [QNet]; have := r.isLt; omega⟩ := by
            simp only [QNet, show r.val + 2 < m by have := r.isLt; omega, ↓reduceIte, mem_insert, mem_singleton]
            rcases (by omega : v.val = 0 ∨ v.val = 1) with h0 | h1
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h1)
          rw [hμ v ⟨⟨r.val, by dsimp [QNet]; have := r.isLt; omega⟩, hr_mem⟩]
        · have hige : ¬ (i.val < m * (m - 2)) := by
            intro hilt; simp only [CascNet, hilt, ↓reduceIte, mem_insert, mem_singleton] at hi
            rcases hi with h0 | h1
            · rw [h0] at hv; simp at hv
            · rw [h1] at hv; simp at hv
          rw [dif_neg hv, dif_neg hige]
          have hm2_mem : v ∈ (QNet m).sees ⟨m - 2, by dsimp [QNet]; omega⟩ := by
            simp only [QNet, show ¬ (m - 2 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]; omega
          rw [hμ v ⟨⟨m - 2, by dsimp [QNet]; omega⟩, hm2_mem⟩]
      · dsimp only [unpackHub, μPhi]
        by_cases hv : v.val < 2
        · have hilt : i.val < m * (m - 2) := by
            by_contra hge; simp only [CascNet, hge, ↓reduceIte, mem_filter, mem_univ, true_and] at hi; omega
          rw [dif_pos hv, dif_pos hilt]
          let r : Fin (m - 2) := ⟨i.val % (m - 2), Nat.mod_lt _ (by omega)⟩
          have hr_mem : v ∈ (QNet m).sees ⟨r.val, by dsimp [QNet]; have := r.isLt; omega⟩ := by
            simp only [QNet, show r.val + 2 < m by have := r.isLt; omega, ↓reduceIte, mem_insert, mem_singleton]
            rcases (by omega : v.val = 0 ∨ v.val = 1) with h0 | h1
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h1)
          rw [hμ v ⟨⟨r.val, by dsimp [QNet]; have := r.isLt; omega⟩, hr_mem⟩]
        · have hige : ¬ (i.val < m * (m - 2)) := by
            intro hilt; simp only [CascNet, hilt, ↓reduceIte, mem_insert, mem_singleton] at hi
            rcases hi with h0 | h1
            · rw [h0] at hv; simp at hv
            · rw [h1] at hv; simp at hv
          rw [dif_neg hv, dif_neg hige]
          have hm2_mem : v ∈ (QNet m).sees ⟨m - 2, by dsimp [QNet]; omega⟩ := by
            simp only [QNet, show ¬ (m - 2 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]; omega
          rw [hμ v ⟨⟨m - 2, by dsimp [QNet]; omega⟩, hm2_mem⟩]
      · dsimp only [unpackPsi, μPsi]
        have hv2 : 2 ≤ v.val := by simpa [TwoStarNet] using hi
        have hmem : v ∈ (QNet m).sees ⟨m - 1, by dsimp [QNet]; omega⟩ := by
          simp only [QNet, show ¬ (m - 1 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]
          exact hv2
        rw [hμ v ⟨⟨m - 1, by dsimp [QNet]; omega⟩, hmem⟩]
    · rintro ⟨⟨μ0, hμ0⟩, ⟨μ1, hμ1⟩, ⟨μp, hμp⟩⟩
      let μ : Fin m → Fin (q ^ (2 * m)) := fun l =>
        if hl : l.val + 2 < m then
          (finFunctionFinEquiv (m := q) (n := 2 * m)) fun t : Fin (2 * m) =>
            if ht : t.val < m then
              μ0 (hubMsg m ⟨t.val, ht⟩ ⟨l.val, by omega⟩)
            else
              μ1 (hubMsg m ⟨t.val - m, by have := t.isLt; omega⟩ ⟨l.val, by omega⟩)
        else if hl2 : l.val = m - 2 then
          (finFunctionFinEquiv (m := q) (n := 2 * m)) fun t : Fin (2 * m) =>
            if ht : t.val < m then
              μ0 ⟨m * (m - 2) + t.val, by dsimp [CascNet]; omega⟩
            else
              μ1 ⟨m * (m - 2) + (t.val - m), by dsimp [CascNet]; have := t.isLt; omega⟩
        else
          (finFunctionFinEquiv (m := q) (n := 2 * m)) μp
      refine ⟨μ, fun v ⟨l, hl⟩ => ?_⟩
      apply (finFunctionFinEquiv (m := q) (n := 2 * m)).symm.injective
      funext t
      by_cases hlt : l.val + 2 < m
      · have hv : v.val < 2 := by
          simp only [QNet, hlt, ↓reduceIte, mem_insert, mem_singleton] at hl
          rcases hl with rfl | rfl <;> simp
        simp only [μ, hlt, ↓reduceDIte, Equiv.symm_apply_apply]
        by_cases ht : t.val < m
        · rw [dif_pos ht]
          let j : Fin m := ⟨t.val, ht⟩
          let r : Fin (m - 2) := ⟨l.val, by omega⟩
          have hmem : v ∈ (CascNet m).sees (hubMsg m j r) := by
            have h1 : (hubMsg m j r).val < m * (m - 2) := by
              simp only [hubMsg]
              calc j.val * (m - 2) + r.val < j.val * (m - 2) + (m - 2) := by omega
                _ = (j.val + 1) * (m - 2) := by ring
                _ ≤ m * (m - 2) := Nat.mul_le_mul_right _ j.isLt
            simp only [CascNet, h1, ↓reduceIte, mem_insert, mem_singleton]
            rcases (by omega : v.val = 0 ∨ v.val = 1) with h0 | h1'
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h1')
          have h := hμ0 v ⟨hubMsg m j r, hmem⟩
          simp only [unpackHub, hv, ↓reduceDIte] at h
          have hdiv : (hubMsg m j r).val / (m - 2) = j.val := by
            simp only [hubMsg]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.isLt, zero_add]
          have hmod : (hubMsg m j r).val % (m - 2) = r.val := by
            simp only [hubMsg]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          convert h using 2
          · apply Fin.ext; simp [hmod, r]
          · apply Fin.ext; simp [hdiv, j]
        · rw [dif_neg ht]
          let j : Fin m := ⟨t.val - m, by have := t.isLt; omega⟩
          let r : Fin (m - 2) := ⟨l.val, by omega⟩
          have hmem : v ∈ (CascNet m).sees (hubMsg m j r) := by
            have h1 : (hubMsg m j r).val < m * (m - 2) := by
              simp only [hubMsg]
              calc j.val * (m - 2) + r.val < j.val * (m - 2) + (m - 2) := by omega
                _ = (j.val + 1) * (m - 2) := by ring
                _ ≤ m * (m - 2) := Nat.mul_le_mul_right _ j.isLt
            simp only [CascNet, h1, ↓reduceIte, mem_insert, mem_singleton]
            rcases (by omega : v.val = 0 ∨ v.val = 1) with h0 | h1'
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h1')
          have h := hμ1 v ⟨hubMsg m j r, hmem⟩
          simp only [unpackHub, hv, ↓reduceDIte] at h
          have hdiv : (hubMsg m j r).val / (m - 2) = j.val := by
            simp only [hubMsg]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt r.isLt, zero_add]
          have hmod : (hubMsg m j r).val % (m - 2) = r.val := by
            simp only [hubMsg]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          convert h using 2
          · apply Fin.ext; simp [hmod, r]
          · apply Fin.ext; simp [hdiv, j]; omega
      · have hv2 : 2 ≤ v.val := by simpa [QNet, hlt] using hl
        have hvnot : ¬ (v.val < 2) := by omega
        by_cases hl2 : l.val = m - 2
        · have hl_eq : l = ⟨m - 2, by dsimp [QNet]; omega⟩ := Fin.ext hl2
          simp only [μ, hl2, show ¬ (m - 2 + 2 < m) by omega, ↓reduceDIte, Equiv.symm_apply_apply]
          by_cases ht : t.val < m
          · rw [dif_pos ht]
            let idx : Fin (CascNet m).a := ⟨m * (m - 2) + t.val, by dsimp [CascNet]; omega⟩
            have hmem : v ∈ (CascNet m).sees idx := by
              simp only [CascNet, idx, show ¬ (m * (m - 2) + t.val < m * (m - 2)) by omega,
                ↓reduceIte, mem_filter, mem_univ, true_and]; exact hv2
            have h := hμ0 v ⟨idx, hmem⟩
            simp only [unpackHub, hvnot, ↓reduceDIte] at h
            have ht_eq : (⟨(0 : Fin 2).val * m + (idx.val - m * (m - 2)), by dsimp [idx]; omega⟩ : Fin (2 * m)) = t :=
              Fin.ext (by simp [idx])
            have h1 : (finFunctionFinEquiv (m := q) (n := 2 * m)).symm
                (x v ⟨⟨m - 2, by dsimp [QNet]; omega⟩, by
                  simp only [QNet, show ¬ (m - 2 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]; omega⟩) t = μ0 idx :=
              Eq.trans (congrArg _ ht_eq.symm) h
            have hsym : x v ⟨l, hl⟩ = x v ⟨⟨m - 2, by dsimp [QNet]; omega⟩, by
                simp only [QNet, show ¬ (m - 2 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]; omega⟩ :=
              congrArg (x v) (Subtype.ext hl_eq)
            rw [hsym]; exact h1
          · rw [dif_neg ht]
            let idx : Fin (CascNet m).a := ⟨m * (m - 2) + (t.val - m), by dsimp [CascNet]; have := t.isLt; omega⟩
            have hmem : v ∈ (CascNet m).sees idx := by
              simp only [CascNet, idx, show ¬ (m * (m - 2) + (t.val - m) < m * (m - 2)) by omega,
                ↓reduceIte, mem_filter, mem_univ, true_and]; exact hv2
            have h := hμ1 v ⟨idx, hmem⟩
            simp only [unpackHub, hvnot, ↓reduceDIte] at h
            have ht_eq : (⟨(1 : Fin 2).val * m + (idx.val - m * (m - 2)), by dsimp [idx]; have := t.isLt; omega⟩ : Fin (2 * m)) = t :=
              Fin.ext (by simp [idx]; omega)
            have h1 : (finFunctionFinEquiv (m := q) (n := 2 * m)).symm
                (x v ⟨⟨m - 2, by dsimp [QNet]; omega⟩, by
                  simp only [QNet, show ¬ (m - 2 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]; omega⟩) t = μ1 idx :=
              Eq.trans (congrArg _ ht_eq.symm) h
            have hsym : x v ⟨l, hl⟩ = x v ⟨⟨m - 2, by dsimp [QNet]; omega⟩, by
                simp only [QNet, show ¬ (m - 2 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]; omega⟩ :=
              congrArg (x v) (Subtype.ext hl_eq)
            rw [hsym]; exact h1
        · have hl1 : l.val = m - 1 := by have := l.isLt; dsimp [QNet] at *; omega
          have hl_eq : l = ⟨m - 1, by dsimp [QNet]; omega⟩ := Fin.ext hl1
          simp only [μ, hl1, show ¬ (m - 1 + 2 < m) by omega, show ¬ (m - 1 = m - 2) by omega,
            ↓reduceDIte, Equiv.symm_apply_apply]
          have hmem : v ∈ (TwoStarNet m).sees t := by simp [TwoStarNet, hv2]
          have h := hμp v ⟨t, hmem⟩
          simp only [unpackPsi] at h
          have hsym : x v ⟨l, hl⟩ = x v ⟨⟨m - 1, by dsimp [QNet]; omega⟩, by
              simp only [QNet, show ¬ (m - 1 + 2 < m) by omega, ↓reduceIte, mem_filter, mem_univ, true_and]; exact hv2⟩ :=
            congrArg (x v) (Subtype.ext hl_eq)
          rw [hsym]; exact h
  -- Assemble the 0/1 heralded restriction on QNet m
  refine ⟨q, {
    M := fun v x τ _ =>
      HΦ.M v (unpackHub v x 0) (fun e => (eWire (τ e)).1.1) 0 *
      HΦ.M v (unpackHub v x 1) (fun e => (eWire (τ e)).1.2) 0 *
      HΨ_pad.M v (unpackPsi v x) (fun e => (eWire (τ e)).2) 0
    nonneg := fun v x τ _ =>
      mul_nonneg (mul_nonneg (HΦ.nonneg _ _ _ _) (HΦ.nonneg _ _ _ _)) (HΨ_pad.nonneg _ _ _ _)
    eq := fun x => by
      classical
      have hdem : (QNet m).demand (q ^ (2 * m)) x =
          (CascNet m).demand q (fun v => unpackHub v (x v) 0) *
          (CascNet m).demand q (fun v => unpackHub v (x v) 1) *
          multiDemand (TwoStarNet m) (fun _ => q) (fun v => unpackPsi v (x v)) := by
        unfold Net.demand multiDemand
        rw [hcons_iff x]
        split_ifs <;> simp_all
      rw [hdem, HΦ.eq, HΦ.eq, HΨ_pad.eq]
      simp only [Fin.sum_univ_one]
      let eT : (Fin (2 * m) → Fin ((D0 m n L) ^ (3 * m - 2))) ≃
          ((Fin (2 * m) → Fin ((D0 m n L) ^ (m - 1))) × (Fin (2 * m) → Fin ((D0 m n L) ^ (m - 1)))) ×
          (Fin (2 * m) → Fin ((D0 m n L) ^ m)) :=
        (Equiv.arrowCongr (Equiv.refl _) eWire).trans
          ((Equiv.arrowProdEquivProdArrow _ _ _).trans
            (Equiv.prodCongr (Equiv.arrowProdEquivProdArrow _ _ _) (Equiv.refl _)))
      symm
      rw [← Fintype.sum_equiv eT.symm _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hprod : ∀ (t₁ t₂ : Fin (2 * m) → Fin ((D0 m n L) ^ (m - 1)))
          (t₃ : Fin (2 * m) → Fin ((D0 m n L) ^ m)),
          (∏ v : Fin (m + 2),
            HΦ.M v (unpackHub v (x v) 0) (fun e => (eWire ((QNet m).localIn (eT.symm ((t₁, t₂), t₃)) v e)).1.1) 0 *
            HΦ.M v (unpackHub v (x v) 1) (fun e => (eWire ((QNet m).localIn (eT.symm ((t₁, t₂), t₃)) v e)).1.2) 0 *
            HΨ_pad.M v (unpackPsi v (x v)) (fun e => (eWire ((QNet m).localIn (eT.symm ((t₁, t₂), t₃)) v e)).2) 0) =
          (∏ v : Fin (m + 2), HΦ.M v (unpackHub v (x v) 0) ((CascNet m).localIn t₁ v) 0) *
          (∏ v : Fin (m + 2), HΦ.M v (unpackHub v (x v) 1) ((CascNet m).localIn t₂ v) 0) *
          (∏ v : Fin (m + 2), HΨ_pad.M v (unpackPsi v (x v)) ((TwoStarNet m).localIn t₃ v) 0) := by
        intro t₁ t₂ t₃
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 1
        · congr 1 <;> refine Finset.prod_congr rfl fun v _ => ?_ <;>
            (congr 1; funext e; simp [eT, Net.localIn])
        · refine Finset.prod_congr rfl fun v _ => ?_
          congr 1; funext e; simp [eT, Net.localIn]
      simp_rw [hprod]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  }, hq, fun v x τ s => by
    dsimp only
    rcases hΦ01 v (unpackHub v x 0) (fun e => (eWire (τ e)).1.1) 0 with h1 | h1 <;>
      rcases hΦ01 v (unpackHub v x 1) (fun e => (eWire (τ e)).1.2) 0 with h2 | h2 <;>
      rcases hΨ_pad01 v (unpackPsi v x) (fun e => (eWire (τ e)).2) 0 with h3 | h3
    all_goals simp [h1, h2, h3]⟩

/-- **Theorem 4 (Achievability of `2m / (3m - 2)` for `Q_m` by 0/1 heralded restrictions with `r = 1`).** -/
theorem qm_achievable (m : ℕ) (hm : 3 ≤ m) :
    (QNet m).HeraldedAchievable (2 * (m : ℝ) / (3 * (m : ℝ) - 2)) := by
  intro ε hε
  let R : ℝ := 2 * (m : ℝ) / (3 * (m : ℝ) - 2)
  have hden : (0 : ℝ) < 3 * (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hRpos : 0 < R := div_pos (by positivity) hden
  by_cases hεR : R ≤ ε
  · obtain ⟨q, H, hq, _⟩ := qm_cascading_block m 1 2 hm le_rfl
    have hD2 : 2 ≤ (D0 m 1 2) ^ (3 * m - 2) := by
      have hbase : 2 ≤ D0 m 1 2 := by unfold D0; simp only [pow_one]; omega
      exact le_trans hbase (Nat.le_self_pow (by omega) _)
    have hq1 : 1 ≤ q := by
      by_contra h0; push_neg at h0
      have : q = 0 := by omega
      rw [this, zero_mul] at hq; simp at hq
    refine ⟨q ^ (2 * m), (D0 m 1 2) ^ (3 * m - 2), 1, hD2, le_rfl, ⟨H⟩, ?_, ?_⟩
    · have hlogD : 0 ≤ log2 ((((D0 m 1 2) ^ (3 * m - 2) : ℕ) : ℝ)) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (D0 m 1 2) ^ (3 * m - 2))))
          (Real.log_nonneg one_le_two)
      have hlogq : 0 ≤ log2 ((q ^ (2 * m) : ℕ) : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.one_le_pow (2 * m) q hq1)))
          (Real.log_nonneg one_le_two)
      nlinarith
    · simp only [Nat.cast_one, log2, Real.log_one, zero_div]
      exact mul_nonneg hε.le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (D0 m 1 2) ^ (3 * m - 2))))
        (Real.log_nonneg one_le_two))
  · push_neg at hεR
    -- Scale ε' = ε / R > 0 and choose L, n so that log q ≥ (1 - ε') * log D0
    let ε' : ℝ := ε / R
    have hε' : 0 < ε' := div_pos hε hRpos
    have hε'1 : ε' < 1 := (div_lt_one hRpos).2 hεR
    let L : ℕ := max 2 ⌈Real.exp (2 * Real.log ((m + 3 : ℕ) : ℝ) / ε')⌉₊
    have hL2 : 2 ≤ L := le_max_left _ _
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hlogL_ge : 2 * Real.log ((m + 3 : ℕ) : ℝ) / ε' ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    have hstep1 : Real.log ((m + 3 : ℕ) : ℝ) ≤ (ε' / 2) * Real.log L := by
      have := (div_le_iff₀ hε').1 hlogL_ge; linarith
    let C : ℝ := Real.log L
    have hCpos : 0 < C := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    let n : ℕ := max 1 ⌈(8 / (ε' * C)) ^ 2 + 8 / ε'⌉₊
    have hn1 : 1 ≤ n := le_max_left _ _
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge : (8 / (ε' * C)) ^ 2 + 8 / ε' ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    obtain ⟨q, H, hq, _⟩ := qm_cascading_block m n L hm hL2
    have hD0_2 : 2 ≤ D0 m n L := by
      unfold D0
      exact le_trans (by nlinarith : 2 ≤ (m + 3) * L) (Nat.le_self_pow (by omega) _)
    have hD2 : 2 ≤ (D0 m n L) ^ (3 * m - 2) :=
      le_trans hD0_2 (Nat.le_self_pow (by omega) _)
    refine ⟨q ^ (2 * m), (D0 m n L) ^ (3 * m - 2), 1, hD2, le_rfl, ⟨H⟩, ?_, ?_⟩
    · have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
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
      have hq_real : (L : ℝ) ^ n ≤ (q : ℝ) * ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hq
      have hlog_qM : (n : ℝ) * C ≤ Real.log q + Real.log ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (pow_pos hLpos n) hq_real
        rw [Real.log_pow, Real.log_mul hqpos.ne' hMpos.ne'] at h1
        exact h1
      have hM_le : ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ 2 := by
        have : 1 + n * (L - 1) ^ 2 ≤ n * L ^ 2 := by
          have hsq : (L - 1) ^ 2 + 1 ≤ L ^ 2 := by
            have : (L - 1) ^ 2 + 2 * (L - 1) + 1 = L ^ 2 := by zify [show 1 ≤ L by omega]; ring
            omega
          calc 1 + n * (L - 1) ^ 2 ≤ n * 1 + n * (L - 1) ^ 2 := by nlinarith
            _ = n * ((L - 1) ^ 2 + 1) := by ring
            _ ≤ n * L ^ 2 := Nat.mul_le_mul_left n hsq
        exact_mod_cast this
      have hlogM : Real.log ((1 + n * (L - 1) ^ 2 : ℕ) : ℝ) ≤ Real.log n + 2 * C := by
        have h1 := Real.log_le_log hMpos hM_le
        rw [Real.log_mul hnpos.ne' (pow_ne_zero 2 hLpos.ne'), Real.log_pow] at h1
        simpa [C] using h1
      have hlogn : Real.log n ≤ 2 * Real.sqrt n := by
        have hsq : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hnpos.le
        have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hnpos)
        have h2 : Real.log n = 2 * Real.log (Real.sqrt n) := by
          conv_lhs => rw [← hsq]
          rw [Real.log_pow]; ring
        linarith
      have hsqrt_le : 2 * Real.sqrt n ≤ (ε' / 4) * (n : ℝ) * C := by
        have hsq_ge : 8 / (ε' * C) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by positivity) hnpos.le]
          have : (0 : ℝ) ≤ 8 / ε' := by positivity
          linarith
        have h1 : 8 ≤ ε' * C * Real.sqrt n := by
          have := (div_le_iff₀ (mul_pos hε' hCpos)).1 hsq_ge
          linarith
        have h2 : 8 * Real.sqrt n ≤ ε' * C * (Real.sqrt n * Real.sqrt n) := by nlinarith [Real.sqrt_nonneg n]
        rw [Real.mul_self_sqrt hnpos.le] at h2; linarith
      have h2C_le : 2 * C ≤ (ε' / 4) * (n : ℝ) * C := by
        have h1 : 8 / ε' ≤ (n : ℝ) := by
          have : (0 : ℝ) ≤ (8 / (ε' * C)) ^ 2 := by positivity
          linarith
        have h2 : 8 ≤ ε' * (n : ℝ) := by linarith [(div_le_iff₀ hε').1 h1]
        nlinarith
      have hlogD0 : Real.log ((D0 m n L : ℕ) : ℝ) = (n : ℝ) * (Real.log ((m + 3 : ℕ) : ℝ) + C) := by
        unfold D0; push_cast; rw [Real.log_pow, Real.log_mul (by positivity) hLpos.ne']
      have hkey : (1 - ε') * Real.log ((D0 m n L : ℕ) : ℝ) ≤ Real.log q := by
        rw [hlogD0]
        have hcomb : (1 - ε') * (Real.log ((m + 3 : ℕ) : ℝ) + C) ≤ (1 - ε' / 2) * C := by
          have h1 : (1 - ε') * Real.log ((m + 3 : ℕ) : ℝ) ≤ (1 - ε') * ((ε' / 2) * C) :=
            mul_le_mul_of_nonneg_left hstep1 (by linarith)
          nlinarith
        have hcomb' := mul_le_mul_of_nonneg_left hcomb hnpos.le
        nlinarith
      -- Multiply by 2m and rewrite (R - ε) * (3m - 2) = 2m * (1 - ε')
      have hcast_sub : ((3 * m - 2 : ℕ) : ℝ) = 3 * (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hcoeff : (R - ε) * (3 * (m : ℝ) - 2) = 2 * (m : ℝ) * (1 - ε') := by
        have hε_eq : ε = R * ε' := by unfold ε'; exact (mul_div_cancel₀ ε hRpos.ne').symm
        have hRm : R * (3 * (m : ℝ) - 2) = 2 * (m : ℝ) := div_mul_cancel₀ _ hden.ne'
        rw [hε_eq]
        calc (R - R * ε') * (3 * (m : ℝ) - 2) = (R * (3 * (m : ℝ) - 2)) * (1 - ε') := by ring
          _ = 2 * (m : ℝ) * (1 - ε') := by rw [hRm]
      have hD0_log : Real.log (((D0 m n L ^ (3 * m - 2) : ℕ) : ℝ)) =
          (3 * (m : ℝ) - 2) * Real.log ((D0 m n L : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow, hcast_sub]
      have hq_log : Real.log (((q ^ (2 * m) : ℕ) : ℝ)) = (2 * (m : ℝ)) * Real.log (q : ℝ) := by
        push_cast; rw [Real.log_pow]; push_cast; ring
      rw [hD0_log, hq_log]
      have h2m : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hkey h2m
      have hR_eq : (R - ε) * ((3 * (m : ℝ) - 2) * Real.log ((D0 m n L : ℕ) : ℝ)) =
          2 * (m : ℝ) * ((1 - ε') * Real.log ((D0 m n L : ℕ) : ℝ)) := by
        calc (R - ε) * ((3 * (m : ℝ) - 2) * Real.log ((D0 m n L : ℕ) : ℝ))
            = ((R - ε) * (3 * (m : ℝ) - 2)) * Real.log ((D0 m n L : ℕ) : ℝ) := by ring
          _ = (2 * (m : ℝ) * (1 - ε')) * Real.log ((D0 m n L : ℕ) : ℝ) := by rw [hcoeff]
          _ = 2 * (m : ℝ) * ((1 - ε') * Real.log ((D0 m n L : ℕ) : ℝ)) := by ring
      linarith
    · simp only [Nat.cast_one, log2, Real.log_one, zero_div]
      exact mul_nonneg hε.le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (D0 m n L) ^ (3 * m - 2))))
        (Real.log_nonneg one_le_two))

/-- **Theorem 4 (Exact heralded rate of `Q_m` and strict gap over routing/coset rate).** -/
theorem qm_exact_rate (m : ℕ) (hm : 3 ≤ m) :
    (QNet m).HeraldedAchievable (2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
    (∀ R, (QNet m).HeraldedAchievable R → R ≤ 2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
    2 * (m : ℝ) / (3 * (m : ℝ) - 2) - (m : ℝ) / (2 * ((m : ℝ) - 1)) =
      (m : ℝ) * ((m : ℝ) - 2) / (2 * ((m : ℝ) - 1) * (3 * (m : ℝ) - 2)) := by
  refine ⟨qm_achievable m hm, ?_, ?_⟩
  · intro R hR
    by_contra hlt; push_neg at hlt
    let δ : ℝ := R - 2 * (m : ℝ) / (3 * (m : ℝ) - 2)
    have hδ : 0 < δ := sub_pos.2 hlt
    let ε : ℝ := δ * (3 * (m : ℝ) - 2) / (5 * (m : ℝ))
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hε : 0 < ε := div_pos (mul_pos hδ (by linarith)) (by linarith)
    obtain ⟨q, D, r, hD2, hr1, ⟨H⟩, hq_lo, hr_hi⟩ := hR ε hε
    have hq_pos : 0 < q := by
      by_contra hq0; push_neg at hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      have hlogD : 0 < log2 (D : ℝ) :=
        div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < D))) (Real.log_pos one_lt_two)
      have hRε : 0 < R - ε := by
        have h1 : ε < δ := by
          unfold ε; rw [div_lt_iff₀ (by linarith)]; nlinarith
        have h2 : 0 < 2 * (m : ℝ) / (3 * (m : ℝ) - 2) := div_pos (by linarith) (by linarith)
        linarith
      simp only [Nat.cast_zero, log2, Real.log_zero, zero_div] at hq_lo
      unfold log2 at hlogD
      nlinarith
    have hP := Gibbs.gibbs_profileProps H hq_pos (KTwoM.qnet_ne (m := m))
    have hdec := KTwoM.qnet_decode hm hP
    have hlogD : 0 < log2 (D : ℝ) :=
      div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < D))) (Real.log_pos one_lt_two)
    have h1 : (3 * (m : ℝ) - 2) * (R - ε) * log2 D ≤ (2 * (m : ℝ) + (m : ℝ) * ε) * log2 D := by nlinarith
    have h2 : (3 * (m : ℝ) - 2) * (R - ε) ≤ 2 * (m : ℝ) + (m : ℝ) * ε :=
      le_of_mul_le_mul_right h1 hlogD
    have h3 : (3 * (m : ℝ) - 2) * R - 2 * (m : ℝ) = δ * (3 * (m : ℝ) - 2) := by
      unfold δ; field_simp [show (3 * (m : ℝ) - 2) ≠ 0 by linarith]
    have h4 : (4 * (m : ℝ) - 2) * ε < δ * (3 * (m : ℝ) - 2) := by
      unfold ε
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      have hpos : 0 < δ * (3 * (m : ℝ) - 2) := mul_pos hδ (by linarith)
      nlinarith
    linarith
  · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (3 * (m : ℝ) - 2) ≠ 0 := by linarith
    have h2 : (2 * ((m : ℝ) - 1)) ≠ 0 := by linarith
    rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h2 h1)]
    ring

end Cascading

end InfoTheory.PaperProofs.HeraldedNetworkCoding.CascadingQm
