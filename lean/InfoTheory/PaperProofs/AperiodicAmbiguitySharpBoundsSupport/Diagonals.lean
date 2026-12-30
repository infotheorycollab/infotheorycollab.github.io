module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Blocks

/-! The two prescribed diagonals and the fixed energy at label zero. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
open Finset
open scoped ComplexConjugate Matrix ComplexOrder Classical
variable {K N L : ℕ} [NeZero N]

def embed (N : ℕ) (a : Fin L) (n : Fin N) : Axis L N := ⟨a.val+n.val,by omega⟩

theorem embed_mod (a : Fin L) (n : Fin N) :
    ((embed N a n).val : ZMod N) = a.val + ZMod.finEquiv N n := by
  simp [embed,bin]

omit [NeZero N] in
theorem inside_embed (a : Fin L) (n : Axis L N) :
    Inside N a n ↔ ∃ i, embed N a i = n := by
  unfold Inside
  constructor
  · intro h
    exact ⟨⟨n.val-a.val,by omega⟩,Fin.ext (by unfold embed; simp;omega)⟩
  rintro ⟨i,rfl⟩
  simp [embed]

theorem same_zero (a : Fin L) (p : Pair L N) (hp : inPair N a p) (hz : label N p = 0) :
    p.1 = p.2 := by
  obtain ⟨i,hi⟩ := (inside_embed a p.1).mp hp.1
  obtain ⟨j,hj⟩ := (inside_embed a p.2).mp hp.2
  rw [label,← hi,← hj,embed_mod,embed_mod,sub_eq_zero,add_right_inj] at hz
  rw [← hi,← hj,(ZMod.finEquiv N).injective hz]

theorem pair_count (a : Fin L) (v : ZMod N) :
    ∑ p : Pair L N, (if label N p = v ∧ inPair N a p then (1:ℝ) else 0) = N := by
  let e := fun i : Fin N => (embed N a i,embed N a ((ZMod.finEquiv N).symm (ZMod.finEquiv N i-v)))
  have he : Function.Injective e := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun p => p.1.val) h))
  have hh (p : Pair L N) : label N p = v ∧ inPair N a p ↔ ∃ i, e i = p := by
    rcases p with ⟨m,n⟩
    constructor
    · rintro ⟨hl,hm,hn⟩
      obtain ⟨i,rfl⟩ := (inside_embed a m).mp hm
      obtain ⟨j,rfl⟩ := (inside_embed a n).mp hn
      simp only [label,embed_mod,add_sub_add_left_eq_sub] at hl
      exact ⟨i,by simp [e,← hl]⟩
    rintro ⟨i,h⟩
    have hi : ∀ j, Inside N a (embed N a j) := fun j => (inside_embed _ _).mpr ⟨j,rfl⟩
    rw [← h]
    simp [e,label,embed_mod,inPair,hi]
  rw [← sum_filter]
  have hs : (univ : Finset (Pair L N)).filter (fun p => label N p = v ∧ inPair N a p) = univ.image e := by
    ext p
    simp [hh]
  rw [hs,sum_const,card_image_of_injective _ he,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

def rwNorm (N : ℕ) (w : Fin L → ℝ) (x : Bundle K L) := (N:ℝ)^2 * w x.1
def share (N : ℕ) (w : Fin L → ℝ) (p : Pair L N) :=
  ∑ a, if inPair N a p then w a else 0

def colNorm (K : ℕ) (w : Fin L → ℝ) (v : ZMod N) (p : Pair L N) :=
  if label N p = v then (K:ℝ)*N * share N w p else 0

theorem block_norm (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i)
    (v : ZMod N) (x : Bundle K L) (p : Pair L N) :
    ‖block F w v x p‖^2 =
      if label N p = v ∧ inPair N x.1 p then (N:ℝ)*w x.1 else 0 := by
  simp only [block,Matrix.of_apply]
  by_cases h : label N p = v
  · rw [ite_eq_left h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hw _)),Complex.norm_conj,pure_norm]
    by_cases hh : inPair N x.1 p <;> simp [h,hh]
  simp [h]

theorem row_diag (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ZMod N) :
    diagonalR (block F w v * (block F w v)ᴴ) = rwNorm N w := by
  funext x
  unfold diagonalR
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.mul_conj',← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re,block_norm F hw]
  have he := congrArg (fun t : ℝ => t * (N*w x.1)) (pair_count x.1 v)
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at he
  rw [he,rwNorm]
  ring

theorem col_diag (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ZMod N) :
    diagonalR (Gram F w v) = colNorm K w v := by
  funext p
  unfold diagonalR Gram
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re,block_norm F hw]
  by_cases h : label N p = v
  · simp only [Fintype.sum_prod_type,h,true_and,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,colNorm,ite_true,share,mul_sum]
    exact sum_congr rfl fun a _ => by split <;> ring
  simp [h,colNorm]

omit [NeZero N] in
theorem one_overlap (N : ℕ) (a b : Fin L) :
    (∑ n : Axis L N, if Inside N a n ∧ Inside N b n then (1 : ℝ) else 0) = overlap N a b := by
  have hs : (univ : Finset (Axis L N)).filter (fun n => Inside N a n ∧ Inside N b n) =
      univ.image (posn N a b) := by
    ext p
    simp [both_inside]
  rw [← sum_filter,hs,sum_const,card_image_of_injective _ (posn_inj a b),card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

omit [NeZero N] in
theorem share_diag (w : Fin L → ℝ) (N : ℕ) :
    (∑ n : Axis L N, share N w (n,n)^2) = weighted w N (fun m => m) := by
  have h (n : Axis L N) : share N w (n,n)^2 = ∑ a, ∑ b,
      w a*w b * (if Inside N a n ∧ Inside N b n then (1:ℝ) else 0) := by
    rw [sq,share,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by
      by_cases ha : Inside N a n <;> by_cases hb : Inside N b n <;> simp [ha,hb,inPair]
  simp_rw [h]
  rw [sum_comm]
  unfold weighted
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,one_overlap]

omit [NeZero N] in
theorem share_square (w : Fin L → ℝ) (N : ℕ) :
    ∑ p, share N w p ^ 2 = weighted w N (fun m => m^2) := by
  let χ := fun (a b : Fin L) (n : Axis L N) =>
    if Inside N a n ∧ Inside N b n then (1:ℝ) else 0
  have h (p : Pair L N) : share N w p^2 = ∑ a, ∑ b,
      w a*w b * (χ a b p.1 * χ a b p.2) := by
    rw [sq,share,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases ha : Inside N a p.1 <;> by_cases hb : Inside N b p.1 <;>
      by_cases hc : Inside N a p.2 <;> by_cases hd : Inside N b p.2 <;>
        simp [ha,hb,hc,hd,inPair,χ]
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [swap_four]
  unfold weighted
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [← mul_sum,← sum_mul,χ,one_overlap,sq]

theorem share_zero (w : Fin L → ℝ) {p : Pair L N} (hp : label N p = 0) (h : p.1 ≠ p.2) :
    share N w p = 0 := sum_eq_zero (fun a _ =>
      ite_eq_right fun hh => h (same_zero a p hh hp))

theorem pure_zero (F : Family K N) (a : Fin L) (i : Fin K) {p : Pair L N}
    (hp : label N p = 0) :
    pure F a i p = if p.1 = p.2 ∧ Inside N a p.1 then 1 else 0 := by
  by_cases hh : p.1 = p.2
  · rw [pure,← hh,Complex.mul_conj']
    unfold shifted Inside
    split_ifs <;> first | simp [F.unit,hh];done | tauto
  have hn : ¬ inPair N a p := fun h => hh (same_zero a _ h hp)
  rw [ite_eq_right (fun he => hh he.1)]
  exact norm_eq_zero.mp (by rw [pure_norm,ite_eq_right hn])

theorem gram_zero (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i)
    (p q : Pair L N) :
    Gram F w 0 p q = if p.1 = p.2 ∧ q.1 = q.2 then
       ↑((K:ℝ)*N * share N w (p.1,q.1)) else 0 := by
  by_cases hp : label N p = 0
  · by_cases hq : label N q = 0
    · rw [factor F hw,ite_eq_left hp]
      simp only [mixed,Fintype.sum_prod_type,mod_sum,hp,hq,ite_true,
        pure_zero F _ _ hp,pure_zero F _ _ hq]
      by_cases h₁ : p.1 = p.2
      · by_cases h₂ : q.1 = q.2
        · simp only [h₁,h₂,ite_true,true_and,share,inPair,sum_const,card_univ,
            Fintype.card_fin,nsmul_eq_mul]
          push_cast
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          by_cases h₃ : Inside N a p.2 <;> by_cases h₄ : Inside N a q.2 <;>
            simp [h₃,h₄] ;ring
        simp [h₂]
      simp [h₁]
    have h : q.1 ≠ q.2 := fun he => hq (by simp [label,he])
    rw [disjoint F w _ (Or.inr hq)]
    simp [h]
  have h : p.1 ≠ p.2 := fun he => hp (by simp [label,he])
  rw [disjoint F w _ (Or.inl hp)]
  simp [h]

theorem zero_power (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i) :
    power F w 0 = (K:ℝ)^2*N^2 * weighted w N (fun m => m^2) := by
  rw [← share_square w N,power]
  have hh (p q : Pair L N) :
      ‖Gram F w 0 p q‖^2 = if p.1 = p.2 then if q.1 = q.2 then
        (K:ℝ)^2*N^2 * share N w (p.1,q.1)^2 else 0 else 0 := by
    rw [gram_zero F hw]
    split_ifs <;> first | simp [sq_abs,mul_pow];done | tauto
  simp only [Fintype.sum_prod_type,hh]
  simp [mul_sum]

theorem col_square (K N : ℕ) [NeZero N] (w : Fin L → ℝ) :
    ∑ v : ZMod N, ∑ p, colNorm K w v p^2 =
      (K:ℝ)^2*N^2 * weighted w N (fun m => m^2) := by
  rw [sum_comm,← share_square]
  simp [colNorm,ite_pow,mul_pow,mul_sum]

theorem col_zero (K N : ℕ) [NeZero N] (w : Fin L → ℝ) :
    ∑ p, colNorm K w (0 : ZMod N) p ^ 2 =
      (K:ℝ)^2*N^2 * weighted w N (fun m => m) := by
  rw [← share_diag w N]
  have he (p : Pair L N) : colNorm K w (0 : ZMod N) p =
      if p.1 = p.2 then (K:ℝ)*N*share N w (p.1,p.1) else 0 := by
    unfold colNorm
    rcases p with ⟨n,m⟩
    by_cases h : n = m
    · subst m; simp [label]
    rw [ite_eq_right (show (n,m).1 ≠ (n,m).2 from h)]
    split_ifs with hh
    · rw [share_zero _ hh h,mul_zero]
    · rfl
  simp [Fintype.sum_prod_type,he,ite_pow,mul_pow,mul_sum]

theorem row_square (K N : ℕ) (w : Fin L → ℝ) :
    ∑ x : Bundle K L, rwNorm N w x ^ 2 = K * (N:ℝ)^4 * squares w := by
  simp only [Fintype.sum_prod_type,rwNorm,squares,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem prescribed (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ZMod N) :
    (feasible (colNorm K w v) (rwNorm (K := K) N w)).Nonempty ∧
    (∑ p, colNorm K w v p) = (∑ i : Bundle K L, rwNorm N w i) ∧
    Phi (colNorm K w v) (rwNorm (K := K) N w) ≤ power F w v := by
  rw [← col_diag F hw v,← row_diag F hw v]
  refine ⟨⟨_,spectral_feasible (block F w v)⟩,?_,schur _⟩
  unfold Gram
  rw [diag_total (Matrix.posSemidef_conjTranspose_mul_self _).1,
    diag_total (Matrix.posSemidef_self_mul_conjTranspose _).1]
  exact (same_roots _ id rfl).symm

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
