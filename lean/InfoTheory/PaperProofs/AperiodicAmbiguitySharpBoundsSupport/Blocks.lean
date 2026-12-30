module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Product
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Spectral

/-! Apply the partial transpose directly to each rank-one summand.
All blocks use a common ambient space, padded with zero columns. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
open Finset AddChar
open scoped ComplexConjugate Matrix ComplexOrder Classical
variable {K N L : ℕ} [NeZero N]

abbrev Axis (L N : ℕ) := Fin (L+N)
abbrev Pair (L N : ℕ) := Axis L N × Axis L N
abbrev Bundle (K L : ℕ) := Fin L × Fin K
abbrev Index (K L N : ℕ) := Fin L × Fin K × ZMod N

def label (N : ℕ) (p : Pair L N) : ZMod N := (p.1.val : ZMod N) - (p.2.val : ZMod N)
def inPair (N : ℕ) (a : Fin L) (p : Pair L N) := Inside N a p.1 ∧ Inside N a p.2

def pure (F : Family K N) (a : Fin L) (i : Fin K) (p : Pair L N) :=
  shifted F a i (0 : ZMod N) p.1 * conj (shifted F a i (0 : ZMod N) p.2)

def phiVec (F : Family K N) (x : Index K L N) (p : Pair L N) :=
  shifted F x.1 x.2.1 x.2.2 p.1 * conj (shifted F x.1 x.2.1 x.2.2 p.2)

theorem phase_label (F : Family K N) (a : Fin L) (i : Fin K) (v : ZMod N) (p : Pair L N) :
    phiVec F (a,i,v) p = pure F a i p * ZMod.stdAddChar (label N p*v) := by
  simp only [phiVec,pure,shifted,label,sub_mul]
  simp only [sub_eq_add_neg,map_add_eq_mul,
    AddChar.map_neg_eq_conj,mul_zero,map_zero_eq_one,mul_one]
  split_ifs <;> simp;ring

theorem pure_norm (F : Family K N) (a : Fin L) (i : Fin K) (p : Pair L N) :
    ‖pure F a i p‖ = if inPair N a p then 1 else 0 := by
  unfold pure shifted inPair Inside
  split_ifs <;> first | simp [F.unit];done | tauto

def block (F : Family K N) (w : Fin L → ℝ) (v : ZMod N) :
    Matrix (Bundle K L) (Pair L N) ℂ :=
  Matrix.of fun x p => if label N p = v then
    (Real.sqrt (N*w x.1) : ℂ) * conj (pure F x.1 x.2 p) else 0

def Gram (F : Family K N) (w : Fin L → ℝ) (v : ZMod N) := (block F w v)ᴴ * block F w v

def mixed (F : Family K N) (w : Fin L → ℝ) (p q : Pair L N) :=
  ∑ x : Index K L N, (w x.1 : ℂ) * (phiVec F x p * conj (phiVec F x q))

theorem mod_sum (F : Family K N) (a : Fin L) (i : Fin K)
    (p q : Pair L N) (r : ℂ) :
    (∑ v : ZMod N, r * (phiVec F (a,i,v) p * conj (phiVec F (a,i,v) q))) =
      if label N p = label N q then (N:ℂ)*r*(pure F a i p * conj (pure F a i q)) else 0 := by
  let c := label N p - label N q
  have he (v : ZMod N) :
      r * (phiVec F (a,i,v) p * conj (phiVec F (a,i,v) q)) =
      r * (pure F a i p * conj (pure F a i q)) * ZMod.stdAddChar (c*v) := by
    simp only [phase_label,c,sub_mul]
    simp only [sub_eq_add_neg,map_add_eq_mul,
      AddChar.map_neg_eq_conj,map_mul]
    ring
  simp_rw [he, ← mul_sum]
  split_ifs with h
  · simp [c,h,map_zero_eq_one,ZMod.card];ring
  have hc : c ≠ 0 := sub_ne_zero.mpr h
  exact mul_eq_zero_of_right _ (sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hc))

theorem factor (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i)
    (v : ZMod N) (p q : Pair L N) :
    Gram F w v p q = if label N p = v then mixed F w p q else 0 := by
  simp only [Gram,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    block,Matrix.of_apply,mixed,Fintype.sum_prod_type,mod_sum]
  by_cases hp : label N p = v
  · rw [ite_eq_left hp]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    have he : ((Real.sqrt (N*w a) : ℂ))^2 = N * (w a : ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hw _))]
      push_cast
      rfl
    by_cases hq : label N q = v
    · simp only [hp,hq,ite_true,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
      linear_combination pure F a i p * conj (pure F a i q) * he
    simp [hp,hq,Ne.symm hq]
  simp [hp]

theorem block_psd (F : Family K N) (w : Fin L → ℝ) (v : ZMod N) :
    (Gram F w v).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

theorem disjoint (F : Family K N) (w : Fin L → ℝ) (v : ZMod N)
    {p q : Pair L N} (h : label N p ≠ v ∨ label N q ≠ v) :
    Gram F w v p q = 0 := by
  rcases h with h|h <;> simp [Gram,Matrix.mul_apply,block,h]

theorem orthogonal (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∑ v : ZMod N, Gram F w v) = Matrix.of (mixed F w) := by
  ext p q
  rw [Matrix.sum_apply]
  simp [factor F hw]

def power (F : Family K N) (w : Fin L → ℝ) (v : ZMod N) :=
  ∑ p, ∑ q, ‖Gram F w v p q‖^2

theorem mixed_dot (F : Family K N) (x y : Index K L N) :
    dot (phiVec F x) (phiVec F y) =
      dot (shifted F x.1 x.2.1 x.2.2) (shifted F y.1 y.2.1 y.2.2) *
      conj (dot (shifted F x.1 x.2.1 x.2.2) (shifted F y.1 y.2.1 y.2.2)) := by
  simp only [dot, Fintype.sum_prod_type, _root_.map_sum,sum_mul,mul_sum,
    phiVec,map_mul,starRingEnd_self_apply]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem sum_power (F : Family K N) {w : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ v, power F w v = N * total F 2 w := by
  calc
    _ = ∑ p, ∑ q, ‖mixed F w p q‖^2 := by
      unfold power
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by
        simp [factor F hw,apply_ite (fun u : ℂ => ‖u‖),ite_pow]
    _ = ∑ x : Index K L N, ∑ y : Index K L N,
        w x.1 * w y.1 * ‖dot (phiVec F x) (phiVec F y)‖^2 :=
      (frame (phiVec F) (fun x => w x.1)).symm
    _ = _ := by
      simp only [mixed_dot,norm_mul,Complex.norm_conj,← sq,gram]
      simp only [← pow_mul]
      have hh := grid (K := K) (N := N)
        (fun a b i j v => w a * w b * ‖gridRow (F.s i) (F.s j) ((a.val : ℤ) - b.val) v‖ ^ (2*2))
      simpa only [total,rowMoment,gridRow,row,bin,mul_sum] using hh

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
