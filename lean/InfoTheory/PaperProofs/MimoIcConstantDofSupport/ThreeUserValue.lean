import InfoTheory.PaperProofs.MimoIcConstantDofSupport.QuantityValue

/-! The three-user crossing, including equal antenna counts.
In the square case an attainable point strictly below the diagonal would
reflect indefinitely to points of strictly larger transmit dimension. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
variable {M N i : ℕ}

theorem square_diagonal (x y : Fin (M+1)) (ha : Attainable 3 M M (x,y)) :
    x.val ≤ y.val := by
  by_contra! h
  let u : Fin (M+1) := ⟨2*x.val-y.val,by
    have ht := necessary_count (D:=M) (by decide) (by omega) (by omega) ha
    omega⟩
  have he : u.val+y.val = (3-1)*x.val := by dsimp [u]; omega
  have hb := (attainable_reflection (by omega : M+M = (3-1)*M) he).mp ha
  have hu := square_diagonal u x hb
  dsimp [u] at hu
  omega
termination_by M - x.val
decreasing_by omega

theorem square_three (hM : 0 < M) : envelopeDoF 3 M M = (M:ℝ)/2 := by
  have hu := crossing_upper (by decide : 2 ≤ 3) hM hM (s:=1) (t:=1) (v:=0)
    (by norm_num) (fun p h => by simpa using square_diagonal p.1 p.2 h)
  have hl := (envelope_crossing_bounds (by decide : 2 ≤ 3) hM hM).2.2.2.1
  have he : (M:ℝ)*M/(M+M:ℝ) = (M:ℝ)/2 := by field_simp; ring
  rw [he] at hl
  linarith

theorem term_three (n : ℕ) : term 3 n = n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i h₁ h₂ =>
    have he := term_rec (by decide : 3 ≤ 3) i
    omega

def indexThree (M N : ℕ) := ⌈(M:ℝ)/((N:ℝ)-M)⌉₊

theorem index_three_eq (hm : M < N) (hi : Interval 3 M N i) : indexThree M N = i+1 := by
  have hp : 0 < (N:ℝ)-M := by exact sub_pos.mpr (by exact_mod_cast hm)
  rw [indexThree,Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,lt_div_iff₀ hp,div_le_iff₀ hp]
  simp only [Interval,term_three] at hi
  have h₁ : (i:ℝ)*N < ((i:ℝ)+1)*M := by exact_mod_cast hi.1
  have h₂ : ((i:ℝ)+2)*M ≤ ((i:ℝ)+1)*N := by exact_mod_cast hi.2
  push_cast
  constructor <;> linarith

def threeValue (M N : ℕ) :=
  let m := min M N
  let n := max M N
  let k := (indexThree m n:ℝ)
  if M = N then (m:ℝ)/2 else min ((m:ℝ)/(2-1/k)) ((n:ℝ)/(2+1/k))

theorem three_value (hM : 0 < M) (hN : 0 < N) :
    envelopeDoF 3 M N = threeValue M N := by
  by_cases h : M = N
  · subst N
    simpa [threeValue] using square_three hM
  let m := min M N
  let n := max M N
  have hmn : m < n := by unfold m n; omega
  have hr : (3-1)*m*n < m*m+n*n := by
    have ht := Nat.mul_lt_mul_of_pos_left hmn (show 0 < n-m by omega)
    have he : n-m+m = n := by omega
    linarith only [ht,congrArg (· * m) he,congrArg (· * n) he]
  obtain ⟨i,hi⟩ := interval_exists (by decide : 3 ≤ 3) (show 0 < m by unfold m; omega)
    hmn.le hr
  rw [oriented_value (by decide : 3 ≤ 3) hM hN hi]
  dsimp only [threeValue,crossing]
  rw [ite_eq_right h,index_three_eq hmn hi,term_three,term_three,term_three,min_comm]
  push_cast
  have hm : (2:ℝ)-1/((i:ℝ)+1) = ((i:ℝ)+1+i)/((i:ℝ)+1) := by field_simp; ring
  have hn : (2:ℝ)+1/((i:ℝ)+1) = ((i:ℝ)+1+(i+2))/((i:ℝ)+1) := by field_simp; ring
  rw [hm,hn,div_div_eq_mul_div,div_div_eq_mul_div]
  congr 1 <;> ring

open Lean in
run_cmd do
  for decl in #[``square_diagonal,``square_three,``term_three,``index_three_eq,``three_value] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
