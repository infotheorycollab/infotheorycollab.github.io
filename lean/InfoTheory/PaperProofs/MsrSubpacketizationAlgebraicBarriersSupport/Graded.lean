module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Posets
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

/-! Radical powers for the full chain and for the alternating cut. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence
open Module Finset Matrix

variable {F P : Type} [Field F] [Fintype P] [DecidableEq P] [PartialOrder P]

def powerSpace (B : Subalgebra F (Matrix P P F)) (n : ℕ) : Submodule F (Matrix P P F) :=
  (((Ring.jacobson B)^n : Ideal B).restrictScalars F).map B.val.toLinearMap

def graded (B : Subalgebra F (Matrix P P F)) (n : ℕ) :=
  finrank F (powerSpace B n) - finrank F (powerSpace B (n+1))

def polynomial (B : Subalgebra F (Matrix P P F)) (t : ℝ) :=
  ∑ n ∈ range (Fintype.card P), (graded B n : ℝ) * t^n

omit [PartialOrder P] in
theorem pattern_le (r : P → P → Prop) (M : Submodule F (Matrix P P F))
    (h : ∀ i j, r i j → ∀ c, Matrix.single i j c ∈ M) : pattern F r ≤ M := by
  intro x hx
  rw [Matrix.matrix_eq_sum_single x]
  apply M.sum_mem
  intro i _
  apply M.sum_mem
  intro j _
  by_cases he : x i j = 0
  · simp [he]
  exact h i j (hx i j he) _

omit [PartialOrder P] [Fintype P] in
theorem single_pattern (r : P → P → Prop) (i j : P) (h : r i j) (c : F) :
    Matrix.single i j c ∈ pattern F r := by
  intro a b he
  by_cases hi : i = a
  · by_cases hj : j = b
    · rwa [← hi, ← hj]
    exact (he (by simp [Matrix.single,hj])).elim
  exact (he (by simp [Matrix.single,hi])).elim

variable (B : Subalgebra F (Matrix P P F)) (hb : B ≤ alg F P)
    (r : ℕ → P → P → Prop) (hr : B.toSubmodule = pattern F (r 0))
    (hs : ∀ n i j, r (n+1) i j ↔ ∃ k, r n i k ∧ r 0 k j ∧ k ≠ j)

include hb hr hs in
theorem power_pattern (n : ℕ) : powerSpace B n = pattern F (r n) := by
  induction n with
  | zero =>
    rw [← hr]
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property
    · intro hx
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      change _ ∈ ((Ring.jacobson B)^0 : Ideal B)
      rw [Submodule.pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change x ∈ ((Ring.jacobson B)^(n+1) : Ideal B) at hx
      rw [Submodule.pow_succ] at hx
      change x.val ∈ pattern F (r (n+1))
      refine Submodule.smul_induction_on hx ?_ (fun x y hx hy => (pattern F (r (n+1))).add_mem hx hy)
      intro a ha b hb'
      have ha' : a.val ∈ pattern F (r n) := ih ▸ (show a.val ∈ powerSpace B n from ⟨a,ha,rfl⟩)
      have h' : b.val ∈ pattern F (r 0) := by rw [← hr]; exact b.property
      rw [radical B hb, RingHom.mem_ker] at hb'
      intro i j he
      change (a.val*b.val) i j ≠ 0 at he
      rw [Matrix.mul_apply] at he
      obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero he
      have hbk := right_ne_zero_of_mul hk
      exact (hs n i j).mpr ⟨k,ha' _ _ (left_ne_zero_of_mul hk),h' _ _ hbk,
        fun e => hbk (by rw [e]; exact congrFun hb' j)⟩
    · apply pattern_le
      intro i j hij c
      obtain ⟨k,hk,hk',hne⟩ := (hs n i j).mp hij
      have he : Matrix.single i k c ∈ powerSpace B n := by
        rw [ih]
        exact single_pattern _ _ _ hk _
      obtain ⟨a,ha,ha'⟩ := he
      let b : B := ⟨Matrix.single k j 1,by
        change _ ∈ B.toSubmodule
        rw [hr]
        exact single_pattern _ _ _ hk' _⟩
      have h' : b ∈ Ring.jacobson B := by
        rw [radical B hb,RingHom.mem_ker]
        funext l
        change Matrix.single k j (1:F) l l = 0
        by_cases hl : k = l
        · subst l; simp [Matrix.single,Ne.symm hne]
        simp [Matrix.single,hl]
      refine ⟨a*b,?_,?_⟩
      · change _ ∈ ((Ring.jacobson B)^(n+1) : Ideal B)
        rw [Submodule.pow_succ]
        exact Ideal.mul_mem_mul ha h'
      · change a.val * Matrix.single k j 1 = _
        change a.val = _ at ha'
        rw [ha',Matrix.single_mul_single_same,mul_one]

omit [PartialOrder P] [DecidableEq P] in
theorem count_filter (r : P → P → Prop) [DecidableRel r] :
    count r = (univ.filter fun z : P × P => r z.1 z.2).card := by
  unfold count; congr 1; ext z; simp

omit [PartialOrder P] in
theorem grade_count (r : P → P → Prop) (s : P → P → Prop)
    (hsr : ∀ i j, s i j → r i j) :
    count r - count s = count (fun i j => r i j ∧ ¬s i j) := by
  classical
  let R : Finset (P × P) := {x | r x.1 x.2}
  let S : Finset (P × P) := {x | s x.1 x.2}
  have h : S ⊆ R := fun x hx => mem_filter.mpr ⟨mem_univ _,hsr _ _ (mem_filter.mp hx).2⟩
  have he : count (fun i j => r i j ∧ ¬s i j) = (R \ S).card := by
    rw [count_filter]; congr 1; ext x; simp [R,S]
  rw [he,card_sdiff_of_subset h]
  rfl

variable (F : Type) [Field F] (k : ℕ)

def alternate : Finset (Fin (k*2)) := {j | j.val % 2 = 1}

def path (n : ℕ) (i j : Fin (k*2)) :=
  i.val ≤ j.val ∧ j.val % 2 ≤ i.val % 2 ∧ i.val/2+n ≤ j.val/2

theorem recurrence (n : ℕ) (i j : Fin (k*2)) :
    path k (n+1) i j ↔ ∃ l, path k n i l ∧ path k 0 l j ∧ l ≠ j := by
  unfold path
  constructor
  · intro h
    exact ⟨⟨i.val+2*n,by omega⟩,by simp only; omega,by simp only; omega,by apply Fin.ne_of_val_ne; simp only; omega⟩
  · rintro ⟨l,hl,hl',hne⟩
    omega

theorem alternate_power (n : ℕ) :
    powerSpace (cut F (coord F (alternate k))) n = pattern F (path k n) := by
  apply power_pattern (cut F (coord F (alternate k))) inf_le_left _ _ (recurrence k)
  rw [cut_pattern]
  congr 1
  funext i j
  apply propext
  simp only [retained,alternate,path,Fin.le_def,mem_filter,mem_univ,true_and]
  omega

def chain (n : ℕ) (i j : Fin k) := i.val + n ≤ j.val

theorem chain_power (n : ℕ) :
    powerSpace (alg F (Fin k)) n = pattern F (chain k n) := by
  apply power_pattern _ le_rfl _ _ _
  · suffices chain k 0 = (· ≤ ·) by rw [this]; rfl
    funext i j; simp only [chain,Fin.le_def, Nat.add_zero]
  · intro m i j
    unfold chain
    constructor
    · intro h
      exact ⟨⟨i.val+m,by omega⟩,le_rfl,by simp only; omega,by apply Fin.ne_of_val_ne; simp only; omega⟩
    · rintro ⟨l,hl,hl',hne⟩
      omega

theorem chain_grade (n : ℕ) : graded (alg F (Fin k)) n = k-n := by
  unfold graded
  rw [chain_power,chain_power,rank,rank,grade_count _ _ (by unfold chain; intros; omega)]
  classical
  rw [count_filter]
  let S := (univ : Finset (Fin k × Fin k)).filter (fun z => chain k n z.1 z.2 ∧ ¬chain k (n+1) z.1 z.2)
  have he (z : Fin k × Fin k) : z ∈ S ↔ z.1.val+n=z.2.val := by
    unfold S; rw [mem_filter]; simp only [mem_univ,true_and,chain]
    omega
  rw [← card_range (k-n)]
  apply card_bij (fun z _ => z.1.val)
  · intro z hz
    rw [mem_range]
    have := (he z).mp hz
    omega
  · intro z hz w hw h
    have := (he z).mp hz
    have := (he w).mp hw
    exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
  · intro i hi
    rw [mem_range] at hi
    exact ⟨(⟨i,by omega⟩,⟨i+n,by omega⟩), (he _).mpr rfl,rfl⟩

theorem alternate_grade (n : ℕ) :
    graded (cut F (coord F (alternate k))) n = if n=0 then k*2 else 3*(k-n) := by
  unfold graded
  rw [alternate_power,alternate_power,rank,rank,grade_count _ _ (by unfold path; intros; omega)]
  classical
  rw [count_filter]
  let S := (univ : Finset (Fin (k*2) × Fin (k*2))).filter
    (fun z => path k n z.1 z.2 ∧ ¬path k (n+1) z.1 z.2)
  have he (z : Fin (k*2) × Fin (k*2)) : z ∈ S ↔
      z.1.val ≤ z.2.val ∧ z.2.val%2 ≤ z.1.val%2 ∧ z.1.val/2+n=z.2.val/2 := by
    unfold S; rw [mem_filter]; simp only [mem_univ,true_and,path]
    omega
  split
  next hn =>
    have h' (z : Fin (k*2) × Fin (k*2)) : z ∈ S ↔ z.1 = z.2 := by rw [he];omega
    conv_rhs => rw [← Fintype.card_fin (k*2),← card_univ]
    apply card_bij (fun z _ => z.1)
    · intro z _; exact mem_univ _
    · intro z hz w hw h
      exact Prod.ext h (((h' z).mp hz).symm.trans (h.trans ((h' w).mp hw)))
    · intro i _
      exact ⟨(i,i),(h' _).mpr rfl,rfl⟩
  next hn =>
    rw [← card_range 3,← card_range (k-n),← card_product]
    apply card_bij (fun z _ => (z.1.val%2+z.2.val%2,z.1.val/2))
    · intro z hz
      have := (he z).mp hz
      simp only [mem_product,mem_range]
      omega
    · intro z hz w hw h
      have := (he z).mp hz
      have := (he w).mp hw
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro ⟨i,j⟩ hij
      simp only [mem_product,mem_range] at hij
      refine ⟨(⟨2*j+(i+1)/2,by omega⟩,⟨2*(j+n)+i/2,by omega⟩),(he _).mpr ?_,?_⟩
      · simp only;omega
      · simp only [Prod.mk.injEq];omega

open Filter Topology

def layers (t : ℝ) := ∑ n ∈ range k, ((k-n : ℕ) : ℝ)*t^n

theorem chain_poly (t : ℝ) : polynomial (alg F (Fin k)) t = layers k t := by
  simp only [polynomial, Fintype.card_fin, chain_grade, layers]

theorem alt_poly (t : ℝ) :
    polynomial (cut F (coord F (alternate k))) t = 3 * layers k t - k := by
  unfold polynomial layers
  rw [Fintype.card_fin]
  have he : ∑ n ∈ range (k*2), ((k-n : ℕ) : ℝ)*t^n =
      ∑ n ∈ range k, ((k-n : ℕ) : ℝ)*t^n := by
    symm
    apply sum_subset (range_mono (show k ≤ k*2 by omega))
    intro n _ hn
    simp [Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hn))]
  rw [← he, mul_sum]
  by_cases hk : k = 0
  · simp [hk]
  have hz : (0:ℕ) ∈ range (k*2) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ hz,← add_sum_erase _ (fun n => 3 * (((k-n : ℕ) : ℝ)*t^n)) hz]
  have hh : (∑ n ∈ (range (k*2)).erase 0, (graded (cut F (coord F (alternate k))) n : ℝ)*t^n) =
      ∑ n ∈ (range (k*2)).erase 0, 3 * (((k-n : ℕ) : ℝ)*t^n) := by
    apply sum_congr rfl
    intro n hn
    rw [alternate_grade,ite_eq_right (mem_erase.mp hn).1]
    push_cast
    ring
  rw [hh,alternate_grade,ite_eq_left rfl]
  push_cast
  simp only [Nat.sub_zero,pow_zero,mul_one]
  ring

theorem layer_succ (t : ℝ) :
    layers (k+1) t = (k+1:ℝ) + t*layers k t := by
  unfold layers
  rw [sum_range_succ',mul_sum,add_comm]
  congr 1
  · simp
  apply sum_congr rfl
  intro n hn
  rw [Nat.add_sub_add_right,pow_succ]
  ring

theorem layer_closed (t : ℝ) :
    (1-t)^2 * layers k t = k * (1-t) - t * (1-t^k) := by
  induction k with
  | zero => simp [layers]
  | succ k ih =>
    rw [layer_succ,pow_succ,Nat.cast_succ]
    linear_combination t*ih

theorem layer_limit (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    Tendsto (fun n : ℕ => layers n t / n) atTop (𝓝 ((1-t)⁻¹)) := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hu
  have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => ((1-t) - t*(1-t^n)*(n:ℝ)⁻¹)/(1-t)^2)
      atTop (𝓝 (((1-t)-t*(1-0)*0)/(1-t)^2)) :=
    (tendsto_const_nhds.sub ((tendsto_const_nhds.mul (tendsto_const_nhds.sub he)).mul hn)).div_const _
  have hp : 0 < 1-t := by linarith
  rw [show ((1-t)-t*(1-0)*0)/(1-t)^2 = (1-t)⁻¹ by field_simp;ring] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  have h' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [layer_closed n t]

theorem poly_limit (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    Tendsto (fun n => polynomial (cut F (coord F (alternate n))) t /
      polynomial (alg F (Fin (n*2))) t) atTop (𝓝 ((2+t)/2)) := by
  have hl := layer_limit t ht hu
  have hd := hl.comp (show Tendsto (fun n : ℕ => n*2) atTop atTop from
    tendsto_atTop_mono (fun n => show n ≤ n*2 by omega) tendsto_id)
  have hp : 0 < 1-t := by linarith
  have hr := ((hl.const_mul 3).sub_const 1).div (hd.const_mul 2) (by positivity)
  rw [show (3*(1-t)⁻¹-1)/(2*(1-t)⁻¹) = (2+t)/2 by field_simp;ring] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  simp only [Pi.div_apply,Function.comp_apply,alt_poly,chain_poly,Nat.cast_mul,Nat.cast_ofNat]
  have h' : (n:ℝ) ≠ 0 := by positivity
  rw [show 3*(layers n t / n)-1 = (3*layers n t-n)/n by field_simp,
      show 2*(layers (n*2) t / ((n:ℝ)*2)) = layers (n*2) t/n by field_simp]
  exact div_div_div_cancel_right₀ h' _ _

theorem chain_nil : powerSpace (alg F (Fin k)) k = ⊥ := by
  rw [chain_power]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  ext i j
  by_contra h
  have he := hx i j h
  unfold chain at he
  omega

theorem alternate_nil : powerSpace (cut F (coord F (alternate k))) k = ⊥ := by
  rw [alternate_power]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  ext i j
  by_contra h
  have he := hx i j h
  unfold path at he
  omega

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence
