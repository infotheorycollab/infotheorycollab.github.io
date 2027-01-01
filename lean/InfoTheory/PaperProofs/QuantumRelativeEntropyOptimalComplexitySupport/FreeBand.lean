import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.ShiftFrame

/-! The inactive columns occupy all but one of the variable coordinates.
The remaining eigenspace is indexed by an option type. -/
noncomputable section
open Matrix Finset Real Function MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Orbit
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

lemma exchange_integral {μ : Law} (h : Atoms μ) (f : GroupE D → ℝ → ℝ)
    (hf : ∀ x, Continuous fun g => f g x) :
    μ (fun x => ∫ g, f g x ∂uniform D) = ∫ g, μ (f g) ∂uniform D := by
  induction h with
  | point x _ => rfl
  | @add m n h₁ h₂ ih₁ ih₂ =>
    dsimp only; rw [ih₁,ih₂,integral_add]
    · exact (law_cont h₁ f hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (law_cont h₂ f hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  | scale c _ h ih => dsimp only; rw [ih,integral_const_mul]

variable {B P : ℕ}
abbrev Space (B P : ℕ) := Fin B ⊕ Fin P
abbrev Free (P : ℕ) := Option (Fin P)

def slot (i : Fin B) : Free P → Space B P
  | none => Sum.inl i
  | some j => Sum.inr j

def inclusion (i : Fin B) : Matrix (Space B P) (Free P) ℂ :=
  Matrix.of fun j l => if j = slot i l then 1 else 0

lemma slot_inj (i : Fin B) : Injective (slot (P:=P) i) := by
  intro a b h
  cases a <;> cases b <;> simp_all [slot]

lemma inclusion_iso (i : Fin B) :
    (inclusion (P:=P) i)ᴴ * inclusion (P:=P) i = 1 := by
  ext a b
  simp [inclusion, Matrix.mul_apply,Matrix.one_apply,(slot_inj i).eq_iff,eq_comm]

def axis (P : ℕ) : Matrix Unit (Free P) ℂ := Matrix.of fun _ j => if j=none then 1 else 0

lemma axis_unit (P : ℕ) : axis P * (axis P)ᴴ = 1 := by
  ext i j
  simp [axis,Matrix.mul_apply,Matrix.one_apply]

lemma diagonal_free (P : ℕ) (l : ℝ) :
    state (axis P ()) l =
      diagonal (fun j => if j=none then (l:ℂ)+(1-l)/(P+1) else (1-l)/(P+1)) := by
  ext i j
  by_cases e : i=j
  · subst j
    cases i <;> simp [state,axis,Free,vecMulVec_apply]
  · simp [state,axis,Free,vecMulVec_apply,Matrix.one_apply,Matrix.diagonal_apply,e]
    grind

lemma include_diag (i : Fin B) (w : Free P → ℂ) :
    inclusion i * diagonal w * (inclusion i)ᴴ =
      diagonal (Sum.elim (fun j => if j=i then w none else 0) (fun j => w (some j))) := by
  ext j k
  cases j <;> cases k <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, inclusion, Fintype.sum_option, slot,
      mul_ite,ite_mul,eq_comm] <;> grind

def slope (r f t : ℝ) := (f+1)/(t*r*f)

lemma slope_bound {r f t : ℝ} (hr : 0 < r) (hf : 1 ≤ f) (hf' : r ≤ 2*f)
    (ht : 1/2 ≤ t) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    |slope r f t * x + -(1/f)| ≤ 8/r := by
  have ht' : 0 < t := by linarith
  have hp : 0 < f := by linarith
  have hu : slope r f t ≤ 4/r := by
    unfold slope
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith [mul_le_mul_of_nonneg_right
      (show f+1 ≤ 4*t*f by nlinarith) hr.le]
  have hv : 1/f ≤ 8/r := (div_le_div_iff₀ hp hr).mpr (by linarith)
  have hn : 0 ≤ slope r f t := by unfold slope; positivity
  exact abs_le.mpr ⟨by linarith [mul_nonneg hn hx.1], by
    linarith [show 4/r*2=8/r by ring, mul_le_mul hu hx.2 hx.1 (by positivity),show 0 < 1/f by positivity]⟩


def inactive (x : Fin B → ℝ) (i : Fin B) (r : ℝ) : Op (Space B P) :=
  diagonal (Sum.elim (fun j => if j=i then 0 else ((x j/r : ℝ):ℂ)) (fun _ => 0))

def mass (x : Fin B → ℝ) (i : Fin B) := ∑ j, if j=i then 0 else x j

def spectrum (P : ℕ) (x : Fin B → ℝ) (r : ℝ) : Op (Space B P) :=
  diagonal (Sum.elim (fun j => ((x j / r : ℝ):ℂ))
    (fun _ => (((r-∑ j, x j)/(r*P):ℝ):ℂ)))

lemma mass_eq (x : Fin B → ℝ) (i : Fin B) (z : ℝ) :
    ∑ j, update x i z j = z + mass x i := by
  have he (j : Fin B) : update x i z j =
      (if j=i then z else 0) + (if j=i then 0 else x j) := by
    by_cases h : j=i <;> simp [h]
  simp_rw [he]
  simp [mass,sum_add_distrib]

lemma mass_bound {x : Fin B → ℝ} (hx : inRange x) (i : Fin B) :
    0 ≤ mass x i ∧ mass x i ≤ 2*B := by
  constructor
  · exact sum_nonneg fun j _ => by split; exact le_rfl; exact (hx j).1
  · exact (sum_le_sum (g:=fun _ => (2:ℝ)) (fun j _ => by split;norm_num;exact (hx j).2)).trans
      (by simp [mul_comm])

lemma inactive_part {x : Fin B → ℝ} (hx : inRange x) (i : Fin B)
    (r : ℝ) (hr : 0 < r) (hp : 4*B ≤ r) (P : ℕ) :
    let t := 1-mass x i/r
    1/2 ≤ t ∧ t ≤ 1 ∧
    ∃ C : Op (Space B P), C.PosSemidef ∧ C.trace=1 ∧
      ((1-t:ℝ):ℂ) • C=inactive x i r ∧ inactive (P:=P) x i r * inclusion (P:=P) i=0 := by
  intro t
  let p := mass x i/r
  have hm := mass_bound hx i
  have hn : 0 ≤ p := div_nonneg hm.1 hr.le
  have hb : p ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith [hm.2])
  have ht : 1-t=p := by unfold t p;ring
  have hz : inactive (P:=P) x i r * inclusion (P:=P) i=0 := by
    ext j l
    cases j <;> cases l <;> simp [inactive,Matrix.diagonal_mul,inclusion,slot] <;> grind
  refine ⟨by linarith,by linarith,?_⟩
  rw [ht]
  by_cases he : p=0
  · have he' : mass x i = 0 := (div_eq_zero_iff.mp he).resolve_right hr.ne'
    have ho (j : Fin B) : (if j=i then 0 else x j)=0 :=
      (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun j => if j=i then 0 else x j)
        (fun j _ => by split;exact le_rfl;exact (hx j).1)).mp he' j (mem_univ j)
    let f : Space B P → ℂ := fun j => if j=Sum.inl i then 1 else 0
    refine ⟨diagonal f,?_,?_,?_,hz⟩
    · rw [posSemidef_diagonal_iff];intro j;unfold f;split <;> simp
    · simp [trace_diagonal,f]
    rw [he,Complex.ofReal_zero,zero_smul]
    ext j k
    cases j with
    | inr a => simp [inactive,Matrix.diagonal_apply]
    | inl a =>
      have ha := ho a
      by_cases e : Sum.inl a = k
      · subst k
        by_cases g : a=i <;> simp [inactive,g] at ha ⊢
        simp [ha]
      simp [inactive,Matrix.diagonal_apply,e]
  have hc : (inactive (P:=P) x i r).PosSemidef := by
    rw [inactive,posSemidef_diagonal_iff]
    intro j
    cases j with
    | inr a => simp
    | inl a =>
      simp only [Sum.elim_inl]
      split;exact le_rfl
      exact Complex.zero_le_real.mpr (div_nonneg (hx a).1 hr.le)
  have htr : (inactive (P:=P) x i r).trace = (p:ℂ) := by
    rw [inactive,trace_diagonal,Fintype.sum_sum_type]
    simp [p,mass,Finset.sum_div,ite_div,apply_ite Complex.ofReal]
  refine ⟨((p⁻¹:ℝ):ℂ) • inactive x i r,
    hc.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hn)),?_,?_,hz⟩
  · rw [trace_smul,htr,smul_eq_mul,← Complex.ofReal_mul,inv_mul_cancel₀ he,Complex.ofReal_one]
  rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ he,Complex.ofReal_one,one_smul]

lemma free_eq (x : Fin B → ℝ) (i : Fin B) (z : ℝ) {r t : ℝ}
    (hr : 0 < r) (hP : 0 < P) (ht : 0 < t) (he : t=1-mass x i/r) :
    spectrum P (update x i z) r = inactive x i r+
      (t:ℂ) • (inclusion (P:=P) i * state (axis P ()) (slope r P t*z+ -(1/(P:ℝ))) * (inclusion (P:=P) i)ᴴ) := by
  rw [diagonal_free,include_diag]
  unfold spectrum inactive
  rw [mass_eq]
  have h1 : (P:ℂ)+1 ≠ 0 := by exact_mod_cast (show P+1 ≠ 0 by omega)
  have h2 : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  ext j k
  by_cases e : j=k
  · subst k
    cases j with
    | inl j =>
      by_cases e : j=i
      · subst j
        simp [slope]
        field_simp
        ring
      simp [e]
    | inr j =>
      simp [slope]
      have ht₁ : (t:ℂ)*r=r-mass x i := by
        exact_mod_cast (show t*r=r-mass x i by rw [he,sub_mul,div_mul_cancel₀ _ hr.ne',one_mul])
      field_simp
      linear_combination -(↑P+1:ℂ) * ht₁
  simp [Matrix.diagonal_apply,e]

variable [Nonempty (Space B P)]
def haar_test {m : ℕ} (H : Op (Hist m (Space B P))) (r : ℝ) (x : Fin B → ℝ) :=
  ∫ u, test H u (spectrum P x r) ∂uniform (Space B P)

theorem frame_indistinguishable {m k : ℕ} {r : ℝ} {μ ν : Law}
    (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128) (hB : 4*B ≤ r)
    (hp : 0 < P) (hp' : r ≤ 2*P)
    {H : Op (Hist m (Space B P))} (hH : 0 ≤ H) (hH' : H ≤ 1)
    (l : List (Fin B)) (w : Fin B → ℝ) (hw : inRange w) :
    |independent μ (haar_test H r) l w - independent ν (haar_test H r) l w| ≤
      l.length * √(8*(1/2:ℝ)^k) := by
  refine telescope h h' hμ hν ?_ (by positivity) l w hw
  intro x hx i
  let t := 1-mass x i/r
  obtain ⟨ht,ht',C,hc,hc',he,hz⟩ := inactive_part hx i r hr hB P
  change 1/2 ≤ t at ht
  have hn : 0 < t := by linarith
  have hu : (((1-t:ℝ):ℂ) • C)*inclusion (P:=P) i=0 := by rw [he,hz]
  have hl := slope_bound hr (show 1 ≤ (P:ℝ) by exact_mod_cast hp) hp' ht
  have hs := frame_step h h' hμ hν hmatch hl hr hm (axis_unit P) hc hc'
    (inclusion_iso i) hu ⟨hn.le,ht'⟩ hH hH'
  let p := fun u z => test H u (spectrum P (update x i z) r)
  have hcont (z : ℝ) : Continuous fun u => p u z := test_cont H _
  unfold haar_test
  rw [exchange_integral h p hcont,exchange_integral h' p hcont]
  unfold p
  simp_rw [free_eq x i _ hr hp hn rfl,← he]
  exact hs
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
