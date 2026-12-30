import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MixedReferences
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.FilterTensors

/-! # Binary reference encoding and the W-state input -/
noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral

variable {n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bit

def zeroString (n : ℕ) : Bits n := fun _ => 0
def hot (i : Fin n) : Bits n := fun j => if j = i then 1 else 0

lemma hot_inj : Function.Injective (hot (n := n)) := by
  intro i j h
  by_contra he
  have hh := congrFun h i
  simp [hot,he] at hh

def encode (n : ℕ) (r : Bit) (x : Bits n) : ℂ :=
  if r = 0 then (if x = zeroString n then 1 else 0)
  else ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, if x = hot i then 1 else 0

lemma encode_zero (f : Bits n → ℂ) :
    ∑ x, encode n 0 x * f x = f (zeroString n) := by
  simp [encode]

lemma encode_one (f : Bits n → ℂ) :
    ∑ x, encode n 1 x * f x = ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ i, f (hot i) := by
  simp only [encode,show (1:Bit) ≠ 0 by decide,↓reduceIte,mul_assoc,← Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

lemma encode_norm (hn : 0 < n) (r : Bit) : ∑ x, encode n r x * star (encode n r x) = 1 := by
  fin_cases r
  · change ∑ x, encode n 0 x * star (encode n 0 x) = 1
    rw [encode_zero]; simp [encode]
  · change ∑ x, encode n 1 x * star (encode n 1 x) = 1
    rw [encode_one]
    have hh (i : Fin n) : encode n 1 (hot i) = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by
      simp [encode,hot_inj.eq_iff]
    simp only [hh,star_inv₀,Complex.star_def,Complex.conj_ofReal,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_left_comm,← mul_inv, ← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),
      Complex.ofReal_natCast,mul_inv_cancel₀]
    exact_mod_cast hn.ne'

def weight (t : ℝ) (r : Bit) : ℂ := if r = 0 then (Real.sqrt (1-t^2):ℂ) else t

def wState (n : ℕ) (t : ℝ) : Matrix Bit (Bits n) ℂ :=
  Matrix.of fun r x => weight t r * encode n r x

lemma wState_norm (hn : 0 < n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (wState n t * (wState n t)ᴴ).trace = 1 := by
  have hs (r : Bit) :
      (wState n t * (wState n t)ᴴ) r r = weight t r * star (weight t r) := by
    rw [Matrix.mul_apply,← mul_one (weight t r * star (weight t r)),← encode_norm hn r,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [wState,Matrix.of_apply,Matrix.conjTranspose_apply,star_mul]
      ring
  have hh : (Real.sqrt (1-t^2):ℂ) * Real.sqrt (1-t^2) = 1-(t:ℂ)^2 := by
    exact_mod_cast Real.mul_self_sqrt (by nlinarith : 0 ≤ 1-t^2)
  simp [Matrix.trace,Fin.sum_univ_two,hs,weight,hh]
  ring

def full (n : ℕ) := jointPowers (Fin n) letter

lemma full_iso (n : ℕ) : Isometry (full n) := by
  apply jointPowers_isometry
  intro x y
  have h := V_M0_isometry x y
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma full_symm (x y : Bits n) (b e : Words n) : full n (x,y) e b = full n (x,y) b e :=
  by
    simp only [full,jointPowers,powers,letter,Matrix.of_apply]
    exact Finset.prod_congr rfl fun _ _ => V_M0_self_complementary _ _ _

lemma full10 (i : Fin n) : full n (hot i,zeroString n) = pulse i W := by
  ext b e
  simp only [full,jointPowers,powers,pulse,Matrix.of_apply,tensor_apply]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h : t = i <;> simp [hot,zeroString,oneSite,h,U,W]

lemma full01 (i : Fin n) : full n (zeroString n,hot i) = pulse i V := by
  ext b e
  simp only [full,jointPowers,powers,pulse,Matrix.of_apply,tensor_apply]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h : t = i <;> simp [hot,zeroString,oneSite,h,U,V]

lemma full11 (i j : Fin n) : full n (hot j,hot i) = twoSite i j := by
  ext b e
  simp only [full,jointPowers,powers,twoSite,Matrix.of_apply,tensor_apply]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h : t = i <;> by_cases h' : t = j <;>
    simp [hot,double,h,h',U,V,W,Z] <;> split <;> rfl

def encoded (n : ℕ) (r s : Bit) : Sq (Words n) :=
  Matrix.of fun b e => ∑ x, encode n s x * ∑ y, encode n r y * full n (x,y) b e

lemma encoded00 (n : ℕ) : encoded n 0 0 = baseline n := by
  ext b e
  rw [encoded,Matrix.of_apply,encode_zero,encode_zero]
  rfl

lemma encoded10 (n : ℕ) : encoded n 1 0 = super V n := by
  ext b e
  rw [encoded,Matrix.of_apply,encode_zero,encode_one]
  simp only [full01,super,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]

lemma encoded01 (n : ℕ) : encoded n 0 1 = super W n := by
  ext b e
  rw [encoded,Matrix.of_apply,encode_one]
  simp only [encode_zero,full10,super,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]

lemma encoded11 (n : ℕ) : encoded n 1 1 = pair n := by
  ext b e
  rw [encoded,Matrix.of_apply,encode_one]
  have hr : ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = (n:ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [encode_one,full11,pair,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    ← Finset.mul_sum,← mul_assoc,hr]
  rw [Finset.sum_comm]

def induced (n : ℕ) (t : ℝ) := fixSender (reversed (full n)) (wState n t)
def Bamp (n : ℕ) (t : ℝ) := dilate (induced n t) (wState n t)
def Eamp (n : ℕ) (t : ℝ) := dilate (fun x => (induced n t x)ᵀ) (wState n t)

lemma Bamp_apply (t : ℝ) (r s : Bit) (b e : Words n) :
    Bamp n t (r,b) (s,e) = weight t s * weight t r * encoded n r s b e := by
  simp only [Bamp,dilate,wState,induced,fixSender,Matrix.of_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,reversed,encoded,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma Eamp_apply (t : ℝ) (r s : Bit) (b e : Words n) :
    Eamp n t e (s,r,b) = weight t s * weight t r * encoded n r s e b := by
  simp only [Eamp,dilate,wState,induced,fixSender,Matrix.of_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,reversed,encoded,Finset.mul_sum,Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [full_symm]
  ring

lemma Bamp_form (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Bamp n t = amplitude (receiver (baseline n) 0 0 0)
      (receiver 0 (super V n) (super W n) 0) (receiver 0 0 0 (pair n)) t := by
  have hsq : (Real.sqrt (1-t^2):ℂ) * Real.sqrt (1-t^2) = 1 - (t:ℂ)^2 := by
    exact_mod_cast Real.mul_self_sqrt (by nlinarith : 0 ≤ 1-t^2)
  ext ⟨r,b⟩ ⟨s,e⟩
  rw [Bamp_apply]
  fin_cases r <;> fin_cases s <;>
    simp [weight,amplitude,receiver,horizontal,vertical,encoded00,encoded01,encoded10,encoded11,
      Complex.real_smul,hsq] <;> ring_nf <;> simp

lemma Eamp_form (n : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Eamp n t = amplitude (environment (baseline n) 0 0 0)
      (environment 0 (super V n) (super W n) 0) (environment 0 0 0 (pair n)) t := by
  have hsq : (Real.sqrt (1-t^2):ℂ) * Real.sqrt (1-t^2) = 1 - (t:ℂ)^2 := by
    exact_mod_cast Real.mul_self_sqrt (by nlinarith : 0 ≤ 1-t^2)
  ext e ⟨s,r,b⟩
  rw [Eamp_apply]
  fin_cases r <;> fin_cases s <;>
    simp [weight,amplitude,environment,horizontal,encoded00,encoded01,encoded10,encoded11,
      Complex.real_smul,hsq] <;> ring_nf <;> simp

lemma induced_iso (hn : 0 < n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Isometry (induced n t) :=
  fixSender_isometry _ (reversed_isometry _ (full_iso n)) _ (wState_norm hn t ht ht')

lemma Bamp_trace (hn : 0 < n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (Bamp n t * (Bamp n t)ᴴ).trace = 1 := by
  unfold Bamp
  rw [dilate_receiver, through_trace _ (induced_iso hn t ht ht'),reduced_trace,wState_norm hn t ht ht']

lemma Eamp_trace (hn : 0 < n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (Eamp n t * (Eamp n t)ᴴ).trace = 1 := by
  have hh : Isometry (fun x => (induced n t x)ᵀ) := by
    intro x y
    change (imageUnits (fun x => (induced n t x)ᵀ) x y).trace = _
    rw [← flip_image,compUnits,Matrix.trace_transpose,Matrix.trace_mul_comm]
    exact induced_iso hn t ht ht' x y
  unfold Eamp
  rw [dilate_receiver,through_trace _ hh,reduced_trace,wState_norm hn t ht ht']

def f (n : ℕ) (ε : ℝ) := (matrixTriple (full n) (reduced (wState n (Real.sqrt ε)))
  (reduced (wState n (Real.sqrt ε)))).1

lemma f_eq (n : ℕ) (ε : ℝ) :
    f n ε = entropy (Bamp n (Real.sqrt ε) * (Bamp n (Real.sqrt ε))ᴴ) -
      entropy (Eamp n (Real.sqrt ε) * (Eamp n (Real.sqrt ε))ᴴ) := by
  unfold f matrixTriple
  dsimp only
  rw [individual_eq _ (wState n (Real.sqrt ε)) _ _ rfl (show (reduced (wState n (Real.sqrt ε))).PosSemidef from posSemidef_self_mul_conjTranspose _),
    ci,flip_image,Bamp,Eamp,dilate_receiver,dilate_receiver]
  rfl

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral
