import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixRegion
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MixedReferences

/-! # A rational grid with a one-sided Löwner order guarantee

Truncate the two components of each entry of a scaled square root toward
zero. A deterministic diagonal correction compensates every rounding
error at once. The correction keeps the denominator positive even for
the all-zero code. -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

variable {A : Type} [Fintype A] [DecidableEq A]

def scale (d t : ℕ) := 2*t*d^2
abbrev Code (A : Type) [Fintype A] (t : ℕ) :=
  A → A → (Bool × Fin (scale (Fintype.card A) t + 1)) × (Bool × Fin (scale (Fintype.card A) t + 1))

def integer {m : ℕ} (p : Bool × Fin (m+1)) : ℝ :=
  if p.1 then p.2.val else -(p.2.val : ℝ)

def decode {t : ℕ} (v : Code A t) : Matrix A A ℂ :=
  Matrix.of fun i j => ⟨integer (v i j).1,integer (v i j).2⟩

lemma truncate {m : ℕ} {x : ℝ} (hx : |x| ≤ m) :
    ∃ p : Bool × Fin (m+1), integer p ^ 2 ≤ x^2 ∧ (x-integer p)^2 ≤ 1 := by
  let k : Fin (m+1) := ⟨⌊|x|⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le hx)⟩
  have a : (k.val:ℝ) ≤ |x| := Nat.floor_le (abs_nonneg x)
  have b : |x| < (k.val:ℝ)+1 := Nat.lt_floor_add_one _
  have h : 0 ≤ (k.val:ℝ) := by positivity
  by_cases hp : 0 ≤ x
  · refine ⟨(true,k),?_⟩
    rw [abs_of_nonneg hp] at a b
    simp only [integer,↓reduceIte]
    exact ⟨pow_le_pow_left₀ h a 2,by nlinarith⟩
  · refine ⟨(false,k),?_⟩
    rw [abs_of_neg (lt_of_not_ge hp)] at a b
    simp only [integer,Bool.false_eq_true,↓reduceIte]
    constructor <;> nlinarith

def mass (T : Matrix A A ℂ) := ∑ i, ∑ j, Complex.normSq (T i j)

omit [DecidableEq A] in
lemma mass_trace (T : Matrix A A ℂ) : (T*Tᴴ).trace = (mass T : ℂ) := by
  simp [Matrix.trace,mass,Matrix.mul_apply,Complex.mul_conj]

omit [DecidableEq A] in
lemma mass_nonneg (T : Matrix A A ℂ) : 0 ≤ mass T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma scaled_mass (T : Matrix A A ℂ) (m : ℝ) : mass (m • T) = m^2 * mass T := by
  apply Complex.ofReal_injective
  rw [← mass_trace,Complex.ofReal_mul,← mass_trace]
  simp [Matrix.conjTranspose_smul,Matrix.trace_smul,
    Complex.real_smul,sq,mul_assoc]

lemma rounded (t : ℕ) (T : Matrix A A ℂ) (h : mass T = 1) :
    let d := Fintype.card A
    let m : ℝ := scale d t
    ∃ v : Code A t, mass (decode v) ≤ m^2 ∧ mass (m • T - decode v) ≤ 2*d^2 := by
  intro d m
  let U := m • T
  have hm : mass U = m^2 := by rw [scaled_mass,h,mul_one]
  have hc (i j : A) : Complex.normSq (U i j) ≤ m^2 := by
    rw [← hm]
    exact (Finset.single_le_sum (f:=fun k => Complex.normSq (U i k))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i))
  have hz : 0 ≤ m := Nat.cast_nonneg _
  have hr (i j : A) : |(U i j).re| ≤ m ∧ |(U i j).im| ≤ m := by
    have hh := hc i j
    rw [Complex.normSq_apply] at hh
    constructor <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (U i j).re,sq_nonneg (U i j).im]
  choose a ha ka using fun i j => truncate (m:=scale d t) (hr i j).1
  choose b hb kb using fun i j => truncate (m:=scale d t) (hr i j).2
  let v : Code A t := fun i j => (a i j,b i j)
  refine ⟨v,?_,?_⟩
  · rw [← hm]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Complex.normSq_apply,decode,Matrix.of_apply,v]
    nlinarith [ha i j,hb i j]
  · have he : mass (U - decode v) ≤ ∑ _ : A, ∑ _ : A, (2:ℝ) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simp only [Complex.normSq_apply,Matrix.sub_apply,Complex.sub_re,Complex.sub_im,
        decode,Matrix.of_apply,v]
      nlinarith [ka i j,kb i j]
    refine he.trans ?_
    simp [d]
    nlinarith

lemma trace_bound (T : Matrix A A ℂ) (b : ℝ) (ht : mass T ≤ b) :
    T*Tᴴ ≤ b • (1 : Matrix A A ℂ) := by
  let M := T*Tᴴ
  have hp : M.PosSemidef := posSemidef_self_mul_conjTranspose _
  let h := hp.isHermitian
  let U : Matrix A A ℂ := h.eigenvectorUnitary
  let d := fun i => (h.eigenvalues i : ℂ)
  have hm : M = U * Matrix.diagonal d * Uᴴ := by
    simpa [U,d,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have hu : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have he : ∑ i, h.eigenvalues i = mass T := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,← mass_trace]
    exact h.trace_eq_sum_eigenvalues.symm
  have hi (i : A) : h.eigenvalues i ≤ b :=
    (Finset.single_le_sum (fun i _ => hp.eigenvalues_nonneg i) (Finset.mem_univ i)).trans
      (he.le.trans ht)
  have hd : (b • (1:Matrix A A ℂ) - Matrix.diagonal d).PosSemidef := by
    have hh : b • (1:Matrix A A ℂ) - Matrix.diagonal d =
        Matrix.diagonal (fun i => ((b-h.eigenvalues i:ℝ):ℂ)) := by
      ext i j
      by_cases h' : i = j <;> simp [d,h',Complex.real_smul]
    rw [hh,Matrix.posSemidef_diagonal_iff]
    exact fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (hi i))
  have hh := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu,← hm] at hh
  exact hh

omit [Fintype A] [DecidableEq A] in
lemma scale_le {M N : Matrix A A ℂ} (h : M ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    c • M ≤ c • N := by
  rw [Matrix.le_iff,← smul_sub,real_smul_matrix]
  exact Matrix.PosSemidef.smul h (Complex.zero_le_real.mpr hc)

omit [Fintype A] [DecidableEq A] in
lemma factor_le (M : Matrix A A ℂ) (hp : M.PosSemidef) {a b : ℝ} (h : a ≤ b) :
    a • M ≤ b • M := by
  rw [Matrix.le_iff,← sub_smul,real_smul_matrix]
  exact hp.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h))

omit [DecidableEq A] in
lemma completion (V W : Matrix A A ℂ) (t : ℝ) :
    t • ((V+W)*(V+W)ᴴ) ≤ (t+1) • (V*Vᴴ + t • (W*Wᴴ)) := by
  have he : (t+1) • (V*Vᴴ + t • (W*Wᴴ)) - t • ((V+W)*(V+W)ᴴ) =
      (V-t • W)*(V-t • W)ᴴ := by
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      star_trivial,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,smul_smul]
    module
  rw [Matrix.le_iff,he]
  exact posSemidef_self_mul_conjTranspose _

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

end

/-! # Corrected Gram matrices dominate arbitrary input densities -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {t : ℕ}

def correction (A : Type) [Fintype A] (t : ℕ) := (t:ℝ)*(2*(Fintype.card A:ℝ)^2)

def gram (v : Code A t) :=
  decode v * (decode v)ᴴ + correction A t • (1:Matrix A A ℂ)
def denom (v : Code A t) := mass (decode v) + correction A t * Fintype.card A
def state (v : Code A t) := (denom v)⁻¹ • gram v
def weight (t : ℕ) : ℝ := (t/(t+1:ℝ))^2

lemma gram_psd (v : Code A t) : (gram v).PosSemidef := by
  rw [gram,real_smul_matrix]
  exact (posSemidef_self_mul_conjTranspose _).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by unfold correction; positivity)))

omit [DecidableEq A] in
lemma denom_pos (ht : 0 < t) (v : Code A t) : 0 < denom v := by
  have hd := Fintype.card_pos (α:=A)
  exact add_pos_of_nonneg_of_pos (mass_nonneg _) (by unfold correction; positivity)

lemma state_density (ht : 0 < t) (v : Code A t) : state v ∈ densities A := by
  have h := denom_pos ht v
  have hh : (gram v).trace = (denom v:ℂ) := by
    simp [gram,denom,Matrix.trace_add,Matrix.trace_smul,mass_trace,Complex.real_smul]
  rw [state,real_smul_matrix]
  refine ⟨(gram_psd v).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr h.le)),?_⟩
  rw [Matrix.trace_smul,hh,smul_eq_mul,Complex.ofReal_inv,inv_mul_cancel₀]
  exact_mod_cast h.ne'

lemma weight_bounds (ht : 0 < t) : 0 < weight t ∧ weight t < 1 := by
  have hh : (0:ℝ) < t := by exact_mod_cast ht
  exact ⟨by unfold weight; positivity,pow_lt_one₀ (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (by decide)⟩

omit [DecidableEq A] in
lemma denom_bound (ht : 0 < t) (v : Code A t)
    (h : mass (decode v) ≤ (scale (Fintype.card A) t:ℝ)^2) :
    (t:ℝ)*denom v ≤ (t+1:ℝ)*(scale (Fintype.card A) t:ℝ)^2 := by
  let d := Fintype.card A
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=A))
  have he : (t:ℝ) * (correction A t * Fintype.card A) ≤ (scale d t:ℝ)^2 := by
    unfold correction scale
    change (t:ℝ)*((t*(2*(d:ℝ)^2))*d) ≤ (↑(2*t*d^2:ℕ):ℝ)^2
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)^2 * d^3 by positivity) (show 0 ≤ 2*(d:ℝ)-1 by linarith)]
  unfold denom
  rw [mul_add,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) he

theorem dominates (ht : 0 < t) (ρ : Matrix A A ℂ) (hp : ρ ∈ densities A) :
    ∃ v : Code A t, weight t • ρ ≤ state v := by
  obtain ⟨φ,hφ⟩ := hasPurification ρ hp.1
  let T := φᵀ
  have hh : T*Tᴴ = ρ := hφ
  have hm : mass T = 1 := by
    apply Complex.ofReal_injective
    rw [← mass_trace,hh,hp.2,Complex.ofReal_one]
  let m : ℝ := scale (Fintype.card A) t
  have hd := Fintype.card_pos (α:=A)
  have mp : 0 < m := by unfold m scale; positivity
  obtain ⟨v,hv,hw⟩ := rounded t T hm
  let W := m • T - decode v
  have he : (t:ℝ) • ((decode v + W)*(decode v + W)ᴴ) ≤ (t+1:ℝ) • gram v := by
    refine (completion _ _ _).trans (scale_le ?_ (by positivity))
    unfold gram correction
    rw [mul_smul]
    exact add_le_add le_rfl (scale_le (trace_bound W _ hw) (Nat.cast_nonneg t))
  have he' : ((t:ℝ)*m^2) • ρ ≤ (t+1:ℝ) • gram v := by
    rw [show decode v + W = m • T by unfold W; abel,
      Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,hh,
      smul_smul,smul_smul,mul_assoc,← sq] at he
    exact he
  have hv' : (t:ℝ)*denom v ≤ (t+1:ℝ)*m^2 := denom_bound ht v hv
  let c := (t:ℝ)/((t+1:ℝ)^2*m^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have he'' := scale_le he' hc
  rw [smul_smul,smul_smul,show c*((t:ℝ)*m^2) = weight t by unfold c weight; field_simp] at he''
  refine ⟨v,he''.trans (factor_le _ (gram_psd v) ?_)⟩
  rw [← one_div]
  unfold c
  field_simp [denom_pos ht v]
  nlinarith [mul_le_mul_of_nonneg_left hv' (by positivity : (0:ℝ) ≤ t+1)]

theorem mix (ht : 0 < t) (ρ : Matrix A A ℂ) (hp : ρ ∈ densities A) :
    ∃ (v : Code A t) (σ : Matrix A A ℂ), σ ∈ densities A ∧
      state v = weight t • ρ + (1-weight t) • σ := by
  obtain ⟨v,hv⟩ := dominates ht ρ hp
  let b := 1-weight t
  have hb : 0 < b := sub_pos.mpr (weight_bounds ht).2
  let M := state v - weight t • ρ
  have hm : M.PosSemidef := hv
  have hh : M.trace = (b:ℂ) := by
    simp [M,b,Matrix.trace_sub,Matrix.trace_smul,hp.2,(state_density ht v).2,Complex.real_smul]
  refine ⟨v,b⁻¹ • M,⟨?_,?_⟩,?_⟩
  · rw [real_smul_matrix]
    exact hm.smul (Complex.zero_le_real.mpr (by positivity))
  · rw [Matrix.trace_smul,hh,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀]
    exact_mod_cast hb.ne'
  · change state v = weight t • ρ + b • b⁻¹ • M
    rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
    unfold M
    abel

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

end

/-! # Computable entropy by traces of matrix polynomials
The spectral remainder is uniform down to the zero eigenvalue. -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

def term (x : ℝ) (j : ℕ) := (1-x)^(j+1)/((j:ℝ)+1)

lemma scalar_error {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    |negPLogP x - x * (∑ j ∈ Finset.range k, term x j) / Real.log 2| ≤ 2 / ((k:ℝ)+1) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [negPLogP]
    positivity
  have hz := sub_nonneg.mpr hx'
  have hu : 1-x < 1 := by linarith
  have hs : HasSum (term x) (-Real.log x) := by
    unfold term
    simpa only [sub_sub_cancel] using
      Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hz).trans_lt hu)
  have ht := (hasSum_nat_add_iff' k).mpr hs
  have hg := (hasSum_geometric_of_lt_one hz hu).mul_right (((k:ℝ)+1)⁻¹)
  have hb := hasSum_le (fun j => show term x (j+k) ≤ (1-x)^j * ((k:ℝ)+1)⁻¹ from by
    rw [term,← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hz hu.le (by omega))
      (by positivity) (by push_cast; linarith)) ht hg
  rw [sub_sub_cancel] at hb
  have hn := hasSum_le (fun j => show 0 ≤ term x (j+k) from by unfold term; positivity)
    hasSum_zero ht
  let R := -Real.log x - ∑ j ∈ Finset.range k, term x j
  have hm : x * R ≤ ((k:ℝ)+1)⁻¹ :=
    (mul_le_mul_of_nonneg_left hb h.le).trans (by rw [← mul_assoc,mul_inv_cancel₀ h.ne',one_mul])
  have hl : 1/2 ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    linarith
  have he : negPLogP x - x * (∑ j ∈ Finset.range k, term x j) / Real.log 2 =
      x*R / Real.log 2 := by
    simp [negPLogP,not_le.mpr h,log2,R]
    ring
  rw [he,abs_of_nonneg (div_nonneg (mul_nonneg h.le hn) (by linarith)),
    div_le_iff₀ (by linarith : 0 < Real.log 2)]
  refine hm.trans ?_
  field_simp
  linarith

variable {A : Type} [Fintype A] [DecidableEq A]

def partialEntropy (M : Matrix A A ℂ) (k : ℕ) :=
  (∑ j ∈ Finset.range k, (((1-M)^(j+1)*M).trace.re) / ((j:ℝ)+1)) / Real.log 2

lemma moment (M : Matrix A A ℂ) (h : M.IsHermitian) (k : ℕ) :
    ((1-M)^k*M).trace.re = ∑ i, (1-h.eigenvalues i)^k * h.eigenvalues i := by
  let x := h.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (x i : ℂ))
  have he : M = U D := h.spectral_theorem
  have hr : 1-M = U (1 - D) := by rw [map_sub,map_one,← he]
  conv_lhs => rw [hr,he,← map_pow,← map_mul]
  unfold U D
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    Unitary.coe_star_mul_self,Matrix.one_mul,← Matrix.diagonal_one,Matrix.diagonal_sub,
    Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((1 - (x i : ℂ))^k * (x i : ℂ)).re = _
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem partial_error (M : Matrix A A ℂ) (h : M ∈ densities A) (k : ℕ) :
    |entropy M - partialEntropy M k| ≤ 2*Fintype.card A / ((k:ℝ)+1) := by
  let u := h.1.isHermitian
  let x := u.eigenvalues
  have hx : ∑ i, x i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one,← h.2]
    exact u.trace_eq_sum_eigenvalues.symm
  have hb (i : A) : x i ≤ 1 :=
    (Finset.single_le_sum (fun i _ => h.1.eigenvalues_nonneg i) (Finset.mem_univ i)).trans hx.le
  have he : partialEntropy M k =
      ∑ i, x i * (∑ j ∈ Finset.range k, term (x i) j) / Real.log 2 := by
    simp only [partialEntropy,moment M u,Finset.sum_div,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [x,term]
    ring
  rw [entropy_spectrum M u x u.charpoly_eq,he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => scalar_error (h.1.eigenvalues_nonneg i) (hb i) k)).trans ?_
  simp [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

end

/-! # Rational evaluation of one grid point
The only numerical queries concern finite arithmetic expressions in
channel entries, square roots of nonnegative rationals and log 2. -/
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

variable {A D B E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {t : ℕ}

noncomputable def raw (v : Code A t) : Matrix (A ⊕ A) A ℂ :=
  Matrix.of fun r a => Sum.elim (fun i => decode v a i)
    (fun i => if a = i then (Real.sqrt (correction A t) : ℂ) else 0) r

noncomputable def amp (v : Code A t) :=
  (Real.sqrt (denom v)⁻¹:ℝ) • raw v

lemma raw_reduced (v : Code A t) : reduced (raw v) = gram v := by
  have hc : 0 ≤ correction A t := by unfold correction; positivity
  ext a b
  rw [reduced,Matrix.mul_apply,Fintype.sum_sum_type]
  by_cases h : a = b
  · subst b
    simp [raw,Function.swap,gram,Matrix.mul_apply,ite_mul,Complex.real_smul,← Complex.ofReal_mul,
      Real.mul_self_sqrt hc]
  · simp [raw,Function.swap,gram,Matrix.mul_apply,ite_mul,h,Ne.symm h]

lemma amp_reduced (ht : 0 < t) (v : Code A t) : reduced (amp v) = state v := by
  have he : reduced (raw v) = gram v := raw_reduced v
  unfold reduced at he
  rw [amp,reduced,Matrix.transpose_smul,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (by
      exact inv_nonneg.mpr (denom_pos ht v).le),he,state]

lemma amp_norm (ht : 0 < t) (v : Code A t) :
    (amp v * (amp v)ᴴ).trace = 1 := by
  rw [← reduced_trace,amp_reduced ht]
  exact (state_density ht v).2

abbrev Answers := (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)
abbrev RTriple := ℚ × ℚ × ℚ

def output (x : Answers) : RTriple :=
  (max 0 (x.1.1-x.1.2),max 0 (x.2.1.1-x.2.1.2),max 0 (x.2.2.1-x.2.2.2))

noncomputable def cast (x : RTriple) : RateTriple := (x.1,x.2.1,x.2.2)

def query (M : Matrix B B ℂ) (t : ℕ) (q : ℚ) : Prop :=
  |partialEntropy M (2*Fintype.card B*t) - (q:ℝ)| ≤ 1/(t:ℝ)

def pairQuery {I : Type} [Fintype I] (U : I → Matrix B E ℂ)
    (ρ : Matrix I I ℂ) (t : ℕ) (q : ℚ × ℚ) : Prop :=
  query (through (imageUnits U) ρ) t q.1 ∧ query (through (compUnits U) ρ) t q.2

def Valid (V : A × D → Matrix B E ℂ) (x : Code A t) (y : Code D t) (a : Answers) : Prop :=
  pairQuery (fixSender (reversed V) (amp y)) (state x) t a.1 ∧
  pairQuery (fixSender V (amp x)) (state y) t a.2.1 ∧
  pairQuery V (state x ⊗ₖ state y) t a.2.2

lemma query_error (M : Matrix B B ℂ) (hm : M ∈ densities B) (ht : 0 < t)
    (q : ℚ) (h : query M t q) : |entropy M - q| ≤ 2/(t:ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have he := partial_error M hm (2*Fintype.card B*t)
  have hh : 2 * (Fintype.card B:ℝ) / ((↑(2*Fintype.card B*t):ℝ)+1) ≤ 1/(t:ℝ) := by
    push_cast
    field_simp
    linarith
  exact (abs_sub_le _ _ _).trans ((add_le_add (he.trans hh) h).trans (by right;ring))

lemma pair_error {I : Type} [Fintype I] [DecidableEq I] (U : I → Matrix B E ℂ)
    (hu : Isometry U) (ρ : Matrix I I ℂ) (hp : ρ ∈ densities I)
    (hn : 0 ≤ ci U ρ) (ht : 0 < t) (q : ℚ × ℚ) (h : pairQuery U ρ t q) :
    |ci U ρ - (↑(max 0 (q.1-q.2)):ℝ)| ≤ 4/(t:ℝ) := by
  have hc : through (compUnits U) ρ ∈ densities E := by
    rw [flip_image]
    exact output_density _ (complementary_iso _ hu) _ hp
  have h1 := abs_le.mp (query_error _ (output_density U hu ρ hp) ht _ h.1)
  have h2 := abs_le.mp (query_error _ hc ht _ h.2)
  have hh : 4/(t:ℝ) = 2/t+2/t := by ring
  unfold ci at hn ⊢
  push_cast
  rw [abs_le]
  rcases le_total 0 ((q.1:ℝ)-q.2) with he|he
  · rw [max_eq_right he]; constructor <;> linarith
  · rw [max_eq_left he]; constructor <;> linarith [show (0:ℝ) ≤ 4/t by positivity]

def Near (x y : RateTriple) (r : ℝ) :=
  |x.1-y.1| ≤ r ∧ |x.2.1-y.2.1| ≤ r ∧ |x.2.2-y.2.2| ≤ r

lemma eval (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ht : 0 < t) (x : Code A t) (y : Code D t)
    (hn : RateTriple.Nonneg (matrixTriple V (state x) (state y)))
    (a : Answers) (ha : Valid V x y a) :
    Near (matrixTriple V (state x) (state y)) (cast (output a)) (4/(t:ℝ)) := by
  have hp := state_density ht x
  have hq := state_density ht y
  unfold RateTriple.Nonneg matrixTriple at hn
  unfold matrixTriple
  rw [individual_eq _ (amp y) _ _ (amp_reduced ht y) hp.1,
    individual_eq _ (amp x) _ _ (amp_reduced ht x) hq.1,sumCut_eq_ci _ _ _ hp.1] at hn ⊢
  exact ⟨pair_error _ (fixSender_isometry _ (reversed_isometry V hv) _ (amp_norm ht y))
      _ hp hn.1 ht _ ha.1,
    pair_error _ (fixSender_isometry _ hv _ (amp_norm ht x)) _ hq hn.2.1 ht _ ha.2.1,
    pair_error V hv _ (product_density _ _ hp hq) hn.2.2 ht _ ha.2.2⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

/-! # One-sided net of triples and explicit precision choice -/
open Matrix Finset Set
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

variable {A D B E G : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] {t : ℕ}

lemma entropy_dim (M : Matrix B B ℂ) (hp : M ∈ densities B) :
    |entropy M| ≤ 2 * Fintype.card B := by
  simpa [partialEntropy] using partial_error M hp 0

lemma ci_dim {I : Type} [Fintype I] [DecidableEq I] (U : I → Matrix B E ℂ)
    (hu : Isometry U) (ρ : Matrix I I ℂ) (hp : ρ ∈ densities I) :
    ci U ρ ≤ 2 * Fintype.card B + 2 * Fintype.card E := by
  have hc : through (compUnits U) ρ ∈ densities E := by
    rw [flip_image]
    exact output_density _ (complementary_iso _ hu) _ hp
  unfold ci
  linarith [(abs_le.mp (entropy_dim _ hc)).1,
    (abs_le.mp (entropy_dim _ (output_density U hu _ hp))).2]

def budget (A D B E : Type) [Fintype A] [Fintype D] [Fintype B] [Fintype E] :=
  2*(Fintype.card A+Fintype.card D+1)*Fintype.card B + 2*Fintype.card E

noncomputable def allThree (r : ℝ) : RateTriple := (r,r,r)

lemma bounded (V : A × D → Matrix B E ℂ) (hv : Isometry V)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hp : ρ ∈ densities A) (hq : σ ∈ densities D) :
    matrixTriple V ρ σ ≤ allThree (budget A D B E) := by
  have fixed {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (U : X × Y → Matrix B E ℂ) (hu : Isometry U)
      (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) (hm : M ∈ densities X) (hn : N ∈ densities Y) :
      individual U M N ≤ 2*((Fintype.card X:ℝ)*Fintype.card B) + 2*Fintype.card E := by
    have ht : (purification M * (purification M)ᴴ).trace = 1 := by
      rw [← reduced_trace,reduced_purification _ hm.1,hm.2]
    simpa [individual] using ci_dim _ (fixSender_isometry U hu (purification M) ht) _ hn
  have h1 := fixed _ (reversed_isometry V hv) σ ρ hq hp
  have h2 := fixed _ hv ρ σ hp hq
  have h3 := ci_dim V hv _ (product_density _ _ hp hq)
  rw [matrixTriple,sumCut_eq_ci _ _ _ hp.1]
  unfold allThree budget
  push_cast
  exact ⟨by nlinarith [show 0 ≤ (Fintype.card A:ℝ)*Fintype.card B by positivity],
    by nlinarith [show 0 ≤ (Fintype.card D:ℝ)*Fintype.card B by positivity],
    by nlinarith [show 0 ≤ (Fintype.card A:ℝ)*Fintype.card B by positivity,
      show 0 ≤ (Fintype.card D:ℝ)*Fintype.card B by positivity]⟩

lemma weight_loss (ht : 0 < t) {x y z L : ℝ} (hu : x ≤ L) (hp : 0 ≤ x)
    (hc : weight t * (weight t * x) ≤ y) (he : |y-z| ≤ 4/(t:ℝ)) :
    x ≤ z + (4*L+4)/(t:ℝ) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  let a := (t:ℝ)/(t+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hd : 1-a ≤ 1/(t:ℝ) := by unfold a; field_simp; linarith
  have hw : 1-weight t ≤ 2/(t:ℝ) := by
    change 1-a^2 ≤ _
    nlinarith [sq_nonneg (1-a),show 2/(t:ℝ) = 2*(1/t) by ring]
  have hw' : 1-weight t * weight t ≤ 4/(t:ℝ) := by
    nlinarith [sq_nonneg (1-weight t),show 4/(t:ℝ) = 2*(2/t) by ring]
  rw [add_div,mul_div_right_comm]
  nlinarith [mul_le_mul_of_nonneg_right hw' hp,
    mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 4/t),(abs_le.mp he).2]

lemma select (conc : ConditionalConcavity) (V : A × D → Matrix B E ℂ)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ht : 0 < t) (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ)
    (hp : ρ ∈ densities A) (hq : σ ∈ densities D) :
    ∃ (v : Code A t) (w : Code D t),
      weight t • (weight t • matrixTriple V ρ σ) ≤ matrixTriple V (state v) (state w) := by
  obtain ⟨v,M,hm,he⟩ := mix ht ρ hp
  obtain ⟨w,N,hn,hf⟩ := mix ht σ hq
  have h := (weight_bounds ht).1.le
  have h' := sub_nonneg.mpr (weight_bounds ht).2.le
  have h1 := (matrix_concave_left conc _ _ hv hl hd _ hq).2 hp hm h h' (by ring)
  have h2 := (matrix_concave_right conc _ _ hv hl hd _ (state_density ht v)).2 hq hn h h' (by ring)
  rw [← he] at h1
  rw [← hf] at h2
  have u : 0 ≤ matrixTriple V M σ := matrix_nonneg conc V L hv hl hd _ _ hm hq
  have z : 0 ≤ matrixTriple V (state v) N :=
    matrix_nonneg conc V L hv hl hd _ _ (state_density ht v) hn
  exact ⟨v,w,(smul_le_smul_of_nonneg_left
    ((le_add_of_nonneg_right (smul_nonneg h' u)).trans h1) h).trans
      ((le_add_of_nonneg_right (smul_nonneg h' z)).trans h2)⟩

lemma states (V : A × D → Matrix B E ℂ) (hv : Isometry V) :
    (system V hv).T1 = {x | ∃ ρ ∈ densities A, ∃ σ ∈ densities D, x = matrixTriple V ρ σ} := by
  ext x
  constructor
  · rintro ⟨a,b,rfl⟩
    change Block A 1 at a
    change Block D 1 at b
    exact ⟨_,slot_density 0 _ a.property,_,slot_density 0 _ b.property,block_one V hv a b⟩
  · rintro ⟨ρ,hp,σ,hq,rfl⟩
    refine ⟨oneUseState ρ hp,oneUseState σ hq,?_⟩
    change _ = blockTriple V 1 (oneUseState _ hp) (oneUseState _ hq)
    rw [block_one V hv]
    unfold oneUseState
    dsimp only
    rw [slot_tensor_density _ _ (fun _ => hp),slot_tensor_density _ _ (fun _ => hq)]

def polytope (ask : Code A t → Code D t → Answers) : Finset RTriple :=
  Finset.univ.image fun p : Code A t × Code D t => output (ask p.1 p.2)

noncomputable def triples (P : Finset RTriple) : Set RateTriple := cast '' (P : Set RTriple)

omit [Nonempty A] [Nonempty D] in
lemma triples_iff (ask : Code A t → Code D t → Answers) (τ : RateTriple) :
    τ ∈ triples (polytope ask) ↔ ∃ v w, τ = cast (output (ask v w)) := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩,rfl⟩

def Covers (S T : Set RateTriple) (r : ℝ) :=
  ∀ x ∈ S, ∃ y ∈ T, x ≤ y + allThree r

noncomputable def loss (A D B E : Type) [Fintype A] [Fintype D] [Fintype B] [Fintype E] (t : ℕ) :=
  (4*(budget A D B E:ℝ)+4)/(t:ℝ)

theorem covers (conc : ConditionalConcavity) (V : A × D → Matrix B E ℂ)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (ht : 0 < t) (ask : Code A t → Code D t → Answers)
    (ha : ∀ v w, Valid V v w (ask v w)) :
    Covers (system V hv).T1 (triples (polytope ask)) (loss A D B E t) ∧
    Covers (triples (polytope ask)) (system V hv).T1 (loss A D B E t) := by
  rw [states V hv]
  constructor
  · rintro _ ⟨ρ,hp,σ,hq,rfl⟩
    obtain ⟨v,w,hh⟩ := select conc V L hv hl hd ht ρ σ hp hq
    refine ⟨_,(triples_iff ask _).mpr ⟨v,w,rfl⟩,?_⟩
    have hu := bounded V hv _ _ hp hq
    have hn := matrix_nonneg conc V L hv hl hd _ _ hp hq
    have he := eval V hv ht v w (matrix_nonneg conc V L hv hl hd _ _
      (state_density ht v) (state_density ht w)) _ (ha v w)
    exact ⟨weight_loss ht hu.1 hn.1 hh.1 he.1,
      weight_loss ht hu.2.1 hn.2.1 hh.2.1 he.2.1,
      weight_loss ht hu.2.2 hn.2.2 hh.2.2 he.2.2⟩
  · intro x hx
    obtain ⟨v,w,rfl⟩ := (triples_iff ask x).mp hx
    refine ⟨_,⟨_,state_density ht v,_,state_density ht w,rfl⟩,?_⟩
    have he := eval V hv ht v w (matrix_nonneg conc V L hv hl hd _ _
      (state_density ht v) (state_density ht w)) _ (ha v w)
    have hh : 4/(t:ℝ) ≤ loss A D B E t :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hh' {a b : ℝ} (h : |a-b| ≤ 4/(t:ℝ)) : b ≤ a + loss A D B E t := by
      linarith [(abs_le.mp h).1]
    exact ⟨hh' he.1,hh' he.2.1,hh' he.2.2⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

/-! # Explicit approximation by the projection of a rational polytope
All loops are finite. A query asks only for a prescribed absolute error
on a real arithmetic expression, never for an entropy or an input net. -/
open Finset Set
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

lemma Covers.hull {S T : Set RateTriple} {r : ℝ} (h : Covers S T r) :
    Covers (convexHull ℝ S) (convexHull ℝ T) r := by
  let U := {x : RateTriple | ∃ y ∈ convexHull ℝ T, x ≤ y + allThree r}
  have hs : S ⊆ U := by
    intro x hx
    obtain ⟨y,hy,hh⟩ := h x hx
    exact ⟨y,subset_convexHull ℝ _ hy,hh⟩
  have hc : Convex ℝ U := by
    rintro x ⟨z,hz,hx⟩ y ⟨w,hw,hy⟩ a b ha hb hab
    refine ⟨_,convex_convexHull ℝ T hz hw ha hb hab,?_⟩
    refine (add_le_add (smul_le_smul_of_nonneg_left hx ha)
      (smul_le_smul_of_nonneg_left hy hb)).trans ?_
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
  exact fun _ hx => convexHull_min hs hc hx

def Close (S T : Set (ℝ × ℝ)) (ε : ℝ) : Prop :=
  ∀ q ∈ S, ∃ p ∈ T, Real.sqrt ((q.1-p.1)^2+(q.2-p.2)^2) ≤ ε

lemma Covers.close {S T : Set RateTriple} {r ε : ℝ} (h : Covers S T r)
    (hr : 0 ≤ r) (he : Real.sqrt 2 * r ≤ ε) (ht : ∀ y ∈ T, RateTriple.Nonneg y) :
    Close (QTSRegion S) (QTSRegion T) ε := by
  intro q hq
  obtain ⟨x,hx,hp⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨y,hy,hh⟩ := h.hull _ hx
  have hn : convexHull ℝ T ⊆ {u : RateTriple | 0 ≤ u} :=
    convexHull_min (fun y h => ht y h) (convex_Ici _)
  have hq' : q ∈ pentagon (y + allThree r) := pentagon_mono ⟨hh.1,hh.2.1,hh.2.2⟩ hp
  obtain ⟨hm,hd⟩ := pentagon_perturb hr hq' (show RateTriple.Nonneg y from hn hy)
    (by simp [allThree,abs_of_nonneg hr]) (by simp [allThree,abs_of_nonneg hr])
    (by simp [allThree,abs_of_nonneg hr])
  exact ⟨_,Set.mem_iUnion₂.mpr ⟨y,hy,hm⟩,hd.trans he⟩

variable {A D B E G : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

def precision (A D B E : Type) [Fintype A] [Fintype D] [Fintype B] [Fintype E] (n : ℕ) :=
  2*(4*budget A D B E+4)*n

theorem approximation (conc : ConditionalConcavity) (V : A × D → Matrix B E ℂ)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (n : ℕ) (hn : 0 < n)
    (ask : Code A (precision A D B E n) → Code D (precision A D B E n) → Answers)
    (ha : ∀ v w, Valid V v w (ask v w)) :
    let S := (system V hv).QTS
    let T := QTSRegion (triples (polytope ask))
    Close S T (1/(n:ℝ)) ∧ Close T S (1/(n:ℝ)) := by
  intro S T
  have ht : 0 < precision A D B E n := by unfold precision; positivity
  have hr : 0 ≤ loss A D B E (precision A D B E n) := by unfold loss; positivity
  have he : Real.sqrt 2 * loss A D B E (precision A D B E n) ≤ 1/(n:ℝ) := by
    have h2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    refine (mul_le_mul_of_nonneg_right h2 hr).trans ?_
    unfold loss precision
    push_cast
    exact le_of_eq (by field_simp)
  obtain ⟨f,g⟩ := covers conc V L hv hl hd ht ask ha
  refine ⟨f.close hr he ?_,g.close hr he ?_⟩
  · intro x hx
    obtain ⟨v,w,rfl⟩ := (triples_iff ask x).mp hx
    unfold RateTriple.Nonneg cast output
    simp
  · rw [states V hv]
    rintro _ ⟨ρ,hp,σ,hq,rfl⟩
    exact matrix_nonneg conc V L hv hl hd ρ σ hp hq

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid
