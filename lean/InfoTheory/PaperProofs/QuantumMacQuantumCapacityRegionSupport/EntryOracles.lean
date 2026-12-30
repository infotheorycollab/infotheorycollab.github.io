import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.EffectivePolytope

/-! # Arbitrary-precision evaluation from entry oracles

A name returns two rationals within reciprocal-integer absolute error.
The arithmetic operations below specify the precision for every call,
even when intermediate values are large. -/
section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

abbrev Pair := ℚ × ℚ
noncomputable def val (p : Pair) : ℂ := ⟨p.1,p.2⟩

structure Name (x : ℂ) where
  get : ℕ → Pair
  ok : ∀ n : ℕ, 0 < n → ‖x - val (get n)‖ ≤ 1/(n:ℝ)

def product (a b : Pair) : Pair := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

lemma val_product (a b : Pair) : val (product a b) = val a * val b := by
  apply Complex.ext <;> simp [val,product]

lemma val_sub (a b : Pair) : val (a - b) = val a - val b := by
  apply Complex.ext <;> simp [val]

def radius (p : Pair) := ⌈|p.1|+|p.2|⌉₊ + 2

lemma radius_bound (p : Pair) : ‖val p‖ + 2 ≤ radius p := by
  have h := Nat.le_ceil (|p.1|+|p.2|)
  have hh : |(p.1:ℝ)|+|(p.2:ℝ)| ≤ (↑⌈|p.1|+|p.2|⌉₊:ℝ) := by exact_mod_cast h
  unfold radius
  push_cast
  exact add_le_add (Complex.norm_le_abs_re_add_abs_im _ |>.trans hh) le_rfl

namespace Name
variable {x y : ℂ}

@[macro_inline] def transport (X : Name x) (h : x = y) : Name y := ⟨X.get,by rw [← h]; exact X.ok⟩

@[macro_inline] def exactPair (p : Pair) : Name (val p) := ⟨fun _ => p,by
  intro n _
  simp
  ⟩

def rat (p : ℚ) : Name (p:ℂ) := (exactPair (p,0)).transport (by apply Complex.ext <;> simp [val])

def zero : Name 0 := (rat 0).transport (by simp)
def one : Name 1 := (rat 1).transport (by simp)

lemma size (X : Name x) : ‖x‖ + 1 ≤ radius (X.get 1) := by
  have h := X.ok 1 (by decide)
  norm_num at h
  linarith [norm_sub_norm_le x (val (X.get 1)),radius_bound (X.get 1)]

@[macro_inline] def sub (X : Name x) (Y : Name y) : Name (x-y) where
  get n := X.get (2*n) - Y.get (2*n)
  ok n hn := by
    rw [val_sub,sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (X.ok _ (by positivity))
      (Y.ok _ (by positivity))).trans ?_)
    push_cast
    exact le_of_eq (by field_simp; ring)

@[macro_inline] def conj (X : Name x) : Name (star x) where
  get n := ((X.get n).1,-(X.get n).2)
  ok n hn := by
    rw [show val ((X.get n).1,-(X.get n).2) = star (val (X.get n)) by apply Complex.ext <;> simp [val],
      ← star_sub,norm_star]
    exact X.ok n hn

@[macro_inline] def mul (X : Name x) (Y : Name y) : Name (x*y) where
  get n :=
    let k := (radius (X.get 1)+radius (Y.get 1))*n
    product (X.get k) (Y.get k)
  ok n hn := by
    let r := radius (X.get 1)+radius (Y.get 1)
    let k := r*n
    have hr : 0 < r := by unfold r radius; omega
    have hk : 0 < k := Nat.mul_pos hr hn
    let a := val (X.get k)
    let b := val (Y.get k)
    have ha : ‖a‖ ≤ radius (X.get 1) := by
      have he : 1/(k:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      have hd : ‖a-x‖ ≤ 1 := by rw [norm_sub_rev]; exact (X.ok k hk).trans he
      linarith [norm_sub_norm_le a x,X.size]
    have hb : ‖y‖ ≤ radius (Y.get 1) := by linarith [Y.size]
    change ‖x*y - val (product (X.get k) (Y.get k))‖ ≤ _
    rw [val_product]
    change ‖x*y-a*b‖ ≤ _
    rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (X.ok k hk) hb (norm_nonneg _) (by positivity))
      (mul_le_mul ha (Y.ok k hk) (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_comm (1/(k:ℝ))]
    have hsum : (radius (X.get 1):ℝ)+radius (Y.get 1) = r := by simp [r]
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,← add_div,add_comm,hsum]
    dsimp only [k]
    push_cast
    exact le_of_eq (by field_simp)

@[macro_inline] def sum {I : Type} (s : Finset I) (f : I → ℂ) (X : ∀ i, Name (f i)) :
    Name (∑ i ∈ s, f i) where
  get n := ∑ i ∈ s, (X i).get ((s.card+1)*n)
  ok n hn := by
    have he : val (∑ i ∈ s, (X i).get ((s.card+1)*n)) =
        ∑ i ∈ s, val ((X i).get ((s.card+1)*n)) := by
      apply Complex.ext <;> simp [val,Complex.re_sum,Complex.im_sum,Prod.fst_sum,Prod.snd_sum]
    rw [he,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (X i).ok _ (by positivity)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    push_cast
    field_simp
    linarith

end Name

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

end

/-! # Finite matrix evaluation and entropy queries -/
section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

variable {A D B E R : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

abbrev Entries (T : Matrix A D ℂ) := ∀ i j, Name (T i j)
abbrev Source (V : A → Matrix B E ℂ) := ∀ a, Entries (V a)

@[macro_inline] def matrixMul {T : Matrix A D ℂ} {U : Matrix D B ℂ}
    (ht : Entries T) (hu : Entries U) : Entries (T*U) :=
  fun i j => Name.sum Finset.univ (fun k => T i k * U k j)
    (fun k => (ht i k).mul (hu k j))

@[macro_inline] def adjoint {T : Matrix A D ℂ} (ht : Entries T) : Entries Tᴴ :=
  fun i j => (ht j i).conj

def identityEntries (A : Type) [DecidableEq A] : Entries (1 : Matrix A A ℂ) :=
  fun i j => if h : i = j then Name.one.transport (by simp [h,Matrix.one_apply])
    else Name.zero.transport (by simp [h])

def matrixPowerSpec {T : Matrix A A ℂ} (ht : Entries T) : (n : ℕ) → Entries (T^n)
  | 0 => fun i j => (identityEntries A i j).transport (by rw [pow_zero])
  | n+1 => fun i j => (matrixMul (matrixPowerSpec ht n) ht i j).transport (by rw [pow_succ])

abbrev RawName := ℕ → Pair

def rawProduct (X Y : RawName) : RawName := fun n =>
  let k := (radius (X 1) + radius (Y 1)) * n
  product (X k) (Y k)

def rawPower (T : A → A → RawName) : ℕ → A → A → RawName
  | 0 => fun i j => if i = j then fun _ => (1,0) else fun _ => (0,0)
  | n+1 => fun i j m =>
    ∑ k, rawProduct (rawPower T n i k) (T k j) ((Fintype.card A + 1) * m)

lemma rawPower_eq {T : Matrix A A ℂ} (ht : Entries T) (n : ℕ) (i j : A) :
    rawPower (fun u v => (ht u v).get) n i j = (matrixPowerSpec ht n i j).get := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · simp only [rawPower,hij,ite_true,matrixPowerSpec,identityEntries,dite_eq_left]
      rfl
    · simp only [rawPower,hij,ite_false,matrixPowerSpec,identityEntries]
      rfl
  | succ n ih =>
    funext m
    rw [rawPower,matrixPowerSpec]
    change _ = ∑ k, rawProduct (matrixPowerSpec ht n i k).get (ht k j).get
      ((Fintype.card A + 1) * m)
    simp_rw [ih]

@[macro_inline] def matrixPower {T : Matrix A A ℂ} (ht : Entries T) (n : ℕ) : Entries (T^n) :=
  fun i j => ⟨rawPower (fun u v => (ht u v).get) n i j,by
    rw [rawPower_eq ht n i j]
    exact (matrixPowerSpec ht n i j).ok⟩

@[macro_inline] def throughEntries {K : D → D → Matrix B B ℂ} {ρ : Matrix D D ℂ}
    (hk : ∀ x y, Entries (K x y)) (hp : Entries ρ) : Entries (through K ρ) :=
  fun i j => (Name.sum Finset.univ (fun x => ∑ y, ρ x y * K x y i j)
    (fun x => Name.sum Finset.univ (fun y => ρ x y * K x y i j)
      (fun y => (hp x y).mul (hk x y i j)))).transport (by
        simp [through_apply,Matrix.sum_apply])

@[macro_inline] def fixed {V : A × D → Matrix B E ℂ} {φ : Matrix R A ℂ} (hv : Source V) (hp : Entries φ) :
    Source (fixSender V φ) :=
  fun x i j => (Name.sum Finset.univ (fun a => φ i.1 a * V (a,x) i.2 j)
    (fun a => (hp i.1 a).mul (hv (a,x) i.2 j))).transport (by
      simp [fixSender,Matrix.sum_apply])

def constantLog := Name (((Real.log 2)⁻¹:ℝ):ℂ)

@[macro_inline] def momentName {M : Matrix B B ℂ} (h : Entries M) (j : ℕ) :
    Name (((1-M)^(j+1)*M).trace) :=
  let Y : Entries (1-M) := fun i k => (identityEntries B i k).sub (h i k)
  Name.sum Finset.univ (fun i => ((1-M)^(j+1)*M) i i)
    (fun i => matrixMul (matrixPower Y (j+1)) h i i)

@[macro_inline] def traceName {M : Matrix B B ℂ} (h : Entries M) (k : ℕ) (c : constantLog) :
    Name ((∑ j ∈ Finset.range k, ((1-M)^(j+1)*M).trace * (↑(((j:ℚ)+1)⁻¹):ℂ)) *
      ((Real.log 2)⁻¹:ℝ)) :=
  (Name.sum (Finset.range k) _
    (fun j => (momentName h j).mul (Name.rat ((j:ℚ)+1)⁻¹))).mul c

@[macro_inline] def read {M : Matrix B B ℂ} (h : Entries M) (t : ℕ) (c : constantLog) :=
  ((traceName h (2*Fintype.card B*t) c).get t).1

lemma read_ok {M : Matrix B B ℂ} (h : Entries M) (t : ℕ) (ht : 0 < t) (c : constantLog) :
    query M t (read h t c) := by
  let k := 2*Fintype.card B*t
  have hh := (traceName h k c).ok t ht
  have he := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at he
  have hx : (∑ j ∈ Finset.range k, ((1-M)^(j+1)*M).trace * (↑(((j:ℚ)+1)⁻¹):ℂ)) *
      ((Real.log 2)⁻¹:ℝ) =
      (∑ j ∈ Finset.range k, ((1-M)^(j+1)*M).trace * (↑(((j:ℝ)+1)⁻¹):ℂ)) *
      ((Real.log 2)⁻¹:ℝ) := by push_cast; rfl
  unfold query read
  change |partialEntropy M k - (((traceName h k c).get t).1:ℝ)| ≤ _
  generalize (traceName h k c).get t = z at he ⊢
  rw [hx,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,
    Complex.re_sum] at he
  simp only [Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re,
    ← div_eq_mul_inv] at he
  exact he

@[macro_inline] def readPair {V : D → Matrix B E ℂ} {ρ : Matrix D D ℂ} (hv : Source V) (hp : Entries ρ)
    (t : ℕ) (c : constantLog) :=
  (read (throughEntries (K:=imageUnits V) (fun x y => matrixMul (hv x) (adjoint (hv y))) hp) t c,
   read (throughEntries (K:=compUnits V) (fun x y i j => matrixMul (adjoint (hv y)) (hv x) j i)
     hp) t c)

omit [DecidableEq D] in
lemma readPair_ok {V : D → Matrix B E ℂ} {ρ : Matrix D D ℂ} (hv : Source V) (hp : Entries ρ)
    (t : ℕ) (ht : 0 < t) (c : constantLog) : pairQuery V ρ t (readPair hv hp t c) :=
  ⟨read_ok _ _ ht _,read_ok _ _ ht _⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

end

/-! # Realization from names for the isometry entries -/
section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

variable {A D B E G : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] {t : ℕ}

def integerQ {m : ℕ} (p : Bool × Fin (m+1)) : ℚ :=
  if p.1 then p.2.val else -(p.2.val:ℚ)

def components (v : Code A t) (i j : A) : Pair := (integerQ (v i j).1,integerQ (v i j).2)

omit [DecidableEq A] [Nonempty A] in
lemma exact_components (v : Code A t) (i j : A) :
    val (components v i j) = decode v i j := by
  apply Complex.ext <;> simp [decode,components,integerQ,val,integer,apply_ite Rat.cast]

def correctionQ (A : Type) [Fintype A] (t : ℕ) := (t:ℚ)*(2*(Fintype.card A:ℚ)^2)

def denomQ (v : Code A t) : ℚ :=
  (∑ i, ∑ j, ((components v i j).1^2 + (components v i j).2^2)) +
  correctionQ A t * Fintype.card A

omit [DecidableEq A] [Nonempty A] in
lemma denomQ_eq (v : Code A t) : (denomQ v:ℝ) = denom v := by
  simp only [denomQ,denom,mass,← exact_components,Complex.normSq_apply,val,correctionQ,correction]
  push_cast
  simp [sq]

structure Constants where
  root : ∀ q : ℚ, Name ((Real.sqrt (q:ℝ)):ℂ)
  log : constantLog

@[macro_inline] def rawEntries (c : Constants) (v : Code A t) : Entries (raw v) :=
  fun i j => match i with
  | .inl a => (Name.exactPair (components v j a)).transport (exact_components v j a)
  | .inr a => if h : j = a then (c.root (correctionQ A t)).transport (by
        simp [raw,h,correctionQ,correction])
      else Name.zero.transport (by simp [raw,h])

@[macro_inline] def ampEntries (c : Constants) (v : Code A t) : Entries (amp v) :=
  fun i j => ((c.root (denomQ v)⁻¹).mul (rawEntries c v i j)).transport (by
    simp [amp,denomQ_eq,Complex.real_smul])

@[macro_inline] def stateEntries (c : Constants) (ht : 0 < t) (v : Code A t) : Entries (state v) :=
  let X : Entries (amp v)ᵀ := fun i j => ampEntries c v j i
  fun i j => (matrixMul X (adjoint X) i j).transport
    (congrArg (fun M => M i j) (amp_reduced ht v))

def request {V : A × D → Matrix B E ℂ} (hv : Source V) (c : Constants)
    (ht : 0 < t) (x : Code A t) (y : Code D t) : Answers :=
  let X := stateEntries c ht x
  let Y := stateEntries c ht y
  let W : Source (reversed V) := fun p => hv (p.2,p.1)
  let Z : Entries (state x ⊗ₖ state y) := fun i j => (X i.1 j.1).mul (Y i.2 j.2)
  (readPair (fixed W (ampEntries c y)) X t c.log,
   readPair (fixed hv (ampEntries c x)) Y t c.log,
   readPair hv Z t c.log)

lemma request_ok {V : A × D → Matrix B E ℂ} (hv : Source V) (c : Constants)
    (ht : 0 < t) (x : Code A t) (y : Code D t) :
    Valid V x y (request hv c ht x y) :=
  ⟨readPair_ok _ _ _ ht _, readPair_ok _ _ _ ht _, readPair_ok _ _ _ ht _⟩

def compute {V : A × D → Matrix B E ℂ} (hv : Source V) (c : Constants)
    (n : ℕ) (hn : 0 < n) : Finset RTriple :=
  polytope (request hv c (show 0 < precision A D B E n by unfold precision; positivity))

theorem compute_correct (conc : ConditionalConcavity) (V : A × D → Matrix B E ℂ)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (names : Source V) (c : Constants) (n : ℕ) (hn : 0 < n) :
    let S := (system V hv).QTS
    let T := QTSRegion (triples (compute names c n hn))
    Close S T (1/(n:ℝ)) ∧ Close T S (1/(n:ℝ)) :=
  approximation conc V L hv hl hd n hn _ (request_ok names c _)

/-- A reciprocal-integer accuracy suffices for every positive tolerance. -/
theorem compute_accuracy (conc : ConditionalConcavity) (V : A × D → Matrix B E ℂ)
    (L : B → Matrix E G ℂ) (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (names : Source V) (c : Constants) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ hn : 0 < n,
      let S := (system V hv).QTS
      let T := QTSRegion (triples (compute names c n hn))
      Close S T ε ∧ Close T S ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have h : 0 < n := by exact_mod_cast (show (0:ℝ) < n from (by positivity : (0:ℝ) < 1/ε).trans hn)
  have he : 1/(n:ℝ) ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr h),mul_comm]
    exact ((div_lt_iff₀ hε).mp hn).le
  have mono {S T} (ht : Close S T (1/(n:ℝ))) : Close S T ε := by
    intro q hq
    obtain ⟨p,hp,hdist⟩ := ht q hq
    exact ⟨p,hp,hdist.trans he⟩
  obtain ⟨hf,hb⟩ := compute_correct conc V L hv hl hd names c n h
  exact ⟨n,h,mono hf,mono hb⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Grid

end
