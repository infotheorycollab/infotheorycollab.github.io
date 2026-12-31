module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Bisection
public import Mathlib.Data.Fin.Tuple.Sort
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.LastPacket

@[expose] public section
noncomputable section

/-! ## Plane -/

open Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi
open Stage.Pivot
variable {n : ℕ}

/-- A plane rotation acting on two coordinates. -/
structure Turn (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  c : ℝ
  s : ℝ
  unit : c^2+s^2=1

namespace Turn
variable (G : Turn n)

def apply (x : Vec n) (r : Fin n) :=
  if r=G.i then G.c*x G.i+G.s*x G.j else
  if r=G.j then G.c*x G.j-G.s*x G.i else x r

theorem at_i (x : Vec n) : G.apply x G.i = G.c*x G.i+G.s*x G.j := by simp [apply]
theorem at_j (x : Vec n) : G.apply x G.j = G.c*x G.j-G.s*x G.i := by simp [apply,G.ne.symm]
theorem elsewhere (x : Vec n) (r : Fin n) (hi : r ≠ G.i) (hj : r ≠ G.j) :
    G.apply x r = x r := by simp [apply,hi,hj]

def inv : Turn n := ⟨G.i,G.j,G.ne,G.c,-G.s,by simpa using G.unit⟩

theorem left (x : Vec n) : G.inv.apply (G.apply x) = x := by
  ext r
  by_cases h : r=G.i
  · subst r;rw [show G.i=G.inv.i from rfl,G.inv.at_i]
    change G.c*G.apply x G.i + (-G.s)*G.apply x G.j = x G.i
    rw [G.at_i,G.at_j];nlinarith [congrArg (fun a => a*x G.i) G.unit]
  by_cases hy : r=G.j
  · subst r;rw [show G.j=G.inv.j from rfl,G.inv.at_j]
    change G.c*G.apply x G.j - (-G.s)*G.apply x G.i = x G.j
    rw [G.at_i,G.at_j];nlinarith [congrArg (fun a => a*x G.j) G.unit]
  rw [G.inv.elsewhere _ r h hy,G.elsewhere _ r h hy]

theorem right (x : Vec n) : G.apply (G.inv.apply x) = x := by
  simpa [inv] using G.inv.left x

theorem sum (a b : Vec n) (h : ∀ r, r ≠ G.i → r ≠ G.j → a r = b r) :
    (∑ r, a r) - (∑ r, b r) = (a G.i+a G.j) - (b G.i+b G.j) := by
  rw [←Finset.sum_sub_distrib,← Finset.sum_subset (Finset.subset_univ {G.i,G.j})]
  · rw [Finset.sum_pair G.ne];ring
  intro r _ hr
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  exact sub_eq_zero.mpr (h r hr.1 hr.2)

theorem preserve (x y : Vec n) : lin (G.apply x) (G.apply y) = lin x y := by
  apply sub_eq_zero.mp
  refine (G.sum _ _ (fun r hi hj => ?_)).trans ?_
  · simp only [G.elsewhere _ r hi hj]
  simp only [G.at_i,G.at_j]
  nlinarith [congrArg (fun a => a*(x G.i*y G.i+x G.j*y G.j)) G.unit]

theorem norm (x : Vec n) : radiusSq (G.apply x) = radiusSq x := by
  simpa [radiusSq,lin,sq] using G.preserve x x

def rotate : Rotation n where
  toFun x := toLp 2 (G.apply (ofLp x))
  invFun x := toLp 2 (G.inv.apply (ofLp x))
  left_inv x := by simp [G.left]
  right_inv x := by simp [G.right]
  map_add' x y := by ext r;simp [apply];split_ifs <;> ring
  map_smul' a x := by ext r;simp [apply];split_ifs <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←Finish.norm2,←Finish.norm2]
    exact G.norm (ofLp x)

theorem act (x : Vec n) : Block.frame G.rotate x = G.apply x := rfl

end Turn

def ratio (a b d : ℝ) :=
  let h := a-d
  let v := √(h^2+4*b^2)
  2*b/(if h < 0 then h-v else h+v)

theorem ratio_eq (a b d : ℝ) :
    b*(1-ratio a b d ^2)-(a-d)*ratio a b d = 0 := by
  by_cases h : b=0
  · simp [h,ratio]
  have hv := Real.sq_sqrt (by positivity : 0 ≤ (a-d)^2+4*b^2)
  have hp : 0 < √((a-d)^2+4*b^2) := by positivity
  unfold ratio
  dsimp only
  generalize √((a-d)^2+4*b^2) = v at *
  split
  next hh =>
    have hu : a-d-v ≠ 0 := by linarith
    field_simp
    nlinarith [congrArg (fun t => b*t) hv]
  next hh =>
    have hu : a-d+v ≠ 0 := by linarith
    field_simp
    nlinarith [congrArg (fun t => b*t) hv]

def turn (i j : Fin n) (h : i ≠ j) (a b d : ℝ) : Turn n :=
  let t := ratio a b d
  let c := 1/√(1+t^2)
  ⟨i,j,h,c,t*c,by
    unfold c
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
    field_simp⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi

/-! ## Congruence -/

open Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi
open Stage.Pivot
variable {n : ℕ}

abbrev Array (n : ℕ) := Fin n → Fin n → ℝ
def Symm (A : Array n) := ∀ i j, A i j = A j i
def flip (A : Array n) (i j : Fin n) := A j i
def bil (A : Array n) (x y : Vec n) := ∑ i, x i * lin (A i) y
def total (A : Array n) := ∑ i, radiusSq (A i)
def diag (A : Array n) := fun i => A i i
def residue (A : Array n) := total A - radiusSq (diag A)
def off (A : Array n) (i j : Fin n) := if i=j then (0:ℝ) else A i j

theorem bil_form (A : Array n) (x : Vec n) : bil A x x = Stage.form A x := by
  simp [Stage.form,bil,lin,Finset.mul_sum,mul_comm,mul_left_comm]

theorem bil_flip (A : Array n) (x y : Vec n) : bil (flip A) y x = bil A x y := by
  unfold bil lin flip
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem total_flip (A : Array n) : total (flip A) = total A := Finset.sum_comm

theorem off_total (A : Array n) : total (off A) = residue A := by
  rw [residue,radiusSq,total,total,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_sub_iff_add_eq,radiusSq,radiusSq]
  have h : (diag A i)^2 = ∑ j, if i=j then A i j^2 else 0 := by simp [diag]
  rw [h,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold off;split <;> simp

theorem residue_nonneg (A : Array n) : 0 ≤ residue A := by
  rw [←off_total,total]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace Turn
variable (G : Turn n) (A : Array n)

def rows (i : Fin n) := G.apply (A i)
def step := G.rows (flip (G.rows A))

theorem rows_bil (x y : Vec n) : bil (G.rows A) x (G.apply y) = bil A x y := by
  simp only [bil,rows,G.preserve]

theorem correct (x y : Vec n) : bil (G.step A) (G.apply x) (G.apply y) = bil A y x := by
  rw [step,G.rows_bil,bil_flip,G.rows_bil]

theorem form (x : Vec n) : Stage.form (G.step A) (G.apply x) = Stage.form A x := by
  rw [←bil_form,←bil_form,G.correct]

theorem symmetric (ha : Symm A) : Symm (G.step A) := by
  have hb (x y : Vec n) : bil (G.step A) x y = bil (G.step A) y x := by
    have hh : flip A = A := by funext i j;exact ha j i
    have hx := G.correct A (G.inv.apply x) (G.inv.apply y)
    have hy := G.correct A (G.inv.apply y) (G.inv.apply x)
    rw [G.right,G.right,←bil_flip A,hh] at hx
    rw [G.right,G.right] at hy
    exact hx.trans hy.symm
  intro i j
  simpa [bil,lin,Pi.single_apply] using
    hb (Pi.single i 1) (Pi.single j 1)

theorem energy : total (G.step A) = total A := by
  have h (B : Array n) : total (G.rows B) = total B := by simp only [total,rows,G.norm]
  rw [step,h,total_flip,h]

theorem diag_change (ha : Symm A) :
    residue (G.step A) + 2*(A G.i G.j)^2 = residue A + 2*(G.step A G.i G.j)^2 := by
  let B := G.step A
  have h (r : Fin n) (hi : r ≠ G.i) (hj : r ≠ G.j) : B r r = A r r := by
    simp only [B,step,rows,flip,G.elsewhere _ r hi hj]
  have hh := G.sum (fun r => (B r r)^2) (fun r => (A r r)^2)
    (fun r hi hj => congrArg (fun x : ℝ => x^2) (h r hi hj))
  have hm : (B G.i G.i)^2+(B G.j G.j)^2+2*(B G.i G.j)^2 =
      (A G.i G.i)^2+(A G.j G.j)^2+2*(A G.i G.j)^2 := by
    simp only [B,step,rows,flip,G.at_i,G.at_j,ha G.j G.i]
    have hu := congrArg (fun t => t^2*((A G.i G.i)^2+(A G.j G.j)^2+2*(A G.i G.j)^2)) G.unit
    linarith
  rw [residue,residue,G.energy]
  unfold radiusSq diag
  unfold B at hm hh
  linarith

end Turn

theorem annihilate (A : Array n) (ha : Symm A) (i j : Fin n) (h : i ≠ j) :
    let G := turn i j h (A i i) (A i j) (A j j)
    G.step A i j = 0 := by
  intro G
  change G.step A G.i G.j = 0
  simp only [Turn.step,Turn.rows,flip,G.at_i,G.at_j]
  let t := ratio (A i i) (A i j) (A j j)
  let c := 1/√(1+t^2)
  change c*(c*A j i+t*c*A j j)-t*c*(c*A i i+t*c*A i j)=0
  rw [ha j i]
  have ht : A i j*(1-t^2)-(A i i-A j j)*t=0 := ratio_eq _ _ _
  linarith [congrArg (fun z => c^2*z) ht]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi

/-! ## Sweeps -/

open Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi
open Stage.Pivot
variable {n : ℕ} [NeZero n]

/-- A row-major scan of all entries, with the diagonal set to zero. -/
def weight (A : Array n) (p : Fin (n*n)) :=
  ((off A) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)^2

def maxima (A : Array n) :=
  Finset.univ.filter fun i => ∀ j, weight A j ≤ weight A i

theorem attained (A : Array n) : (maxima A).Nonempty := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (weight A) Finset.univ_nonempty
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => hi j (Finset.mem_univ _)⟩⟩

def peak (A : Array n) : Fin n × Fin n :=
  finProdFinEquiv.symm ((maxima A).min' (attained A))

theorem peak_bound (A : Array n) :
    residue A ≤ (n:ℝ)^2*(off A (peak A).1 (peak A).2)^2 := by
  have hh (i j : Fin n) : (off A i j)^2 ≤ (off A (peak A).1 (peak A).2)^2 := by
    have ht := (Finset.mem_filter.mp (Finset.min'_mem _ (attained A))).2
      (finProdFinEquiv (i,j))
    simpa [weight,peak] using ht
  rw [←off_total,total]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hh i j))).trans_eq ?_
  simp [sq,mul_assoc]

def advance (A : Array n) : Rotation n × Array n :=
  let i := (peak A).1
  let j := (peak A).2
  if h : i=j then (LinearIsometryEquiv.refl ℝ _,A) else
  let G := turn i j h (A i i) (A i j) (A j j)
  (G.rotate,G.step A)

theorem advance_ok (A : Array n) (ha : Symm A) :
    Symm (advance A).2 ∧
    (∀ x, Stage.form (advance A).2 (Block.frame (advance A).1 x) = Stage.form A x) ∧
    residue (advance A).2 ≤ Real.exp (-(1/(n:ℝ)^2))*residue A := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hh := peak_bound A
  have hr := residue_nonneg A
  unfold advance;dsimp only
  split
  next hi =>
    simp only [off,ite_eq_left hi] at hh
    have hz : residue A = 0 := by nlinarith
    exact ⟨ha,fun _ => rfl,by simp [hz]⟩
  next hi =>
    let G := turn (peak A).1 (peak A).2 hi (A (peak A).1 (peak A).1)
      (A (peak A).1 (peak A).2) (A (peak A).2 (peak A).2)
    refine ⟨G.symmetric A ha,G.form A,?_⟩
    have hv := G.diag_change A ha
    have hx : G.step A G.i G.j = 0 := annihilate A ha _ _ hi
    simp only [off,ite_eq_right hi] at hh
    rw [hx] at hv
    change residue (G.step A) ≤ _
    have hs : 1/(n:ℝ)^2*residue A ≤ (A G.i G.j)^2 := by
      rw [one_div,inv_mul_le_iff₀ (by positivity)];exact hh
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1/(n:ℝ)^2))) hr,
      sq_nonneg (A G.i G.j)]

def iterate : ℕ → Array n → Rotation n × Array n
  | 0,A => (LinearIsometryEquiv.refl ℝ _,A)
  | m+1,A =>
    let v := advance A
    let h := iterate m v.2
    (v.1.trans h.1,h.2)

theorem iterate_ok (m : ℕ) (A : Array n) (ha : Symm A) :
    Symm (iterate m A).2 ∧
    (∀ x, Stage.form (iterate m A).2 (Block.frame (iterate m A).1 x) = Stage.form A x) ∧
    residue (iterate m A).2 ≤ Real.exp (-(m:ℝ)/(n:ℝ)^2)*residue A := by
  induction m generalizing A with
  | zero => exact ⟨ha,fun _ => rfl,by simp [iterate]⟩
  | succ m ih =>
    obtain ⟨hs,hf,hr⟩ := advance_ok A ha
    obtain ⟨hs',hf',hr'⟩ := ih _ hs
    refine ⟨hs',fun x => (hf' _).trans (hf x),hr'.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add,Nat.cast_succ]
    congr 2;ring

def rounds (n : ℕ) (δ : ℝ) := ⌈(n:ℝ)^2*Real.log (64*(n:ℝ)^8/δ^2)⌉₊

theorem approximation {A : Array n} {δ : ℝ} (hd : 0 < δ) (ha : Symm A)
    (hb : ∀ i j, |A i j| ≤ 2*n) :
    let v := iterate (rounds n δ) A
    (∀ x, Stage.form v.2 (Block.frame v.1 x) = Stage.form A x) ∧
    ∀ i j, |off v.2 i j| ≤ δ/(4*(n:ℝ)^2) := by
  obtain ⟨_,hf,hr⟩ := iterate_ok (rounds n δ) A ha
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ht : residue A ≤ 4*(n:ℝ)^4 := by
    have h (i j) : A i j ^2 ≤ (2*(n:ℝ))^2 :=
      sq_le_sq.mpr ((hb i j).trans (le_abs_self _))
    refine le_trans (sub_le_self (total A) (show 0 ≤ radiusSq (diag A) from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => h i j).trans_eq ?_
    simp;ring
  have he : Real.exp (-(rounds n δ:ℝ)/(n:ℝ)^2) ≤ (64*(n:ℝ)^8/δ^2)⁻¹ := by
    rw [neg_div,Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) (by positivity),
      ←Real.log_le_iff_le_exp (by positivity),le_div_iff₀ (by positivity),mul_comm]
    exact Nat.le_ceil _
  refine ⟨hf,fun i j => ?_⟩
  let B := (iterate (rounds n δ) A).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have hv : (off B i j)^2 ≤ residue B := by
    rw [←off_total]
    exact (Finset.single_le_sum (f:=fun r => (off B i r)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun r => radiusSq (off B r))
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  refine (hv.trans (hr.trans (mul_le_mul he ht (residue_nonneg _) (by positivity)))).trans_eq ?_
  field_simp;ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi

/-! ## Sorted -/

open Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi
open Stage.Pivot
variable {n : ℕ} {δ : ℝ}

def sparse (x : Vec n) (i j : Fin n) := if i=j then x i else 0

theorem sparse_form (x v : Vec n) : Stage.form (sparse x) v = quad x v := by
  simp [Stage.form,quad,sparse,sq,mul_assoc]

def rearrange (q : Equiv.Perm (Fin n)) : Rotation n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ q.symm

theorem permute (x v : Vec n) (q : Equiv.Perm (Fin n)) :
    quad (x ∘ q) (Block.frame (rearrange q) v) = quad x v := by
  change (∑ i, x (q i)*(v (q i))^2) = _
  exact Equiv.sum_comp q (fun i => x i*v i^2)

variable [NeZero n]

def plane (A : Array n) (δ : ℝ) :=
  let z := iterate (rounds n δ) A
  let x := diag z.2
  let q := Tuple.sortDesc x
  (x ∘ q,z.1.trans (rearrange q))

theorem decreasing (A : Array n) : Antitone (plane A δ).1 :=
  Tuple.antitone_sortDesc (diag (iterate (rounds n δ) A).2)

theorem plane_error (A : Array n) (hd : 0 < δ) (ha : Symm A)
    (hb : ∀ i j, |A i j| ≤ 2*n) (v : Vec n) :
    let y := plane A δ
    |quad y.1 (Block.frame y.2 v)-Stage.form A v| ≤ δ/(4*n)*radiusSq v := by
  let z := iterate (rounds n δ) A
  let B := z.2
  let x := diag B
  let q := Tuple.sortDesc x
  let w := Block.frame z.1 v
  obtain ⟨hf,hh⟩ := approximation hd ha hb
  have he : Stage.form B w = Stage.form A v := hf v
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  intro y
  change |quad (x ∘ q) (Block.frame (rearrange q) w) - _| ≤ _
  rw [permute,←sparse_form,←he]
  have hv (i j : Fin n) : |sparse x i j-B i j| ≤ δ/(4*(n:ℝ)^2) := by
    by_cases hij : i = j
    · subst j;simp [sparse,x,diag];positivity
    simpa [sparse,off,hij,B,z] using hh i j
  refine (Stage.perturbation B (sparse x) (by positivity) hv w).trans_eq ?_
  rw [show (∑ i, w i^2) = radiusSq v from Encode.frame_norm _ _]
  field_simp

theorem relative (A : Array n) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (ha : Stage.Regular (8*δ) A) (v : Vec n) :
    let y := plane (Stage.rounded (8*δ) A) δ
    (1-1/(2*n))*Stage.form A v ≤ quad y.1 (Block.frame y.2 v) ∧
    quad y.1 (Block.frame y.2 v) ≤ (1+1/(2*n))*Stage.form A v := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le (n:=n))
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨hs,hc⟩ := Stage.relative_grid hn (by positivity) A ha
  have hm : 0 < Stage.mesh n (8*δ) := by unfold Stage.mesh;positivity
  have hm' : Stage.mesh n (8*δ) ≤ 1 := by unfold Stage.mesh;field_simp;nlinarith
  have hb (i j : Fin n) : |Stage.rounded (8*δ) A i j| ≤ 2*n := by
    have hh := Stage.mesh_error hm (A i j)
    unfold Stage.rounded
    rw [abs_le] at hh ⊢
    constructor <;> linarith [(abs_le.mp (ha.2.1 i j)).1,(abs_le.mp (ha.2.1 i j)).2]
  have ht := (ha.2.2 v)
  change 8*δ/8*radiusSq v ≤ _ at ht
  have hg : δ/(4*n)*radiusSq v ≤ 1/(4*n)*Stage.form A v := by
    field_simp;linarith
  have ho := abs_le.mp (plane_error _ hd hs hb v)
  have hr : 1/(2*(n:ℝ)) = 2*(1/(4*(n:ℝ))) := by ring
  dsimp only
  rw [hr]
  constructor <;> linarith [(hc v).1,(hc v).2]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi

/-! ## View -/

open Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi
open Stage.Pivot
variable {n : ℕ} {δ : ℝ}

structure View (n : ℕ) where
  x : Vec n
  U : Rotation n
  nonneg : ∀ i, 0 ≤ x i
  tr : ∑ i, x i = n

namespace View
variable (V : View n)

def reg (δ : ℝ) (i : Fin n) := (1-δ)*V.x i+δ
def raw (δ : ℝ) (i j : Fin n) :=
  ∑ r, V.reg δ r * Block.axis V.U r i * Block.axis V.U r j

theorem register (δ : ℝ) : ∑ i, V.reg δ i = n := by
  rw [show V.reg δ = (fun i => (1-δ)*V.x i+δ) from rfl,Finset.sum_add_distrib,
    ←Finset.mul_sum,V.tr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem raw_form (δ : ℝ) (w : Vec n) :
    Stage.form (V.raw δ) w = quad (V.reg δ) (Block.frame V.U w) := by
  have hv (r : Fin n) : lin (Block.axis V.U r) w = Block.frame V.U w r := by
    simpa [lin,col,Fintype.sum_prod_type] using
      Block.row_value V.U r (fun ij : Fin n × Fin 1 => w ij.1) 0
  unfold Stage.form raw quad
  simp only [Finset.sum_mul,←hv,lin,sq,Finset.mul_sum]
  conv =>
    lhs
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem blend (δ : ℝ) (w : Vec n) :
    Stage.form (V.raw δ) w =
      (1-δ)*quad V.x (Block.frame V.U w)+δ*radiusSq w := by
  rw [V.raw_form,←Encode.frame_norm V.U w]
  simp only [reg,quad,radiusSq,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem regular (hd : 0 < δ) (hu : δ ≤ 1/8) : Stage.Regular (8*δ) (V.raw δ) := by
  have hm (i) : 0 ≤ V.reg δ i := add_nonneg
    (mul_nonneg (by linarith) (V.nonneg i)) hd.le
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro i j
    have h (r i : Fin n) : |Block.axis V.U r i| ≤ 1 := by
      have hh := (Finset.single_le_sum (f:=fun t => (Block.axis V.U r t)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (Block.unit_axis V.U r)
      exact le_of_sq_le_sq (by rw [sq_abs];simpa using hh) (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (V.register δ).le)
    apply Finset.sum_le_sum
    intro r _
    rw [abs_mul,abs_mul,abs_of_nonneg (hm r)]
    exact (mul_le_of_le_one_right (mul_nonneg (hm r) (abs_nonneg _)) (h r j)).trans
      (mul_le_of_le_one_right (hm r) (h r i))
  intro w
  have h : 0 ≤ quad V.x (Block.frame V.U w) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (V.nonneg i) (sq_nonneg _)
  rw [V.blend]
  change 8*δ/8*radiusSq w ≤ _
  nlinarith

variable [NeZero n]
def cell (δ : ℝ) := Stage.rounded (8*δ) (V.raw δ)
def read (δ : ℝ) := plane (V.cell δ) δ

theorem compare (hd : 0 < δ) (hu : δ ≤ 1/8) (v : Vec n) :
    let y := V.read δ
    (1-1/(2*n))*quad (V.reg δ) (Block.frame V.U v) ≤ quad y.1 (Block.frame y.2 v) ∧
    quad y.1 (Block.frame y.2 v) ≤ (1+1/(2*n))*quad (V.reg δ) (Block.frame V.U v) := by
  rw [←V.raw_form]
  exact relative _ hd hu (V.regular hd hu) v

end View

theorem tr_identity (x : Vec n) (U : Rotation n) :
    (∑ i, quad x (Block.frame U (Pi.single i 1))) = ∑ i, x i := by
  simp only [←expectation_directions]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,(frame_mix U).cols,one_mul]

namespace View
variable [NeZero n] (V : View n)

theorem trace (hd : 0 < δ) (hu : δ ≤ 1/8) :
    (n:ℝ)/2 ≤ ∑ i, (V.read δ).1 i ∧ (∑ i, (V.read δ).1 i) ≤ 2*n := by
  let z := fun i : Fin n => (Pi.single i 1 : Vec n)
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (V.compare hd hu (z i)).1)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (V.compare hd hu (z i)).2)
  unfold z at h₁ h₂
  rw [←Finset.mul_sum,tr_identity,tr_identity,V.register] at h₁ h₂
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hp : 0 < (n:ℝ) := by positivity
  rw [sub_mul,div_mul_eq_mul_div,one_mul,show (n:ℝ)/(2*n) = 1/2 by field_simp] at h₁
  rw [add_mul,div_mul_eq_mul_div,one_mul,show (n:ℝ)/(2*n) = 1/2 by field_simp] at h₂
  constructor <;> linarith

theorem floor (hd : 0 < δ) (hu : δ ≤ 1/8) (i : Fin n) : δ/2 ≤ (V.read δ).1 i := by
  let y := V.read δ
  let v := Block.frame y.2.symm (Pi.single i 1)
  have he : Block.frame y.2 v = Pi.single i 1 := by unfold v Block.frame;simp;ext j;simp [Pi.single_apply]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hp : 1/2 ≤ 1-1/(2*(n:ℝ)) := by field_simp;linarith
  have ht : radiusSq v = 1 := by rw [Encode.frame_norm];simp [radiusSq,Pi.single_apply,ite_pow]
  have hv := (V.compare hd hu v).1
  rw [←V.raw_form] at hv
  have hx := (V.regular hd hu).2.2 v
  change 8*δ/8*radiusSq v ≤ _ at hx
  rw [ht] at hx
  have hy : quad y.1 (Block.frame y.2 v) = y.1 i := by
    rw [he];simp [quad,Pi.single_apply,ite_pow]
  exact le_trans (by nlinarith : δ/2 ≤ (1-1/(2*n))*Stage.form (V.raw δ) v) (hv.trans_eq hy)

end View
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi

/-! ## Net -/

open Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi
open Stage.Pivot
variable {n : ℕ} {δ : ℝ} [NeZero n]

structure Covers (δ X : ℝ) (n : ℕ) [NeZero n] where
  S : Finset (Array n)
  input : S → Schedule.Input n δ
  address : View n → S
  rounded : ∀ V, (address V).val = V.cell δ
  peak_zero : ∀ i, (input i).A.peak = 0
  cardinal : (S.card:ℝ) ≤ Real.exp X
  basis : ∀ V, (input (address V)).U = (V.read δ).2
  eig : ∀ V, (input (address V)).A.x = (V.read δ).1

theorem cover {X : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/8) (hx : Sections.mass (8*δ) n ≤ X) :
    Nonempty (Covers δ X n) := by
  classical
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  obtain ⟨T,ht,h₁⟩ := Stage.grid hn (by positivity : 0 < 8*δ) (by linarith)
  let S := T.filter (fun A => ∃ V : View n, V.cell δ = A)
  let a : View n → S := fun V => ⟨V.cell δ,
    Finset.mem_filter.mpr ⟨h₁ _ (V.regular hd hu),V,rfl⟩⟩
  have hh : (S.card:ℝ) ≤ Real.exp X :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ T)) (ht.trans
      (Real.exp_le_exp.mpr hx))
  have hr (z : S) : ∃ V : View n, V.cell δ = z.val := (Finset.mem_filter.mp z.property).2
  have tr (z : S) : (n:ℝ)/2 ≤ ∑ i, (plane z.val δ).1 i ∧
      (∑ i, (plane z.val δ).1 i) ≤ 2*n := by
    obtain ⟨V,hV⟩ := hr z
    rw [← hV];exact V.trace hd hu
  have floor (z : S) (i : Fin n) : δ/2 ≤ (plane z.val δ).1 i := by
    obtain ⟨V,hV⟩ := hr z
    rw [← hV];exact V.floor hd hu i
  let f := fun z : S => (⟨⟨(plane z.val δ).1,0,fun i => decreasing _ (Fin.zero_le i),hn,
    fun i => (half_pos hd).trans_le (floor z i),(tr z).2⟩,(plane z.val δ).2,decreasing _,
    floor z,(tr z).1,hd⟩ : Schedule.Input n δ)
  exact ⟨⟨S,f,a,fun _ => rfl,fun _ => rfl,hh,fun _ => rfl,fun _ => rfl⟩⟩

def minRegular (L e : ℝ) (n : ℕ) := e/4*Real.exp (-(n*L))

theorem exact_entropy {L T e : ℝ} (h : T < L) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Sections.mass (8*minRegular T e n) n ≤ Sections.zeroMass L n := by
  have hp : 0 < L-T := sub_pos.mpr h
  filter_upwards [large 1,large (2*(128/(2*e))/(L-T)),
    Sections.subpoly (6/(L-T)) 1 (by norm_num : (0:ℝ)<1)] with n hn hb hs
  have hw : 0 < (n:ℝ) := by linarith
  have hh : 1 ≤ (Sections.last n:ℝ) := by
    unfold Sections.last;rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
  rw [Real.rpow_one,pow_one] at hs
  have hl := (le_mul_of_one_le_right
    (show 0 ≤ 6/(L-T)*Real.log n from mul_nonneg (by positivity) (Real.log_nonneg hn)) hh).trans hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hl
  rw [div_le_iff₀ hp] at hb
  unfold Sections.mass minRegular Sections.zeroMass
  rw [show 128*(n:ℝ)^3/(8*(e/4*Real.exp (-(n*T)))) =
    (128/(2*e))*(n:ℝ)^3/Real.exp (-(n*T)) by ring,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_exp]
  norm_num
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (n:ℝ))) (show
    (n:ℝ)^2*(L*n) ≤ L*(n:ℝ)^3 by linarith)
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 128/(2*e))]

variable {X : ℝ} (G : Covers δ X n) (V : View n)

theorem transfer {s a L R : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hx : Oracle V.x a L) (hR : 0 ≤ R)
    (hs : 0 < s) (hg : (L+R)+optimum (L+R) ≤ Schedule.f (G.input (G.address V)).A s) :
    distortion (G.input (G.address V)).A.x s ≤
      (1+1/(2*n))*Real.exp (-R)*((1-δ)*water V.x a+δ) := by
  let I := G.input (G.address V)
  let y := I.A.x
  let t := (∑ i, y i)/n
  have hn := hx.dim
  have ht : 0 < t := div_pos ((half_pos hn).trans_le I.tr) hn
  have hm (z : Vec n) : quad y (Block.frame (V.U.symm.trans I.U) z) ≤
      (1+1/(2*n))*((1-δ)*quad V.x z + δ*radiusSq z) := by
    let w := Block.frame V.U.symm z
    have hv : Block.frame V.U w = z := by unfold w Block.frame;simp
    have hb := (V.compare hd hu w).2
    rw [←V.raw_form,V.blend,hv,show radiusSq w = radiusSq z from Encode.frame_norm _ _] at hb
    change quad (G.input (G.address V)).A.x (Block.frame (G.input (G.address V)).U w) ≤ _
    rw [G.eig,G.basis]
    exact hb
  refine root_transfer hx _ (fun i => (I.A.pos i).le)
    (show (∑ i, y i)=t*n from (div_mul_cancel₀ _ hn.ne').symm) ht (by positivity) hd.le hR hm hs ?_
  unfold Schedule.f at hg
  unfold growth
  linarith [(le_div_iff₀ hn).mp hg]

theorem lower (hd : 0 < δ) (hu : δ ≤ 1/8) (w : Vec n) :
    ((1-1/(2*n))*(1-δ))*lossAt V.x V.U w ≤
      lossAt (G.input (G.address V)).A.x (G.input (G.address V)).U w := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hp : 0 ≤ 1-1/(2*(n:ℝ)) := by field_simp;linarith
  have hv := (V.compare hd hu w).1
  rw [←V.raw_form,V.blend] at hv
  rw [G.eig,G.basis,lossAt,lossAt,←mul_div_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hd.le (show 0 ≤ radiusSq w from
      Finset.sum_nonneg fun _ _ => sq_nonneg _))) hp).trans hv) (Nat.cast_nonneg _)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Jacobi
