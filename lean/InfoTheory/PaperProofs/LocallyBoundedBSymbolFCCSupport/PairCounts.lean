module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Rigidity
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Varshamov

/-! Cube variance, separation, exact two-point recurrences and central binomial estimates. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Variance

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

/-- Trivial binary product identification, with the cyclic read-distance model unchanged. -/
def splitCube (n m : ℕ) : Cube n × Cube m ≃ Cube (n+m) :=
  Equiv.ofBijective (fun p => cat p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y e
      change cat x.1 x.2 = cat y.1 y.2 at e
      exact Prod.ext (by simpa [prefix_cat] using congrArg (prefixVec n m) e)
        (by simpa [suffix_cat] using congrArg (suffixVec n m) e),by simp [Cube,pow_add]⟩)

def bit (b : Bool) : Cube 1 := fun _ => b

theorem ends (f : Cube (k+1) → ℝ) :
    ∑ u, f u = ∑ v : Cube k, (f (cat v (bit false)) + f (cat v (bit true))) := by
  let e : Bool ≃ Cube 1 := ⟨bit,(fun x => x 0),fun _ => rfl,fun x => by
    funext i; have : i = 0 := Subsingleton.elim _ _;subst i;rfl⟩
  rw [← Equiv.sum_comp (splitCube k 1) f,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp e]
  simp [splitCube,e,add_comm]; rfl

def fluct (f : Cube k → ℝ) := ∑ x, ∑ y, (f x - f y)^2

def Lip (f : Cube k → ℝ) := ∀ x y, |f x - f y| ≤ (dist 1 x y:ℝ)

theorem section_lip {f : Cube (k+1) → ℝ} (hf : Lip f) (b : Bool) :
    Lip (fun x : Cube k => f (cat x (bit b))) := by
  intro x y
  simpa [hcat,refl_dist] using hf (cat x (bit b)) (cat y (bit b))

theorem vertical {f : Cube (k+1) → ℝ} (hf : Lip f) (x : Cube k) :
    |f (cat x (bit false)) - f (cat x (bit true))| ≤ 1 := by
  simpa [hcat,refl_dist,show dist 1 (bit false) (bit true) = 1 by rw [← hdif];simp [dif,bit]] using hf (cat x (bit false)) (cat x (bit true))

theorem cube_variance {f : Cube k → ℝ} (hf : Lip f) :
    2 * fluct f ≤ (k:ℝ) * (2^k)^2 := by
  induction k with
  | zero => simp [fluct,Cube]
  | succ k ih =>
    let g (x : Cube k) := f (cat x (bit false))
    let h (x : Cube k) := f (cat x (bit true))
    have h1 : 2*fluct g ≤ (k:ℝ)*(2^k)^2 := ih (section_lip hf false)
    have h2 : 2*fluct h ≤ (k:ℝ)*(2^k)^2 := ih (section_lip hf true)
    have H (x y) : (g x-g y)^2 + (g x-h y)^2 + ((h x-g y)^2 + (h x-h y)^2)
        ≤ 2*(g x-g y)^2 + 2*(h x-h y)^2 + 2 := by
      have hx : |g x-h x| ≤ 1 := vertical hf x
      have hy : |g y-h y| ≤ 1 := vertical hf y
      have h3 := abs_le.mp hx
      have h4 := abs_le.mp hy
      nlinarith [mul_nonneg (sub_nonneg.mpr h3.2) (sub_nonneg.mpr h4.1),
        mul_nonneg (sub_nonneg.mpr h4.2) (sub_nonneg.mpr h3.1)]
    have h3 : fluct f ≤ 2*fluct g + 2*fluct h + 2*(2^k:ℝ)^2 := by
      unfold fluct
      rw [ends]
      have he : (2:ℝ)*(2^k)^2 = ∑ _x : Cube k, ∑ _y : Cube k, (2:ℝ) := by
        simp [Cube];ring
      rw [he,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      rw [ends,ends,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum fun y _ => H x y
    rw [pow_succ _ k,Nat.cast_succ];linarith

def size (k : ℕ) : ℝ := 2^k

theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity

theorem cube_count (k : ℕ) : ((univ : Finset (Cube k)).card:ℝ) = size k := by simp [size,Cube]

theorem centered {f : Cube k → ℝ} (hf : Lip f) :
    ∃ u : ℝ, 4 * (∑ x, (f x - u)^2) ≤ (k:ℝ)*size k := by
  let u := (∑ x, f x) / size k
  have hn := size_pos k
  have he : ∑ x, (f x-u) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,cube_count]
    unfold u; field_simp
    ring
  have h1 : fluct f = 2*size k*(∑ x, (f x-u)^2) := by
    have h (x y : Cube k) :
        (f x-f y)^2 = (f x-u)^2+(f y-u)^2-2*(f x-u)*(f y-u) := by ring
    unfold fluct
    simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,he,mul_zero,sub_zero,
      sum_const,nsmul_eq_mul,cube_count]
    ring
  have h2 := cube_variance hf
  rw [h1] at h2
  change 2*(2*size k*(∑ x, (f x-u)^2)) ≤ (k:ℝ)*(size k)^2 at h2
  refine ⟨u, (mul_le_mul_iff_right₀ hn).mp ?_⟩
  nlinarith only [h2]

def distance (S : Finset (Cube k)) (D : ℕ) (x : Cube k) : ℕ :=
  (insert D (S.image (fun y => dist 1 x y))).min' (insert_nonempty _ _)

theorem distance_le (S : Finset (Cube k)) (D : ℕ) (x : Cube k) :
    distance S D x ≤ D := min'_le _ _ (mem_insert_self _ _)

theorem distance_point {S : Finset (Cube k)} (D : ℕ) (x : Cube k) (hy : y ∈ S) :
    distance S D x ≤ dist 1 x y :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hy))

theorem distance_or (S : Finset (Cube k)) (D : ℕ) (x : Cube k) :
    distance S D x = D ∨ ∃ y ∈ S, distance S D x = dist 1 x y := by
  have h : distance S D x ∈ insert D (S.image fun y => dist 1 x y) := min'_mem _ _
  simpa [eq_comm (a := distance S D x)] using h

theorem distance_lip (S : Finset (Cube k)) (D : ℕ) :
    Lip (fun x => distance S D x) := by
  have h (x y) : distance S D x ≤ dist 1 x y + distance S D y := by
    rcases distance_or S D y with e|⟨z,hz,e⟩
    · rw [e];exact (distance_le _ _ _).trans (Nat.le_add_left _ _)
    rw [e];exact (distance_point _ _ hz).trans (dist_triangle 1 _ _ _)
  intro x y
  rw [abs_le]
  have h1 := h x y
  have h2 := h y x
  rw [dist_symm 1 y x] at h2
  dsimp only
  constructor
  · rw [neg_le_sub_iff_le_add];exact_mod_cast (show distance S D y ≤ distance S D x + dist 1 x y by omega)
  rw [sub_le_iff_le_add]; exact_mod_cast h1

theorem separation {D : ℕ} {S T : Finset (Cube k)} (hd : 0 < D)
    (h : ∀ x ∈ S, ∀ y ∈ T, D ≤ dist 1 y x) :
    4 * (D:ℝ)^2 * S.card * T.card ≤ (k:ℝ)*size k*(S.card+(T.card:ℝ)) := by
  obtain ⟨u,hu⟩ := centered (distance_lip S D)
  have hS (x) (hx : x ∈ S) : distance S D x = 0 := by
    have h0 := distance_point D x hx
    rw [refl_dist] at h0;omega
  have hT (x) (hx : x ∈ T) : distance S D x = D := by
    rcases distance_or S D x with e|⟨y,hy,e⟩
    · exact e
    have := h y hy x hx;have := distance_le S D x;omega
  have h1 : Disjoint S T := disjoint_left.mpr fun x hx hy => by
    have := h x hx x hy;rw [refl_dist] at this;omega
  have h2 : (S.card:ℝ)*u^2+T.card*((D:ℝ)-u)^2 ≤
      ∑ x, ((distance S D x:ℝ)-u)^2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (S ∪ T)) (fun _ _ _ => sq_nonneg _))
    rw [sum_union h1,sum_congr (s₁ := S) rfl (fun x hx => by rw [hS x hx]),
      sum_congr (s₁ := T) rfl (fun x hx => by rw [hT x hx])]
    simp
  have h3 := mul_le_mul_of_nonneg_right (show 4*((S.card:ℝ)*u^2+T.card*((D:ℝ)-u)^2) ≤
    (k:ℝ)*size k by linarith) (show 0 ≤ S.card+(T.card:ℝ) by positivity)
  nlinarith only [h3,sq_nonneg ((S.card:ℝ)*u - T.card*((D:ℝ)-u))]

end Binary

end Variance

section PairCount

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

def black (k : ℕ) : Cube k := fun _ => true

def flip (x y : Cube k) (i : Fin k) : Bool := if x i then !(y i) else y i

theorem flip_again (x y : Cube k) : flip x (flip x y) = y := by
  funext i; simp [flip];split <;> simp_all

theorem flip_dist (x y z : Cube k) : dist 1 (flip z x) (flip z y) = dist 1 x y := by
  rw [← hdif,← hdif]
  congr 1
  ext i
  simp only [mem_dif,flip]
  split <;> simp

theorem antipodes (x : Cube k) : dist 1 (white k) x + dist 1 (black k) x = k := by
  rw [← hdif,← hdif]
  have h1 : Disjoint (dif (white k) x) (dif (black k) x) := by
    apply disjoint_left.mpr
    intro i
    simp [mem_dif,white,black]
  have h2 : dif (white k) x ∪ dif (black k) x = univ := by
    ext i; cases h : x i <;> simp [mem_dif,white,black,h]
  rw [← card_union_of_disjoint h1,h2,card_univ,Fintype.card_fin]

def weightWord (k w : ℕ) : Cube k := fun i => decide (i.val < w)

theorem weightWord_dist (h : w ≤ k) :
    dist 1 (white k) (weightWord k w) = w := by
  rw [← hdif]
  have he : (dif (white k) (weightWord k w)).image Fin.val = range w := by
    ext i
    simp only [mem_image,mem_dif,white,weightWord,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩;simpa using hi
    intro hi
    exact ⟨⟨i,hi.trans_le h⟩,by simp [hi],rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,he,card_range]

def U (k t w : ℕ) := ((outside (white k) (weightWord k w) t).card:ℝ) / size k

def atom (k j : ℕ) := (k.choose j:ℝ) / size k

theorem atom_sphere (k j : ℕ) : atom k j = ((sphere (white k) j).card:ℝ) / size k := by
  simp [atom,sphere_count]

def miss (R a b : ℕ) : ℝ := if R < min a b then 1 else 0

theorem outside_sum (x y : Cube k) (t : ℕ) :
    ((outside x y t).card:ℝ) = ∑ z, miss (2*t) (dist 1 x z) (dist 1 y z) := by
  unfold outside nearest miss
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem value (x y : Cube k) (t : ℕ) (h : dist 1 x y = w) :
    U k t w = ((outside x y t).card:ℝ) / size k := by
  have hw := h ▸ dist_le 1 x y
  have hx : flip x x = white k := by
    funext i;cases h : x i <;> simp [flip,white,h]
  have hd := flip_dist x y x
  rw [hx,h] at hd
  unfold U
  rw [outside_same _ (flip x y) t ((weightWord_dist hw).trans hd.symm),outside_sum,outside_sum]
  congr 1
  let e : Cube k ≃ Cube k := ⟨flip x,flip x,flip_again x,flip_again x⟩
  rw [← Equiv.sum_comp e (fun z => miss (2*t) (dist 1 (white k) z) (dist 1 (flip x y) z))]
  refine sum_congr rfl fun z _ => ?_
  change miss _ (dist 1 (white k) (flip x z)) (dist 1 (flip x y) (flip x z)) = _
  rw [← hx,flip_dist,flip_dist]

theorem antitone (t : ℕ) (h : w ≤ a) (hk : a ≤ k) : U k t a ≤ U k t w := by
  induction a,h using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih =>
    have h := (pair_monotone (weightWord k a) (weightWord k (a+1)) t (by
      rw [weightWord_dist hk,weightWord_dist (by omega)])).1
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (size_pos k).le).trans (ih (by omega))

theorem pair_equal (t : ℕ) (hw : Odd w) (hk : w+1 ≤ k) : U k t (w+1) = U k t w := by
  have h := (pair_monotone (weightWord k w) (weightWord k (w+1)) t (by
    rw [weightWord_dist hk,weightWord_dist (by omega)])).2 (by rw [weightWord_dist (by omega)];exact hw)
  unfold U;rw [h]

theorem odd_midpoint (t : ℕ) : U (4*t+1) t 0 = 1/2 := by
  let k := 4*t+1
  have h1 : U k t 0 * size k =
      ∑ z, miss (2*t) (dist 1 (white k) z) (dist 1 (white k) z) := by
    rw [value (white k) (white k) t (refl_dist _ _),div_mul_cancel₀ _ (size_pos _).ne',outside_sum]
  have h2 : U k t 0 * size k =
      ∑ z, miss (2*t) (dist 1 (black k) z) (dist 1 (black k) z) := by
    rw [value (black k) (black k) t (refl_dist _ _),div_mul_cancel₀ _ (size_pos _).ne',outside_sum]
  have h3 : U k t 0 * size k + U k t 0 * size k = size k := by
    have e := congrArg₂ (·+·) h1 h2
    apply e.trans
    rw [← sum_add_distrib]
    apply Eq.trans (sum_congr rfl (g := fun _ => (1:ℝ)) ?_)
    · simp [size]
    intro z _
    have := antipodes z
    unfold miss
    unfold k at *
    split_ifs <;> first | norm_num;done | omega
  change U k t 0 = _
  apply mul_right_cancel₀ (size_pos k).ne'
  linarith

theorem bit_dist : dist 1 (bit false) (bit true) = 1 := by rw [← hdif];simp [dif,bit]

theorem reverse_bit : dist 1 (bit true) (bit false) = 1 := by rw [dist_symm,bit_dist]

theorem neighbor (k t : ℕ) : U (k+1) t 1 = U k t 0 := by
  let u := white k
  let x := cat u (bit false)
  let y := cat u (bit true)
  have hd : dist 1 x y = 1 := by simp [x,y,hcat,refl_dist,bit_dist]
  rw [value x y t hd,value u u t (refl_dist _ _),outside_sum,outside_sum,ends]
  have h1 : size (k+1) = 2 * size k := by unfold size;ring
  rw [h1]
  simp only [x,y,hcat,refl_dist,bit_dist,reverse_bit,add_zero]
  simp [miss,sum_add_distrib]
  ring

theorem loss_aux (a b R : ℕ) :
    miss R a b + miss R (a+1) (b+1) -
      (miss R a (b+1) + miss R (a+1) b) = if a = R ∧ b = R then 1 else 0 := by
  unfold miss
  split_ifs <;> first | norm_num;done | omega

theorem even_loss {j : ℕ} (hj : j ≤ 2*t) :
    U (2*j+z+1) t (2*j) - U (2*j+z+1) t (2*j+1) =
      atom (2*j) j * atom z (2*t-j) / 2 := by
  let u := cat (white (2*j)) (white z)
  let v := cat (black (2*j)) (white z)
  let x := cat u (bit false)
  let y := cat v (bit false)
  let y' := cat v (bit true)
  have h : dist 1 u v = 2*j := by simp [u,v,hcat,refl_dist];rw [← hdif];simp [dif,white,black]
  have h0 : dist 1 x y = 2*j := by simp [x,y,hcat,h,refl_dist]
  have h1 : dist 1 x y' = 2*j+1 := by simp [x,y',hcat,h,bit_dist]
  rw [value x y t h0,value x y' t h1,← sub_div,outside_sum,outside_sum,ends,ends,
    ← sum_sub_distrib]
  have he (w) :
      (miss (2*t) (dist 1 x (cat w (bit false))) (dist 1 y (cat w (bit false))) +
       miss (2*t) (dist 1 x (cat w (bit true))) (dist 1 y (cat w (bit true)))) -
      (miss (2*t) (dist 1 x (cat w (bit false))) (dist 1 y' (cat w (bit false))) +
       miss (2*t) (dist 1 x (cat w (bit true))) (dist 1 y' (cat w (bit true)))) =
      if dist 1 u w = 2*t ∧ dist 1 v w = 2*t then 1 else 0 := by
    simpa [x,y,y',hcat,bit_dist,reverse_bit,refl_dist] using loss_aux (dist 1 u w) (dist 1 v w) (2*t)
  simp only [he]
  have hh : univ.filter (fun w => dist 1 u w = 2*t ∧ dist 1 v w = 2*t) =
      ((sphere (white (2*j)) j) ×ˢ (sphere (white z) (2*t-j))).image (splitCube (2*j) z) := by
    ext w
    obtain ⟨⟨p,q⟩,rfl⟩ := (splitCube (2*j) z).surjective w
    simp only [mem_filter,mem_image,Equiv.apply_eq_iff_eq,exists_eq_right,mem_product]
    change (_ ∧ (dist 1 u (cat p q) = _ ∧ dist 1 v (cat p q) = _)) ↔ _
    simp only [u,v,hcat,mem_univ,sphere,mem_filter,true_and]
    have := antipodes p
    omega
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,mul_one,card_image_of_injective _ (splitCube _ _).injective,
    card_product,atom_sphere,atom_sphere]
  unfold size
  rw [pow_succ,pow_add,Nat.cast_mul]
  ring

end Binary

end PairCount

section Atom

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

open Real

def peak (j : ℕ) := atom (2*j) j

theorem atom_pos (h : a ≤ n) : 0 < atom n a := div_pos
  (Nat.cast_pos.mpr (Nat.choose_pos h)) (size_pos n)

theorem peak_pos (j : ℕ) : 0 < peak j := atom_pos (by omega)

theorem size_succ (n : ℕ) : size (n+1) = 2*size n := by unfold size;ring

theorem step_atom (a z : ℕ) :
    (2*a+2*z+2:ℝ)*atom (2*a+(z+1)) a = (2*a+z+1:ℝ)*atom (2*a+z) a := by
  have h1 := Nat.add_one_mul_choose_eq (2*a+z) (a+z)
  rw [Nat.choose_symm_of_eq_add (show 2*a+z = a+z+a by omega),
    Nat.choose_symm_of_eq_add (show 2*a+z+1 = a+z+1+a by omega)] at h1
  have h2 : (2*a+z+1:ℝ)*((2*a+z).choose a:ℝ) =
      ((2*a+z+1).choose a:ℝ)*(a+z+1:ℝ) := by exact_mod_cast h1
  unfold atom
  rw [← Nat.add_assoc,size_succ]
  have := size_pos (2*a+z)
  field_simp
  linarith

theorem peak_step (j : ℕ) :
    (2*j+2:ℝ)*peak (j+1) = (2*j+1:ℝ)*peak j := by
  have h : peak (j+1) = atom (2*j+1) j := by
    have h1 : (2*(j+1)).choose (j+1) = 2*(2*j+1).choose j := by
      rw [show 2*(j+1)=2*j+1+1 by omega,Nat.choose_succ_succ',
        Nat.choose_symm_of_eq_add (show 2*j+1 = j+1+j by omega)]
      omega
    unfold peak atom
    rw [h1,show 2*(j+1)=2*j+1+1 by omega,size_succ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [h]
  simpa [peak] using step_atom j 0

theorem peak_bounds (j : ℕ) :
    1 ≤ (4*j+1:ℝ)*peak j^2 ∧ (2*j+1:ℝ)*peak j^2 ≤ 1 := by
  induction j with
  | zero => norm_num [peak,atom,size]
  | succ j ih =>
    have h := congrArg (fun x : ℝ => x^2) (peak_step j)
    have h1 := mul_le_mul_of_nonneg_right ih.1 (sq_nonneg (2*j+2:ℝ))
    have h2 := mul_le_mul_of_nonneg_right ih.2 (sq_nonneg (2*j+2:ℝ))
    have hp : 0 < (2*j+2:ℝ)^2 := by positivity
    rw [Nat.cast_succ]
    constructor
    · apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [h1,sq_nonneg (peak j),congrArg (fun x : ℝ => (4*((j:ℝ)+1)+1)*x) h]
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [h2,sq_nonneg (peak j),mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
      (sq_nonneg (peak j)),congrArg (fun x : ℝ => (2*((j:ℝ)+1)+1)*x) h]

theorem atom_bounds (a z : ℕ) :
    atom (2*a+z) a ≤ peak a ∧
    (2*a:ℝ)*(peak a-atom (2*a+z) a) ≤ (z:ℝ)^2*peak a := by
  induction z with
  | zero => simp [peak]
  | succ z ih =>
    have h := step_atom a z
    have h1 := atom_pos (by omega : a ≤ 2*a+(z+1))
    have h2 : atom (2*a+(z+1)) a ≤ atom (2*a+z) a := by
      apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*a+z+1 by positivity)).mp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) z) h1.le]
    refine ⟨h2.trans ih.1,?_⟩
    have h3 : (2*a:ℝ)*(atom (2*a+z) a - atom (2*a+(z+1)) a) ≤ (z+1:ℝ)*peak a := by
      have hp := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2*z+2 by positivity)
      nlinarith only [hp,h,mul_le_mul_of_nonneg_left ih.1 (show (0:ℝ) ≤ z+1 by positivity)]
    rw [Nat.cast_succ]
    nlinarith only [ih.2,h3,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (peak_pos a).le]

theorem first_peak (ht : 225 ≤ t) (hj : 2*a ≤ t) :
    70/100 ≤ √(t:ℝ)*peak a := by
  have h1 : (4*a+1:ℝ) ≤ (201/100)*(t:ℝ) := by
    have h' : (225:ℝ) ≤ t := by exact_mod_cast ht
    have h'' : (2:ℝ)*a ≤ t := by exact_mod_cast hj
    linarith
  have h2 := ((peak_bounds a).1.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)))
  have h3 : (√(t:ℝ)*peak a)^2 = (t:ℝ)*peak a^2 := by rw [mul_pow,sq_sqrt (by positivity)]
  have h4 := mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < t))) (peak_pos a)
  nlinarith only [h2,h3,h4]

theorem other_peak (ht : 225 ≤ t) (hu : 3*t ≤ 2*a) (hv : a ≤ 2*t)
    (hc : 25*z^2 ≤ t) : 32/100 ≤ √(t:ℝ)*atom (2*a+z) a := by
  have h1 : (4*a+1:ℝ) ≤ 9*(t:ℝ) := by
    have h' : (225:ℝ) ≤ t := by exact_mod_cast ht
    have h'' : (a:ℝ) ≤ 2*t := by exact_mod_cast hv
    linarith
  have h2 := ((peak_bounds a).1.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)))
  have h3 : (√(t:ℝ)*peak a)^2 = (t:ℝ)*peak a^2 := by rw [mul_pow,sq_sqrt (by positivity)]
  have h4 := mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < t))) (peak_pos a)
  have h5 : 1/3 ≤ √(t:ℝ)*peak a := by nlinarith only [h2,h3,h4]
  have h6 : (75:ℝ)*(z:ℝ)^2 ≤ 2*a := by
    exact_mod_cast (show 75*z^2 ≤ 2*a by omega)
  have h7 : (74/75)*peak a ≤ atom (2*a+z) a := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*a by
      exact_mod_cast (show 0 < 2*a by omega))).mp
    nlinarith only [(atom_bounds a z).2,mul_le_mul_of_nonneg_right h6 (peak_pos a).le]
  linarith [mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg t)]

end Binary

end Atom

section Super

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

open Real

theorem single_rec (k t : ℕ) :
    U (k+1) t 0 = U k t 0 + atom k (2*t)/2 := by
  have h := even_loss (z := k) (t := t) (by omega : 0 ≤ 2*t)
  simp [atom,size,neighbor] at h
  unfold atom size
  linarith

theorem single_limit (t c : ℕ) :
    U (4*t+1+c) t 0 ≤ 1/2 + (c:ℝ)*peak (2*t)/2 := by
  induction c with
  | zero => simp [odd_midpoint]
  | succ c ih =>
    rw [← Nat.add_assoc,single_rec,Nat.cast_succ]
    have h := (atom_bounds (2*t) (1+c)).1
    rw [show 2*(2*t)+(1+c) = 4*t+1+c by omega] at h
    linarith

theorem single_small (hc : 25*c^2 ≤ t) :
    U (4*t+1+c) t 0 ≤ 55/100 := by
  have h1 : 100*(c:ℝ)^2 ≤ 2*((2*t:ℕ):ℝ)+1 := by
    exact_mod_cast (show 100*c^2 ≤ 2*(2*t)+1 by omega)
  have h2 := (mul_le_mul_of_nonneg_right h1 (sq_nonneg (peak (2*t)))).trans
    (peak_bounds (2*t)).2
  have h3 : (c:ℝ)*peak (2*t) ≤ 1/10 := by nlinarith
  linarith [single_limit t c]

theorem accumulated_loss (ht : 225 ≤ t) (hc : 25*c^2 ≤ t) (hj : 2*a ≤ t) :
    (a+1:ℝ)*(112/1000) ≤ (t:ℝ)*(U (4*t+1+c) t 0 - U (4*t+1+c) t (2*a+1)) := by
  have each (a : ℕ) (hj : 2*a ≤ t) :
      112/1000 ≤ (t:ℝ)*(U (4*t+1+c) t (2*a)-U (4*t+1+c) t (2*a+1)) := by
    have h0 : 3*t ≤ 2*(2*t-a) := by omega
    have h1 := other_peak ht h0 (Nat.sub_le _ _) hc
    have h2 := first_peak ht hj
    have h3 := mul_le_mul h2 h1 (by norm_num) (by linarith)
    rw [mul_mul_mul_comm,← sq,sq_sqrt (by positivity)] at h3
    have h4 := even_loss (z := 2*(2*t-a)+c) (j := a) (t := t) (by omega)
    rw [show 2*a+(2*(2*t-a)+c)+1 = 4*t+1+c by omega] at h4
    have h5 := congrArg (fun u : ℝ => (t:ℝ)*u) h4
    unfold peak at h3
    linarith
  induction a with
  | zero => simpa using each 0 (by omega)
  | succ a ih =>
    have h1 := ih (by omega)
    have h2 := each (a+1) hj
    have h3 := antitone t (show 2*a+1 ≤ 2*(a+1) by omega)
      (show 2*(a+1) ≤ 4*t+1+c by omega)
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) t)]

theorem pair_small (ht : 225 ≤ t) (hc : 25*c^2 ≤ t) :
    U (4*t+1+c) t (t+1) ≤ 494/1000 := by
  have h1 := accumulated_loss ht hc (show 2*(t/2) ≤ t by omega)
  have h2 := antitone t (show 2*(t/2)+1 ≤ t+1 by omega) (show t+1 ≤ 4*t+1+c by omega)
  have h3 : (t:ℝ) ≤ 2*((t/2:ℕ):ℝ)+2 := by exact_mod_cast (show t ≤ 2*(t/2)+2 by omega)
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  apply (mul_le_mul_iff_right₀ ht').mp
  nlinarith only [h1,h3,mul_le_mul_of_nonneg_left h2 ht'.le,
    mul_le_mul_of_nonneg_left (single_small hc) ht'.le]

theorem three_small (ht : 2 ≤ t) :
    U (4*t+2) t 3 ≤ 1/2 - peak (2*t)/4 := by
  have h1 := pair_equal (k := 4*t+2) t (show Odd 1 from ⟨0,rfl⟩) (by omega)
  rw [neighbor,odd_midpoint] at h1
  have h2 := even_loss (z := 2*(2*t-1)+1) (j := 1) (t := t) (by omega)
  rw [show 2*1+(2*(2*t-1)+1)+1 = 4*t+2 by omega] at h2
  have h3 : atom (2*(2*t-1)+1) (2*t-1) = peak (2*t) := by
    have he (j : ℕ) : atom (2*j+1) j = peak (j+1) := by
      have h := step_atom j 0; simp only [Nat.zero_add,Nat.cast_zero,mul_zero,add_zero] at h
      apply (mul_right_injective₀ (by positivity : (2*j+2:ℝ) ≠ 0))
      dsimp only
      rw [peak_step];exact h
    rw [he,Nat.sub_add_cancel (by omega)]
  rw [h3] at h2
  have h4 : atom (2*1) 1 = 1/2 := by norm_num [atom,size]
  rw [h4] at h2
  norm_num at h1 h2
  linarith

end Binary

end Super

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
