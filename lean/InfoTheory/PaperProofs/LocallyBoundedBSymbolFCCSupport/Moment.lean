module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Varshamov
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Biclique

/-! Reflected lattice walks, quadratic moments and three-cluster concentration. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Box

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ}

def digit (B i : ℕ) : ℤ :=
  if i/B % 2 = 0 then (i%B : ℕ) else (B-1-i%B : ℕ)

/-- Reflected base-B expansion. Each consecutive pair differs by at most a unit step. -/
def walk (B : ℕ) : (d : ℕ) → ℕ → Fin d → ℤ
| 0, _ => Fin.elim0
| d+1, i => Fin.cons (digit B i) (walk B d (i/B))

theorem walk_bound (hB : 0 < B) (d i : ℕ) (a : Fin d) : |walk B d i a| ≤ (B:ℤ) := by
  induction d generalizing i with
  | zero => exact a.elim0
  | succ d ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [walk, Fin.cons_zero, digit]
      have hb := hB
      have := Nat.mod_lt i hb
      rw [abs_le]; split <;> omega
    | succ a => simpa [walk] using ih (i/B) a

theorem walk_inj (hB : 0 < B) (hi : i < B^d) (hj : j < B^d)
    (he : walk B d i = walk B d j) : i = j := by
  induction d generalizing i j with
  | zero => simp only [pow_zero] at *; omega
  | succ d ih =>
    rw [pow_succ] at hi hj
    have h : i/B = j/B := ih ((Nat.div_lt_iff_lt_mul hB).mpr hi)
      ((Nat.div_lt_iff_lt_mul hB).mpr hj) (by
        funext a; simpa [walk] using congrFun he a.succ)
    have h0 := congrFun he 0
    simp only [walk, Fin.cons_zero, digit, h] at h0
    have he' := Nat.div_add_mod i B
    rw [h] at he'
    have := Nat.div_add_mod j B
    have hi' := Nat.mod_lt i hB
    have hj' := Nat.mod_lt j hB
    split at h0 <;> omega

def tax (x y : Fin d → ℤ) := ∑ a, |x a - y a|

theorem tax_symm (x y : Fin d → ℤ) : tax x y = tax y x := by
  unfold tax
  exact sum_congr rfl (fun _ _ => abs_sub_comm _ _)

theorem tax_triangle (x y z : Fin d → ℤ) : tax x z ≤ tax x y + tax y z := by
  unfold tax
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem walk_step (hB : 0 < B) (d i : ℕ) :
    tax (walk B d i) (walk B d (i+1)) ≤ 1 := by
  induction d generalizing i with
  | zero => simp [tax]
  | succ d ih =>
    unfold tax
    rw [Fin.sum_univ_succ]
    simp only [walk,Fin.cons_zero,Fin.cons_succ,digit]
    have h := Nat.div_add_mod i B
    have hm := Nat.mod_lt i hB
    by_cases hr : i%B+1 < B
    · have he : i+1 = B*(i/B)+(i%B+1) := by omega
      have h1 : (i+1)/B = i/B := by rw [he,Nat.mul_add_div hB,Nat.div_eq_of_lt hr,add_zero]
      have h2 : (i+1)%B = i%B+1 := by rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
      simp only [h1,h2,sub_self,abs_zero,sum_const_zero,add_zero]
      rw [abs_le]
      split <;> omega
    · have he : i+1 = B*(i/B+1) := by rw [Nat.mul_succ]; omega
      have h1 : (i+1)/B = i/B+1 := by rw [he,Nat.mul_div_cancel_left _ hB]
      have h2 : (i+1)%B = 0 := by rw [he,Nat.mul_mod_right]
      rw [h1,h2]
      have hd : digit B i =
          (if (i/B+1)%2=0 then (0:ℤ) else ((B-1-0:ℕ):ℤ)) := by
        unfold digit
        split_ifs <;> omega
      unfold digit at hd
      rw [hd,Nat.cast_zero,sub_self,abs_zero,zero_add]
      exact ih (i/B)

theorem walk_tax (hB : 0 < B) (d i j : ℕ) (h : i ≤ j) :
    tax (walk B d i) (walk B d j) ≤ (j:ℤ)-i := by
  induction j, h using Nat.le_induction with
  | base => simp [tax]
  | succ j _ ih =>
    apply (tax_triangle _ (walk B d j) _).trans
    have := walk_step hB d j
    omega

def turn (i : Fin k) := min i.val (k-i.val)

def side (i : Fin k) := decide (i.val ≤ k-i.val)

theorem turn_inj {u v : Fin k} (h : turn u = turn v) (he : side u = side v) : u = v := by
  unfold turn at h
  simp [side] at he
  ext
  omega

theorem turn_close {u v : Fin k} (h : offset k u.val v.val < L) (hB : 0 < B) (d : ℕ) :
    tax (walk B d (turn u)) (walk B d (turn v)) ≤ (L:ℤ) := by
  unfold offset at h
  rcases le_total (turn u) (turn v) with h1|h1
  · apply (walk_tax hB d _ _ h1).trans
    unfold turn
    split at h <;> omega
  · rw [tax_symm]
    apply (walk_tax hB d _ _ h1).trans
    unfold turn
    split at h <;> omega

end Box

end Box

section Moment

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

/-- In every family with at most three nonzero weights, all but one have a common sign. -/
theorem sign_choice {U : Finset J} (hu : U.Nonempty) (hs : U.card ≤ 3)
    (w : J → ℤ) (hw : ∀ j ∈ U, w j ≠ 0) :
    ∃ z ∈ U, ∃ c : ℤ, |c| = 1 ∧ ∀ j ∈ U, j ≠ z → 1 ≤ c*w j := by
  have choose (P : J → Prop) [DecidablePred P] (hp : (U.filter P).card ≤ 1) :
      ∃ z ∈ U, ∀ j ∈ U, j ≠ z → ¬P j := by
    by_cases h : (U.filter P).Nonempty
    · obtain ⟨z,hz⟩ := h
      exact ⟨z,(mem_filter.mp hz).1,fun j hj h' h'' =>
        h' (card_le_one.mp hp _ (mem_filter.mpr ⟨hj,h''⟩) _ hz)⟩
    obtain ⟨z,hz⟩ := hu
    exact ⟨z,hz,fun j hj _ h' => h ⟨j,mem_filter.mpr ⟨hj,h'⟩⟩⟩
  by_cases h : (U.filter (fun j => w j < 0)).card ≤ 1
  · obtain ⟨z,hz,h'⟩ := choose (fun j => w j < 0) h
    refine ⟨z,hz,1,by simp,fun j hj h1 => ?_⟩
    have := h' j hj h1; have := hw j hj; omega
  have h' := card_filter_add_card_filter_not (s := U) (fun j => w j < 0)
  obtain ⟨z,hz,h''⟩ := choose (fun j => ¬ w j < 0) (by omega)
  refine ⟨z,hz,-1,by simp,fun j hj h1 => ?_⟩
  have := h'' j hj h1; omega

def energy (x z : Fin d → ℤ) := ∑ i, (x i - z i)^2

theorem energy_bound (x y z : Fin d → ℤ) {D : ℤ} (hd : 0 ≤ D)
    (hx : ∀ j, |x j - z j| ≤ D) (ht : tax x y ≤ (L:ℤ)) :
    |energy x z - energy y z| ≤ L*(2*D+L) := by
  unfold energy
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*D+L))
  unfold tax
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have h1 : |x j - y j| ≤ (L:ℤ) :=
    (single_le_sum (f := fun a => |x a-y a|) (fun _ _ => abs_nonneg _) hj).trans ht
  rw [show (x j-z j)^2-(y j-z j)^2 = (x j-y j)*(2*(x j-z j)-(x j-y j)) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  have := abs_le.mp (hx j)
  have := abs_le.mp h1
  omega

theorem moment_zero (v : I → Fin d → ℤ) (h0 : ∑ i, a i = 0)
    (h1 : ∀ j, ∑ i, a i*v i j = 0) (h2 : ∑ i, a i*energy (v i) 0 = 0) (z : Fin d → ℤ) :
    ∑ i, a i*energy (v i) z = 0 := by
  have he (i) : a i * energy (v i) z =
      a i*energy (v i) 0 + ∑ j, (a i * (z j)^2 - 2 * (a i * v i j) * z j) := by
    simp only [energy, Pi.zero_apply,sub_zero,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [he,sum_add_distrib,h2,zero_add]
  rw [sum_comm]
  simp [sum_sub_distrib,← sum_mul,← mul_sum,h0,h1]

theorem energy_large {U : Finset J} {w : J → ℤ} (x : J → Fin d → ℤ) (z : J)
    {c : ℤ} (hc : |c| = 1) (hp : ∀ j ∈ U, j ≠ z → 1 ≤ c*w j)
    (j : J) (hj : j ∈ U) (p : Fin d) :
    |x j p - x z p|^2 ≤ |∑ i ∈ U, w i * energy (x i) (x z)| := by
  let g (i : J) := c * w i * energy (x i) (x z)
  have h (i) (hi : i ∈ U) : energy (x i) (x z) ≤ g i := by
    by_cases e : i = z
    · subst i; simp [g,energy]
    exact le_mul_of_one_le_left (sum_nonneg (fun _ _ => sq_nonneg _)) (hp i hi e)
  rw [sq_abs]
  have h1 : (x j p - x z p)^2 ≤ energy (x j) (x z) :=
    single_le_sum (f := fun a => (x j a-x z a)^2) (fun _ _ => sq_nonneg _) (mem_univ p)
  have h2 := single_le_sum (f := g) (fun i hi =>
    (show 0 ≤ energy (x i) (x z) from sum_nonneg fun _ _ => sq_nonneg _).trans (h i hi)) hj
  refine (h1.trans ((h j hj).trans h2)).trans ((le_abs_self _).trans_eq ?_)
  simp only [g,mul_assoc,← mul_sum,abs_mul,hc,one_mul]

theorem regroup [DecidableEq J] (u : I → J) (f : J → ℤ) :
    (∑ j ∈ univ.image u, (∑ i ∈ univ.filter (fun i => u i = j), a i) * f j) =
      ∑ i, a i * f (u i) := by
  rw [← sum_fiberwise_of_maps_to (fun i (hi : i ∈ univ) => mem_image_of_mem u hi)
    (fun i => a i * f (u i))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end Box

end Moment

section Concentrate

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

theorem quadratic {D C : ℤ} (h : D^2 ≤ C*L*(2*D+L))
    (hc : 0 ≤ C) : D ≤ 3*C*L+L := by
  by_contra! he
  have h1 : (L:ℤ) ≤ D := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (show 2*D+L ≤ 3*D by omega)
    (show 0 ≤ C*L by positivity)
  have h3 := mul_lt_mul_of_pos_right (show 3*C*L < D by omega) (show 0 < D by nlinarith)
  nlinarith only [h,h2,h3]

def reach (C L : ℕ) := 2*(3*C*L+2*L)

/-- The primary checksums confine every surviving difference to one small box. -/
theorem concentrate [DecidableEq J] [Nonempty I] {C : ℕ} (u : I → J)
    (hu : (univ.image u).card ≤ 3)
    (hw : ∀ j ∈ univ.image u, (∑ i ∈ univ.filter (fun i => u i = j), a i) ≠ 0)
    (v : I → Fin d → ℤ) (x : J → Fin d → ℤ)
    (hL : ∀ i, tax (x (u i)) (v i) ≤ (L:ℤ))
    (ha : ∑ i, |a i| ≤ (C:ℤ))
    (h0 : ∑ i, a i = 0) (h1 : ∀ j, ∑ i, a i*v i j = 0)
    (h2 : ∑ i, a i*energy (v i) 0 = 0) (i i' : I) (p : Fin d) :
    |v i p - v i' p| ≤ (reach C L:ℤ) := by
  let U := univ.image u
  let w (j : J) := ∑ i ∈ univ.filter (fun i => u i = j), a i
  have hi (j) : u j ∈ U := mem_image_of_mem _ (mem_univ j)
  obtain ⟨z,hz,c,hc,hp⟩ := sign_choice (U := U) ⟨u i,hi i⟩ hu w hw
  let S := U ×ˢ (univ : Finset (Fin d))
  let g (e : J × Fin d) := |x e.1 e.2 - x z e.2|
  obtain ⟨⟨j,q⟩,hj,hmax⟩ := exists_max_image S g ⟨(z,p),mem_product.mpr ⟨hz,mem_univ _⟩⟩
  let D := |x j q - x z q|
  have hd : 0 ≤ D := abs_nonneg _
  have hm (i) (p) : |x (u i) p - x z p| ≤ D :=
    hmax (u i,p) (mem_product.mpr ⟨hi _,mem_univ _⟩)
  have hD : D^2 ≤ (C:ℤ)*L*(2*D+L) := by
    refine (energy_large x z hc hp j (mem_product.mp hj).1 q).trans ?_
    unfold w U
    rw [regroup u (fun j => energy (x j) (x z)),← sub_zero (∑ i, a i * _),
      ← moment_zero v h0 h1 h2 (x z),← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (L:ℤ)*(2*D+L)))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (energy_bound _ _ _ hd (hm i) (hL i)) (abs_nonneg _)
  have hD' := quadratic hD (Int.natCast_nonneg _)
  have close (i) : |v i p - x z p| ≤ L+D := by
    have h := single_le_sum (f := fun j => |x (u i) j - v i j|)
      (fun _ _ => abs_nonneg _) (mem_univ p)
    apply (abs_sub_le _ (x (u i) p) _).trans
    rw [abs_sub_comm (v i p)]
    exact add_le_add (h.trans (hL i)) (hm i p)
  apply (abs_sub_le _ (x z p) _).trans
  rw [abs_sub_comm (x z p)]
  unfold reach
  push_cast
  have := close i
  have := close i'
  omega

end Box

end Concentrate

section Weight

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

def residue (n : ℕ) (a : ℤ) : Fin (n+1) :=
  ⟨(a%((n:ℤ)+1)).toNat,by
    have := Int.emod_lt_of_pos a (show (0:ℤ) < n+1 by omega)
    omega⟩

theorem residue_unique {x y : ℤ} {n : ℕ} (he : residue n x = residue n y)
    (hd : |x-y| ≤ (n:ℤ)) : x = y := by
  let r : ℤ := (n:ℤ)+1
  have hr : 0 < r := by unfold r; omega
  have h' : (x%r).toNat = (y%r).toNat := congrArg Fin.val he
  have hx := Int.emod_nonneg x hr.ne'
  have hy := Int.emod_nonneg y hr.ne'
  have ex := Int.emod_add_mul_ediv x r
  have ey := Int.emod_add_mul_ediv y r
  have hh : r = (n:ℤ)+1 := rfl
  have := abs_le.mp hd
  rcases lt_trichotomy (x/r) (y/r) with h|h|h
  · have h1 := mul_le_mul_of_nonneg_left (show x/r+1 ≤ y/r by omega) hr.le
    rw [mul_add,mul_one] at h1; omega
  · rw [h] at ex; omega
  · have h1 := mul_le_mul_of_nonneg_left (show y/r+1 ≤ x/r by omega) hr.le
    rw [mul_add,mul_one] at h1; omega

def tone (L : ℕ) (i : Fin k) := 2*(turn i%(L+1)) + (side i).toNat

theorem tone_bound (L : ℕ) (i : Fin k) : tone L i ≤ 2*L+1 := by
  unfold tone
  have := Nat.mod_lt (turn i) (by omega : 0 < L+1)
  cases side i <;> simp <;> omega

theorem tone_unique {u v z : Fin k} (hu : offset k u.val z.val < L)
    (hv : offset k v.val z.val < L) (he : tone L u = tone L v) : u = v := by
  unfold tone at he
  have hs : side u = side v := by
    cases h : side u <;> cases h' : side v <;> simp [h,h'] at * <;> omega
  apply turn_inj _ hs
  have he' : turn u%(L+1) = turn v%(L+1) := by rw [hs] at he; omega
  have h1 := Nat.div_add_mod (turn u) (L+1)
  have h2 := Nat.div_add_mod (turn v) (L+1)
  have hx : turn u ≤ turn v+L ∧ turn v ≤ turn u+L := by
    simp only [side,decide_eq_decide] at hs
    unfold turn offset at *
    split_ifs at * <;> omega
  rcases lt_trichotomy (turn u/(L+1)) (turn v/(L+1)) with h|h|h
  · have h' := Nat.mul_le_mul_left (L+1) h
    rw [Nat.mul_succ] at h'; omega
  · rw [h] at h1; omega
  · have h' := Nat.mul_le_mul_left (L+1) h
    rw [Nat.mul_succ] at h'; omega

def base (q L : ℕ) := L*q+1

def weight (q L : ℕ) (i : Fin k) := (base q L:ℤ)^tone L i

def total (q L : ℕ) := L * (base q L)^(2*L+1) * q

variable {q : ℕ}

theorem total_bound {f : I → Fin k} {g : I → ℤ} (h : Fintype.card I ≤ L)
    (hg : ∀ i, |g i| ≤ (q:ℤ)) :
    ∑ i, |weight q L (f i) * g i| ≤ (total q L:ℤ) := by
  have hb : 1 ≤ (base q L:ℤ) := by simp [base]; positivity
  apply le_trans (sum_le_sum (g := fun _ => (base q L:ℤ)^(2*L+1)*q) ?_)
  · simp only [sum_const,card_univ,nsmul_eq_mul,total,Nat.cast_mul,Nat.cast_pow]
    rw [← mul_assoc]
    gcongr
  intro i _
  rw [abs_mul,weight,abs_of_nonneg (by positivity : 0 ≤ (base q L:ℤ)^_)]
  exact mul_le_mul (pow_le_pow_right₀ hb (tone_bound _ _)) (hg i) (abs_nonneg _) (by positivity)

theorem local_sum {f : I → Fin k} {g : I → ℤ} (h : Fintype.card I ≤ L)
    (hg : ∀ i, |g i| ≤ (q:ℤ)) (hn : ∀ i, g i ≠ 0) (hi : Function.Injective f)
    (S : Finset I) (hs : S.Nonempty) (z : Fin k)
    (hz : ∀ i ∈ S, offset k (f i).val z.val < L) :
    ∑ i ∈ S, weight q L (f i)*g i ≠ 0 := by
  obtain ⟨i,his,hm⟩ := exists_max_image S (tone L ∘ f) hs
  have hb : 1 ≤ (base q L:ℤ) := by simp [base]; positivity
  have h' (j) (hj : j ∈ S.erase i) : tone L (f j) < tone L (f i) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (hm j hj) (fun e => hne (hi (tone_unique (hz j hj) (hz i his) e)))
  have hp : 0 < (base q L:ℤ)^tone L (f i) := pow_pos (by omega) _
  intro he
  rw [← add_sum_erase _ _ his,add_eq_zero_iff_eq_neg] at he
  have h0 := congrArg abs he
  rw [abs_mul,abs_neg,weight,abs_of_pos hp] at h0
  have h1 := le_mul_of_one_le_right hp.le (show 1 ≤ |g i| by have := abs_pos.mpr (hn i); omega)
  rw [h0] at h1
  have h2 := h1.trans (abs_sum_le_sum_abs _ _)
  have hs' : (S.erase i).card ≤ L := (card_le_univ _).trans h
  by_cases e : tone L (f i) = 0
  · have emp : S.erase i = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := h' j hj; omega
    rw [emp,sum_empty] at h2; omega
  let P := (base q L:ℤ)^(tone L (f i)-1)
  have hp' : 0 < P := pow_pos (by omega) _
  have hx (j) (hj : j ∈ S.erase i) : |weight q L (f j)*g j| ≤ P*q := by
    rw [abs_mul,weight,abs_of_nonneg (by positivity : 0 ≤ (base q L:ℤ)^_)]
    exact mul_le_mul (pow_le_pow_right₀ hb (by have := h' j hj;omega)) (hg j) (abs_nonneg _) hp'.le
  have h3 := h2.trans (sum_le_sum hx)
  rw [sum_const,nsmul_eq_mul] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (show ((S.erase i).card:ℤ) ≤ L by exact_mod_cast hs')
    (show 0 ≤ P*q by positivity))
  have h5 : (base q L:ℤ)^tone L (f i) = P*(L*q+1) := by
    unfold P
    rw [show (L:ℤ)*q+1 = base q L by simp [base],← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [h5] at h4
  nlinarith

end Box

end Weight

section Checksum

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

variable {q : ℕ} (e : A ↪ Fin q)

def diff (x y : Fin k → A) (i : Fin k) : ℤ :=
  ((e (x i)).val:ℤ) - (e (y i)).val

theorem diff_bound (x y : Fin k → A) (i : Fin k) : |diff e x y i| ≤ ((q-1:ℕ):ℤ) := by
  unfold diff
  rw [abs_le]; omega

def coeff (L : ℕ) (x y : Fin k → A) (i : ↥(dif x y)) := weight q L i.val * diff e x y i.val

def checksum (L n : ℕ) (F : Fin k → ℤ) (x : Fin k → A) :=
  residue (total q L*n) (∑ i, weight q L i * (e (x i)).val * F i)

theorem coeff_bound {x y : Fin k → A} (h : (dif x y).card ≤ L) :
    ∑ i, |coeff e L x y i| ≤ (total q L:ℤ) := by
  refine total_bound (f := fun i : ↥(dif x y) => i.val) (g := fun i => diff e x y i.val)
    (by simpa only [Fintype.card_coe] using h) ?_
  intro i
  have := diff_bound e x y i.val; omega

theorem check_eq {x y : Fin k → A} {n : ℕ} (h : (dif x y).card ≤ L)
    {F : Fin k → ℤ} (hf : ∀ i, |F i| ≤ (n:ℤ))
    (he : checksum e L n F x = checksum e L n F y) :
    ∑ i, coeff e L x y i * F i.val = 0 := by
  have h1 : (∑ i, weight q L i * (e (x i)).val * F i) -
      (∑ i, weight q L i * (e (y i)).val * F i) = ∑ i, coeff e L x y i * F i.val := by
    rw [← sum_sub_distrib]
    rw [← sum_subset (subset_univ (dif x y)) (by
      intro i _ hi
      have hxy : x i = y i := by simpa [mem_dif] using hi
      rw [hxy,sub_self])]
    rw [(dif x y).sum_subtype (p := (· ∈ dif x y)) (by simp)]
    exact sum_congr rfl fun _ _ => by simp [coeff,diff,mul_sub,sub_mul]
  rw [← h1,sub_eq_zero]
  refine residue_unique he ?_
  rw [h1,Nat.cast_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (coeff_bound e h) (Nat.cast_nonneg n))
  rw [sum_mul]
  exact sum_le_sum fun i _ => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hf i.val) (abs_nonneg _)

def vector (B d : ℕ) (i : Fin k) := walk B d (turn i)

theorem vector_energy (hb : 0 < B) (d : ℕ) (i : Fin k) :
    |energy (vector B d i) 0| ≤ ((d*B^2:ℕ):ℤ) := by
  unfold energy
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum (g := fun _ => (B:ℤ)^2) ?_) (by simp)
  intro j _
  have := walk_bound hb d (turn i) j
  simp only [Pi.zero_apply,sub_zero,abs_pow,vector]
  gcongr

abbrev Primary (q L B d : ℕ) :=
  Fin (total q L*1+1) × (Fin d → Fin (total q L*B+1)) × Fin (total q L*(d*B^2)+1)

def primary (L B d : ℕ) (x : Fin k → A) : Primary q L B d :=
  (checksum e L 1 (fun _ => 1) x,fun j => checksum e L B (fun i => vector B d i j) x,
    checksum e L (d*B^2) (fun i => energy (vector B d i) 0) x)

end Box

end Checksum

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
