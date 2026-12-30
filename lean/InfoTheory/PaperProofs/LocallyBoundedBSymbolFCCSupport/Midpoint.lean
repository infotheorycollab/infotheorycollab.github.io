module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.PairCounts

/-! Binary rigidity, the super-midpoint window and the global five-fiber structure. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section FiberStats

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

variable (f : Cube k → Fin M)

def fiber (f : Cube k → Fin M) (i : Fin M) := univ.filter fun x => f x = i
def unseen (f : Cube k → Fin M) (t : ℕ) (i : Fin M) :=
  univ.filter fun x => i ∉ (ball x 1 (2*t)).image f

def absent (f : Cube k → Fin M) (t : ℕ) (i : Fin M) := ((unseen f t i).card:ℝ) / size k

theorem absent_nonneg (i : Fin M) (t : ℕ) : 0 ≤ absent f t i :=
  div_nonneg (Nat.cast_nonneg _) (size_pos _).le

theorem invisible {i : Fin M} (hx : x ∈ fiber f i) (hy : y ∈ unseen f t i) :
    2*t < dist 1 y x := by
  by_contra! hn
  exact (mem_filter.mp hy).2 (mem_image.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,hn⟩,(mem_filter.mp hx).2⟩)

theorem pair_bound {i : Fin M} (hx : x ∈ fiber f i) (hy : y ∈ fiber f i)
    (hd : w ≤ dist 1 x y) (t : ℕ) : absent f t i ≤ U k t w := by
  apply le_trans _ (antitone t hd (dist_le 1 x y))
  rw [value x y t rfl]
  apply div_le_div_of_nonneg_right _ (size_pos _).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  have h1 := invisible f hx hz
  have h2 := invisible f hy hz
  rw [dist_symm] at h1 h2
  exact mem_filter.mpr ⟨mem_univ _,lt_min h1 h2⟩

theorem single_bound (hu : Function.Surjective f) (t : ℕ) (i : Fin M) :
    absent f t i ≤ U k t 0 := by
  obtain ⟨x,hx⟩ := hu i
  have h : x ∈ fiber f i := mem_filter.mpr ⟨mem_univ _,hx⟩
  exact pair_bound f h h (Nat.zero_le _) t

theorem neighbor_bound {i : Fin M} (h : 2 ≤ (fiber f i).card) (t : ℕ) :
    absent f t i ≤ U k t 1 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
  apply pair_bound f hx hy
  rw [← hdif]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
  exact card_pos.mpr ⟨j,mem_dif.mpr hj⟩

theorem total_fibers : ∑ i, ((fiber f i).card:ℝ) = size k := by
  simp only [fiber,card_eq_sum_ones,Nat.cast_sum,sum_filter]
  rw [sum_comm]
  simp [size]

theorem missing (hf : Local f 1 t 3) : (M:ℝ)-3 ≤ ∑ i, absent f t i := by
  unfold absent
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,le_div_iff₀ (size_pos _)]
  simp only [unseen,card_eq_sum_ones,Nat.cast_sum,sum_filter]
  rw [sum_comm]
  have he : ((M:ℝ)-3)*size k = ∑ _x : Cube k, ((M:ℝ)-3) := by
    rw [sum_const,nsmul_eq_mul,cube_count,mul_comm]
  rw [he]
  apply sum_le_sum
  intro x _
  push_cast
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let S := (ball x 1 (2*t)).image f
  have h1 : S.card ≤ 3 := by unfold S;convert hf x using 3
  have h2 : (univ.filter fun i => i ∉ S) = univ \ S := by ext;simp
  rw [h2,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have h3 : M ≤ M-S.card+3 := by omega
  linarith [show (M:ℝ) ≤ ((M-S.card:ℕ):ℝ)+3 by exact_mod_cast h3]

theorem largest (t : ℕ) :
    ∃ i, size k ≤ (M:ℝ)*(fiber f i).card ∧
      (4*(2*t+1:ℝ)^2 - (M:ℝ)*k)*absent f t i ≤ k := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ (fun i => (fiber f i).card)
    ⟨f (white k),mem_univ _⟩
  have h1 : size k ≤ (M:ℝ)*(fiber f i).card := by
    rw [← total_fibers f]
    apply le_trans (sum_le_sum (fun j hj => Nat.cast_le.mpr (hmax j hj))) (by simp)
  have h2 := separation (show 0 < 2*t+1 by omega)
    (S := fiber f i) (T := unseen f t i) (fun _ hx _ hy => invisible f hx hy)
  push_cast at h2
  have h3 : 0 < ((fiber f i).card:ℝ) := pos_of_mul_pos_right ((size_pos _).trans_le h1) (by positivity)
  refine ⟨i,h1,?_⟩
  unfold absent
  rw [← mul_div_assoc,div_le_iff₀ (size_pos _)]
  apply (mul_le_mul_iff_right₀ h3).mp
  nlinarith only [h2,mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k:ℝ)*(unseen f t i).card by positivity)]

theorem missing_rest (hf : Local f 1 t 3) (i : Fin M) {p : ℝ}
    (hp : ∀ j, j ≠ i → absent f t j ≤ p) :
    (M:ℝ)-3 ≤ absent f t i + ((M:ℝ)-1)*p := by
  have hm : 1 ≤ M := Nat.zero_lt_of_lt i.isLt
  apply (missing f hf).trans
  rw [← add_sum_erase _ _ (mem_univ i)]
  apply add_le_add le_rfl
  refine (sum_le_sum (fun j hj => hp j (mem_erase.mp hj).1)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub hm,Nat.cast_one]

end Binary

end FiberStats

section Minimal

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

def close (t : ℕ) (x y : Cube k) := dist 1 x y ≤ 2*t

theorem close_self (t : ℕ) (x : Cube k) : close t x x := by simp [close,refl_dist]
theorem close_sym (t : ℕ) (x y : Cube k) : close t x y → close t y x := by
  simp [close,dist_symm 1 y x]

theorem same_graph (f : Cube k → Y) (t : ℕ) :
    nearGraph (close t) f = conflict f 1 (2*t) := by
  funext x y; simp [nearGraph,conflict,close,and_comm]

theorem same_local [Fintype Y] (f : Cube k → Y) (t : ℕ) :
    Bounded (close t) f 3 ↔ Local f 1 t 3 := by
  have he (u : Cube k) : observed f (close t u) = (ball u 1 (2*t)).image f := by
    ext i; simp [mem_observed,close,ball]
  simp [Bounded,Local,he]

def Bad (k t M : ℕ) :=
  ∃ f : Cube k → Fin M, Function.Surjective f ∧ Local f 1 t 3 ∧ 4 ≤ chi f 1 t

theorem transfer {Z : Type} (f : Cube k → Y) (g : Cube k → Z)
    (he : ∀ x y, f x = f y ↔ g x = g y) (hf : Local f 1 t 3) (hc : 4 ≤ chi f 1 t) :
    Local g 1 t 3 ∧ 4 ≤ chi g 1 t := by
  have h : conflict g 1 (2*t) = conflict f 1 (2*t) := by
    funext x y; simp [conflict,Ne,he]
  refine ⟨fun x => le_trans ?_ (hf x),by rwa [chi,h]⟩
  let H := fun y : ↥((ball x 1 (2*t)).image g) => (mem_image.mp y.property).choose
  have hh (y) : H y ∈ ball x 1 (2*t) ∧ g (H y) = y.val :=
    (mem_image.mp y.property).choose_spec
  rw [← card_attach]
  apply card_le_card_of_injOn (fun y => f (H y))
  · intro y _; exact mem_image.mpr ⟨_,(hh y).1,rfl⟩
  intro u _ v _ huv
  exact Subtype.ext ((hh u).2.symm.trans (((he _ _).mp huv).trans (hh v).2))

theorem compress {f : Cube k → Y} (hf : Local f 1 t 3) (hc : 4 ≤ chi f 1 t) :
    Bad k t (univ.image f).card := by
  let S := univ.image f
  let E := Fintype.equivFinOfCardEq (show Fintype.card ↥S = S.card by simp)
  let g := fun x => E ⟨f x,mem_image_of_mem _ (mem_univ x)⟩
  refine ⟨g,?_,transfer f g (fun x y => by simp [g]) hf hc⟩
  intro i
  obtain ⟨x,_,hx⟩ := mem_image.mp (E.symm i).property
  exact ⟨x,(Equiv.eq_symm_apply E).mp (Subtype.ext hx)⟩

theorem at_least_five {f : Cube k → Fin M} (hf : Local f 1 t 3) (hc : 4 ≤ chi f 1 t) :
    5 ≤ M := by
  by_contra! hn
  let g := fun x => Fin.castLE hn.le (f x)
  obtain ⟨hl,hd⟩ := transfer f g (fun x y => by simp [g]) hf hc
  have he : 4 ≤ chrom (nearGraph (close t) g) := by rwa [same_graph]
  obtain ⟨S,hs,hg⟩ := six_members (close_self t) (close_sym t)
    ((same_local g t).mpr hl) he ⟨M,hn⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have : (f x).val = M := congrArg Fin.val (hg x hx)
  omega

theorem minimal_bad (hb : ∃ M, Bad k t M) :
    ∃ M, ∃ f : Cube k → Fin M, Function.Surjective f ∧ Local f 1 t 3 ∧ 4 ≤ chi f 1 t ∧
      ∀ i, 2 ≤ (fiber f i).card := by
  let M := Nat.find hb
  obtain ⟨f,hs,hf,hc⟩ := show Bad k t M from Nat.find_spec hb
  have hm := at_least_five hf hc
  have hu : used f = univ := by ext i; simp [used,mem_observed,hs i]
  have hn (g : Cube k → Fin M) (hl : Bounded (close t) g 3)
      (he : nearGraph (close t) g = nearGraph (close t) f) : (used f).card ≤ (used g).card := by
    have he' : used g = @image _ _ (fun a b => Classical.propDecidable (a=b)) g univ := by ext; simp [used,mem_observed]
    rw [hu,card_univ,Fintype.card_fin,he']
    rw [same_graph,same_graph] at he
    exact Nat.find_min' hb (compress ((same_local g t).mp hl) (by rwa [chi,he]))
  refine ⟨M,f,hs,hf,hc,fun i => ?_⟩
  have h := minimal_fiber (close_self t) (close_sym t) ((same_local f t).mpr hf)
    (show i ∈ used f by simp [hu]) hn (fiber f i) (by simp [fiber])
  rw [hu,card_univ,Fintype.card_fin] at h
  omega

theorem five_bound (f : Cube k → Fin 5) (hs : Function.Surjective f) (hk : t < k)
    (hf : Local f 1 t 3) (hc : 4 ≤ chi f 1 t) (i : Fin 5) :
    absent f t i ≤ U k t (t+1) := by
  let H := fun x y : Cube k => dist 1 x y ≤ t
  have he : squareGraph H = close t := by funext x y; exact propext (hamming_square t x y)
  obtain ⟨x,hx⟩ := hs i
  obtain ⟨y,hy,hd⟩ := no_inclusion (H := H) (fun v => by simp [H,refl_dist])
    (fun u v => by simp [H,dist_symm 1 u v]) (hamming_inclusion hk)
    (f := f) (by rwa [he,same_local]) (by rwa [he,same_graph]) i x
  exact pair_bound f (mem_filter.mpr ⟨mem_univ _,hx⟩) (mem_filter.mpr ⟨mem_univ _,hy⟩)
    (Nat.lt_of_not_ge hd) t

end Binary

end Minimal

section WindowBound

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

theorem total_bound (f : Cube k → Fin M) (hf : Local f 1 t 3)
    {p : ℝ} (hp : ∀ i, absent f t i ≤ p) :
    (M:ℝ)-3 ≤ M*p := by
  refine (missing f hf).trans ((sum_le_sum (fun i _ => hp i)).trans ?_)
  simp

theorem window (hk : t < k) {p q : ℝ} (hp : U k t 1 ≤ p) (hp' : p ≤ 55/100)
    (hq : U k t (t+1) ≤ q)
    (h6 : (k:ℝ) < (4*(2*t+1:ℝ)^2 - 6*k)*(3-5*p))
    (h5 : (k:ℝ) < (4*(2*t+1:ℝ)^2 - 5*k)*(2-4*q))
    (hpos : 6*(k:ℝ) ≤ 4*(2*t+1:ℝ)^2) :
    X Bool k 1 t 3 ≤ 3 := by
  apply X_le
  intro Y g hg
  by_contra! hn
  obtain ⟨M,f,hs,hf,hc,h2⟩ := minimal_bad ⟨_,compress hg hn⟩
  have hm := at_least_five hf hc
  have hall (i) := (neighbor_bound f (h2 i) t).trans hp
  have hM : M ≤ 6 := by
    have h := total_bound f hf hall
    by_contra! h7
    have : (7:ℝ) ≤ M := by exact_mod_cast h7
    nlinarith
  obtain ⟨i,_,hi⟩ := largest f t
  rcases (show M = 5 ∨ M = 6 by omega) with rfl | rfl
  · have h := missing_rest f hf i (fun j _ => (five_bound f hs hk hf hc j).trans hq)
    norm_num at h hi
    nlinarith only [hi,h5,mul_le_mul_of_nonneg_left
      (show 2-4*q ≤ absent f t i by linarith)
      (show 0 ≤ 4*(2*t+1:ℝ)^2 - 5*k by linarith [Nat.cast_nonneg (α:=ℝ) k])]
  · have h := missing_rest f hf i (fun j _ => hall j)
    norm_num at h hi
    nlinarith only [hi,h6,mul_le_mul_of_nonneg_left
      (show 3-5*p ≤ absent f t i by linarith)
      (show 0 ≤ 4*(2*t+1:ℝ)^2 - 6*k by linarith)]

theorem root_window (ht : 225 ≤ t) (hc : 25*c^2 ≤ t) :
    X Bool (4*t+1+c) 1 t 3 ≤ 3 := by
  have h1 := (antitone t (show 0 ≤ 1 by decide) (show 1 ≤ 4*t+1+c by omega)).trans (single_small hc)
  have h2 : (225:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (c:ℝ) ≤ t := by exact_mod_cast (show c ≤ t by nlinarith)
  apply window (by omega) h1 le_rfl (pair_small ht hc) <;> push_cast <;> nlinarith

theorem peak_test {d : ℝ} (hd : 0 ≤ d) (h : (8*t+1:ℝ) < d^2) :
    1 < d*peak (2*t) := by
  have h1 := (peak_bounds (2*t)).1
  push_cast at h1
  have hp := peak_pos (2*t)
  have h2 := mul_lt_mul_of_pos_right h (sq_pos_of_pos hp)
  nlinarith only [h1,h2,mul_nonneg hd hp.le]

theorem two_window (ht : 2 ≤ t) : X Bool (4*t+2) 1 t 3 ≤ 3 := by
  have h1 : U (4*t+2) t 1 ≤ 1/2 := by rw [neighbor,odd_midpoint]
  have h2 := (antitone t (show 3 ≤ t+1 by omega) (show t+1 ≤ 4*t+2 by omega)).trans (three_small ht)
  have h3 : (2:ℝ) ≤ t := by exact_mod_cast ht
  apply window (by omega) h1 (by norm_num) h2
  · push_cast; nlinarith
  · have h := peak_test (t := t) (show (0:ℝ) ≤ 4*t-3 by linarith) (by nlinarith)
    push_cast
    nlinarith only [mul_lt_mul_of_pos_left h (show (0:ℝ) < 4*t+2 by positivity)]
  · push_cast; nlinarith

theorem exact_window (ht : 2 ≤ t) (hk : 2 ≤ k) (hd : k ≤ 4*t + max 2 (Nat.sqrt t/5)) :
    X Bool k 1 t 3 = 3 ∧
    InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC.R Bool k 1 t 3 = 3*t ∧
    N Bool 3 1 (2*t) = 3*t := by
  have h : X Bool k 1 t 3 ≤ 3 := by
    by_cases h1 : k ≤ 4*t+2
    · exact (hamming_mono h1 t 3).1.trans (two_window ht)
    have h2 : 15 ≤ Nat.sqrt t := by omega
    have h3 := Nat.sqrt_le t
    have h4 : 225 ≤ t := by nlinarith
    let c := Nat.sqrt t / 5 - 1
    have hc : 25*c^2 ≤ t := by
      have : 5*c ≤ Nat.sqrt t := by unfold c;omega
      nlinarith
    exact (hamming_mono (by unfold c;omega : k ≤ 4*t+1+c) t 3).1.trans (root_window h4 hc)
  exact ⟨le_antisymm h (three_lower (by omega) hk),binary_exact (by simp) hk (by omega)
    (by decide) (by decide) (h.trans (by decide))⟩

end Binary

end WindowBound

section Global

variable {k r t b m l : ℕ} {A Y : Type}

namespace Binary

variable {n R M c w a z : ℕ} {x y : Cube k}

theorem half_loss (t : ℕ) : U (4*t+1) t 1 = 1/2 - peak (2*t)/2 := by
  have h := even_loss (z := 4*t) (j := 0) (t := t) (by omega)
  rw [show 2*0+(4*t)+1 = 4*t+1 by omega,odd_midpoint] at h
  simp only [mul_zero,zero_add,Nat.sub_zero] at h
  rw [show atom 0 0 = 1 by norm_num [atom,size],show atom (4*t) (2*t) = peak (2*t) by
    unfold peak; rw [show 2*(2*t) = 4*t by omega]] at h
  linarith

theorem before_half (hk : k ≤ 4*t) : U k t 0 ≤ 1/2-peak (2*t)/2 := by
  rw [← half_loss,neighbor]
  suffices h : ∀ n, k ≤ n → U k t 0 ≤ U n t 0 from h _ hk
  intro n hk
  induction n,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    rw [single_rec]
    have ha : 0 ≤ atom n (2*t) := div_nonneg (Nat.cast_nonneg _) (size_pos _).le
    exact le_trans ih (by linarith)

theorem global_size {f : Cube k → Fin M} (hs : Function.Surjective f)
    (hf : Local f 1 t 3) (ht : 1 ≤ t) (hk : k ≤ 4*t) : M ≤ 4 := by
  by_contra! h
  have hall (i) := (single_bound f hs t i).trans (before_half hk)
  have hm := total_bound f hf hall
  have hp := peak_pos (2*t)
  have h5 : (5:ℝ) ≤ M := by exact_mod_cast h
  have h6 : M = 5 := by
    by_contra hn
    have : (6:ℝ) ≤ M := by exact_mod_cast (show 6 ≤ M by omega)
    nlinarith
  subst M
  obtain ⟨i,_,hi⟩ := largest f t
  have h1 := missing_rest f hf i (fun j _ => hall j)
  norm_num at hi h1
  have h2 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (k:ℝ) ≤ 4*t := by exact_mod_cast hk
  have h4 := peak_test (t:=t) (show (0:ℝ) ≤ 4*t by positivity) (by nlinarith)
  have h8 : (0:ℝ) < 4*(2*t+1:ℝ)^2 - 5*k := by nlinarith
  have h7 : (4*t:ℝ)*(4*t) < 2*(4*(2*t+1:ℝ)^2 - 5*k) := by nlinarith
  nlinarith only [h3,hi,mul_le_mul_of_nonneg_left
    (show 2*peak (2*t) ≤ absent f t i by linarith) h8.le,
    mul_lt_mul_of_pos_right h7 hp,mul_lt_mul_of_pos_left h4 (show (0:ℝ) < 4*t by linarith)]

theorem weighted_threshold (ht : 2 ≤ t) :
    (298:ℝ)*(4*t+1) < 99*(4*(2*t+1:ℝ)^2)*peak (2*t) := by
  by_cases hh : t = 2
  · subst t;norm_num [peak,atom,size,Nat.choose]
  have h3 : (3:ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
  have h4 := peak_test (t:=t) (show (0:ℝ) ≤ t+2001/1000 by positivity) (by nlinarith)
  have h5 : (298:ℝ)*(4*t+1)*(t+2001/1000) < 99*(4*(2*t+1:ℝ)^2) := by nlinarith
  nlinarith only [mul_lt_mul_of_pos_right h5 (peak_pos (2*t)),
    mul_lt_mul_of_pos_left h4 (show (0:ℝ) < 298*(4*t+1) by positivity)]

theorem small_mass {n D p S A k : ℝ}
    (hk : 0 < k) (hp : 0 < p) (hs : 0 < S) (ha : 0 < A)
    (hc : 298*k < 99*D*p) (hh : n*p ≤ 2*A) (hv : D*S*A ≤ k*n*(S+A)) :
    100*S < 99*n*p := by
  apply (mul_lt_mul_iff_right₀ (mul_pos hk ha)).mp
  nlinarith only [mul_lt_mul_of_pos_right hc (mul_pos hs ha),
    mul_le_mul_of_nonneg_right hv hp.le,mul_le_mul_of_nonneg_right hh (mul_pos hk hs).le]

theorem large_deficit (ht : 2 ≤ t) (f : Cube (4*t+1) → Fin 5)
    (hs : Function.Surjective f) (hf : Local f 1 t 3) :
    ∃ i, absent f t i < peak (2*t)/2 := by
  by_contra! hn
  have h (i) : ((fiber f i).card:ℝ) ≤
      1 + (99/100)*size (4*t+1)*(1-2*absent f t i) := by
    by_cases hi : 2 ≤ (fiber f i).card
    · have he := neighbor_bound f hi t
      rw [half_loss] at he
      have h1 := hn i
      rw [absent,le_div_iff₀ (size_pos _)] at h1
      have h2 := separation (show 0 < 2*t+1 by omega)
        (S := fiber f i) (T := unseen f t i) (fun _ hx _ hy => invisible f hx hy)
      push_cast at h2
      have hp := peak_pos (2*t)
      have hm := size_pos (4*t+1)
      have H := small_mass (by positivity) hp
        (Nat.cast_pos.mpr (show 0 < (fiber f i).card by omega))
        (show 0 < ((unseen f t i).card:ℝ) by nlinarith [mul_pos hp hm])
        (weighted_threshold ht) (by linarith) h2
      nlinarith only [H,mul_le_mul_of_nonneg_left he hm.le]
    have he := single_bound f hs t i
    rw [odd_midpoint] at he
    have hi' : ((fiber f i).card:ℝ) ≤ 1 := by exact_mod_cast (show (fiber f i).card ≤ 1 by omega)
    nlinarith only [hi',mul_le_mul_of_nonneg_left he (size_pos (4*t+1)).le]
  have H := sum_le_sum (s := univ) (fun i _ => h i)
  rw [total_fibers,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin] at H
  have hm : 512 ≤ size (4*t+1) := by
    apply le_trans (show (512:ℝ) ≤ 2^9 by norm_num)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have HH := missing f hf
  norm_num at HH H
  nlinarith [mul_le_mul_of_nonneg_left HH (size_pos (4*t+1)).le]

theorem singleton_structure (ht : 2 ≤ t) (f : Cube (4*t+1) → Fin 5)
    (hs : Function.Surjective f) (hf : Local f 1 t 3) :
    ∃ i, (fiber f i).card = 2^(4*t+1)-4 ∧ ∀ j, j ≠ i → (fiber f j).card = 1 := by
  obtain ⟨i,hi⟩ := large_deficit ht f hs hf
  have hu (j) (hji : j ≠ i) : (fiber f j).card = 1 := by
    obtain ⟨x,hx⟩ := hs j
    have hp : 0 < (fiber f j).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    by_contra hn
    have hj := neighbor_bound f (by omega : 2 ≤ (fiber f j).card) t
    rw [half_loss] at hj
    have H := missing f hf
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨hji,mem_univ _⟩)] at H
    have H1 := sum_le_sum (s := (univ.erase i).erase j) (fun u _ => single_bound f hs t u)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_erase.mpr ⟨hji,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,odd_midpoint] at H1
    norm_num at H H1
    linarith
  refine ⟨i,?_,hu⟩
  have H := total_fibers f
  rw [← add_sum_erase _ _ (mem_univ i),sum_congr rfl
    (g:=fun _ => (1:ℝ)) (fun j hj => by rw [hu j (mem_erase.mp hj).1,Nat.cast_one]),
    sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,size] at H
  norm_num at H
  have H1 : (fiber f i).card + 4 = 2^(4*t+1) := by exact_mod_cast H
  omega

end Binary

end Global

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
