module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Moment
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Merging
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A short secondary coloring, Gilbert coding and the leading redundancy constant. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Secondary

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

variable {q n : ℕ} (e : A ↪ Fin q)

/-- The secondary checksum has Hamming weight at most the number of changed positions.
It detects every change supported on pairwise distinct buckets. -/
def bucket (h : Fin k → Fin n) (x : Fin k → A) (j : Fin n) :=
  residue (q-1) (∑ i ∈ univ.filter (fun i => h i = j), ((e (x i)).val:ℤ))

theorem bucket_bound (h : Fin k → Fin n) (x y : Fin k → A) :
    dist 1 (bucket e h x) (bucket e h y) ≤ (dif x y).card := by
  rw [← hdif]
  apply le_trans _ (card_image_le (f := h) (s := dif x y))
  apply card_le_card
  intro j hj
  by_contra hn
  apply mem_dif.mp hj
  unfold bucket
  apply congrArg (residue (q-1))
  refine sum_congr rfl fun i hi => ?_
  have hxy : x i = y i := by
    by_contra hd
    exact hn (mem_image.mpr ⟨i,mem_dif.mpr hd,(mem_filter.mp hi).2⟩)
  rw [hxy]

theorem bucket_ne (h : Fin k → Fin n) {x y : Fin k → A} (hn : x ≠ y)
    (hi : Set.InjOn h ↑(dif x y)) : bucket e h x ≠ bucket e h y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  intro he
  let T := univ.filter fun i => h i = h j
  have h1 : (∑ i ∈ T, ((e (x i)).val:ℤ)) - (∑ i ∈ T, ((e (y i)).val:ℤ)) = diff e x y j := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem j (by simp [T])]
    · rfl
    intro i hi' hij
    have hxy : x i = y i := by
      by_contra hne
      exact hij (hi (mem_dif.mpr hne) (mem_dif.mpr hj) (mem_filter.mp hi').2)
    rw [hxy,sub_self]
  have h2 := residue_unique (congrFun he (h j)) (by rw [h1]; exact diff_bound e x y j)
  rw [h2,sub_self] at h1
  apply hj
  apply e.injective
  apply Fin.ext
  unfold diff at h1
  omega

def paletteSize (q n L : ℕ) := n^L * (q-1+1)^(L*L)+1

theorem short_color (hq : 2 ≤ q) (hL : L < n) :
    ∃ c : (Fin n → Fin (q-1+1)) → Fin (paletteSize q n L),
      ∀ x y, x ≠ y → dist 1 x y ≤ L → c x ≠ c y := by
  have : Nontrivial (Fin (q-1+1)) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  let G (x y : Fin n → Fin (q-1+1)) := x ≠ y ∧ dist 1 x y ≤ L
  have h (x : Fin n → Fin (q-1+1)) : (ball x 1 L).card < paletteSize q n L := by
    have h1 := volume (by decide : 1 ≤ 1) hL x
    simp only [Nat.div_one,Fintype.card_fin] at h1
    exact Nat.lt_succ_of_le h1
  obtain ⟨c,hc⟩ := greedy (G := G) (fun x y h => ⟨h.1.symm,by rw [dist_symm]; exact h.2⟩)
    (fun x h => h.1 rfl) univ (Nat.succ_pos _) (fun x => ball x 1 L) (fun x _ => h x)
    (fun x y h => mem_filter.mpr ⟨mem_univ _,h.2⟩)
  exact ⟨c,fun x y h1 h2 => hc x (mem_univ _) y (mem_univ _) ⟨h1,h2⟩⟩

end Box

end Secondary

section BoxColor

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

variable {q : ℕ} (e : A ↪ Fin q)

def slots (q L d : ℕ) := 2 * (reach (total q L) L+1)^d + L+1

abbrev Marks (q L d : ℕ) := Bool × (Fin d → Fin (reach (total q L) L+1))

def tag (q L B d : ℕ) (i : Fin k) : Marks q L d :=
  (side i, fun j => residue (reach (total q L) L) (vector B d i j))

theorem tag_unique {x y : Fin k → A} (hb : 1 ≤ b) (hk : L < k) (ht : L/b ≤ 3)
    (hB : 0 < B) (hf : k ≤ B^d) (hd : dist b x y ≤ L)
    (he : primary e L B d x = primary e L B d y) :
    Set.InjOn (tag (k := k) q L B d) ↑(dif x y) := by
  intro i hi j hj eq
  let T := dif x y
  have hT : T.card ≤ L := (hdif x y).trans_le ((dist_mono hb x y).trans hd)
  have : Nonempty ↥T := ⟨⟨i,hi⟩⟩
  obtain ⟨w,hw⟩ := contained hb hk x y hd
  have h (a : ↥T) : ∃ j, offset k a.val.val (w j).val < L := by
    obtain ⟨j,_,h1⟩ := mem_biUnion.mp (hw a.val (mem_dif.mp a.property))
    exact ⟨j,(mem_filter.mp h1).2⟩
  choose u hu using h
  have h1 : (univ.image u).card ≤ 3 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le ht)
  have h2 (j) (hj : j ∈ univ.image u) :
      (∑ i ∈ univ.filter (fun i => u i = j), coeff e L x y i) ≠ 0 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    refine local_sum (f := fun i : ↥T => i.val) (g := fun i => diff e x y i.val)
      (L := L) (q := q) (by simpa using hT) (fun i => ?_) (fun i => ?_)
      Subtype.val_injective _ ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩ (w (u a)) ?_
    · have := diff_bound e x y i.val; omega
    · intro h'
      apply mem_dif.mp i.property
      apply e.injective
      apply Fin.ext
      unfold diff at h';omega
    · intro i hi; rw [← (mem_filter.mp hi).2]; exact hu i
  have h0 : ∑ a, coeff e L x y a = 0 := by
    simpa using check_eq e hT (n := 1) (F := fun _ => 1) (by simp) (congrArg Prod.fst he)
  have hv (p) : ∑ a, coeff e L x y a * vector B d a.val p = 0 :=
    check_eq e hT (n := B) (F := fun a => vector B d a p) (fun a => walk_bound hB d _ p)
      (congrFun (congrArg (fun s => s.2.1) he) p)
  have hn : ∑ a, coeff e L x y a * energy (vector B d a.val) 0 = 0 :=
    check_eq e hT (n := d*B^2) (F := fun a => energy (vector B d a) 0) (vector_energy hB d)
      (congrArg (fun s => s.2.2) he)
  apply turn_inj _ (congrArg Prod.fst eq)
  have hlt (i : Fin k) : turn i < B^d := (min_le_left _ _).trans_lt (i.isLt.trans_le hf)
  refine walk_inj hB (hlt i) (hlt j) ?_
  funext p
  exact residue_unique (congrFun (congrArg Prod.snd eq) p)
    (concentrate u h1 h2 (fun a => vector B d a.val) (fun a => vector B d (w a))
      (fun a => (tax_symm _ _).trans_le (turn_close (hu a) hB d))
      (coeff_bound e hT) h0 hv hn ⟨i,hi⟩ ⟨j,hj⟩ p)

def colorBound (q L B d : ℕ) := (total q L*1+1) *
  ((total q L*B+1)^d * (total q L*(d*B^2)+1)) * paletteSize q (slots q L d) L

theorem box_color [Fintype A] (e : A ↪ Fin q) (hq : 2 ≤ q)
    (hb : 1 ≤ b) (hk : 2*t < k) (ht : 2*t/b ≤ 3)
    (hB : 0 < B) (hf : k ≤ B^d) :
    X A k b t l ≤ colorBound q (2*t) B d := by
  let n := slots q (2*t) d
  have hn : 2*t < n := by unfold n slots;omega
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Marks q (2*t) d) ≤ Fintype.card (Fin n) by
      simp [Marks,n,slots]; omega)
  let h : Fin k → Fin n := E ∘ tag q (2*t) B d
  obtain ⟨c,hc⟩ := short_color hq hn
  let F (x : Fin k → A) := (primary e (2*t) B d x,c (bucket e h x))
  refine X_le fun _ f _ => le_trans (chrom_le F ?_) ?_
  · intro x y hxy he
    have h1 := tag_unique e hb hk ht hB hf hxy.2 (congrArg Prod.fst he)
    have h2 := bucket_ne e h (show x ≠ y from fun e => hxy.1 (congrArg f e))
      (fun _ hi _ hj h => h1 hi hj (E.injective h))
    exact hc _ _ h2 ((bucket_bound e h x y).trans
      ((hdif x y).trans_le ((dist_mono hb x y).trans hxy.2))) (congrArg Prod.snd he)
  · simp [Primary,colorBound,n]

end Box

end BoxColor

section Exponential

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

def ExpBound (f : ℕ → ℕ) := ∃ H : ℕ, 1 ≤ H ∧ ∀ d : ℕ, 0 < d → f d ≤ H^d

theorem exp_const (a : ℕ) : ExpBound (fun _ => a) :=
  ⟨a+1,by omega,fun d hd => (Nat.le_succ _).trans (Nat.le_self_pow hd.ne' _)⟩

theorem exp_id : ExpBound (fun d => d) := ⟨2,by decide,fun _ _ => Nat.lt_two_pow_self.le⟩

theorem exp_pow (a : ℕ) : ExpBound (fun d => a^d) :=
  ⟨a+1,by omega,fun _ _ => Nat.pow_le_pow_left (Nat.le_succ _) _⟩

theorem exp_mul {f g} (h : ExpBound f) (h' : ExpBound g) : ExpBound (fun d => f d * g d) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  exact ⟨A*B,Nat.mul_pos hA hB,fun d hd => (Nat.mul_le_mul (hf d hd) (hg d hd)).trans_eq
    (mul_pow _ _ _).symm⟩

theorem exp_add {f g} (h : ExpBound f) (h' : ExpBound g) : ExpBound (fun d => f d + g d) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  refine ⟨2 * max A B,by omega,fun d hd => ?_⟩
  rw [mul_pow]
  have h1 := (hf d hd).trans (Nat.pow_le_pow_left (le_max_left A B) d)
  have h2 := (hg d hd).trans (Nat.pow_le_pow_left (le_max_right A B) d)
  exact le_trans (by omega : f d + g d ≤ 2*(max A B)^d)
    (Nat.mul_le_mul_right _ (Nat.le_self_pow hd.ne' _))

theorem exp_fixed {f} (n : ℕ) (h : ExpBound f) : ExpBound (fun d => (f d)^n) := by
  obtain ⟨A,hA,hf⟩ := h
  refine ⟨A^n,Nat.one_le_pow n A hA,fun d hd => ?_⟩
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (hf d hd) _

theorem cost_bound (q L : ℕ) (hq : 2 ≤ q) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ d : ℕ, 0 < d → colorBound q L (q^d) d ≤ q^(d*d) * H^d := by
  let P := total q L
  have h : ExpBound (fun d => (P*1+1) * ((P+1)^d * (P*(d*(q^d)^2)+1))
      * paletteSize q (slots q L d) L) := by
    unfold paletteSize slots
    exact exp_mul (exp_mul (exp_const _) (exp_mul (exp_pow _) (exp_add
      (exp_mul (exp_const _) (exp_mul exp_id (exp_fixed _ (exp_pow _)))) (exp_const _))))
      (exp_add (exp_mul (exp_fixed _ (exp_add (exp_add (exp_mul (exp_const _) (exp_pow _))
        (exp_const _)) (exp_const _))) (exp_const _)) (exp_const _))
  obtain ⟨H,hH,h1⟩ := h
  refine ⟨H,hH,fun d hd => ?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (q^(d*d)) (h1 d hd))
  have hp : P*q^d+1 ≤ q^d*(P+1) := by
    rw [Nat.mul_succ,mul_comm P]
    have : 0 < q^d := by positivity
    omega
  unfold colorBound
  calc
    _ ≤ (P*1+1)*((q^d*(P+1))^d*(P*(d*(q^d)^2)+1))*paletteSize q (slots q L d) L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp d)))
    _ = _ := by rw [mul_pow,← pow_mul]; ring

variable {q : ℕ}

theorem dimension (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ∃ d : ℕ, 0 < d ∧ k ≤ q^(d*d) ∧ q^((d-1)*(d-1)) < k := by
  have h : ∃ d : ℕ, k ≤ q^(d*d) := ⟨k,(Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left hq _)).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))⟩
  let d := Nat.find h
  have hd : k ≤ q^(d*d) := Nat.find_spec h
  have h1 : 0 < d := by
    by_contra! h1
    rw [show d = 0 by omega] at hd
    simp at hd
    omega
  exact ⟨d,h1,hd,lt_of_not_ge (Nat.find_min h (show d-1 < d by omega))⟩

end Box

end Exponential

section ParityFit

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

open Filter Topology Real
variable {q : ℕ}

theorem coefficient (hq : 2 ≤ q) (G s m : ℕ) :
    ∃ c : ℕ, m ≤ c ∧ G*c^s ≤ q^c := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have h := (tendsto_pow_const_div_const_pow_of_one_lt s hq').const_mul (G:ℝ)
  rw [mul_zero] at h
  obtain ⟨c,hc,h1⟩ := ((eventually_ge_atTop m).and (h.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1)))).exists
  refine ⟨c,hc,?_⟩
  change (G:ℝ)*((c:ℝ)^s/(q:ℝ)^c) < 1 at h1
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h1
  exact_mod_cast h1.le

theorem parity_fit (hq : 2 ≤ q) (H m s T : ℕ) :
    ∃ c : ℕ, m ≤ c ∧ ∀ d : ℕ, 0 < d →
      q^(d*d) * H^d * ((d*d+c*d)^s * q^T) ≤ q^(d*d+c*d) := by
  obtain ⟨c,hc,h⟩ := coefficient hq (H*(2*q^2)^s*q^T) s (m+1)
  refine ⟨c,by omega,fun d hd => ?_⟩
  have h1 : d ≤ q^d := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq _)
  have h2 : d*d+c*d ≤ (2*c*q^2)^d := by
    rw [mul_pow,← pow_mul,mul_comm 2 d,pow_mul,sq]
    have h' : d*d+c*d ≤ 2*c*(d*d) := by
      have h3 : d*d ≤ c*(d*d) := Nat.le_mul_of_pos_left _ (by omega)
      have h4 : d ≤ d*d := Nat.le_mul_of_pos_left _ hd
      nlinarith [Nat.mul_le_mul_left c h4]
    exact h'.trans (Nat.mul_le_mul (Nat.le_self_pow hd.ne' _) (Nat.mul_le_mul h1 h1))
  have h3 : H * ((2*c*q^2)^s * q^T) ≤ q^c := by
    rw [show 2*c*q^2 = 2*q^2*c by ring,mul_pow]
    convert h using 1;ring
  rw [pow_add,pow_mul q c, mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left h3 d)
  rw [mul_pow,mul_pow ((2*c*q^2)^s),← pow_mul,mul_comm s d,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) (Nat.le_self_pow hd.ne' _))

theorem parity_log (hq : 2 ≤ q) (hk : q ≤ k) (hd : 0 < d)
    (h : q^((d-1)*(d-1)) < k) (c : ℕ) :
    ((d*d+c*d:ℕ):ℝ) ≤ logb q k + 2*(c+2:ℝ)*√(logb q k) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have h1 : (1:ℝ) ≤ logb q k := by
    rw [← logb_self_eq_one hq']
    exact logb_le_logb_of_le hq' (by positivity) (by exact_mod_cast hk)
  have h2 : ((d:ℝ)-1)*((d:ℝ)-1) ≤ logb q k := by
    have h3 := logb_le_logb_of_le hq' (by positivity : 0 < (q:ℝ)^((d-1)*(d-1)))
      (show (q:ℝ)^((d-1)*(d-1)) ≤ (k:ℝ) by exact_mod_cast h.le)
    rw [logb_pow,logb_self_eq_one hq',mul_one,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one] at h3
    exact h3
  have h3 := Real.sq_sqrt (show 0 ≤ logb q k by linarith)
  have h4 := Real.sqrt_nonneg (logb q k)
  have h5 : (1:ℝ) ≤ √(logb q k) := by nlinarith
  have h6 : (d:ℝ) ≤ 2*√(logb q k) := by nlinarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ (c:ℝ) by positivity)]

end Box

end ParityFit

section Leading

variable {k r t b m l : ℕ} {A Y : Type}

namespace Box

variable {d B i j L : ℕ} {I J : Type} [Fintype I] {a : I → ℤ}

open Real Filter
variable [Fintype A] [Nontrivial A]

/-- A box of side q^d needs only one extra scalar moment. This improves the
permutation-sphere overhead to O(sqrt(log k)), uniformly in locality. -/
theorem box_leading (hb : 1 ≤ b) (ht : b ≤ t) (hs : 2*t < 4*b) :
    let q := Fintype.card A
    ∃ C : ℝ, 0 < C ∧ ∀ k l : ℕ, q ≤ k → 2*t < k →
      max (logb q (X A k b t l)) (R A k b t l:ℝ) ≤ logb q k + C*√(logb q k) := by
  intro q
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨H,hH,hfit⟩ := cost_bound q (2*t) hq
  let s := (2*t-1)/b
  obtain ⟨c,hc,hcost⟩ := parity_fit hq H (2*t) s (s*(2*t-1))
  refine ⟨2*(c+2:ℝ),by positivity,fun k l hk hk' => ?_⟩
  obtain ⟨d,hd,hd1,hd2⟩ := dimension hq (hq.trans hk)
  have ht' : 2*t/b ≤ 3 := by
    have := (Nat.div_lt_iff_lt_mul hb).mpr hs
    omega
  have h1 : X A k b t l ≤ q^(d*d)*H^d := by
    apply le_trans _ (hfit d hd)
    exact box_color (Fintype.equivFin A).toEmbedding hq hb hk' ht' (by positivity) (by
      rwa [← pow_mul])
  let r := d*d+c*d
  have h2 : X A k b t l * (r^s*q^(s*(2*t-1))) ≤ q^r :=
    (Nat.mul_le_mul_right _ h1).trans (hcost d hd)
  have hr : 2*t ≤ r := hc.trans ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_add_left _ _))
  refine le_trans (max_le ?_ ?_) (parity_log hq hk hd hd2 c)
  · by_cases h : X A k b t l = 0
    · simp [h]; positivity
    have h3 : 0 < r^s*q^(s*(2*t-1)) := by
      have : 0 < r := by omega
      positivity
    exact log_pow_nat hq (by positivity) (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ h3).trans h2))
  · exact_mod_cast gilbert_upper hb (by omega) (by omega) hr h2

/-- Comparison to the log k / log log k overhead, with natural logarithms. -/
theorem smaller_overhead {q x : ℝ} (hq : 1 < q) (hx : 1 < log x) :
    √(logb q x) ≤ (2 / √(log q)) * (log x / log (log x)) := by
  have hp := log_pos hx
  have hq' := Real.sqrt_pos.mpr (log_pos hq)
  have hx' : 0 < log x := by linarith
  have h1 := Real.sqrt_pos.mpr hx'
  have h2 : log (log x) ≤ 2 * √(log x) := by
    have h := log_le_sub_one_of_pos h1
    rw [Real.log_sqrt hx'.le] at h;linarith
  rw [logb,Real.sqrt_div hx'.le,div_mul_div_comm,div_le_div_iff₀ hq' (mul_pos hq' hp)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1.le hq'.le)
  have h4 := congrArg (fun y => y * √(log q)) (Real.sq_sqrt hx'.le)
  nlinarith only [h3,h4]

theorem width_quadratic (ht : 2 ≤ t) {c : ℝ} (hc : 0 < c) :
    let q := Fintype.card A
    let b := t/2
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, c*(k:ℝ)^2 ≤ l →
      (1-ε)*logb q k ≤ (R A k b t l:ℝ) - R A k (b+1) t l := by
  intro q b ε he
  have hb : 1 ≤ b := by unfold b;omega
  have hm : 2 ≤ t/b := (Nat.le_div_iff_mul_le hb).mpr (by unfold b;omega)
  have hq : (1:ℝ) < q := by exact_mod_cast (Fintype.one_lt_card (α := A))
  obtain ⟨C,hc',h⟩ := box_leading (A := A) (by omega : 1 ≤ b+1)
    (by unfold b;omega : b+1 ≤ t) (by unfold b;omega)
  obtain ⟨D,hD⟩ := multi_growth (A := A) hb t hm hc
  have hg : Tendsto (fun k : ℕ => logb q k) atTop atTop :=
    (tendsto_logb_atTop hq).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop q,eventually_ge_atTop (2*t+1),hD,
    hg.eventually (eventually_ge_atTop (2*D/ε)),
    hg.eventually (eventually_ge_atTop ((2*C/ε)^2))] with k hk hk' h1 h2 h3
  intro l hl
  have h4 := (le_max_right _ _).trans (h k l hk (by omega))
  have h5 : 2*C/ε ≤ √(logb q k) := Real.le_sqrt_of_sq_le h3
  have h6 := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h5) (Real.sqrt_nonneg (logb q k))
  have h7 := congrArg (fun x => x*ε) (Real.sq_sqrt ((sq_nonneg (2*C/ε)).trans h3))
  have h8 := (div_le_iff₀ he).mp h2
  have h9 := h1 l hl
  norm_num only [Nat.cast_ofNat] at h9
  change 2*logb q k ≤ (R A k b t l:ℝ) + D at h9
  change (R A k (b+1) t l:ℝ) ≤ logb q k + C*√(logb q k) at h4
  nlinarith only [h4,h6,h7,h8,h9]

end Box

end Leading

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
