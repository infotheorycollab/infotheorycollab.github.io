module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Cut
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Avoid

@[expose] public section
noncomputable section

/-! Reduction of an entire conversion to frozen rows. We allow the
encoders to differ across stripes, and permit arbitrary bijections
on the local messages in place of coordinate permutations. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N F I J : Type} [Fintype N] [DecidableEq N] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {q a k l r f : ℕ} {P U : I → J → ℕ}

namespace Storage
variable (C : Storage N q a k r)

theorem fill {t : ℕ} [Nonempty (Fin t)] (e : Fin t ↪ N) (ht : t ≤ k)
    (w : Fin t → Word q a) : ∃ x, ∀ i, C.enc x (e i) = w i := by
  obtain ⟨S, hS, _, hs⟩ := exists_subsuperset_card_eq
    (subset_univ (univ.map e)) (n := k) (by simpa using ht)
    (by rw [card_univ, C.size]; omega)
  let E : (Fin k → Word q a) → S → Word q a := fun x i => C.enc x i.val
  have he : Function.Bijective E := by
    refine (Fintype.bijective_iff_injective_and_card E).mpr ⟨?_, ?_⟩
    · exact fun x y h => C.mds S hs x y fun i hi => congrFun h ⟨i, hi⟩
    · simp [hs]
  obtain ⟨x,hx⟩ := he.2 (fun i => w (Function.invFun e i.val))
  refine ⟨x, fun i => ?_⟩
  have h := congrFun hx ⟨e i, hS (mem_map.mpr ⟨i,mem_univ i,rfl⟩)⟩
  change C.enc x (e i) = w (Function.invFun e (e i)) at h
  rwa [Function.leftInverse_invFun e.injective i] at h

theorem erase (B : Finset N) (hb : B.card ≤ r) (x y : Fin k → Word q a)
    (h : ∀ i ∉ B, C.enc x i = C.enc y i) : x = y := by
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (s := Bᶜ) (n := k)
    (by rw [card_compl, C.size]; omega)
  exact C.mds S hs x y fun i hi => h i (mem_compl.mp (hS hi))

end Storage

/-- The row and column bijections specify how the shared messages
are ordered. The final storage's download fields are never used.
Matched coordinates are indexed by their initial node names. -/
structure Conversion (N F : Type) [Fintype N] [DecidableEq N] [Fintype F]
    (q a k l r f : ℕ) (P U : I → J → ℕ) where
  different : k ≠ l
  dims : Valid k l P
  src : I → Storage N q a k r
  dst : J → Storage F q a l f
  split : ∀ i, (Fin k → Word q a) ≃ (∀ j, Fin (P i j) → Word q a)
  join : ∀ j, (∀ i, Fin (P i j) → Word q a) ≃ (Fin l → Word q a)
  g : I → J → Finset N
  idx : ∀ i j, Fin (U i j) ≃ ↥(g i j)
  sep : ∀ i, Pairwise (Function.onFun Disjoint (g i))
  dest : I → J → N → F
  inj : ∀ i j, Set.InjOn (dest i j) ↑(g i j)
  match_eq : ∀ (X : I → Fin k → Word q a) i j v, v ∈ g i j →
    (src i).enc (X i) v = (dst j).enc (join j (fun h => split h (X h) j)) (dest i j v)
  convert : ∀ (X Y : I → Fin k → Word q a),
    (∀ i v, (src i).msg (X i) v = (src i).msg (Y i) v) →
    ∀ j w, (∀ i v, v ∈ g i j → dest i j v ≠ w) →
    (dst j).enc (join j (fun h => split h (X h) j)) w =
      (dst j).enc (join j (fun h => split h (Y h) j)) w

namespace Conversion
variable (C : Conversion N F q a k l r f P U)

def zero (i : I) : Fin k → Word q a :=
  fun _ _ => ⟨0, lt_trans Nat.zero_lt_one (C.src i).alphabet⟩

def other (j : J) (i : I) := C.split i (C.zero i) j

def final (X : I → Fin k → Word q a) (j : J) :=
  (C.dst j).enc (C.join j (fun i => C.split i (X i) j))

def freeze (i : I) (x : Fin k → Word q a) := Function.update C.zero i x

def common (i : I) (j : J) (z : Fin (P i j) → Word q a) (b : Fin (U i j)) :=
  (C.dst j).enc (C.join j (Function.update (C.other j) i z))
    (C.dest i j (C.idx i j b))

omit [DecidableEq F] [DecidableEq J] in
theorem factor (i : I) (j : J) (x : Fin k → Word q a) (b : Fin (U i j)) :
    (C.src i).enc x (C.idx i j b) = C.common i j (C.split i x j) b := by
  have hh := C.match_eq (C.freeze i x) i j _ (C.idx i j b).property
  have he : (fun h => C.split h (C.freeze i x h) j) =
      Function.update (C.other j) i (C.split i x j) := by
    funext h
    by_cases hi : h = i
    · subst h; simp [freeze]
    · simp [freeze, other, hi]
  rw [he, show C.freeze i x i = x by simp [freeze]] at hh
  exact hh

theorem onto (i : I) (j : J) (e : Fin (P i j + 1) ↪ Fin (U i j)) :
    Function.Surjective (fun z b => C.common i j z (e b)) := by
  intro w
  let g : Fin (P i j + 1) ↪ N :=
    ⟨fun b => (C.idx i j (e b)).val, fun _ _ h =>
      e.injective ((C.idx i j).injective (Subtype.ext h))⟩
  by_cases h : P i j < k
  · obtain ⟨x,hx⟩ := (C.src i).fill g h w
    refine ⟨C.split i x j, ?_⟩
    funext b
    exact (C.factor i j x (e b)).symm.trans (hx b)
  have hl : P i j < l := by
    have hr := (single_le_sum (fun t _ => Nat.zero_le (P i t)) (mem_univ j)).trans_eq (C.dims.1 i)
    have hc := (single_le_sum (fun t _ => Nat.zero_le (P t j)) (mem_univ i)).trans_eq (C.dims.2 j)
    have := C.different
    omega
  let d : Fin (P i j + 1) ↪ F :=
    ⟨fun b => C.dest i j (g b), fun b c hbc =>
      g.injective (C.inj i j (C.idx i j (e b)).property (C.idx i j (e c)).property hbc)⟩
  obtain ⟨y,hy⟩ := (C.dst j).fill d hl w
  let X (t : I) := (C.split t).symm (Function.update
    (C.split t (C.zero t)) j ((C.join j).symm y t))
  have he : C.join j (fun t => C.split t (X t) j) = y := by
    simp [X]
  refine ⟨C.split i (X i) j, ?_⟩
  funext b
  have he' := C.match_eq X i j _ (C.idx i j (e b)).property
  rw [he] at he'
  exact (C.factor i j (X i) (e b)).symm.trans (he'.trans (hy b))

end Conversion
end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N F I J : Type} [Fintype N] [DecidableEq N] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {q a k l r f : ℕ} {P U : I → J → ℕ}

namespace Conversion
variable (C : Conversion N F q a k l r f P U)

/-- The tuple of unmatched outputs, padded by constants at matched positions. -/
def padded (i : I) (j : J) (x : Fin k → Word q a) (w : F) : Word q a := by
  classical
  exact if ∀ h v, v ∈ C.g h j → C.dest h j v ≠ w then C.final (C.freeze i x) j w
    else fun _ => ⟨0, Nat.zero_lt_one.trans (C.src i).alphabet⟩

omit [DecidableEq J] in
theorem same (i : I) (x y : Fin k → Word q a) (h : ∀ v, (C.src i).msg x v = (C.src i).msg y v)
    (j : J) : C.padded i j x = C.padded i j y := by
  have ha (t : I) (v : N) : (C.src t).msg (C.freeze i x t) v =
      (C.src t).msg (C.freeze i y t) v := by
    by_cases ht : t = i
    · subst t; simpa [freeze] using h v
    · simp [freeze,ht]
  funext w
  unfold padded
  split
  · exact C.convert _ _ ha j w ‹_›
  · rfl

omit [DecidableEq J] in
theorem decode (i : I) (j : J) (x y : Fin k → Word q a) (O : Finset N) (hc : O.card ≤ f)
    (hout : C.padded i j x = C.padded i j y)
    (h : ∀ v ∈ C.g i j, v ∉ O → (C.src i).enc x v = (C.src i).enc y v) :
    C.split i x j = C.split i y j := by
  classical
  let B := O.image (C.dest i j)
  have he (w : F) (hw : w ∉ B) : C.final (C.freeze i x) j w = C.final (C.freeze i y) j w := by
    by_cases hfree : ∀ t v, v ∈ C.g t j → C.dest t j v ≠ w
    · have hh := congrFun hout w
      unfold padded at hh
      split at hh
      · exact hh
      · exact False.elim (‹¬ _› hfree)
    push Not at hfree
    obtain ⟨t,v,hv,rfl⟩ := hfree
    unfold final
    rw [← C.match_eq _ t j v hv, ← C.match_eq _ t j v hv]
    by_cases ht : t = i
    · subst t
      have hnot : v ∉ O := fun hh => hw (mem_image_of_mem _ hh)
      simpa [freeze] using h v hv hnot
    · simp [freeze,ht]
  have hd := (C.dst j).erase B (card_image_le.trans hc)
    (C.join j (fun t => C.split t (C.freeze i x t) j))
    (C.join j (fun t => C.split t (C.freeze i y t) j)) he
  simpa [freeze] using congrFun ((C.join j).injective hd) i

def row (i : I) : Row N q a k r f (P i) (U i) where
  toStorage := C.src i
  total := C.dims.1 i
  v := (univ.biUnion (C.g i))ᶜ
  g := C.g i
  gc := fun j => by simpa using (Fintype.card_congr (C.idx i j)).symm
  apart := fun j => disjoint_left.mpr fun v hv hv' =>
    mem_compl.mp hv (mem_biUnion.mpr ⟨j, mem_univ _, hv'⟩)
  sep := C.sep i
  cover := by simp
  idx := C.idx i
  common := C.common i
  onto := C.onto i
  shared := fun j x => C.split i x j
  factor := fun j x b => C.factor i j x b
  partition := fun _ _ h => (C.split i).injective (funext h)
  w := fun _ => Fintype.card F
  out := fun j x t => C.padded i j x ((Fintype.equivFin F).symm t)
  convert := fun x y h j => funext fun t => congrFun (C.same i x y h j) _
  final_mds := by
    intro j x y O hc hout h
    apply C.decode i j x y O hc _ h
    funext w
    simpa using congrFun hout ((Fintype.equivFin F) w)

def read := ∑ i, ∑ v, (C.src i).rate v

def total := C.read + writeCost l f U

theorem converse :
    (∀ i j, U i j ≤ P i j) ∧
    (∑ i, ∑ j, ((P i j : ℝ) - ↑(U i j - f))) ≤ C.read ∧
    (∑ i, ∑ j, min (P i j) f : ℕ) ≤
      (∑ i, ∑ j, ((P i j : ℝ) - ↑(U i j - f))) ∧
    (∑ i, rLP r f (P i) (U i)) ≤ C.read ∧
    (Fintype.card J : ℝ) * f + stableRead r f P ≤ C.total ∧
    ∃ Q : I → J → ℕ, Valid k l Q ∧ stableRead r f Q ≤ stableRead r f P ∧
      ∀ W : I → J → ℕ, Valid k l W → stableRead r f Q ≤ stableRead r f W := by
  obtain ⟨h₁,h₂,h₃⟩ := basic_cut C.row
  exact ⟨h₁,h₂,h₃,master_converse C.row,stability_total C.row C.dims.2⟩

omit [DecidableEq F] in
/-- Any realized global stable LP optimum beats every unrestricted
converter with the same dimensions, over any alphabet and packet size. -/
theorem optimal {P' U' : I → J → ℕ} {N' F' : Type}
    [Fintype N'] [DecidableEq N'] [Fintype F'] [DecidableEq F'] {q' a' : ℕ}
    (C' : Conversion N' F' q' a' k l r f P' U')
    (attains : C.total = (Fintype.card J : ℝ) * f + stableRead r f P)
    (best : ∀ W : I → J → ℕ, Valid k l W → stableRead r f P ≤ stableRead r f W) :
    C.total ≤ C'.total := by
  rw [attains]
  exact (add_le_add_right (best P' C'.dims) _).trans (stability_total C'.row C'.dims.2).1

end Conversion
end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N F I J : Type} [Fintype N] [DecidableEq N] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {q a k l r f : ℕ} {P U : I → J → ℕ}

theorem reduce_divisor (hf : 0 < f) (h : f ∣ r * a) : f / Nat.gcd r f ∣ a := by
  have hg := Nat.gcd_pos_of_pos_right r hf
  have hc := Nat.coprime_div_gcd_div_gcd hg
  apply hc.symm.dvd_of_dvd_mul_left
  obtain ⟨b,hb⟩ := h
  refine ⟨b, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),hb]

namespace Conversion
variable (C : Conversion N F q a k l r f P U)

theorem slope_bound (m : I → ℕ) (hm : ∀ i, f ≤ m i) (hp : ∀ i j, P i j ≤ m i) :
    (f : ℝ) * ((Fintype.card I : ℝ) * ((k : ℝ) + r) - C.read) ≤
      (∑ i, (m i : ℝ)) * r := by
  have h := sum_le_sum (s := univ) fun i _ => (C.row i).largest_bound (hm i) (hp i)
  rw [← mul_sum, sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at h
  exact h

theorem divisibility (hf : 0 < f) (m : I → ℕ) (hm : ∀ i, f ≤ m i)
    (hp : ∀ i j, P i j ≤ m i) (hi : ∃ i, f < m i)
    (tight : (∑ i, (m i : ℝ)) * r ≤
      (f : ℝ) * ((Fintype.card I : ℝ) * ((k : ℝ) + r) - C.read)) :
    f / Nat.gcd r f ∣ a := by
  have h : ∑ i, (f : ℝ) * ((k : ℝ) + r - (∑ v, (C.row i).rate v)) =
      ∑ i, (m i : ℝ) * r := by
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
    exact (C.slope_bound m hm hp).antisymm tight
  obtain ⟨i, hi⟩ := hi
  apply reduce_divisor hf
  apply (C.row i).largest_divides hf hi (hp i)
  exact (sum_eq_sum_iff_of_le (fun j _ => (C.row j).largest_bound (hm j) (hp j))).mp h i
    (mem_univ _)

end Conversion
end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Packing the largest block in each row. Columns have t whole
stripes and one residual piece of size d. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Packing
open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {t d k l f g r : ℕ} {P : I → J → ℕ}

theorem transport (m : I → ℕ) (n : J → ℕ) (he : ∑ i, m i = ∑ j, n j) :
    ∃ W : I → J → ℕ, (∀ i, ∑ j, W i j = m i) ∧ (∀ j, ∑ i, W i j = n j) := by
  let X := Σ i, Fin (m i)
  let Y := Σ j, Fin (n j)
  let e : X ≃ Y := Fintype.equivOfCardEq (by simp [X,Y,Fintype.card_sigma,he])
  refine ⟨fun i j => ∑ x : X, if x.1 = i ∧ (e x).1 = j then 1 else 0,?_,?_⟩
  · intro i
    rw [sum_comm]
    have hh (x : X) : (∑ j, if x.1 = i ∧ (e x).1 = j then 1 else 0) =
        if x.1 = i then 1 else 0 := by by_cases h : x.1 = i <;> simp [h]
    simp only [hh]
    rw [Fintype.sum_sigma]
    simp [apply_ite Finset.card]
  · intro j
    rw [sum_comm]
    have hh (x : X) : (∑ i, if x.1 = i ∧ (e x).1 = j then 1 else 0) =
        if (e x).1 = j then 1 else 0 := by by_cases h : (e x).1 = j <;> simp [h]
    simp only [hh]
    rw [Fintype.sum_equiv e _ (fun y => if y.1 = j then 1 else 0) (fun _ => rfl),
      Fintype.sum_sigma]
    simp [apply_ite Finset.card]

omit [DecidableEq I] in
theorem column (x : I → ℕ) (hx : ∀ i, x i ≤ k) (he : ∑ i, x i = t*k+d)
    (h : d ≤ l) : (∑ i, (x i-l)) ≤ t*(k-l) := by
  let A := univ.filter (fun i => l < x i)
  have he' : (∑ i, (x i-l)) = ∑ i ∈ A, (x i-l) := by
    refine (sum_subset (subset_univ _) ?_).symm
    exact fun i _ hi => Nat.sub_eq_zero_of_le (le_of_not_gt fun hgt =>
      hi (mem_filter.mpr ⟨mem_univ _, hgt⟩))
  rw [he']
  rcases le_or_gt A.card t with hl|hl
  · have hh := sum_le_sum (s := A) fun i _ => Nat.sub_le_sub_right (hx i) l
    rw [sum_const,smul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hl)
  have hs : (∑ i ∈ A, (x i-l)) + A.card*l = ∑ i ∈ A, x i := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (mem_filter.mp hi).2.le
  have hA := (sum_le_sum_of_subset (subset_univ A) (f := x)).trans_eq he
  have hh := Nat.mul_le_mul_right l hl
  rw [Nat.succ_mul] at hh
  rw [Nat.mul_sub]
  omega

def budget (n m t k d f : ℕ) := n*max d f + m*(t*(k-max d f))

omit [DecidableEq I] [DecidableEq J] in
theorem upper (hp : Valid k (t*k+d) P) (f : ℕ) :
    ∃ m : I → ℕ, (∀ i, f ≤ m i) ∧ (∀ i j, P i j ≤ m i) ∧
      ∑ i, m i ≤ budget (Fintype.card I) (Fintype.card J) t k d f := by
  let l := max d f
  let m i := l + ∑ j, (P i j-l)
  refine ⟨m,fun i => (le_max_right _ _).trans (Nat.le_add_right _ _),?_,?_⟩
  · intro i j
    have hh := single_le_sum (fun j _ => Nat.zero_le (P i j-l)) (mem_univ j)
    unfold m
    omega
  have hk (i : I) (j : J) := (single_le_sum
    (fun j _ => Nat.zero_le (P i j)) (mem_univ j)).trans_eq (hp.1 i)
  have hh := sum_le_sum (s := univ) fun j _ => column (fun i => P i j) (fun i => hk i j)
    (hp.2 j) (le_max_left d f)
  rw [sum_const,smul_eq_mul,card_univ,sum_comm] at hh
  unfold m budget
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ]
  exact Nat.add_le_add_left hh _


abbrev Stripe (J : Type) (t g : ℕ) := (J × Fin t) ⊕ Fin g

def chosen (e : Fin g ↪ J) : Stripe J t g → J
  | .inl b => b.1
  | .inr i => e i

def size (k d : ℕ) : Stripe J t g → ℕ
  | .inl _ => k
  | .inr _ => d

theorem pack (hd : d < k) (h : g*k = Fintype.card J*d) (f : ℕ) (t : ℕ) (hf : f ≤ k) :
    ∃ P : Stripe J t g → J → ℕ, ∃ e : Fin g ↪ J,
      Valid k (t*k+d) P ∧ (∀ i, P i (chosen e i) = size k d i) ∧
      ∑ i : Stripe J t g, max (size k d i : ℕ) f =
        budget (Fintype.card (Stripe J t g)) (Fintype.card J) t k d f := by
  have hg : g ≤ Fintype.card J := Nat.le_of_mul_le_mul_right
    (h.trans_le (Nat.mul_le_mul_left _ hd.le)) (by omega)
  let e : Fin g ↪ J := (Fin.castLEEmb hg).trans (Fintype.equivFin J).symm.toEmbedding
  let A := univ.image e
  let n (j : J) := if j ∈ A then 0 else d
  have hcard : A.card = g := by simp [A,card_image_of_injective _ e.injective]
  have hn : ∑ j, n j = (Fintype.card J-g)*d := by
    rw [← sum_add_sum_compl A]
    have h0 : ∑ j ∈ A, n j = 0 := sum_eq_zero fun j hj => ite_eq_left hj
    have h1 : ∑ j ∈ Aᶜ, n j = ∑ _j ∈ Aᶜ, d :=
      sum_congr rfl fun j hj => ite_eq_right (mem_compl.mp hj)
    rw [h0,h1,sum_const,zero_add,smul_eq_mul,card_compl,hcard]
  obtain ⟨W,hW,hc⟩ := transport (fun _ : Fin g => k-d) n (by
    rw [hn,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Nat.mul_sub,Nat.sub_mul,h])
  let P (i : Stripe J t g) (j : J) :=
    match i with
    | .inl b => if b.1 = j then k else 0
    | .inr b => W b j + if e b = j then d else 0
  refine ⟨P,e,⟨?_,?_⟩,?_,?_⟩
  · rintro (b|i)
    · simp [P]
    · simp [P,sum_add_distrib,hW,Nat.sub_add_cancel hd.le]
  · intro j
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    have ht : (∑ i : Fin g, if e i = j then d else 0) = if j ∈ A then d else 0 := by
      by_cases hj : j ∈ A
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        simp [e.injective.eq_iff,A]
      · rw [ite_eq_right hj]
        exact sum_eq_zero fun i _ => ite_eq_right fun hi => hj (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    simp only [P,sum_add_distrib,hc,ht]
    have hh : n j+(if j ∈ A then d else 0) = d := by unfold n; split <;> simp
    rw [hh]
    rw [sum_comm]; simp
  · rintro (b|i)
    · simp [P,chosen,size]
    have hh := (single_le_sum (fun t _ => Nat.zero_le (W t (e i))) (mem_univ i)).trans_eq
      (hc (e i))
    have he : n (e i) = 0 := by simp [n,A]
    rw [he] at hh
    simp [P,chosen,size,Nat.eq_zero_of_le_zero hh]
  · rw [Fintype.sum_sum_type]
    simp only [size,max_eq_left hf,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      smul_eq_mul,budget,Stripe,Fintype.card_sum]
    rw [add_mul]
    have hh : max d f + (k-max d f) = k := Nat.add_sub_of_le (max_le hd.le hf)
    linarith only [congrArg (fun z => Fintype.card J*t*z) hh]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Packing

/-! Global slope and its divisibility obstruction. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Packing
open Finset

variable {I J N F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype N] [DecidableEq N] [Fintype F] [DecidableEq F]
  {t d k l f n m q a r : ℕ} {P U : I → J → ℕ}

theorem gap (hn : 0 < n) (hm : 0 < m) (hfk : f < k) (hfl : f < t*k+d) :
    n*f < budget n m t k d f := by
  unfold budget
  rcases lt_or_ge f d with h|h
  · exact (Nat.mul_lt_mul_of_pos_left (lt_max_of_lt_left h) hn).trans_le (Nat.le_add_right _ _)
  rw [max_eq_right h]
  have ht : 0 < t := Nat.pos_of_ne_zero fun h0 => by rw [h0,zero_mul,zero_add] at hfl; omega
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hm (Nat.mul_pos ht (Nat.sub_pos_of_lt hfk)))

theorem shape (h : n*k = m*(t*k+d)) (hk : 0 < k) :
    m*t ≤ n ∧ (n-m*t)*k = m*d := by
  rw [mul_add,← mul_assoc] at h
  have hh := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans_eq h.symm) hk
  rw [Nat.sub_mul]
  exact ⟨hh,by omega⟩

theorem packed_bound (C : Conversion N F q a k (t*k+d) r f P U)
    (hn : 0 < Fintype.card I) (hm : 0 < Fintype.card J)
    (hr : 0 < r) (hf : 0 < f) (hfk : f < k) (hfl : f < t*k+d) :
    let B : ℝ := budget (Fintype.card I) (Fintype.card J) t k d f
    let M := (Fintype.card I : ℝ)*((k : ℝ)+r)
    let T := (Fintype.card J : ℝ)*f
    (f : ℝ)*(M-C.read) ≤ B*r ∧ (f : ℝ)*(M+T-C.total) ≤ B*r ∧
      ((f : ℝ)*(M-C.read) = B*r ∨ (f : ℝ)*(M+T-C.total) = B*r →
        f/Nat.gcd r f ∣ a) := by
  intro B M T
  obtain ⟨w,hw,hp,hb⟩ := upper C.dims f
  have h₀ : (∑ i, (w i : ℝ)) ≤ B := by unfold B; exact_mod_cast hb
  have h₁ : (f : ℝ)*(M-C.read) ≤ (∑ i, (w i : ℝ))*r := C.slope_bound w hw hp
  have h₂ : (f : ℝ)*(M+T-C.total) ≤ (f : ℝ)*(M-C.read) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Conversion.total,write_eq C.dims]
    unfold T
    linarith only [sum_nonneg (s := univ) (fun i _ => retired_nonneg (C.row i).sub)]
  have h₃ := mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) r)
  refine ⟨h₁.trans h₃,h₂.trans (h₁.trans h₃),?_⟩
  intro he
  have hh : B*r ≤ (f : ℝ)*(M-C.read) := he.elim Eq.ge (fun h => h.ge.trans h₂)
  have hEq := le_of_mul_le_mul_right (hh.trans h₁) (Nat.cast_pos.mpr hr)
  have h₄ : (Fintype.card I : ℝ)*f < B := by
    unfold B
    exact_mod_cast gap hn hm hfk hfl
  apply C.divisibility hf w hw hp _ (h₃.trans hh)
  by_contra! bad
  have hbad := sum_le_sum (s := univ) fun i _ => (Nat.cast_le.mpr (bad i) : (w i : ℝ) ≤ f)
  rw [sum_const,card_univ,nsmul_eq_mul] at hbad
  exact h₄.not_ge (hEq.trans hbad)

end InfoTheory.PaperProofs.MdsConvertibleCodes.Packing

/-! One code for every size of distinguished group. Store h hidden
coordinates per systematic node. On a row of size d>f, expose those
coordinates only outside the first d nodes and read all r parities.
The recovered whole-stripe checks restrict to any final offset. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Packing
open Finset

variable {K : Type} [Field K] {k d a f r h t m n g : ℕ}

abbrev singleGroup (k : ℕ) := fun _ : Unit => k

def prefixSet (d k : ℕ) := univ.filter fun j : Fin k => j.val < d

theorem prefix_card (hd : d ≤ k) : (prefixSet d k).card = d := by
  have e : prefixSet d k = univ.image (Fin.castLEEmb hd) := by
    ext i
    simp only [prefixSet,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [e,card_image_of_injective _ (Fin.castLEEmb hd).injective,card_univ,Fintype.card_fin]

def exposure (K : Type) [Field K] (d k a h : ℕ) :
    Local K 0 a (singleGroup k) (singleGroup h)
  | none => ⊥
  | some (.inl _) => known K (prefixSet d k)
  | some (.inr _) => ⊤

def segment (x : K) (k d off : ℕ) (i : Fin f) (j : Fin k) :=
  if j.val < d then x^(i.val*(off+j.val)) else 0

def requested (x : K) (f d k a h off : ℕ) :
    Local K 0 a (singleGroup k) (singleGroup h)
  | none => ⊥
  | some (.inl _) => rows K (segment x k d off) (univ : Finset (Fin f))
  | some (.inr _) => rows K (segment x k d off) (univ : Finset (Fin f))

theorem restricted {x : K} {R H}
    (E : Realized x r f 0 a 0 (singleGroup k) (singleGroup h) R H) (d off : ℕ) :
    block (requested x f d k a h off) ≤
      block (exposure K d k a h) ⊔ rows K R univ := by
  let W := block (exposure K d k a h)
  let Q := block (payload x f 0 a (singleGroup k) (singleGroup h))
  have hw : block (visible K 0 a (singleGroup k) (singleGroup h)) ≤ W := by
    intro z hz i
    rcases i with _|(i|i)
    · exact hz _
    · exact (show (⊥ : Submodule K (Fin k → K)) ≤ known K (prefixSet d k) from bot_le)
        (hz (.some (.inl i)))
    · exact hz _
  have hq : Q ≤ W ⊔ rows K R univ := E.1.trans (sup_le_sup_right hw _)
  refine le_trans (b := W ⊔ Q) ?_ (sup_le le_sup_left hq)
  unfold W Q
  rw [block_sup]
  intro z hz i
  specialize hz i
  rcases i with _|(j|j)
  · exact Submodule.mem_sup_left hz
  · suffices e : rows K (segment x k d off) (univ : Finset (Fin f)) ≤
        known K (prefixSet d k) ⊔ rows K (parity x k) (univ : Finset (Fin f)) from e hz
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    let v := (x ^ (i.val*off)) • parity x k i
    refine Submodule.mem_sup.mpr ⟨segment x k d off i-v,?_,v,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,mem_univ _,rfl⟩),sub_add_cancel _ _⟩
    apply LinearMap.mem_ker.mpr
    funext j
    change segment x k d off i j.val - v j.val = 0
    simp only [segment,ite_eq_left (mem_filter.mp j.property).2,v,Pi.smul_apply,smul_eq_mul,
      parity,translate]
    ring
  · have he : rows K (segment x k d off) (univ : Finset (Fin f)) ≤
        (⊤ : Submodule K (Fin k → K)) := le_top
    exact Submodule.mem_sup_left (he hz)

theorem hide_count (hr : r ≤ f) (hf : 0 < f) (hdiv : f/Nat.gcd r f ∣ a) :
    ∃ h, h ≤ a ∧ f*h = r*a := by
  obtain ⟨c,rfl⟩ := hdiv
  have hg := Nat.gcd_pos_of_pos_right r hf
  let g := Nat.gcd r f
  have he : f*(r/g*c) = r*(f/g*c) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = f*(Nat.gcd r f*(r/g))*c := by ring
      _ = r*(Nat.gcd r f*(f/g))*c := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        ring
      _ = _ := by ring
  exact ⟨_,Nat.le_of_mul_le_mul_left (he.trans_le (Nat.mul_le_mul_right _ hr)) hf,he⟩

theorem packed_encoder (l : ℕ) (K : Type) [Field K] [Fintype K] (hr : r ≤ f) (hf : 0 < f)
    (hk : f ≤ k) (hdiv : f/Nat.gcd r f ∣ a)
    (hq : threshold f (max k l) r 0 (singleGroup k) < Fintype.card K) :
    ∃ h, h ≤ a ∧ f*h = r*a ∧ ∃ x : K, Good K f (max k l) x ∧ ∃ R H,
      Realized x r f 0 a 0 (singleGroup k) (singleGroup h) R H ∧
      ∀ d off, block (requested x f d k a h off) ≤
        block (exposure K d k a h) ⊔ rows K R univ := by
  obtain ⟨h,ha,he⟩ := hide_count hr hf hdiv
  have hi : Integral r f 0 a 0 (singleGroup k) (singleGroup h) := by
    refine ⟨Nat.zero_le _,fun _ => ha,?_,?_⟩
    · simp [singleGroup,min_eq_right hk,he]
    intro c _ hc
    simp only [Fintype.sum_unique] at hc
    simp [singleGroup,min_eq_right hk,max_eq_right (hc.trans hr),he]
  obtain ⟨x,hx,R,H,E⟩ := linear_row K (fun _ => le_max_left k l) hi hq
  exact ⟨h,ha,he,x,hx,R,H,E,restricted E⟩

/-- If the designated block has at most f nodes, read all k
systematics. Otherwise read every node except for h coordinates of
each of the designated d systematic nodes. -/
def cost (f k r a h d : ℕ) := if d ≤ f then k*a else r*a+(k-d)*a+d*(a-h)

theorem cost_id (ha : h ≤ a) (he : f*h = r*a) (hd : d ≤ k) :
    f * cost f k r a h d + max d f * (r*a) = f * ((k+r)*a) := by
  unfold cost
  split
  · rw [max_eq_right (by assumption : d ≤ f)]
    ring
  rename_i hl
  rw [max_eq_left (le_of_not_ge hl)]
  have h₁ : (k-d)*a+d*a = k*a := by rw [← add_mul,Nat.sub_add_cancel hd]
  have h₂ : d*(a-h)+d*h = d*a := by rw [← mul_add,Nat.sub_add_cancel ha]
  linarith only [congrArg (f*·) h₁,congrArg (f*·) h₂,congrArg (d*·) he]

theorem attain_budget {J : Type} [Fintype J] [DecidableEq J]
    (hd : d < k) (h : g*k = Fintype.card J*d) (t : ℕ)
    (ha : n ≤ a) (he : f*n = r*a) (hf : f ≤ k) :
    ∃ P : Stripe J t g → J → ℕ, ∃ e : Fin g ↪ J,
      Valid k (t*k+d) P ∧ (∀ i, P i (chosen e i) = size k d i) ∧
      f * (∑ i, cost f k r a n (P i (chosen e i))) +
        budget (Fintype.card (Stripe J t g)) (Fintype.card J) t k d f * (r*a) =
          Fintype.card (Stripe J t g) * (f*((k+r)*a)) := by
  obtain ⟨P,e,hp,hc,heq⟩ := pack hd h f t hf
  refine ⟨P,e,hp,hc,?_⟩
  have hh := sum_congr (show (univ : Finset (Stripe J t g)) = univ from rfl)
    (fun i (_ : i ∈ univ) => cost_id ha he (show P i (chosen e i) ≤ k from
      (single_le_sum (fun j _ => Nat.zero_le (P i j)) (mem_univ _)).trans_eq (hp.1 i)))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_univ,smul_eq_mul,hc,heq] at hh ⊢
  linarith only [hh]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Packing
