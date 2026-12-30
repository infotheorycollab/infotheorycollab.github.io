module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Bad
public import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Finset Module
variable {F V I R : Type} [Field F] [Ring R] [Algebra F R]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def value (X : R) (d : ℕ) (p : ℕ → R) := ∑ t ∈ range d, X^t * p t

def blend (u w : ℕ) (P : ℕ → R) (D : ℕ → R) : ℕ → R :=
  fun k => ∑ a ∈ range w, if a ≤ k ∧ k-a ≤ u then P (k-a) * D a else 0

theorem blend_value (X : R) (u w : ℕ) (P D : ℕ → R) :
    value X (u+w) (blend u w P D) =
      ∑ a ∈ range w, X ^ a * value X (u+1) P * D a := by
  unfold value blend
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_mul]
  symm
  have hw := mem_range.mp ha
  let z := fun k => X^k * (if a ≤ k ∧ k-a ≤ u then P (k-a) * D a else 0)
  have he : ∑ k ∈ range (u+w), z k = ∑ k ∈ (range (u+1)).image (a + ·), z k := by
    symm
    apply sum_subset
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      rw [mem_range] at hj ⊢
      omega
    intro k _ hk
    have hh : ¬(a ≤ k ∧ k-a ≤ u) := by
      intro h
      exact hk (mem_image.mpr ⟨k-a,mem_range.mpr (by omega),by omega⟩)
    unfold z;rw [ite_eq_right hh,mul_zero]
  rw [he,sum_image (by intro j _ k _ h;simpa using h)]
  apply sum_congr rfl
  intro t ht
  have hh : t ≤ u := by rw [mem_range] at ht;omega
  unfold z
  rw [ite_eq_left (by omega)]
  simp [pow_add,mul_assoc]

def Fits (U Y : R) := U * Y = Y

def Preserves (U X : R) := ∀ Y, Fits U Y → Fits U (X*Y)

theorem Preserves.pow {U X : R} (h : Preserves U X) (n : ℕ) : Preserves U (X^n) := by
  induction n with
  | zero => intro Y hY;simpa using hY
  | succ n ih =>
    intro Y hY
    rw [pow_succ',mul_assoc]
    exact h _ (ih _ hY)

theorem Fits.sum {U : R} {S : Finset I} {p : I → R} (h : ∀ i ∈ S, Fits U (p i)) :
    Fits U (∑ i ∈ S, p i) := by
  unfold Fits
  rw [mul_sum]
  exact sum_congr rfl h

theorem Fits.right {U X : R} (h : Fits U X) (Y : R) : Fits U (X*Y) := by
  unfold Fits
  rw [← mul_assoc,h]

theorem Fits.transfer {U P : R} (h : Fits U P) {Y : R} (hy : Fits P Y) : Fits U Y :=
  (congrArg (U * ·) hy.symm).trans (by rw [← mul_assoc,h,hy])

theorem Fits.smul {U X : R} (h : Fits U X) (z : F) : Fits U (z • X) := by
  unfold Fits;rw [mul_smul_comm,h]

theorem Fits.zero (U : R) : Fits U 0 := mul_zero _

theorem Fits.sub {U X Y : R} (h : Fits U X) (h' : Fits U Y) : Fits U (X-Y) := by
  unfold Fits;rw [mul_sub,h,h']

theorem Fits.add {U X Y : R} (h : Fits U X) (h' : Fits U Y) : Fits U (X+Y) := by
  unfold Fits;rw [mul_add,h,h']

theorem Fits.blend {u w : ℕ} {U : R} {P D : ℕ → R} (h : ∀ t, Fits U (P t)) (k : ℕ) :
    Fits U (Transfer.blend u w P D k) := by
  apply Fits.sum
  intro a _
  split
  · exact (h _).right _
  exact Fits.zero _

theorem Fits.value {U P X : R} (h : Fits U P) (hs : Preserves U X) (d : ℕ) {p : ℕ → R}
    (hp : ∀ t, Fits P (p t)) : Fits U (Transfer.value X d p) :=
  Fits.sum fun t _ => hs.pow t _ (h.transfer (hp t))

theorem value_rmul (X : R) (d : ℕ) (p : ℕ → R) (Y : R) :
    value X d (fun t => p t * Y) = value X d p * Y := by
  simp [value,sum_mul,mul_assoc]

theorem value_add (X : R) (d : ℕ) (p q : ℕ → R) :
    value X d (fun t => p t + q t) = value X d p + value X d q := by
  simp [value,mul_add,sum_add_distrib]

def trim (u : ℕ) (p : ℕ → R) (t : ℕ) : R := if t < u then p t else 0

theorem value_trim (X : R) (u w : ℕ) (p : ℕ → R) :
    value X (u+w) (trim u p) = value X u p := by
  unfold value
  rw [sum_range_add]
  simp [trim,show ∀ i : ℕ, ¬ u+i < u from fun _ => by omega]
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

def Interp (A : I → R) (S : Finset I) (d : ℕ) (P : R) (Q : I → R) :=
  ∀ Y : I → R, (∀ i ∈ S, Fits (Q i) (Y i)) →
    ∃ p : ℕ → R, (∀ t, Fits P (p t)) ∧ ∀ i ∈ S, value (A i) d p = Y i

theorem monic {A : I → R} {S : Finset I} {d : ℕ} {P : R} {Q : I → R}
    (h : Interp A S d P Q) (hp : Fits P P)
    (hq : ∀ i ∈ S, Fits (Q i) P) (ha : ∀ i ∈ S, Preserves (Q i) (A i)) :
    ∃ p : ℕ → R, p d = P ∧ (∀ t, Fits P (p t)) ∧ ∀ i ∈ S, value (A i) (d+1) p = 0 := by
  obtain ⟨p,hp',he⟩ := h (fun i => 0 - A i ^ d * P) (fun i hi =>
    (Fits.zero _).sub ((ha i hi).pow d _ (hq i hi)))
  let q := fun t => if t = d then P else p t
  refine ⟨q,by simp [q],fun t => by unfold q;split;exact hp;exact hp' _,?_⟩
  intro i hi
  have hh : value (A i) d q = value (A i) d p := by
    apply sum_congr rfl
    intro t ht
    simp [q,(mem_range.mp ht).ne]
  rw [show value (A i) (d+1) q = value (A i) d q + A i ^ d * q d from sum_range_succ _ _,
    hh,he i hi,show q d = P by simp [q],sub_add_cancel]

theorem solve [Finite R] {U X : R} (hu : Preserves U X) (hx : IsUnit X) {Y : R}
    (hy : Fits U Y) : ∃ W : R, Fits U W ∧ X * W = Y := by
  let f : {Z : R // Fits U Z} → {Z : R // Fits U Z} := fun Z => ⟨_,hu _ Z.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (hx.mul_right_injective (congrArg Subtype.val h))
  obtain ⟨W,hW⟩ := Finite.surjective_of_injective hf ⟨Y,hy⟩
  exact ⟨_,W.property,congrArg Subtype.val hW⟩

def lead (X : R) (u w : ℕ) (P D : ℕ → R) (t : ℕ) : R :=
  if t = u then X^u else ∑ a ∈ range w, X^a * (X^t * P t) * D a

theorem lead_preserves {X U P : R} {u w : ℕ} {p D : ℕ → R} (z : F)
    (h : Preserves U X) (hp : ∀ t, Fits P (p t)) (hu : Fits U P) :
    Preserves U (eval u (lead X u w p D) z) := by
  intro Y hy
  unfold eval
  rw [sum_mul]
  apply Fits.sum
  intro t _
  rw [smul_mul_assoc]
  apply Fits.smul
  unfold lead
  split
  · exact h.pow u Y hy
  rw [sum_mul]
  apply Fits.sum
  intro a _
  exact ((h.pow a _ (h.pow t _ (hu.transfer (hp _)))).right _).right _

theorem lead_value {X U P : R} {u w : ℕ} {p D : ℕ → R} {z : F} (hz : z ≠ 0)
    (hp : p u = P) (hD : ∀ t, Fits P (D t)) (hd : value X w D = U)
    {W : R} (hw : Fits U W) :
    value (z • X) (u+w) (blend u w p (fun a => (z^a)⁻¹ • (D a * W))) =
      eval u (lead X u w p D) z * W := by
  rw [blend_value]
  unfold value eval
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have h (a : ℕ) : (z • X)^a * ((z • X)^t * p t) * ((z^a)⁻¹ • (D a * W)) =
      z^t • ((X^a * (X^t * p t) * D a) * W) := by
    rw [smul_pow,smul_pow,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      smul_inv_smul₀ (pow_ne_zero a hz)]
    simp [mul_assoc]
  simp only [h,← smul_sum,← sum_mul]
  unfold lead
  split
  · subst t
    rw [smul_mul_assoc]
    congr 1
    calc
      _ = X^u * value X w D * W := by
        unfold value
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro a _
        rw [hp,← mul_assoc,← pow_add,add_comm,pow_add,mul_assoc _ P _,hD a,mul_assoc]
      _ = X^u * W := by rw [hd,mul_assoc,hw]
  rw [smul_mul_assoc]

theorem mono {A B : I → R} {S : Finset I} {u : ℕ} {P : R} {Q : I → R}
    (h : Interp A S u P Q) (he : ∀ i ∈ S, A i = B i) : Interp B S u P Q := by
  intro Y hy
  obtain ⟨p,hp,ha⟩ := h Y hy
  exact ⟨p,hp,fun i hi => by rw [← he i hi,ha i hi]⟩

theorem extend [DecidableEq I] [Fintype F] [Finite R] [FiniteDimensional F R]
    {A : I → R} {S : Finset I} {u w : ℕ} {P : R} {Q : I → R} {j : I}
    (h : Interp A S u P Q) (hpp : Fits P P)
    (hq : ∀ i, Fits (Q i) P) (ha : ∀ i ∈ S, Preserves (Q i) (A i))
    (X : R) (hx : IsUnit X) (hx' : Preserves (Q j) X)
    (D : ℕ → R) (hD : ∀ t, Fits P (D t)) (hd : value X w D = Q j) :
    ∃ T : Finset F, T.card ≤ u * finrank F R ∧
      ∀ z : F, z ≠ 0 → z ∉ T → ∀ B : I → R, (∀ i ∈ S, A i = B i) → B j = z • X →
        Interp B (insert j S) (u+w) P Q := by
  obtain ⟨p,hp,hp',he⟩ := monic h hpp (fun i _ => hq i) ha
  let L := lead X u w p D
  have hl : IsUnit (L u) := by simpa [L,lead] using hx.pow u
  refine ⟨bad u L,bad_card u L hl,?_⟩
  intro z hz hz' B hB hj Y hy
  have hb := mono h hB
  obtain ⟨q,hq',hY⟩ := hb Y (fun i hi => hy i (mem_insert_of_mem hi))
  have hunit : IsUnit (eval u L z) := not_not.mp ((mem_bad u L z).not.mp hz')
  have hpz : Preserves (Q j) (B j) := by
    rw [hj]
    intro W hW
    rw [smul_mul_assoc]
    exact (hx' _ hW).smul _
  have hR := (hy j (mem_insert_self ..)).sub ((hq j).value hpz u hq')
  obtain ⟨W,hW,hW'⟩ := solve (lead_preserves z hx' hp' (hq j)) hunit hR
  let b := blend u w p (fun a => (z^a)⁻¹ • (D a * W))
  have ht (t : ℕ) : Fits P (trim u q t) := by
    unfold trim
    split
    · exact hq' t
    exact Fits.zero _
  refine ⟨fun t => trim u q t + b t,fun t => (ht t).add (Fits.blend hp' t),?_⟩
  intro i hi
  rw [value_add,value_trim]
  rcases mem_insert.mp hi with rfl | hi
  · rw [hj,show value (z • X) (u+w) b = eval u L z * W from lead_value hz hp hD hd hW,
      hW',hj,add_sub_cancel]
  rw [hY i hi,← hB i hi]
  unfold b
  rw [blend_value]
  simp [he i hi]

