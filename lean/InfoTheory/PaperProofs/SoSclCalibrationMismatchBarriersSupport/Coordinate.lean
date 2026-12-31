module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.PolarDual
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Extrinsic erasure duality and the one-quarter erasure probability.
An erasure pattern is a Boolean mask on all code coordinates. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Polar
open scoped Classical
variable {m : ℕ}

theorem better (a b : Index m) (h : a ≤ b) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    BEC.Z (List.ofFn b) x ≤ BEC.Z (List.ofFn a) x := by
  induction m generalizing x with
  | zero => simp [BEC.Z]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, BEC.Z_cons, BEC.Z_cons]
    have h' : BEC.nextZ (b 0) x ≤ BEC.nextZ (a 0) x := by
      have hh := h 0
      have hl := hx.1
      have hu := hx.2
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha,hb,BEC.nextZ] at hh ⊢ <;> first | exact False.elim ((by decide : ¬true ≤ false) hh) | nlinarith
    apply le_trans (ih _ _ (fun i => h i.succ) _ (BEC.next_mem _ hx))
    exact BEC.mono _ (BEC.next_mem _ hx).1 h' (BEC.next_mem _ hx).2

theorem flip_encode (a b : Index m) :
    (∑ x, G a (rev x) * G x b) = G b a := by
  have h (p q : Bool) : (∑ x : Bool, kernel p (!x) * kernel x q) = kernel q p := by
    cases p <;> cases q <;> decide
  simp only [G, rev, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun i x => kernel (a i) (!x) * kernel x (b i))]
  simp_rw [h]

theorem flip_code {x : Word m} (hx : x ∈ code m) : flip x ∈ code m := by
  intro b hb
  have hf : encode (flip (encode (encode x))) b =
      ∑ a, encode x a * G b a := by
    generalize encode x = u
    simp only [encode, flip, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, flip_encode]
  rw [involution] at hf
  rw [hf]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : a ≤ b
  · have hn : ¬ good a := fun ha => hb (lt_of_le_of_lt
      (better a b h (1/2) ⟨by norm_num, by norm_num⟩) ha)
    rw [hx a hn, zero_mul]
  have h' : ∃ i, ¬ a i ≤ b i := not_forall.mp h
  obtain ⟨i, hi⟩ := h'
  have hz : kernel (b i) (a i) = 0 := by
    cases ha : a i <;> cases hb : b i <;> simp [ha,hb,kernel] at hi ⊢
  rw [G, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

theorem self_dual (hm : 0 < m) : dual (code m) = code m := by
  rw [duality hm]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact flip_code hy
  intro h
  exact ⟨flip x, flip_code h, flip_flip _⟩

def space (m : ℕ) : Submodule Bit (Word m) where
  carrier := code m
  zero_mem' i _ := by simp [encode]
  add_mem' {a b} ha hb i hi := by
    have e : encode (a+b) i = encode a i + encode b i := by
      simp [encode, add_mul, Finset.sum_add_distrib]
    rw [e, ha i hi, hb i hi, add_zero]
  smul_mem' c a ha i hi := by
    have e : encode (c • a) i = c * encode a i := by
      simp [encode, Finset.mul_sum, mul_assoc]
    rw [e, ha i hi, mul_zero]

abbrev Mask (m : ℕ) := Index m → Bool

def erased (S : Set (Word m)) (j : Index m) (e : Mask m) :=
  ∃ x ∈ S, x j = 1 ∧ ∀ i, i ≠ j → e i = false → x i = 0

def hidden (j : Index m) (e : Mask m) : Submodule Bit (Word m) where
  carrier := {x | ∀ i, (i = j ∨ e i = false) → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i h := by simp [hx i h,hy i h]
  smul_mem' c x hx i h := by simp [hx i h]

def bar (e : Mask m) : Mask m := fun i => !(e i)

theorem extrinsic (S : Submodule Bit (Word m)) (j : Index m) (e : Mask m) :
    erased (dual S) j (bar e) ↔ ¬erased S j e := by
  constructor
  · rintro ⟨y,hy,hyj,hys⟩ ⟨x,hx,hxj,hxs⟩
    have h := hy x hx
    unfold dot at h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), hxj, hyj, one_mul] at h
    · exact one_ne_zero h
    intro i _ hi
    cases he : e i with
    | false => rw [hxs i hi he, zero_mul]
    | true => rw [hys i hi (by simp [bar, he]), mul_zero]
  intro hn
  let v (i : Index m) : Word m := fun k => if k = i then 1 else 0
  let T := S ⊔ hidden j e
  have hv : v j ∉ T := by
    intro h
    obtain ⟨x, hx, w, hw, hsum⟩ := Submodule.mem_sup.mp h
    have eq (i : Index m) (hi : i = j ∨ e i = false) : x i = v j i := by
      simpa [hw i hi] using congrFun hsum i
    exact hn ⟨x,hx, by simpa [v] using eq j (.inl rfl),
      fun i hi he => by simpa [v,hi] using eq i (.inr he)⟩
  obtain ⟨g,hg,hj⟩ := LinearMap.exists_extend_of_notMem (0 : T →ₗ[Bit] Bit) hv 1
  have kill (x : Word m) (hx : x ∈ T) : g x = 0 :=
    DFunLike.congr_fun hg ⟨x,hx⟩
  refine ⟨fun i => g (v i), ?_, hj, ?_⟩
  · intro x hx
    have he : ∑ i, x i • v i = x := by
      funext k
      simp [Finset.sum_apply, v]
    have h := congrArg g he
    rw [map_sum, kill x (Submodule.mem_sup_left hx)] at h
    simpa [dot] using h
  intro i hi he
  apply kill
  apply Submodule.mem_sup_right
  intro k hk
  have hki : k ≠ i := by
    rintro rfl
    rcases hk with hk|hk
    · exact hi hk
    simp [bar,hk] at he
  simp [v,hki]


def toggle (j : Index m) (e : Mask m) : Mask m := fun i => if i=j then !(e i) else e i

theorem toggle_toggle (j : Index m) (e : Mask m) : toggle j (toggle j e) = e := by
  funext i
  by_cases h : i=j <;> simp [toggle,h]

theorem erased_toggle (S : Set (Word m)) (j : Index m) (e : Mask m) :
    erased S j (toggle j e) ↔ erased S j e := by
  unfold erased
  simp only [toggle]
  constructor <;> rintro ⟨x,hx,hj,h⟩ <;>
    exact ⟨x,hx,hj,fun i hi he => h i hi (by simpa [hi] using he)⟩

def unknown (j : Index m) (e : Mask m) : ℝ :=
  if e j ∧ erased (code m) j e then 1 else 0

theorem quarter (hm : 0 < m) (j : Index m) :
    (∑ e : Mask m, unknown j e) / Fintype.card (Mask m) = 1/4 := by
  let T : Equiv.Perm (Mask m) := ⟨toggle j,toggle j,toggle_toggle j,toggle_toggle j⟩
  have hb : Function.Involutive (bar (m := m)) := by
    intro e; funext i; simp [bar]
  let B : Equiv.Perm (Mask m) := ⟨bar,bar,hb,hb⟩
  have step (e : Mask m) :
      unknown j e + unknown j (T e) + (unknown j (B e) + unknown j (T (B e))) = 1 := by
    have hx : erased (code m) j (bar e) ↔ ¬ erased (code m) j e := by
      have h := extrinsic (space m) j e
      change erased (dual (code m)) j (bar e) ↔ ¬ erased (code m) j e at h
      rwa [self_dual hm] at h
    change unknown j e + unknown j (toggle j e) +
      (unknown j (bar e) + unknown j (toggle j (bar e))) = 1
    simp only [unknown, erased_toggle, hx]
    by_cases he : erased (code m) j e <;> cases h : e j <;> simp [he,toggle,bar,h]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ => step e
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp T, Equiv.sum_comp B, Equiv.sum_comp B (fun e => unknown j (T e)),
    Equiv.sum_comp T, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  linarith

theorem unknown_mono (j : Index m) {e f : Mask m} (h : e ≤ f) :
    unknown j e ≤ unknown j f := by
  unfold unknown
  split
  · rename_i he
    obtain ⟨hj, x, hx, hxj, hs⟩ := he
    have hf : f j ∧ erased (code m) j f := by
      have top : ∀ b : Bool, true ≤ b → b = true := by decide
      have bot : ∀ b : Bool, b ≤ false → b = false := by decide
      refine ⟨top _ (by simpa [hj] using h j), x, hx, hxj, ?_⟩
      intro i hi he
      exact hs i hi (bot _ (by simpa [he] using h i))
    rw [ite_eq_left hf]
  split <;> norm_num
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Polar
