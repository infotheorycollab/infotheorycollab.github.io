module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.NhdsWithin

@[expose] public section
noncomputable section

/- All counts are naturals. d = 1 - β₀, h j = 1 - βⱼ. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J]

def retired (p u : J → ℕ) : ℝ := ∑ j, ((p j : ℝ) - u j)

def readCost (r : ℕ) (p u : J → ℕ) (d : ℝ) (h : J → ℝ) :=
  ((r : ℝ) + retired p u) * (1 - d) + ∑ j, (u j : ℝ) * (1 - h j)

/-- ME moved to the left by subtracting r*d. The quantifier only binds
c on T. Values outside T do not enter that cut. -/
structure Feasible (r f : ℕ) (p u : J → ℕ) (d : ℝ) (h : J → ℝ) : Prop where
  sub : ∀ j, u j ≤ p j
  base : d ∈ Set.Icc (0 : ℝ) 1
  box : ∀ j, h j ∈ Set.Icc (0 : ℝ) 1
  c0 : ((r : ℝ) + retired p u) * d + (∑ j, (min (u j) f : ℕ) * h j) ≤ r
  me : ∀ (T : Finset J) (c : J → ℕ), (∀ j ∈ T, c j ≤ u j) → (∑ j ∈ T, c j) ≤ r →
    (∑ j ∈ T, (c j : ℝ) * (h j - d)) +
    (∑ j ∈ Tᶜ, (min (u j) f : ℕ) * h j) ≤ r * (1 - d)

def values (r f : ℕ) (p u : J → ℕ) : Set ℝ :=
  {x | ∃ d h, Feasible r f p u d h ∧ readCost r p u d h = x}

def rLP (r f : ℕ) (p u : J → ℕ) := sInf (values r f p u)

def avg (u v : ℕ) (h z : ℝ) := ((u : ℝ) * h + ((v : ℝ) - u) * z) / v

variable {r f : ℕ} {p u v : J → ℕ} {d z : ℝ} {h : J → ℝ}

omit [DecidableEq J] in
theorem retired_mono (huv : ∀ j, u j ≤ v j) :
    retired p v ≤ retired p u := by
  exact sum_le_sum fun j _ => sub_le_sub_left (Nat.cast_le.mpr (huv j)) _

omit [DecidableEq J] in
@[simp] theorem retired_self (p : J → ℕ) : retired p p = 0 := by simp [retired]

omit [DecidableEq J] in
theorem retired_nonneg (hu : ∀ j, u j ≤ p j) : 0 ≤ retired p u := by
  simpa using (retired_mono (p := p) hu)

theorem full_download (r f : ℕ) (hu : ∀ j, u j ≤ p j) : (values r f p u).Nonempty := by
  refine ⟨_, 0, fun _ => 0, ?_, rfl⟩
  refine ⟨hu, ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simp
  · intro T c _ _
    simp

theorem lp_le (F : Feasible r f p u d h) : rLP r f p u ≤ readCost r p u d h := by
  refine csInf_le ?_ (show readCost r p u d h ∈ values r f p u from ⟨d, h, F, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨a, b, G, rfl⟩
  exact add_nonneg
    (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (retired_nonneg G.sub))
      (sub_nonneg.mpr G.base.2))
    (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (G.box j).2))

theorem projection (F : Feasible r f p u d h)
    (huv : ∀ j, u j ≤ v j) (hvp : ∀ j, v j ≤ p j)
    (hz : 0 ≤ z) (hzd : z ≤ d)
    (allow : ∀ j, u j < v j → z = 0 ∨ (f ≤ u j ∧ z ≤ h j)) :
    ∃ g, Feasible r f p v d g ∧
      readCost r p v d g = readCost r p u d h + (retired p u - retired p v) * (d-z) := by
  let g (j : J) := avg (u j) (v j) (h j) z
  have hcast (j : J) : (u j : ℝ) ≤ v j := by exact_mod_cast huv j
  have hmul (j : J) :
      (v j : ℝ) * g j = u j * h j + ((v j : ℝ) - u j) * z := by
    by_cases hv : v j = 0
    · have hu : u j = 0 := by have := huv j; omega
      simp [hu, hv]
    · exact mul_div_cancel₀ _ (by exact_mod_cast hv : (v j : ℝ) ≠ 0)
  have hzj (j : J) (hj : u j < v j) : z ≤ h j := by
    rcases allow j hj with h0 | h1
    · exact h0.trans_le (F.box j).1
    · exact h1.2
  have hg (j : J) : g j ∈ Set.Icc (0 : ℝ) (h j) := by
    have hn := (F.box j).1
    have hdiff := sub_nonneg.mpr (hcast j)
    refine ⟨div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hn)
      (mul_nonneg hdiff hz)) (Nat.cast_nonneg _), ?_⟩
    by_cases hv : v j = 0
    · simpa [g, avg, hv] using hn
    apply le_of_mul_le_mul_left _ (show 0 < (v j : ℝ) by
      exact_mod_cast Nat.pos_of_ne_zero hv)
    rw [hmul]
    rcases (huv j).eq_or_lt with he | he
    · simp [he]
    · linarith only [mul_le_mul_of_nonneg_left (hzj j he) hdiff]
  have clip (j : J) (s : ℕ) (hs : s ≤ v j) :
      (s : ℝ) * g j ≤ (min s (u j) : ℕ) * h j + ((s : ℝ) - (min s (u j) : ℕ)) * z := by
    rcases le_or_gt s (u j) with hsu | hsu
    · rw [min_eq_left hsu, sub_self, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hg j).2 (Nat.cast_nonneg _)
    rw [min_eq_right hsu.le]
    have hv : 0 < (v j : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (hsu.trans_le hs)
    have hzg : z ≤ g j := by
      apply le_of_mul_le_mul_left _ hv
      rw [hmul]
      linarith only [mul_le_mul_of_nonneg_left (hzj j (hsu.trans_le hs))
        (Nat.cast_nonneg (u j) : 0 ≤ (u j : ℝ))]
    have hle : (s : ℝ) ≤ v j := by exact_mod_cast hs
    linarith only [hmul j, mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hzg)]
  have hmin (j : J) : (min (v j) f : ℕ) * g j ≤ (min (u j) f : ℕ) * h j := by
    by_cases hfu : f ≤ u j
    · rw [min_eq_right hfu, min_eq_right (hfu.trans (huv j))]
      exact mul_le_mul_of_nonneg_left (hg j).2 (Nat.cast_nonneg _)
    rcases (huv j).eq_or_lt with he | he
    · rw [he]
      exact mul_le_mul_of_nonneg_left (hg j).2 (Nat.cast_nonneg _)
    have h0 := (allow j he).resolve_right (fun hf => hfu hf.1)
    have hc := clip j (min (v j) f) (min_le_left _ _)
    have heq : min (min (v j) f) (u j) = min (u j) f := by omega
    simpa only [heq, h0, mul_zero, add_zero] using hc
  refine ⟨g, ⟨hvp, F.base, fun j => ⟨(hg j).1, (hg j).2.trans (F.box j).2⟩, ?_, ?_⟩, ?_⟩
  · exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add_right (retired_mono huv) _) F.base.1)
      (sum_le_sum fun j _ => hmin j)) F.c0
  · intro T c hc hs
    let b (j : J) := min (c j) (u j)
    have hb : (∑ j ∈ T, b j) ≤ r :=
      (sum_le_sum fun j _ => min_le_left (c j) (u j)).trans hs
    refine le_trans (add_le_add (sum_le_sum ?_) (sum_le_sum fun j _ => hmin j))
      (F.me T b (fun j _ => min_le_right _ _) hb)
    intro j hj
    have hbc : ((b j : ℕ) : ℝ) ≤ c j := by exact_mod_cast min_le_left (c j) (u j)
    dsimp [b] at hbc ⊢
    linarith only [clip j (c j) (hc j hj),
      mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hzd)]
  · have heq : (∑ j, (v j : ℝ) * (1 - g j)) =
        (∑ j, (u j : ℝ) * (1 - h j)) + (retired p u - retired p v) * (1-z) := by
      unfold retired
      rw [← sum_sub_distrib, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      linarith only [hmul j]
    unfold readCost
    rw [heq]
    ring

theorem stability (r f : ℕ) (hu : ∀ j, u j ≤ p j) :
    rLP r f p p ≤ rLP r f p u + retired p u := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (full_download r f hu)
  rintro _ ⟨a, b, F, rfl⟩
  obtain ⟨g, G, he⟩ := projection F hu (fun _ => le_rfl) (le_refl (0 : ℝ)) F.base.1
    (fun _ _ => Or.inl rfl)
  have hle := lp_le G
  rw [he, retired_self, sub_zero, sub_zero] at hle
  linarith only [hle, mul_le_mul_of_nonneg_left F.base.2 (retired_nonneg hu)]

/-- Promote any collection of heavy groups simultaneously at zero cost. -/
theorem promote (F : Feasible r f p u d h)
    (huv : ∀ j, u j ≤ v j) (hvp : ∀ j, v j ≤ p j)
    (allow : ∀ j, u j < v j → f ≤ u j ∧ d ≤ h j) :
    ∃ g, Feasible r f p v d g ∧ readCost r p v d g = readCost r p u d h := by
  obtain ⟨g, G, he⟩ := projection F huv hvp F.base.1 le_rfl
    (fun j hj => Or.inr (allow j hj))
  exact ⟨g, G, by simpa only [sub_self, mul_zero, add_zero] using he⟩

theorem promote_one (F : Feasible r f p u d h)
    (j : J) (hj : f ≤ u j) (hh : d ≤ h j) :
    ∃ g, Feasible r f p (Function.update u j (p j)) d g ∧
      readCost r p (Function.update u j (p j)) d g = readCost r p u d h := by
  apply promote F
  · intro i
    by_cases hi : i = j
    · simpa [hi] using F.sub j
    · simp [hi]
  · intro i
    by_cases hi : i = j
    · simp [hi]
    · simpa [hi] using F.sub i
  · intro i hi
    by_cases he : i = j
    · subst i
      exact ⟨hj, hh⟩
    · simp [he] at hi

theorem necessary (F : Feasible r f p u d h) (hlt : readCost r p u d h < rLP r f p p) :
    (∃ j, u j < min (p j) f) ∨ (∃ j, f ≤ u j ∧ u j < p j ∧ h j < d) := by
  by_contra hno
  have allow (j : J) (hj : u j < p j) : f ≤ u j ∧ d ≤ h j := by
    have hf : f ≤ u j := le_of_not_gt fun hbad =>
      hno (Or.inl ⟨j, lt_min hj hbad⟩)
    exact ⟨hf, le_of_not_gt fun hbad => hno (Or.inr ⟨j, hf, hj, hbad⟩)⟩
  obtain ⟨g, G, he⟩ := promote F F.sub (fun _ => le_rfl) allow
  exact (not_lt_of_ge ((lp_le G).trans_eq he)) hlt

/-- Composition with the separate read converse and write accounting. -/
theorem total_bound {I : Type} [Fintype I] (r f : ℕ) (P U : I → J → ℕ)
    (hu : ∀ i j, U i j ≤ P i j) (read write : ℝ)
    (hr : (∑ i, rLP r f (P i) (U i)) ≤ read)
    (hw : write = (Fintype.card J : ℝ) * f + ∑ i, retired (P i) (U i)) :
    (Fintype.card J : ℝ) * f + (∑ i, rLP r f (P i) (P i)) ≤ read + write := by
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ => stability r f (hu i)
  rw [sum_add_distrib] at h
  linarith only [h, hr, hw]

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J]
variable {r f : ℕ} {p u : J → ℕ} {d : ℝ} {h : J → ℝ}

private theorem update_sum (j : J) (g w : J → ℝ) (hw : ∀ i, i ≠ j → w i = g i) :
    (∑ i, w i) + g j = (∑ i, g i) + w j := by
  have h₁ : (∑ i ∈ univ.erase j, w i) = ∑ i ∈ univ.erase j, g i :=
    sum_congr rfl fun i hi => hw i (mem_erase.mp hi).1
  rw [← sum_erase_add _ w (mem_univ j), ← sum_erase_add _ g (mem_univ j), h₁]
  ring

/-- Pool a small matched group into the unmatched nodes. -/
theorem retire_point_ext (F : Feasible r f p u d h) (j : J) (hj : 0 < u j) (hf : u j ≤ f ∨ h j = 0) :
    ∃ a, Feasible r f p (Function.update u j 0) a h ∧
      readCost r p (Function.update u j 0) a h = readCost r p u d h := by
  have hcap : (min (u j) f : ℕ)*h j = (u j : ℝ)*h j := by
    rcases hf with hl | hl
    · rw [min_eq_left hl]
    · rw [hl,mul_zero,mul_zero]
  let v := Function.update u j 0
  let b := (r : ℝ) + retired p u
  let x := (u j : ℝ)
  let a := (b * d + x * h j) / (b + x)
  have vx : v j = 0 := Function.update_self ..
  have vi : ∀ i, i ≠ j → v i = u i := fun i hi => Function.update_of_ne hi ..
  have hb : (r : ℝ) ≤ b := le_add_of_nonneg_right (retired_nonneg F.sub)
  have hb' : 0 ≤ b := (Nat.cast_nonneg _).trans hb
  have hx : 0 < x := Nat.cast_pos.mpr hj
  have hp : 0 < b + x := add_pos_of_nonneg_of_pos hb' hx
  have ha : (b+x)*a = b*d+x*h j := mul_div_cancel₀ _ hp.ne'
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (mul_nonneg hb' F.base.1)
      (mul_nonneg hx.le (F.box j).1)) hp.le, ?_⟩
    apply le_of_mul_le_mul_left _ hp
    rw [ha, mul_one]
    exact add_le_add (mul_le_of_le_one_right hb' F.base.2)
      (mul_le_of_le_one_right hx.le (F.box j).2)
  have hv : (r : ℝ) + retired p v = b+x := by
    have hs := update_sum j (fun i => (p i : ℝ) - u i) (fun i => (p i : ℝ) - v i)
      (fun i hi => by rw [vi i hi])
    rw [vx, Nat.cast_zero] at hs
    unfold b x retired
    linarith only [hs]
  change ∃ a, Feasible r f p v a h ∧ readCost r p v a h = _
  refine ⟨a, ⟨?_, ha', F.box, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i = j
    · rw [hi, vx]; exact Nat.zero_le _
    rw [vi i hi]; exact F.sub i
  · have hs := update_sum j (fun i => (min (u i) f : ℕ) * h i)
      (fun i => (min (v i) f : ℕ) * h i) (fun i hi => by rw [vi i hi])
    rw [vx, Nat.zero_min, Nat.cast_zero, zero_mul, hcap] at hs
    rw [hv, ha]
    unfold x b
    linarith only [hs, F.c0]
  · intro T c hc hs
    let A := T.erase j
    have hA : ∀ i ∈ A, c i ≤ u i := fun i hi =>
      (hc i (mem_erase.mp hi).2).trans_eq (vi i (mem_erase.mp hi).1)
    have ht : (∑ i ∈ A, c i) ≤ r :=
      (sum_le_sum_of_subset (erase_subset j T)).trans hs
    have he (z : ℝ) : (∑ i ∈ T, (c i : ℝ) * (h i - z)) =
        ∑ i ∈ A, (c i : ℝ) * (h i - z) := by
      by_cases hjT : j ∈ T
      · have hcj := hc j hjT
        rw [vx] at hcj
        rw [← sum_erase_add _ _ hjT, Nat.eq_zero_of_le_zero hcj, Nat.cast_zero, zero_mul, add_zero]
      · simp [A, erase_eq_of_notMem hjT]
    have he' : (∑ i ∈ Tᶜ, (min (v i) f : ℕ) * h i) + x*h j =
        ∑ i ∈ Aᶜ, (min (u i) f : ℕ) * h i := by
      have hjA : j ∈ Aᶜ := by simp [A]
      rw [← sum_erase_add _ _ hjA, hcap]
      refine congrArg (· + x*h j) ?_
      have hset : Aᶜ.erase j = Tᶜ.erase j := by ext; simp [A]
      rw [hset]
      have hsum : (∑ i ∈ Tᶜ.erase j, (min (v i) f : ℕ) * h i) =
          ∑ i ∈ Tᶜ.erase j, (min (u i) f : ℕ) * h i :=
        sum_congr rfl fun i hi => by rw [vi i (mem_erase.mp hi).1]
      rw [← hsum]
      by_cases hjT : j ∈ Tᶜ
      · rw [← sum_erase_add _ _ hjT, vx, Nat.zero_min, Nat.cast_zero, zero_mul, add_zero]
      · rw [erase_eq_of_notMem hjT]
    have hme := F.me A c hA ht
    rw [he]
    rw [← he'] at hme
    have hc' : (∑ i ∈ A, (c i : ℝ)) ≤ r := by exact_mod_cast ht
    have hw : ((r : ℝ) - ∑ i ∈ A, (c i : ℝ)) * (a-d) ≤ x*h j := by
      rcases le_total a d with hl | hl
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc') (sub_nonpos.mpr hl)).trans
          (mul_nonneg hx.le (F.box j).1)
      refine (mul_le_mul_of_nonneg_right ((sub_le_self _ (sum_nonneg fun _ _ =>
        Nat.cast_nonneg _)).trans hb) (sub_nonneg.mpr hl)).trans ?_
      linarith only [ha, mul_nonneg hx.le ha'.1]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hme ⊢
    linarith only [hw, hme]
  · have hs := update_sum j (fun i => (u i : ℝ) * (1 - h i))
      (fun i => (v i : ℝ) * (1 - h i)) (fun i hi => by rw [vi i hi])
    rw [vx, Nat.cast_zero, zero_mul] at hs
    unfold readCost
    rw [hv]
    change (b+x)*(1-a) + _ = b*(1-d) + _
    unfold x at *
    linarith only [ha, hs]

theorem retire_point (F : Feasible r f p u d h) (j : J) (hj : 0 < u j) (hf : u j ≤ f) :
    ∃ a, Feasible r f p (Function.update u j 0) a h ∧
      readCost r p (Function.update u j 0) a h = readCost r p u d h :=
  retire_point_ext F j hj (Or.inl hf)

theorem retire (r : ℕ) (hu : ∀ i, u i ≤ p i) (j : J) (hj : 0 < u j) (hf : u j ≤ f) :
    rLP r f p (Function.update u j 0) ≤ rLP r f p u := by
  apply le_csInf (full_download r f hu)
  rintro _ ⟨d, h, F, rfl⟩
  obtain ⟨a, G, he⟩ := retire_point F j hj hf
  exact (lp_le G).trans_eq he

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}

/-- The infimum is an attained LP minimum, including groups of size zero. -/
theorem attain (r f : ℕ) (hu : ∀ j, u j ≤ p j) :
    ∃ d h, Feasible r f p u d h ∧ readCost r p u d h = rLP r f p u := by
  let A := {x : ℝ × (J → ℝ) | Feasible r f p u x.1 x.2}
  let B := Set.Icc (0 : ℝ × (J → ℝ)) 1
  let G := {x : ℝ × (J → ℝ) |
    ((r : ℝ) + retired p u) * x.1 + (∑ j, (min (u j) f : ℕ) * x.2 j) ≤ r}
  let H (T : Finset J) (c : J → ℕ) := {x : ℝ × (J → ℝ) |
    (∑ j ∈ T, (c j : ℝ) * (x.2 j - x.1)) +
    (∑ j ∈ Tᶜ, (min (u j) f : ℕ) * x.2 j) ≤ r * (1 - x.1)}
  have he : A = B ∩ G ∩ (⋂ (T : Finset J) (c : J → ℕ) (_ : ∀ j ∈ T, c j ≤ u j)
      (_ : (∑ j ∈ T, c j) ≤ r), H T c) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      have F : Feasible r f p u x.1 x.2 := h
      exact ⟨⟨⟨⟨F.base.1, fun j => (F.box j).1⟩, ⟨F.base.2, fun j => (F.box j).2⟩⟩,
        F.c0⟩, F.me⟩
    · rintro ⟨⟨⟨⟨hd, hh⟩, ⟨hd', hh'⟩⟩, hc⟩, hm⟩
      exact ⟨hu, ⟨hd, hd'⟩, fun j => ⟨hh j, hh' j⟩, hc, hm⟩
  have ha : IsCompact A := by
    rw [he]
    have hg : IsClosed G := isClosed_le (by fun_prop) (by fun_prop)
    have hh (T : Finset J) (c : J → ℕ) : IsClosed (H T c) :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact (isCompact_Icc.inter_right hg).inter_right (isClosed_iInter fun T =>
      isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_iInter fun _ => hh T c)
  have hv : values r f p u = (fun x : ℝ × (J → ℝ) => readCost r p u x.1 x.2) '' A := by
    ext x
    constructor
    · rintro ⟨d,h,F,hx⟩
      exact ⟨⟨d,h⟩,F,hx⟩
    · rintro ⟨⟨d,h⟩,F,hx⟩
      exact ⟨d,h,F,hx⟩
  have hc : IsCompact (values r f p u) := by
    rw [hv]
    exact ha.image (by unfold readCost; fun_prop)
  exact hc.sInf_mem (full_download r f hu)

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! The capped potential is bounded column by column. Neither a spanning
tree argument nor ordering the entries within any row is needed. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {a m d : ℕ}

theorem capped_column (hm : 1 ≤ m) (x : I → ℕ)
    (hx : ∀ i, x i ≤ m*d) (hs : ∑ i, x i = (a*m + 1)*d) :
    (a+1)*d ≤ ∑ i, min (x i) d := by
  classical
  let B := univ.filter fun i => d < x i
  have hl : B.card * d ≤ ∑ i, min (x i) d := by
    calc
      _ = ∑ i ∈ B, min (x i) d := by
        rw [sum_congr rfl (g := fun _ => d) (fun i hi =>
          min_eq_right (mem_filter.mp hi).2.le)]
        simp
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  rcases le_or_gt (a+1) B.card with h | h
  · exact (Nat.mul_le_mul_right d h).trans hl
  have he : ∑ i, x i ≤ (∑ i, min (x i) d) + B.card * ((m-1)*d) := by
    calc
      _ ≤ ∑ i, (min (x i) d + if d < x i then (m-1)*d else 0) := by
        refine sum_le_sum fun i _ => ?_
        split
        · rw [min_eq_right (by omega : d ≤ x i), Nat.sub_mul, one_mul]
          have := Nat.mul_le_mul_right d hm
          have := hx i
          omega
        · rw [min_eq_left (by omega : x i ≤ d), add_zero]
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [B]
  have ht := Nat.mul_le_mul_right ((m-1)*d) (Nat.le_of_lt_succ h)
  have heq : (a*m+1)*d = (a+1)*d + a*((m-1)*d) := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    ring
  omega

/-- Removing any single entry per row suffices, in particular a maximum. -/
theorem potential (hm : 1 ≤ m) (hI : Fintype.card I = a*m+1) (hJ : Fintype.card J = m)
    (P : I → J → ℕ) (rows : ∀ i, ∑ j, P i j = m*d)
    (cols : ∀ j, ∑ i, P i j = (a*m+1)*d) (omitCol : I → J) :
    (m-1)*d ≤ ∑ i, ∑ j ∈ univ.erase (omitCol i), min (P i j) d := by
  have hp (i : I) (j : J) : P i j ≤ m*d :=
    (single_le_sum (fun l _ => Nat.zero_le (P i l)) (mem_univ j)).trans_eq (rows i)
  have h := sum_le_sum (s := univ) (fun j _ =>
    capped_column hm (fun i => P i j) (fun i => hp i j) (cols j))
  rw [sum_const, smul_eq_mul, card_univ, hJ, sum_comm] at h
  have he := sum_le_sum (s := univ) (fun i _ => show (∑ j, min (P i j) d) ≤
      (∑ j ∈ univ.erase (omitCol i), min (P i j) d) + d by
    rw [← sum_erase_add _ _ (mem_univ (omitCol i))]
    exact Nat.add_le_add_left (min_le_right _ _) _)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, hI] at he
  have heq : m*((a+1)*d) = (m-1)*d + (a*m+1)*d := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    ring
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! A finite system of rational linear inequalities through a real point
contains a rational point and its reflection in that real point. Only
the rational linear relations and the signs of finitely many slacks
are needed. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

theorem rational_maps (s : Finset ℝ) :
    ∃ F G : ℝ →+ ℝ, F 1 = 1 ∧ G 1 = 1 ∧
      (∀ x, ∃ q : ℚ, F x = q) ∧ (∀ x, F x + G x = x + x) ∧
      (∀ x ∈ s, 0 ≤ x → 0 ≤ F x) ∧ (∀ x ∈ s, 0 ≤ x → 0 ≤ G x) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let H (y : I → ℝ) : ℝ →ₗ[ℚ] ℝ := b.constr ℚ y
  have cont (x : ℝ) : Continuous (fun y => H y x) := by
    simp only [H,Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    fun_prop
  have he (x : ℝ) : H b x = x := by
    rw [show H b = LinearMap.id by apply b.ext; intro i; simp [H]]
    rfl
  let T (x : ℝ) := {y : I → ℝ | 0 < H y x ∧ H y x < (x+x)*H y 1}
  let U := {y : I → ℝ | 0 < H y 1} ∩ ⋂ x ∈ s.filter (0 < ·), T x
  have ho : IsOpen U := by
    refine (isOpen_lt continuous_const (cont 1)).inter (isOpen_biInter_finset fun x _ => ?_)
    exact (isOpen_lt continuous_const (cont x)).inter (isOpen_lt (cont x)
      (continuous_const.mul (cont 1)))
  have hb : (b : I → ℝ) ∈ U := by
    refine ⟨by change 0 < H b 1; rw [he]; exact zero_lt_one, ?_⟩
    simp only [Set.mem_iInter,mem_filter,T,Set.mem_ofPred_eq,he,mul_one]
    exact fun x hx => ⟨hx.2,lt_add_of_pos_right _ hx.2⟩
  let cast : I → ℚ → ℝ := fun _ q => q
  have hd : DenseRange (Pi.map cast) := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨w,hw⟩ := hd.exists_mem_open ho ⟨(b : I → ℝ),hb⟩
  let y := Pi.map cast w
  have hy : 0 < H y 1 := hw.1
  let F : ℝ →+ ℝ :=
    { toFun := fun x => H y x / H y 1
      map_zero' := by simp
      map_add' := fun x z => by rw [map_add,add_div] }
  let G : ℝ →+ ℝ := AddMonoidHom.id ℝ + AddMonoidHom.id ℝ - F
  have hF : F 1 = 1 := div_self hy.ne'
  have hG (x : ℝ) : G x = x+x-F x := rfl
  have hr (x : ℝ) : H y x = ((b.constr ℚ w x : ℚ) : ℝ) := by
    simp [H,Basis.constr_apply,Finsupp.sum,Rat.smul_def,y,Pi.map,cast]
  have both (x : ℝ) (hx : x ∈ s) (hp : 0 ≤ x) : 0 ≤ F x ∧ 0 ≤ G x := by
    rcases hp.eq_or_lt with rfl | hp'
    · simp
    have h : y ∈ T x := Set.mem_iInter₂.mp hw.2 x (mem_filter.mpr ⟨hx,hp'⟩)
    exact ⟨div_nonneg h.1.le hy.le,by rw [hG]; exact sub_nonneg.mpr ((div_le_iff₀ hy).mpr h.2.le)⟩
  refine ⟨F,G,hF,by rw [hG,hF,add_sub_cancel_right],?_,fun x => by rw [hG,add_sub_cancel],
    fun x hx hp => (both x hx hp).1, fun x hx hp => (both x hx hp).2⟩
  intro x
  refine ⟨b.constr ℚ w x / b.constr ℚ w 1,?_⟩
  change H y x / H y 1 = _
  rw [hr,hr,Rat.cast_div]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Exact rational optimizers for the finite LP. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {p u : J → ℕ}
  {r f : ℕ} {d : ℝ} {h : J → ℝ}

private theorem map_coeff (F : ℝ →+ ℝ) (n : ℕ) (x : ℝ) :
    F (n*x) = n*F x := by rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

private theorem map_int (F : ℝ →+ ℝ) (hF : F 1 = 1) (n : ℕ) : F n = n := by
  simpa only [hF,mul_one] using map_coeff F n 1

omit [DecidableEq J] in
private theorem map_weight (F : ℝ →+ ℝ) (r : ℕ) (p u : J → ℕ) (x : ℝ) :
    F ((r + retired p u)*x) = (r + retired p u)*F x := by
  simp only [retired,add_mul,sum_mul,sub_mul,map_add,map_sum,map_sub,map_coeff]

omit [DecidableEq J] in
private theorem map_cost (F : ℝ →+ ℝ) (hF : F 1 = 1) :
    F (readCost r p u d h) = readCost r p u (F d) (fun j => F (h j)) := by
  simp only [readCost,map_add,map_weight,map_sub,map_sum,map_coeff,hF]

private theorem finitely_many (H : Feasible r f p u d h) :
    ∃ s : Finset ℝ, ∀ F : ℝ →+ ℝ, F 1 = 1 → (∀ x ∈ s, 0 ≤ x → 0 ≤ F x) →
      Feasible r f p u (F d) (fun j => F (h j)) := by
  classical
  let b := (r : ℝ) - ((r + retired p u)*d + ∑ j, (min (u j) f : ℕ)*h j)
  let tests := Finset J × (∀ j, Fin (u j+1))
  let a (w : tests) := (r : ℝ) * (1-d) - ((∑ j ∈ w.1, (w.2 j).val * (h j-d)) +
    ∑ j ∈ w.1ᶜ, (min (u j) f : ℕ) * h j)
  let s := insert d (insert (1-d) (insert b ((univ.image h ∪ univ.image (fun j => 1-h j)) ∪
    (univ : Finset tests).image a)))
  refine ⟨s,?_⟩
  intro F h1 hp
  refine ⟨H.sub, ⟨hp d (by simp [s]) H.base.1,?_⟩, ?_, ?_, ?_⟩
  · have := hp (1-d) (by simp [s]) (sub_nonneg.mpr H.base.2)
    rwa [map_sub,h1,sub_nonneg] at this
  · intro j
    have h₁ : h j ∈ s := by
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))))))
    have h₂ : 1-h j ∈ s := by
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun i => 1-h i) (mem_univ j))))))
    refine ⟨hp _ h₁ (H.box j).1,?_⟩
    have := hp _ h₂ (sub_nonneg.mpr (H.box j).2)
    rwa [map_sub,h1,sub_nonneg] at this
  · have := hp b (by simp [s]) (sub_nonneg.mpr H.c0)
    unfold b at this
    rw [map_sub,map_int F h1,map_add,map_weight,map_sum,sub_nonneg] at this
    simpa only [map_coeff] using this
  · intro T c hc hs
    let w : tests := (T,fun j => ⟨min (c j) (u j),Nat.lt_succ_of_le (min_le_right _ _)⟩)
    have hm : a w ∈ s := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem a (mem_univ w)))))
    have he : a w = (r : ℝ) * (1-d) - ((∑ j ∈ T, (c j : ℝ) * (h j-d)) +
        ∑ j ∈ Tᶜ, (min (u j) f : ℕ) * h j) := by
      unfold a
      dsimp only [w]
      congr 2
      exact sum_congr rfl fun j hj => by rw [min_eq_left (hc j hj)]
    rw [he] at hm
    have hw := hp _ hm (sub_nonneg.mpr (H.me T c hc hs))
    simpa only [map_sub,map_add,map_sum,map_coeff,h1,sub_nonneg] using hw

theorem rational_optimum (r f : ℕ) (hu : ∀ j, u j ≤ p j) :
    ∃ d : ℚ, ∃ h : J → ℚ, Feasible r f p u d (fun j => h j) ∧
      readCost r p u d (fun j => h j) = rLP r f p u := by
  obtain ⟨d,h,H,he⟩ := attain r f hu
  obtain ⟨s,hs⟩ := finitely_many H
  obtain ⟨F,G,hF,hG,rat,mid,h₁,h₂⟩ := rational_maps s
  have HF := hs F hF h₁
  have HG := hs G hG h₂
  have hsum := mid (readCost r p u d h)
  rw [map_cost F hF,map_cost G hG] at hsum
  have hcost : readCost r p u (F d) (fun j => F (h j)) = rLP r f p u := by
    linarith only [hsum,he,lp_le HF,lp_le HG]
  obtain ⟨d',hd⟩ := rat d
  choose h' hh using (fun j => rat (h j))
  exact ⟨d',h',by simpa only [hd,hh] using HF,by simpa only [hd,hh] using hcost⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes
