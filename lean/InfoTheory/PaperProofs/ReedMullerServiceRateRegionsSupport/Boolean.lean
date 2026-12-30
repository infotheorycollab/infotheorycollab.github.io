module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Service
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Binary coordinates and the monomial code

A point of the Boolean cube is identified with its support. The evaluation
matrix is the inclusion matrix. Its inverse over the binary field is the
same matrix, because every nonsingleton Boolean interval has even size.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

abbrev Cube (m : ℕ) := Finset (Fin m)
abbrev Object (r m : ℕ) := {J : Cube m // J.card ≤ r}

variable {m r : ℕ}

def mono (J x : Cube m) : ZMod 2 := if J ⊆ x then 1 else 0

def monomial (r m : ℕ) (I : Object r m) (x : Cube m) : ZMod 2 := mono I.val x

def bits (D : Finset (Cube m)) (x : Cube m) : ZMod 2 := if x ∈ D then 1 else 0

def anf (c : Cube m → ZMod 2) (J : Cube m) : ZMod 2 := ∑ x ∈ J.powerset, c x

def Degree (r : ℕ) (c : Cube m → ZMod 2) : Prop := ∀ J, r < J.card → anf c J = 0

theorem mono_mul (J K x : Cube m) : mono J x * mono K x = mono (J ∪ K) x := by
  by_cases h : J ⊆ x <;> by_cases k : K ⊆ x <;> simp [mono, union_subset_iff, h, k]

theorem anf_mono (I J : Cube m) : anf (mono I) J = if I = J then 1 else 0 := by
  unfold anf mono
  rw [← sum_filter, ← Icc_eq_filter_powerset]
  by_cases h : I ⊆ J
  · rw [sum_const, nsmul_eq_mul, card_Icc_finset h, Nat.cast_pow, mul_one]
    by_cases he : I = J
    · simp [he]
    · have hp : I.card < J.card := card_lt_card (ssubset_of_subset_of_ne h he)
      rw [ite_eq_right he, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_pow (by omega)]
  · have hne : I ≠ J := by rintro rfl; exact h (Subset.refl _)
    rw [show Icc I J = ∅ by ext K; simp only [mem_Icc, notMem_empty, iff_false]; exact fun ⟨a,b⟩ => h (a.trans b), sum_empty, ite_eq_right hne]

theorem standard_recovery (I : Object r m) : Recover (monomial r m) I I.val.powerset := by
  intro J
  have hh := anf_mono J.val I.val
  by_cases h : J = I
  · subst J
    rw [ite_eq_left rfl] at hh ⊢
    exact hh
  · rw [ite_eq_right (mt Subtype.ext h)] at hh
    rw [ite_eq_right h]
    exact hh

theorem anf_involution (c : Cube m → ZMod 2) (x : Cube m) : anf (anf c) x = c x := by
  have aux (y : Cube m) : anf c y = ∑ J, c J * mono J y := by
    have h : univ.filter (fun J : Cube m => J ⊆ y) = y.powerset := by ext; simp
    simp only [mono, mul_ite, mul_one, mul_zero, ← sum_filter, h, anf]
  change ∑ y ∈ x.powerset, anf c y = _
  simp_rw [aux]
  rw [sum_comm]
  simp_rw [← mul_sum, ← show ∀ J : Cube m, anf (mono J) x = ∑ y ∈ x.powerset, mono J y from
    fun _ => rfl, anf_mono]
  simp [mul_ite]

theorem degree_iff (c : Cube m → ZMod 2) :
    Degree r c ↔ ∃ u, Word (monomial r m) u = c := by
  constructor
  · intro h
    refine ⟨fun J => anf c J.val, ?_⟩
    funext x
    rw [← anf_involution c x]
    change (∑ J : Object r m, anf c J.val * mono J.val x) = ∑ J ∈ x.powerset, anf c J
    have extn : ∀ J : Cube m, (if J.card ≤ r then anf c J * mono J x else 0) =
        (if J ⊆ x then anf c J else 0) := by
      intro J
      by_cases hj : J.card ≤ r
      · simp [mono, hj, mul_ite]
      · simp [h J (by omega)]
    have hset : univ.filter (fun J : Cube m => J ⊆ x) = x.powerset := by ext; simp
    rw [← hset, sum_filter]
    simp_rw [← extn]
    rw [← sum_filter, sum_subtype (p := fun J : Cube m => J.card ≤ r) _ (by simp)]
  · rintro ⟨u, rfl⟩ J hj
    unfold anf Word monomial
    rw [sum_comm]
    refine sum_eq_zero fun I _ => ?_
    rw [← mul_sum]
    change u I * anf (mono I.val) J = _
    have hne : I.val ≠ J := by rintro rfl; exact (not_le.mpr hj) I.property
    rw [anf_mono, ite_eq_right hne, mul_zero]

/-- A basis change preserves exactly the space of degree ≤ r words. -/
def Generates {I : Type} [Fintype I] (r : ℕ) (G : I → Cube m → ZMod 2) : Prop :=
  ∀ c, Degree r c ↔ ∃ u, Word G u = c

theorem monomial_generates : Generates r (monomial r m) := degree_iff

/-- A parity test on bits equals the sum over the original support. -/
theorem dot_bits (D : Finset (Cube m)) (f : Cube m → ZMod 2) :
    ∑ x, bits D x * f x = ∑ x ∈ D, f x := by
  have h : univ.filter (fun x => x ∈ D) = D := by ext; simp
  simp only [bits, ite_mul, one_mul, zero_mul, ← sum_filter, h]

theorem sum_mono (J x : Cube m) :
    ∑ K ∈ J.powerset, mono K x = if x ⊆ Jᶜ then 1 else 0 := by
  have h : J.powerset.filter (fun K => K ⊆ x) = (x ∩ J).powerset := by
    ext; simp [subset_inter_iff, and_comm]
  unfold mono
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, mul_one]
  have he : x ⊆ Jᶜ ↔ x ∩ J = ∅ := by
    simp only [Finset.subset_iff, mem_compl, ← disjoint_iff_inter_eq_empty, disjoint_left]
  by_cases h0 : x ∩ J = ∅
  · simp [he, h0]
  · rw [ite_eq_right (mt he.mp h0), show ((2 : ℕ) : ZMod 2) = 0 by decide,
      zero_pow (mt card_eq_zero.mp h0)]

theorem dual_degree {c : Cube m → ZMod 2}
    (h : ∀ J : Cube m, J.card ≤ r → ∑ x, c x * mono J x = 0) :
    Degree (m - r - 1) c := by
  intro J hj
  have hc : Jᶜ.card ≤ r := by rw [card_compl, Fintype.card_fin]; omega
  have h0 : ∑ K ∈ Jᶜ.powerset, ∑ x, c x * mono K x = 0 :=
    sum_eq_zero fun K hK => h K ((card_le_card (mem_powerset.mp hK)).trans hc)
  rw [sum_comm] at h0
  have hset : univ.filter (fun x : Cube m => x ⊆ J) = J.powerset := by ext; simp
  simpa only [← mul_sum, sum_mono, compl_compl, mul_ite, mul_one, mul_zero,
    ← sum_filter, hset, anf] using h0

theorem degree_mono {J : Cube m} (h : J.card ≤ r) : Degree r (mono J) := by
  intro K hk
  rw [anf_mono, ite_eq_right (show J ≠ K by rintro rfl; omega)]

theorem degree_sum {Y : Type} (T : Finset Y) {c : Y → Cube m → ZMod 2}
    (hc : ∀ y ∈ T, Degree r (c y)) : Degree r (fun x => ∑ y ∈ T, c y x) := by
  intro J hj
  unfold anf
  rw [sum_comm]
  exact sum_eq_zero fun y hy => hc y hy J hj

theorem degree_smul {c : Cube m → ZMod 2} (hc : Degree r c) (a : ZMod 2) :
    Degree r (fun x => a * c x) := by
  intro J hj
  unfold anf
  rw [← mul_sum, show (∑ x ∈ J.powerset, c x) = 0 from hc J hj, mul_zero]

theorem degree_mul_mono {t : ℕ} {c : Cube m → ZMod 2} (hc : Degree r c)
    {K : Cube m} (hk : r + K.card ≤ t) : Degree t (fun x => c x * mono K x) := by
  obtain ⟨u, rfl⟩ := (degree_iff c).mp hc
  simp only [Word, monomial, sum_mul, mul_assoc, mono_mul]
  exact degree_sum univ (c := fun I x => u I * mono (I.val ∪ K) x) fun I _ =>
    degree_smul (degree_mono ((card_union_le _ _).trans
      ((Nat.add_le_add_right I.property _).trans hk))) _

theorem degree_dual {c : Cube m → ZMod 2} (hr : r < m) (hc : Degree (m - r - 1) c)
    (K : Cube m) (hk : K.card ≤ r) : ∑ x, c x * mono K x = 0 := by
  have h : Degree (m - 1) (fun x => c x * mono K x) := degree_mul_mono hc (by omega)
  have he : (univ : Cube m).powerset = univ := by ext; simp
  have hh := h univ (by rw [card_univ, Fintype.card_fin]; omega)
  simpa only [anf, he] using hh

theorem coset {R : Finset (Cube m)} (I : Object r m) (hr : r < m) :
    Recover (monomial r m) I R ↔
      Degree (m - r - 1) (fun x => bits R x + bits I.val.powerset x) := by
  have hsum (J : Object r m) :
      (∑ x, (bits R x + bits I.val.powerset x) * mono J.val x) =
      (∑ x ∈ R, monomial r m J x) + if J = I then 1 else 0 := by
    simp_rw [add_mul, sum_add_distrib, dot_bits]
    exact congrArg (_ + ·) (standard_recovery I J)
  constructor
  · intro h
    apply dual_degree (r := r)
    intro K hk
    rw [hsum ⟨K,hk⟩, h, CharTwo.add_self_eq_zero]
  · intro h J
    have he := degree_dual hr h J.val J.property
    rw [hsum J] at he
    exact add_right_cancel (he.trans (CharTwo.add_self_eq_zero _).symm)

/-- A systematic row expansion is determined by its values on systematic servers. -/
theorem determined {I : Type} [Fintype I] [DecidableEq I] {s : I ↪ Cube m}
    {G : I → Cube m → ZMod 2} (hs : Systematic G s) (hg : Generates r G)
    {c : Cube m → ZMod 2} (hc : Degree r c) (h : ∀ i, c (s i) = 0) : ∀ x, c x = 0 := by
  obtain ⟨u, rfl⟩ := (hg c).mp hc
  have hu (i : I) : u i = 0 := by simpa [Word, hs i, mul_ite] using h i
  intro x
  simp [Word, hu]

theorem recovery_dual {I : Type} [Fintype I] [DecidableEq I] {s : I ↪ Cube m}
    {G : I → Cube m → ZMod 2} (hs : Systematic G s) (hg : Generates r G)
    {R : Finset (Cube m)} {i : I} (hr : Recover G i R) :
    Degree (m - r - 1) (fun x => bits R x + bits {s i} x) := by
  apply dual_degree (r := r)
  intro J hj
  obtain ⟨u, he⟩ := (hg (mono J)).mp (degree_mono hj)
  rw [← he]
  simp_rw [add_mul, sum_add_distrib, dot_bits, recover_word hr u, sum_singleton]
  simp [Word, hs i, mul_ite, CharTwo.add_self_eq_zero]

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
