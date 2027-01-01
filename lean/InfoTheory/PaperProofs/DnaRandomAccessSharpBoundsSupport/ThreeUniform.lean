import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecificLimits.Basic
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.ThreeGeometry
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.FamilyModel

/-! For three coordinates, count the contributions by incidence, round the
positive line weights, and control the first-order error for actual matrices.
Both infimum comparisons allow arbitrary finite fields and lengths. -/
noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds.Three
open Finset Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "S" => Submodule F (Fin 3 → F)
local notation "L" => ProjLine F 3
local notation "I" => Fin 3
local notation "m" => ((Fintype.card F : ℝ) - 1)

def sym (a b c : ℝ) (A : L) : ℝ :=
  if A ∈ Set.range (axis F) then a else if (zeros A).card = 1 then b else c

omit [Fintype F] [DecidableEq F] in
lemma sym_apply (a b c : ℝ) (f : ℝ → ℝ) (A : L) :
    f (sym a b c A) = sym (f a) (f b) (f c) A := by unfold sym; split_ifs <;> rfl

omit [Fintype F] [DecidableEq F] in
lemma sym_axis (a b c : ℝ) (i : I) : sym a b c (axis F i) = a := by
  simp [sym, show axis F i ∈ Set.range (axis F) from ⟨i,rfl⟩]

lemma sym_expand (a b c : ℝ) (A : L) :
    sym a b c A = c + (b - c) * (zeros A).card +
      (if A ∈ Set.range (axis F) then a - 2*b + c else 0) := by
  by_cases h : A ∈ Set.range (axis F)
  · obtain ⟨i,rfl⟩ := h
    have he : zeros (axis F i) = univ.erase i := by ext; simp [zeros, coord_test, ne_comm]
    rw [sym_axis, he, card_erase_of_mem (mem_univ i), card_fin,
        ite_eq_left (show axis F i ∈ Set.range (axis F) from ⟨i,rfl⟩)]
    norm_num; ring
  · have ho := zero_small A (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold sym
    rcases (show (zeros A).card = 0 ∨ (zeros A).card = 1 by omega) with he | he <;>
      simp [he,h]

lemma line_count (V : S) :
    ((univ.filter (fun A : L => A.1 ≤ V)).card : ℝ) =
      qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  have he := card_intermediate_subspaces (bot_le : (⊥ : S) ≤ V) 1
  rw [finrank_bot, Nat.sub_zero] at he
  rw [← he]
  congr 1
  apply card_bij (fun A _ => A.1)
  · intro A ha
    simp [(mem_filter.mp ha).2, A.2]
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro U hu
    simp at hu
    exact ⟨⟨U,hu.2⟩, mem_filter.mpr ⟨mem_univ _,hu.1⟩,rfl⟩

lemma plane_count : ((planes F).card : ℝ) = m^2 + 3*m + 3 := by
  have he := card_intermediate_subspaces (bot_le : (⊥ : S) ≤ ⊤) 2
  simpa [planes, qBinom] using he.trans (by simp [qBinom]; ring :
    qBinom (Fintype.card F) (Module.finrank F (⊤ : S) - Module.finrank F (⊥ : S)) 2 =
      m^2 + 3*m + 3)

lemma pencil_count (A : L) :
    (((planes F).filter (fun U => A.1 ≤ U)).card : ℝ) = m + 2 := by
  have he := card_intermediate_subspaces (le_top : A.1 ≤ ⊤) 1
  have hh : ∀ n : ℕ, n - 1 = 1 ↔ n = 2 := fun n => by omega
  simp only [A.2, finrank_top, Module.finrank_fin_fun, filter_filter, le_top, and_true, hh] at he
  rw [planes, filter_filter]
  simpa [and_comm, qBinom] using he.trans (show qBinom (Fintype.card F) (3 - 1) 1 = m + 2 by
    norm_num [qBinom]; ring)

lemma sym_mass (a b c : ℝ) (V : S) :
    mass (sym a b c) V = c * qBinom (Fintype.card F) (Module.finrank F V) 1 +
      (b-c) * (∑ i : I, qBinom (Fintype.card F) (Module.finrank F (V ⊓ coord F i : S)) 1) +
      (a - 2*b + c) * (axesIn V).card := by
  let s := univ.filter fun A : L => A.1 ≤ V
  have hz : ∑ A ∈ s, ((zeros A).card : ℝ) =
      ∑ i : I, qBinom (Fintype.card F) (Module.finrank F (V ⊓ coord F i : S)) 1 := by
    have he : ∀ A : L, ((zeros A).card : ℝ) = ∑ i : I, if A.1 ≤ coord F i then (1:ℝ) else 0 :=
      fun A => by rw [← sum_filter]; simp [zeros]
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← line_count]
    simp [s, filter_filter, le_inf_iff]
  have ha : s.filter (fun A : L => A ∈ Set.range (axis F)) = (axesIn V).image (axis F) := by
    ext A
    simp [s, axesIn]
    constructor
    · rintro ⟨h, i, rfl⟩; exact ⟨i,h,rfl⟩
    · rintro ⟨i,h,rfl⟩; exact ⟨h,i,rfl⟩
  change ∑ A ∈ s, sym a b c A = _
  simp_rw [sym_expand, sum_add_distrib, ← mul_sum]
  rw [hz, ← sum_filter, ha, sum_const, sum_const,
    card_image_of_injective _ (show Function.Injective (axis F) from axis_inj),
    nsmul_eq_mul, nsmul_eq_mul, ← line_count]
  change (s.card : ℝ) * c + _ + _ = c * s.card + _ + _
  ring

lemma coord_inter {U V : S} (hu : U ∈ planes F) (hv : V ∈ planes F) (hne : U ≠ V) :
    Module.finrank F (U ⊓ V : S) = 1 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2] at he
  have hl := Submodule.finrank_lt_finrank_of_lt (show U < U ⊔ V from
    lt_of_le_of_ne le_sup_left fun e => hne (plane_eq hv hu (sup_eq_left.mp e.symm)).symm)
  have hm := Submodule.finrank_le (U ⊔ V : S)
  rw [Module.finrank_fin_fun] at hm
  rw [(mem_filter.mp hu).2] at hl
  omega

lemma sym_sum (a b c : ℝ) :
    (∑ A : L, sym a b c A) = 3*a + 3*m*b + m^2*c := by
  have he := sym_mass a b c (⊤ : S)
  have hh : axesIn (⊤ : S) = univ := by simp [axesIn]
  have h : ∀ i : I, Module.finrank F (⊤ ⊓ coord F i : S) = 2 := by
    intro i; rw [top_inf_eq]; exact (mem_filter.mp (coord_mem i)).2
  simp only [mass, le_top, filter_true, finrank_top, Module.finrank_fin_fun,
    h, hh, sum_const, card_fin, nsmul_eq_mul] at he
  rw [he]
  norm_num [qBinom]
  ring

lemma sym_coord (a b c : ℝ) (i : I) :
    mass (sym a b c) (coord F i) = 2*a + m*b := by
  have h : ∀ j : I, Module.finrank F (coord F i ⊓ coord F j : S) = if j = i then 2 else 1 := by
    intro j
    by_cases e : j = i
    · rw [e, inf_idem, ite_eq_left rfl, (mem_filter.mp (coord_mem i)).2]
    rw [ite_eq_right e]
    exact coord_inter (coord_mem i) (coord_mem j) (fun he => e (coord_inj he.symm))
  have he : axesIn (coord F i) = univ.erase i := by ext; simp [axesIn, coord_test]
  rw [sym_mass, he, card_erase_of_mem (mem_univ i), card_fin, (mem_filter.mp (coord_mem i)).2]
  simp_rw [h]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, qBinom] <;> ring

lemma sym_general (a b c : ℝ) {U : S} (h : U ∈ nonCoord F) :
    mass (sym a b c) U = 3*b + (m-1)*c + (a-2*b+c) * (axesIn U).card := by
  have he := (mem_filter.mp h).1
  have h1 : ∀ i : I, Module.finrank F (U ⊓ coord F i : S) = 1 := fun i =>
    coord_inter he (coord_mem i) (fun e => (mem_filter.mp h).2 ⟨i,e.symm⟩)
  rw [sym_mass, (mem_filter.mp he).2]
  simp_rw [h1, sum_const, card_fin, nsmul_eq_mul]
  norm_num [qBinom]
  ring

/-- Theorem 1(1), including zero columns, with the maximum taken over actual iid costs. -/
theorem family_stability {n : ℕ} (G : Fin n → I → F) (hG : fullFamily G) (hn : 0 < n)
    {a : ℝ} (lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) (ha : P_A3 a = 0) :
    let P := inducedLaw G hG hn (by decide)
    (1 / (1 - familyProb G ⊥)) * (A3_of_a a + (1/6 : ℝ) * ((∑ i, (p P i - (1-a))^2) +
      ∑ i, (w P i - w2_of_a a)^2)) ≤ familyAvg G ∧
      familyAvg G ≤ (univ.image (familyMean G)).max' (univ_nonempty.image _) := by
  intro P
  constructor
  · rw [familyAvg_eq G hG hn (by decide), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (projective_stability P lo hi ha)
      (keepRate_pos G hG hn (by decide)).le
  · let M := (univ.image (familyMean G)).max' (univ_nonempty.image _)
    have h : ∑ i, familyMean G i ≤ ∑ _ : I, M :=
      sum_le_sum fun i _ => le_max' _ _ (mem_image_of_mem _ (mem_univ i))
    rw [sum_const, card_fin, nsmul_eq_mul] at h
    change 1 / (↑(3 : ℕ) : ℝ) * ∑ i, familyMean G i ≤ M
    norm_num at h ⊢
    linarith
lemma nonCoord_count : ((nonCoord F).card : ℝ) = m^2 + 3*m := by
  have h := plane_partition (fun _ : S => (1:ℝ))
  simp only [sum_const, card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat, plane_count] at h
  linarith

lemma axes_count (i : I) :
    (∑ U ∈ nonCoord F, if (axis F i).1 ≤ U then (1:ℝ) else 0) = m := by
  have h := plane_partition (fun U : S => if (axis F i).1 ≤ U then (1:ℝ) else 0)
  have he : ∑ j : I, (if (axis F i).1 ≤ coord F j then (1:ℝ) else 0) = 2 := by
    simp_rw [coord_test]
    rw [← sum_filter, show univ.filter (fun j => i ≠ j) = univ.erase i by ext; simp [ne_comm],
      sum_const, card_erase_of_mem (mem_univ i), card_fin]
    norm_num
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, pencil_count, he] at h
  linarith

lemma nonCoord_eval (f : S → ℝ) (x y : ℝ)
    (hf : ∀ U ∈ nonCoord F, f U = if (axesIn U).card = 1 then y else x) (i : I) :
    ∑ U ∈ nonCoord F, (if ¬ (axis F i).1 ≤ U then f U else 0) = m^2*x + 2*m*y := by
  have he : ∀ U ∈ nonCoord F, (if ¬ (axis F i).1 ≤ U then f U else 0) =
      x + (y-x) * ((axesIn U).card : ℝ) - y * (if (axis F i).1 ≤ U then 1 else 0) := by
    intro U hU
    have h := axesIn_small hU
    rw [hf _ hU]
    by_cases ha : (axis F i).1 ≤ U
    · have hpos := card_pos.mpr (show (axesIn U).Nonempty from
        ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
      simp [ha, show (axesIn U).card = 1 by omega]
    · rcases (show (axesIn U).card = 0 ∨ (axesIn U).card = 1 by omega) with hh | hh <;>
        simp [hh,ha]
  have ha : ∑ U ∈ nonCoord F, ((axesIn U).card : ℝ) = 3*m := by
    have hh : ∀ U : S, ((axesIn U).card : ℝ) =
        ∑ j : I, if (axis F j).1 ≤ U then (1:ℝ) else 0 := by
      intro U
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    simp_rw [hh]
    rw [sum_comm]
    simp only [axes_count, sum_const, card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sum_congr rfl he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ha, axes_count, sum_const, nsmul_eq_mul, nonCoord_count]
  ring

lemma plane_mass_eval (a b c : ℝ) (i : I) :
    ∑ U ∈ planes F, (if ¬ (axis F i).1 ≤ U then 1 / (1 - mass (sym a b c) U) else 0) =
      1/(1-(2*a+m*b)) + (m^2 * (1/(1-(3*b+(m-1)*c))) + 2*m*(1/(1-(a+b+m*c)))) := by
  rw [plane_partition]
  congr 1
  · simp [coord_test, sym_coord]
  · apply nonCoord_eval (fun U => 1 / (1 - mass (sym a b c) U))
    intro U hU
    rw [sym_general _ _ _ hU]
    have h := axesIn_small hU
    rcases (show (axesIn U).card = 0 ∨ (axesIn U).card = 1 by omega) with e | e
    · simp [e]
    · rw [e, ite_eq_left rfl, Nat.cast_one]
      congr 2
      ring

lemma line_mass_eval (a b c : ℝ) (i : I) :
    ∑ A : L, (if ¬ (axis F i).1 ≤ A.1 then (1 - (Fintype.card F : ℝ)) /
      (1 - sym a b c A) else 0) =
    -m * (2 * (1/(1-a)) + 3*m*(1/(1-b)) + m^2*(1/(1-c))) := by
  let f := fun A : L => 1 / (1 - sym a b c A)
  have he : ∑ A : L, f A = 3*(1/(1-a)) + 3*m*(1/(1-b)) + m^2*(1/(1-c)) := by
    have hh : ∀ A : L, f A = sym (1/(1-a)) (1/(1-b)) (1/(1-c)) A :=
      fun A => sym_apply a b c (fun t => 1/(1-t)) A
    simp_rw [hh]
    exact sym_sum _ _ _
  have hs : univ.filter (fun A : L => ¬ (axis F i).1 ≤ A.1) = univ.erase (axis F i) := by
    ext A
    simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, line_le, ne_eq, ne_comm]
  rw [← sum_filter, hs]
  have ha : ∀ A : L, (1 - (Fintype.card F : ℝ)) / (1 - sym a b c A) = -m * f A := by
    intro A
    unfold f
    ring
  simp_rw [ha, ← mul_sum]
  rw [sum_erase_eq_sub (mem_univ _), he, show f (axis F i) = 1 / (1-a) by simp [f,sym_axis]]
  ring

theorem symmetric_read (P : ProjDist F 3) (a b c : ℝ)
    (ha : 0 < a) (hb0 : 0 < b) (hc : 0 < c) (hs : 3*a+3*b+c=1)
    (hp : P.prob = sym a (b / m) (c / m^2)) (i : I) :
    expTau P i = Tmax_k3_unif m a b c := by
  let u := b / m
  let v := c / m^2
  let f (V : S) := if ¬ (axis F i).1 ≤ V then
    (∏ r ∈ Ico 1 (3 - Module.finrank F V), (1 - (Fintype.card F : ℝ)^r)) / (1 - subProb P V)
    else 0
  have he : expTau P i = ∑ V : S, f V := by
    rw [thm_A4_upper_part1_mobius, sum_filter]
    apply sum_congr rfl
    intro V _
    have h : (axis F i).1 ≤ V ↔ stdBasisVec F i ∈ V := Submodule.span_singleton_le_iff_mem _ _
    simp only [f,h]
  have hb : f ⊥ = (1 - (Fintype.card F : ℝ)) * (1 - (Fintype.card F : ℝ)^2) := by
    have hn : ¬ (axis F i).1 ≤ ⊥ := by
      intro h
      have hh := (axis F i).2
      rw [le_bot_iff.mp h, finrank_bot] at hh
      omega
    simp only [f, ite_eq_left hn, finrank_bot, Nat.sub_zero, show Ico (1:ℕ) 3 = {1,2} from by decide, subProb_bot]
    norm_num
  have hl : ∑ A : L, f A.1 =
      -m * (2 * (1/(1-a)) + 3*m*(1/(1-u)) + m^2*(1/(1-v))) := by
    rw [← line_mass_eval (F := F) a u v i]
    apply sum_congr rfl
    intro A _
    simp only [f, A.2, show 3 - 1 = (2:ℕ) by decide, show Ico (1:ℕ) 2 = {1} from by decide,
      prod_singleton, pow_one, subProb_line, hp, u, v]
  have ht : ∑ U ∈ planes F, f U =
      1/(1-(2*a+m*u)) + (m^2 * (1/(1-(3*u+(m-1)*v))) + 2*m*(1/(1-(a+u+m*v)))) := by
    rw [← plane_mass_eval (F := F) a u v i]
    apply sum_congr rfl
    intro U hu
    have h : subProb P U = mass (sym a u v) U := by unfold subProb mass; rw [hp]
    simp [f, h, (mem_filter.mp hu).2]
  rw [he, proper_restrict f (by simp [f]), hb, hl, ht]
  have hm1 : 1 ≤ m := by
    have hh : (2:ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
    linarith
  have hm : 0 < m := by linarith
  have h1 : m * u = b := by unfold u; field_simp
  have h2 : 3*u + (m-1)*v = (3*b+c)/m - c/m^2 := by unfold u v; field_simp; ring
  have h3 : a + u + m*v = a + (b+c)/m := by unfold u v; field_simp; ring
  have ho : ∀ z : ℝ, z < 1 → 1 / (1-z) = 1 + odds z := by
    intro z hz
    have hh := sub_pos.mpr hz
    unfold odds
    field_simp
    ring
  have hu : u < 1 := lt_of_le_of_lt (div_le_self hb0.le hm1) (by linarith)
  have hv : v < 1 := lt_of_le_of_lt (div_le_self hc.le (one_le_pow₀ hm1)) (by linarith)
  have hd : a + (b+c)/m < 1 := by linarith [div_le_self (add_pos hb0 hc).le hm1]
  have hf : (3*b+c)/m - c/m^2 < 1 := by
    linarith [div_le_self (show 0 ≤ 3*b+c by positivity) hm1, show 0 < c/m^2 by positivity]
  rw [h1, h2, h3, ho _ hu, ho _ hv, ho _ hd, ho _ hf, ho a (by linarith),
    show 1-(2*a+b) = 1-2*a-b by ring]
  unfold Tmax_k3_unif u v
  ring

/-- Assign each projective direction its prescribed positive number of columns.
The columns are enumerated before calculating their iid index probabilities. -/
theorem realize (c : L → ℕ) (hc : ∀ A, 0 < c A) :
    ∃ (n : ℕ) (G : Fin n → I → F) (hn : 0 < n) (hG : fullFamily G),
      (n : ℝ) = ∑ A, (c A : ℝ) ∧ keepRate G = 1 ∧
      ∀ A, (inducedLaw G hG hn (by decide)).prob A = c A / (n : ℝ) := by
  have hx : ∀ A : L, ∃ x : I → F, x ≠ 0 ∧ Submodule.span F {x} = A.1 := by
    intro A
    obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show A.1 ≠ ⊥ by
      intro e
      have hh := A.2
      rw [e, finrank_bot] at hh
      omega)
    exact ⟨x,h0,Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      (by rw [finrank_span_singleton h0, A.2])⟩
  choose x hx hspan using hx
  let T := Σ A, Fin (c A)
  let e := (Fintype.equivFin T).symm
  let n := Fintype.card T
  let G (j : Fin n) := x (e j).1
  have hn : 0 < n := Fin.pos (e.symm ⟨axis F 0, ⟨0,hc _⟩⟩)
  have hG : fullFamily G := by
    intro V hV
    by_contra! hf
    have ha : axes F (univ : Finset I) ≤ V := by
      apply iSup_le
      intro i
      apply iSup_le
      intro _
      change (axis F i).1 ≤ V
      rw [← hspan, Submodule.span_singleton_le_iff_mem]
      simpa [G] using hf (e.symm ⟨axis F i, ⟨0,hc _⟩⟩)
    have h := Submodule.finrank_mono ha
    have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hV)
    rw [rank_axes, card_fin] at h
    rw [finrank_top, Module.finrank_fin_fun] at hu
    omega
  have hk : keepRate G = 1 := by
    have h0 : ∀ j, G j ≠ 0 := fun _ => hx _
    simp [keepRate, familyProb, h0]
  refine ⟨n,G,hn,hG,?_,hk,?_⟩
  · simp [n, T, Fintype.card_sigma]
  intro A
  change lineMass G A / keepRate G = _
  rw [hk, div_one, lineMass, sum_filter]
  have he : ∀ j : Fin n, Submodule.span F {G j} = A.1 ↔ (e j).1 = A := by
    intro j
    unfold G
    rw [hspan]
    exact ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩
  simp_rw [he]
  rw [Equiv.sum_comp e (fun t : T => if t.1 = A then 1/(n:ℝ) else 0)]
  rw [Fintype.sum_sigma]
  simp [div_eq_mul_inv]

open Filter Topology
def approximates (F : Type*) [Field F] [Fintype F] [DecidableEq F] (cost err : ℝ) :=
  ∃ (n : ℕ) (G : Fin n → I → F) (hn : 0 < n) (hG : fullFamily G)
    (a b c : ℝ), keepRate G = 1 ∧ (inducedLaw G hG hn (by decide)).prob = sym a b c ∧
      ∀ i : I, |familyMean G i - cost| < err

set_option maxHeartbeats 1200000 in
lemma rounded (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : 3*a+3*b+c=1) {err : ℝ} (herr : 0 < err) :
    approximates F (Tmax_k3_unif m a b c) err := by
  have hm1 : 1 ≤ m := by
    have hh : (2:ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
    linarith
  have hm : 0 < m := by linarith
  let A := fun t : ℝ => (⌊a*t⌋₊ : ℝ) / t
  let B := fun t : ℝ => m * ((⌊(b/m)*t⌋₊ : ℝ) / t)
  let C := fun t : ℝ => m^2 * ((⌊(c/m^2)*t⌋₊ : ℝ) / t)
  let r := fun t => 3*A t + 3*B t + C t
  have ha' : Tendsto A atTop (𝓝 a) := tendsto_nat_floor_mul_div_atTop ha.le
  have hb' : Tendsto B atTop (𝓝 b) := by
    simpa only [B, show m * (b/m) = b by field_simp] using (tendsto_nat_floor_mul_div_atTop (div_nonneg hb.le hm.le)).const_mul m
  have hc' : Tendsto C atTop (𝓝 c) := by
    have ht := (tendsto_nat_floor_mul_div_atTop (div_nonneg hc.le (sq_nonneg m))).const_mul (m^2)
    rw [mul_div_cancel₀ c (pow_ne_zero 2 hm.ne')] at ht
    exact ht
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [hs] using ((ha'.const_mul 3).add (hb'.const_mul 3)).add hc'
  have ha1 : Tendsto (fun t => A t / r t) atTop (𝓝 a) := by
    simpa only [div_one] using! ha'.div hr one_ne_zero
  have hb1 : Tendsto (fun t => B t / r t) atTop (𝓝 b) := by
    simpa only [div_one] using! hb'.div hr one_ne_zero
  have hc1 : Tendsto (fun t => C t / r t) atTop (𝓝 c) := by
    simpa only [div_one] using! hc'.div hr one_ne_zero
  have hu : b/m < 1 := lt_of_le_of_lt (div_le_self hb.le hm1) (by linarith)
  have hv : c/m^2 < 1 := lt_of_le_of_lt (div_le_self hc.le (one_le_pow₀ hm1)) (by linarith)
  have hd : a + (b+c)/m < 1 := by linarith [div_le_self (add_pos hb hc).le hm1]
  have hf : (3*b+c)/m - c/m^2 < 1 := by
    linarith [div_le_self (show 0 ≤ 3*b+c by positivity) hm1, show 0 < c/m^2 by positivity]
  have he : Tendsto (fun t => Tmax_k3_unif m (A t / r t) (B t / r t) (C t / r t))
      atTop (𝓝 (Tmax_k3_unif m a b c)) := by
    have hct : ContinuousAt (fun x : ℝ × ℝ × ℝ => Tmax_k3_unif m x.1 x.2.1 x.2.2) (a,b,c) := by
      unfold Tmax_k3_unif odds
      fun_prop (disch := first | positivity | linarith)
    have htr : Tendsto (fun t => (A t / r t,B t / r t,C t / r t)) atTop (𝓝 (a,b,c)) :=
      ha1.prodMk_nhds (hb1.prodMk_nhds hc1)
    have hcomp := hct.tendsto.comp htr
    simp only [Function.comp_def] at hcomp
    exact hcomp
  obtain ⟨t, ht, hA, hB, hC, hR, hE⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((ha'.eventually (lt_mem_nhds ha)).and ((hb'.eventually (lt_mem_nhds hb)).and
      ((hc'.eventually (lt_mem_nhds hc)).and ((hr.eventually (lt_mem_nhds zero_lt_one)).and
        (he.eventually (Metric.ball_mem_nhds _ herr))))))).exists
  let cnt : L → ℕ := fun l => if l ∈ Set.range (axis F) then ⌊a*t⌋₊ else
    if (zeros l).card = 1 then ⌊(b/m)*t⌋₊ else ⌊(c/m^2)*t⌋₊
  change 0 < A t at hA
  change 0 < B t at hB
  change 0 < C t at hC
  change 0 < r t at hR
  have hp : ∀ l, 0 < cnt l := by
    intro l
    unfold cnt
    split_ifs
    · by_contra! hn
      simp [A, Nat.eq_zero_of_le_zero hn] at hA
    · by_contra! hn
      simp [B, Nat.eq_zero_of_le_zero hn] at hB
    · by_contra! hn
      simp [C, Nat.eq_zero_of_le_zero hn] at hC
  obtain ⟨n,G,hn,hG,hnc,hk,hP⟩ := realize cnt hp
  have heq : ∀ l, (cnt l : ℝ) =
      sym (⌊a*t⌋₊ : ℝ) (⌊(b/m)*t⌋₊ : ℝ) (⌊(c/m^2)*t⌋₊ : ℝ) l := by
    intro l; unfold cnt sym; split_ifs <;> rfl
  have hn' : (n : ℝ) = t * r t := by
    simp_rw [hnc, heq, sym_sum]
    unfold r A B C
    field_simp
  have hprob : (inducedLaw G hG hn (by decide)).prob =
      sym (A t / r t) (B t / r t / m) (C t / r t / m^2) := by
    ext l
    rw [hP, hn', heq]
    unfold sym A B C
    split_ifs <;> field_simp
  refine ⟨n,G,hn,hG,_,_,_,hk,hprob,?_⟩
  intro i
  have hsum : 3*(A t / r t) + 3*(B t / r t) + C t / r t = 1 := by
    rw [← mul_div_assoc 3 (A t) (r t), ← mul_div_assoc 3 (B t) (r t), ← add_div, ← add_div]
    exact div_self hR.ne'
  rw [familyMean_eq G hG hn (by decide), hk, div_one, symmetric_read _ _ _ _
    (div_pos hA hR) (div_pos hB hR) (div_pos hC hR) hsum hprob]
  simpa only [Metric.mem_ball, Real.dist_eq] using hE

/-- Cancelling the singular terms at reciprocal alphabet parameter zero
leaves a continuous rational remainder. -/
def remainder (a b c z : ℝ) :=
  let d := 3*b+c
  let y := d - c*z
  2 * (b+c)^3 / (a^3 * (a - z*(b+c))) +
    (c^2 - c*(y^2 + y*d + d^2) + y^4/(1-z*y)) -
    3*b^4/(1-z*b) - z*c^3/(1-z^2*c)

lemma cancel_dense (M y : ℝ) (hm : 0 < M) (hy : y/M < 1) :
    M^2 * odds (y/M) = M*y + y^2 / (1-M⁻¹*y) := by
  rw [inv_mul_eq_div]
  have hh : 0 < 1 - y/M := by linarith
  unfold odds
  apply mul_right_cancel₀ hh.ne'
  rw [mul_assoc, div_mul_cancel₀ _ hh.ne', add_mul, div_mul_cancel₀ _ hh.ne']
  field_simp
  ring

lemma cancel_axis (M a s : ℝ) (hm : 0 < M) (ha : 0 < a) (hs : s/M < a) :
    2*M*(odds (1-a+s/M) - odds (1-a)) =
      2*s/a^2 + M⁻¹ * (2*s^2/a^3) + (M⁻¹)^2 * (2*s^3/(a^3*(a-M⁻¹*s))) := by
  have hx := sub_pos.mpr hs
  unfold odds
  rw [show 1-(1-a+s/M) = a-s/M by ring, show 1-(1-a) = a by ring, show M⁻¹*s = s/M by ring]
  apply mul_right_cancel₀ hx.ne'
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hx.ne', add_mul, mul_assoc (M⁻¹ ^ 2), show 2*s^3/(a^3*(a-s/M)) = 2*s^3/a^3/(a-s/M) by rw [div_div], div_mul_cancel₀ _ hx.ne']
  field_simp [hx.ne']
  ring

lemma expand_dense (d c z : ℝ) (hh : z*(d-c*z) < 1) :
    let y := d-c*z
    y^2/(1-z*y) = d^2 + z*(d^3 - 2*d*c) +
      z^2*(c^2 - c*(y^2+y*d+d^2) + y^4/(1-z*y)) := by
  intro y
  have hx : 0 < 1-z*y := sub_pos.mpr hh
  apply mul_right_cancel₀ hx.ne'
  rw [div_mul_cancel₀ _ hx.ne', add_mul, mul_assoc (z^2), add_mul, add_mul, div_mul_cancel₀ _ hx.ne']
  unfold y
  ring

set_option maxHeartbeats 1200000 in
lemma expansion (a b c M : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < 1-a) (hs : 3*(1-a)+3*b+c=1) (hm1 : 1 ≤ M) :
    Tmax_k3_unif M (1-a) b c =
      (1 / (2*a-1-b) + 2*b/a^2 + (2/a^2 - 1)*c + (1-3*(1-a))^2 - 3*b^2) +
      (2*(b+c)^2/a^3 + (3*b+c)^3 - 2*(3*b+c)*c - 3*b^3 - c^2) / M +
      (M⁻¹)^2 * remainder a b c M⁻¹ := by
  have hm : 0 < M := by linarith
  have hu : b/M < 1 := lt_of_le_of_lt (div_le_self hb.le hm1) (by linarith)
  have hv : c/M^2 < 1 := lt_of_le_of_lt (div_le_self hc.le (one_le_pow₀ hm1)) (by linarith)
  have hd : (b+c)/M < a := by linarith [div_le_self (add_pos hb hc).le hm1]
  have hf : (3*b+c)/M - c/M^2 < 1 := by
    linarith [div_le_self (show 0 ≤ 3*b+c by positivity) hm1, show 0 < c/M^2 by positivity]
  let z := M⁻¹
  let d := 3*b+c
  have he : (3*b+c)/M - c/M^2 = (d-c*z)/M := by unfold d z; ring
  rw [he] at hf
  have hdiff : z*(d-c*z) < 1 := by unfold z; rw [inv_mul_eq_div]; exact hf
  have hlin : M*(d-c*z) = M*d-c := by unfold z; field_simp
  have hB : b^2/(1-z*b) = b^2 + z*b^3 + z^2*(b^4/(1-z*b)) := by
    have hx : 0 < 1-z*b := sub_pos.mpr (by unfold z; rw [inv_mul_eq_div]; exact hu)
    apply mul_right_cancel₀ hx.ne'
    rw [div_mul_cancel₀ _ hx.ne', add_mul, mul_assoc (z^2), div_mul_cancel₀ _ hx.ne']
    ring
  have hC : M^3 * odds (c/M^2) = M*c + z*c^2 + z^2*(z*c^3/(1-z^2*c)) := by
    have hx : 0 < 1-c/M^2 := sub_pos.mpr hv
    unfold odds z
    rw [show (M⁻¹)^2 * c = c/M^2 by ring]
    apply mul_right_cancel₀ hx.ne'
    rw [mul_assoc, div_mul_cancel₀ _ hx.ne', add_mul, mul_assoc ((M⁻¹)^2), div_mul_cancel₀ _ hx.ne']
    field_simp
    ring
  unfold Tmax_k3_unif
  rw [show 1-2*(1-a)-b = 2*a-1-b by ring, cancel_axis M a (b+c) hm ha hd, he,
    cancel_dense M _ hm hf, hlin, expand_dense d c z hdiff, mul_assoc 3 (M^2),
    cancel_dense M b hm hu, hB, hC, show 1-3*(1-a) = 3*b+c by linarith]
  unfold remainder
  dsimp only [d,z]
  ring

def residual (a : ℝ) :=
  remainder a (w2_of_a a) (1-3*(1-a)-3*w2_of_a a)

set_option maxHeartbeats 800000 in
lemma continuous_residual {a : ℝ} (ha : 0 < a) : ContinuousAt (residual a) 0 := by
  unfold residual remainder
  dsimp only
  fun_prop (disch := simp [ha.ne'])

lemma interior {a : ℝ} (ha_lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (ha_hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) :
    0 < w2_of_a a ∧ 0 < 1 - 3*(1-a)-3*w2_of_a a := by
  have ha_lo' : (8397909 / 10000000 : ℝ) < a := by linarith
  have ha_hi' : a < (8397910 / 10000000 : ℝ) := by linarith
  have ha2_lo : (70524875 / 100000000 : ℝ) < a ^ 2 := by nlinarith only [ha_lo']
  have ha2_hi : a ^ 2 < (70524893 / 100000000 : ℝ) := by nlinarith only [ha_lo', ha_hi']
  have ha3_lo : (59226147 / 100000000 : ℝ) < a ^ 3 := by nlinarith only [ha_lo', ha2_lo]
  have ha3_hi : a ^ 3 < (59226175 / 100000000 : ℝ) := by nlinarith only [ha_lo', ha_hi', ha2_hi]
  have ha4_lo : (49737575 / 100000000 : ℝ) < a ^ 4 := by nlinarith only [ha_lo', ha3_lo]
  have ha4_hi : a ^ 4 < (49737615 / 100000000 : ℝ) := by nlinarith only [ha_lo', ha_hi', ha3_hi]
  have hw2_lo : (15080 / 100000 : ℝ) < (w2_of_a a) := by
    unfold w2_of_a
    have hden : 4 * (3 * a ^ 3 - 2) < 0 := by linarith only [ha3_hi]
    rw [lt_div_iff_of_neg hden]
    linarith only [ha_lo', ha_hi', ha3_lo, ha3_hi, ha4_hi]
  have hw2_hi : (w2_of_a a) < (15084 / 100000 : ℝ) := by
    unfold w2_of_a
    have hden : 4 * (3 * a ^ 3 - 2) < 0 := by linarith only [ha3_hi]
    rw [div_lt_iff_of_neg hden]
    linarith only [ha_lo', ha_hi', ha3_lo, ha3_hi, ha4_lo]
  constructor <;> linarith

/-- For every finite field the iid cost of a weight-uniform matrix can be
chosen within the explicit quadratic error of the first-order expansion. -/
theorem achievability {a : ℝ} (ha_lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (ha_hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) :
    approximates F (A3_of_a a + C3_of_a a / m) ((1+|residual a m⁻¹|)*(m⁻¹)^2) := by
  have hm1 : 1 ≤ m := by
    have hh : (2:ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
    linarith
  have hm : 0 < m := by linarith
  have ha : 0 < a := by linarith
  have hp : 0 < 1-a := by linarith
  obtain ⟨hb,hc⟩ := interior ha_lo ha_hi
  have hs : 3*(1-a) + 3*w2_of_a a + (1-3*(1-a)-3*w2_of_a a) = 1 := by ring
  have h := rounded (F := F) _ _ _ hp hb hc hs (show 0 < (m⁻¹)^2 by positivity)
  rw [expansion _ _ _ _ ha hb hc hp hs hm1] at h
  change approximates F (A3_of_a a + C3_of_a a / m + (m⁻¹)^2 * residual a m⁻¹) _ at h
  obtain ⟨n,G,hn,hG,u,v,w,hk,hsym,he⟩ := h
  refine ⟨n,G,hn,hG,u,v,w,hk,hsym,?_⟩
  intro i
  set x := A3_of_a a + C3_of_a a / m
  set e := (m⁻¹)^2 * residual a m⁻¹
  have heq : |e| = |residual a m⁻¹| * (m⁻¹)^2 := by
    unfold e
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  rw [show familyMean G i - x = familyMean G i - (x+e) + e by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [heq, add_mul, one_mul]
  exact add_lt_add_left (he i) _

/-- A uniform constant in the O((q−1)⁻²) error for all large finite fields. -/
theorem rate {a : ℝ} (ha_lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (ha_hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) :
    ∃ K N : ℝ, 0 < K ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      N ≤ (Fintype.card F:ℝ)-1 → approximates F
        (A3_of_a a + C3_of_a a / ((Fintype.card F:ℝ)-1))
        (K / ((Fintype.card F:ℝ)-1)^2) := by
  have ht := (continuous_residual (show 0 < a by linarith)).abs.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (show |residual a 0| < |residual a 0|+1 by linarith)))
  refine ⟨2 + |residual a 0|, N, by positivity, ?_⟩
  intro K _ _ _ hK
  obtain ⟨n,G,hn,hG,u,v,w,hk,hsym,he⟩ := achievability (F := K) ha_lo ha_hi
  refine ⟨n,G,hn,hG,u,v,w,hk,hsym,?_⟩
  intro i
  apply lt_of_lt_of_le (he i)
  rw [div_eq_mul_inv, inv_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : |residual a ((Fintype.card K:ℝ)-1)⁻¹| < |residual a 0|+1 := hN _ hK
  linarith

/-- The admissible class can enforce symmetry or allow arbitrary matrices. -/
def costs (uniform : Bool) : Set ℝ :=
  {z | ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (n : ℕ) (G : Fin n → I → K) (hn : 0 < n) (hG : fullFamily G),
    (uniform = true → ∃ a b c, (inducedLaw G hG hn (by decide)).prob = sym a b c) ∧
      z = (univ.image (familyMean G)).max' (univ_nonempty.image _)}

lemma upper_exists {a : ℝ} (lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) :
    ∀ w, A3_of_a a < w → ∃ u ∈ costs true, u < w := by
  obtain ⟨K,N,hK,hr⟩ := rate lo hi
  have hupper : ∀ w, A3_of_a a < w → ∃ u ∈ costs true, u < w := by
    intro w hw
    have ht := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have he : Tendsto (fun t : ℝ => A3_of_a a + C3_of_a a / t + K/t^2) atTop
        (𝓝 (A3_of_a a)) := by
      simpa only [div_eq_mul_inv, inv_pow, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
        add_zero] using ((tendsto_const_nhds (x := A3_of_a a)).add
          (ht.const_mul (C3_of_a a))).add ((ht.pow 2).const_mul K)
    obtain ⟨D,hD⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hw))
    obtain ⟨r,hr'⟩ := exists_nat_gt (max D N + 1)
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes r
    let _ : Fact q.Prime := ⟨hprime⟩
    have hq' : max D N ≤ (Fintype.card (ZMod q):ℝ)-1 := by
      rw [ZMod.card]
      linarith [show (r:ℝ) ≤ q by exact_mod_cast hq]
    obtain ⟨n,G,hn,hG,u,v,t,_,hsym,hmean⟩ := hr (ZMod q) ((le_max_right _ _).trans hq')
    refine ⟨_,⟨ZMod q,inferInstance,inferInstance,inferInstance,n,G,hn,hG,
      fun _ => ⟨u,v,t,hsym⟩,rfl⟩,?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp (max'_mem (univ.image (familyMean G)) (univ_nonempty.image _))
    rw [← hi]
    have h := hD _ ((le_max_left _ _).trans hq')
    linarith only [h,(abs_lt.mp (hmean i)).2]
  exact hupper

/-- Exact equality for arbitrary matrices and projectively weight-uniform
matrices. Any intermediate restriction on support multiplicities is squeezed. -/
theorem exact_infimum {a : ℝ} (lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) (ha : P_A3 a = 0)
    {C : Set ℝ} (hlo : costs true ⊆ C) (hhi : C ⊆ costs false) :
    sInf C = A3_of_a a := by
  have hupper : ∀ w, A3_of_a a < w → ∃ u ∈ C, u < w := by
    intro w hw
    obtain ⟨u,hu,hu'⟩ := upper_exists lo hi w hw
    exact ⟨u,hlo hu,hu'⟩
  have hn : C.Nonempty := by
    obtain ⟨u,hu,_⟩ := hupper _ (lt_add_one (A3_of_a a))
    exact ⟨u,hu⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt hn _ hupper
  intro z hz
  obtain ⟨K,f,e,d,n,G,hn,hG,_,rfl⟩ := hhi hz
  have hs := family_stability G hG hn lo hi ha
  apply le_trans _ hs.2
  have h := hs.1
  have hp := keepRate_pos G hG hn (by decide)
  unfold keepRate at hp
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hp] at h
  have hnn : 0 ≤ familyAvg G := by
    have hb := family_pi4_lower G hG hn (by decide)
    have hn0 : 0 ≤ familyAvg G / (3:ℕ) := le_trans (by positivity) hb
    norm_num at hn0
    linarith
  have h' := mul_le_mul_of_nonneg_left (keepRate_le G) hnn
  have haux : ∀ p w : I → ℝ, 0 ≤ (1/6:ℝ)*((∑ i, (p i - (1-a))^2) +
      ∑ i, (w i - w2_of_a a)^2) := fun p w => by positivity
  unfold keepRate at h'
  linarith only [h,h', haux (p (inducedLaw G hG hn (by decide))) (w (inducedLaw G hG hn (by decide)))]


def stats (T ρ : ℝ) (u v : I → ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (n : ℕ) (G : Fin n → I → K) (hn : 0 < n) (hG : fullFamily G),
    familyAvg G ≤ T ∧ ρ = familyProb G ⊥ ∧ u = p (inducedLaw G hG hn (by decide)) ∧
      v = w (inducedLaw G hG hn (by decide))

lemma penalties {a : ℝ} (lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) (ha : P_A3 a = 0)
    {T ρ : ℝ} {u v : I → ℝ} (h : stats T ρ u v) :
    0 ≤ ρ ∧ ρ + (1/6:ℝ)*((∑ i, (u i - (1-a))^2) + ∑ i, (v i - w2_of_a a)^2) ≤ T-A3_of_a a := by
  obtain ⟨K,f,e,d,n,G,hn,hG,hG',rfl,rfl,rfl⟩ := h
  have hρ : 0 ≤ familyProb G ⊥ := by unfold familyProb; exact sum_nonneg fun _ _ => by positivity
  refine ⟨hρ,?_⟩
  have h := (family_stability G hG hn lo hi ha).1
  have hp := keepRate_pos G hG hn (by decide)
  unfold keepRate at hp
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hp] at h
  have h1 : 1 ≤ familyAvg G := by
    have hh := family_pi4_lower G hG hn (by decide)
    have hu : Real.pi / 4 ≤ familyAvg G / (3:ℕ) :=
      le_trans (le_add_of_nonneg_right (by positivity)) hh
    norm_num at hu
    linarith [Real.pi_gt_three]
  linarith only [h,hG',mul_le_mul_of_nonneg_right h1 hρ]

/-- Sequences may vary both their alphabet and block length. The bound T
can be either the maximum cost or the average cost. -/
theorem stability_limit {a : ℝ} (lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) (ha : P_A3 a = 0)
    (T ρ : ℕ → ℝ) (u v : ℕ → I → ℝ) (h : ∀ n, stats (T n) (ρ n) (u n) (v n))
    (ht : Tendsto T atTop (𝓝 (A3_of_a a))) :
    Tendsto ρ atTop (𝓝 0) ∧
      Tendsto (fun n => (∑ i, (u n i - (1-a))^2) + ∑ i, (v n i - w2_of_a a)^2) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => T n - A3_of_a a) atTop (𝓝 0) := by
    simpa using ht.sub_const (A3_of_a a)
  have hx : ∀ n, 0 ≤ (∑ i, (u n i - (1-a))^2) + ∑ i, (v n i - w2_of_a a)^2 :=
    fun n => by positivity
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    · exact fun n => (penalties lo hi ha (h n)).1
    intro n
    linarith only [hx n, (penalties lo hi ha (h n)).2]
  · have h6 : Tendsto (fun n => 6*(T n - A3_of_a a)) atTop (𝓝 0) := by
      simpa using hz.const_mul 6
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 hx
    intro n
    obtain ⟨h1,h2⟩ := penalties lo hi ha (h n)
    linarith

def equalSupportCosts : Set ℝ :=
  {z | ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (n : ℕ) (G : Fin n → I → K) (hn : 0 < n) (hG : fullFamily G),
    let P := inducedLaw G hG hn (by decide)
    (∀ i j, p P i = p P j ∧ w P i = w P j) ∧
      z = (univ.image (familyMean G)).max' (univ_nonempty.image _)}

def avgCosts : Set ℝ :=
  {z | ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (n : ℕ) (G : Fin n → I → K), 0 < n ∧ fullFamily G ∧ z = familyAvg G}

theorem equal_optima {a : ℝ} (lo : (83979090530899093134 / 10 ^ 20 : ℝ) < a)
    (hi : a < (83979090530899093136 / 10 ^ 20 : ℝ)) (ha : P_A3 a = 0) :
    sInf (costs false) = A3_of_a a ∧ sInf equalSupportCosts = A3_of_a a ∧
      sInf avgCosts = A3_of_a a := by
  have hsmall : costs true ⊆ equalSupportCosts := by
    rintro z ⟨K,f,e,d,n,G,hn,hG,h,rfl⟩
    obtain ⟨x,y,t,hp⟩ := h rfl
    let P := inducedLaw G hG hn (by decide)
    have hx : ∀ i, p P i = x := fun i => by unfold p P; rw [hp, sym_axis]
    have hy : ∀ i, subProb P (coord K i) = 2*x + (↑(Fintype.card K)-1)*y := by
      intro i
      unfold subProb P
      rw [hp]
      exact sym_coord x y t i
    refine ⟨K,f,e,d,n,G,hn,hG,?_,rfl⟩
    intro i j
    exact ⟨(hx i).trans (hx j).symm,by
      change w P i = w P j
      linarith only [coord_mass P i, coord_mass P j, hx i, hx j, hy i, hy j]⟩
  have hlarge : equalSupportCosts ⊆ costs false := by
    rintro z ⟨K,f,e,d,n,G,hn,hG,h,rfl⟩
    exact ⟨K,f,e,d,n,G,hn,hG,by simp,rfl⟩
  refine ⟨exact_infimum lo hi ha (hsmall.trans hlarge) (Set.Subset.refl _),
    exact_infimum lo hi ha hsmall hlarge, ?_⟩
  have hu : ∀ t, A3_of_a a < t → ∃ z ∈ avgCosts, z < t := by
    intro t ht
    obtain ⟨z,⟨K,f,e,d,n,G,hn,hG,_,rfl⟩,hz⟩ := upper_exists lo hi t ht
    exact ⟨_,⟨K,f,e,d,n,G,hn,hG,rfl⟩,lt_of_le_of_lt (family_stability G hG hn lo hi ha).2 hz⟩
  obtain ⟨u,hu',_⟩ := hu _ (lt_add_one (A3_of_a a))
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨u,hu'⟩ _ hu
  rintro z ⟨K,f,e,d,n,G,hn,hG,rfl⟩
  let P := inducedLaw G hG hn (by decide)
  have h : stats (familyAvg G) (familyProb G ⊥) (p P) (w P) := ⟨K,f,e,d,n,G,hn,hG,le_rfl,rfl,rfl,rfl⟩
  obtain ⟨h1,h2⟩ := penalties lo hi ha h
  exact sub_nonneg.mp (le_trans (add_nonneg h1 (by positivity)) h2)

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds.Three
