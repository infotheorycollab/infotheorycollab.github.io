import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A separable simplex maximum with a single change of curvature. -/
open Set Filter Topology
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section
set_option linter.deprecated false

def potts {q : ℕ} (t : ℝ) (P : Fin q → ℝ) (i : Fin q) := (1-t)/q+t*P i

def hybrid {q : ℕ} (c : ℝ) (P : Fin q → ℝ) :=
  ∑ i, (P i * Real.log (q * P i) + c*q/2*(P i - 1/q)^2)

variable {q : ℕ} {P : Fin q → ℝ} {f g h : ℝ → ℝ}

private theorem pair_max (hp : P ∈ stdSimplex ℝ (Fin q))
    (hm : IsMaxOn (fun X => ∑ i, f (X i)) (stdSimplex ℝ (Fin q)) P)
    {i j : Fin q} (hne : i ≠ j) {t : ℝ} (ha : 0 ≤ P i + t) (hb : 0 ≤ P j - t) :
    f (P i + t) + f (P j - t) ≤ f (P i) + f (P j) := by
  let Q := fun k => if k = i then P i + t else if k = j then P j - t else P k
  have eqn (F : ℝ → ℝ) : ∑ k, F (Q k) =
      ∑ k, F (P k) + (F (P i + t) - F (P i)) + (F (P j - t) - F (P j)) := by
    calc
      _ = ∑ k, (F (P k) + (if k = i then F (P i + t) - F (P i) else 0) +
          (if k = j then F (P j - t) - F (P j) else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hi : k = i
        · subst k; simp [Q, hne]
        by_cases hj : k = j
        · subst k; simp [Q, hi]
        simp [Q, hi, hj]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hQ : Q ∈ stdSimplex ℝ (Fin q) := by
    constructor
    · intro k
      unfold Q
      split_ifs
      · exact ha
      · exact hb
      · exact hp.1 k
    · have e := eqn id
      simp only [id, hp.2] at e
      linarith
  have hh : ∑ k, f (Q k) ≤ ∑ k, f (P k) := hm hQ
  rw [eqn] at hh
  linarith

private theorem no_gain {F G : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn F (Icc 0 b)) (hm : ∀ t ∈ Icc 0 b, F t ≤ F 0)
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt F (G t) t)
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t) : False := by
  obtain ⟨a, ha, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  let u := min a b
  have hu : 0 < u := lt_min ha hb
  have hub : u ≤ b := min_le_right _ _
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope F G hu
    (hc.mono (Icc_subset_Icc_right hub)) (fun y hy => hd y ⟨hy.1,hy.2.trans_le hub⟩)
  have hpos : 0 < G x := hs (show x ∈ Ioo 0 a from ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩)
  rw [e] at hpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm u ⟨hu.le,hub⟩)) (sub_nonneg.mpr hu.le))) hpos

structure ShapeCondition (f g h : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  first : ∀ x ∈ Ioc 0 1, HasDerivAt f (g x) x
  second : ∀ x ∈ Ioc 0 1, HasDerivAt g (h x) x
  boundary : Tendsto g (𝓝[>] 0) atTop
  crossing : ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 → h x = 0 → 0 < h y

private theorem pair_no_gain (s : ShapeCondition f g h)
    (hp : P ∈ stdSimplex ℝ (Fin q))
    (hm : IsMaxOn (fun X => ∑ i, f (X i)) (stdSimplex ℝ (Fin q)) P)
    {i j : Fin q} (hne : i ≠ j) (hj : 0 < P j)
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (P j - t) < g (P i + t)) : False := by
  have hi := hp.1 i
  have hij : P i + P j ≤ 1 := by
    rw [← hp.2]
    simpa [hne] using (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset (Fin q))) (f := P) (fun k _ _ => hp.1 k))
  refine no_gain (F := fun t => f (P i + t) + f (P j - t))
    (G := fun t => g (P i + t) - g (P j - t)) hj ?_ ?_ ?_
    (hg.mono fun _ ht => sub_pos.mpr ht)
  · exact (s.cont.comp (continuousOn_const.add continuousOn_id)
      (fun t ht => by change P i + t ∈ Icc 0 1; constructor <;> linarith [ht.1,ht.2])).add
      (s.cont.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht => by constructor <;> linarith [ht.1,ht.2]))
  · intro t ht
    simpa using pair_max hp hm hne (add_nonneg hi ht.1) (sub_nonneg.mpr ht.2)
  · intro t ht
    have A := s.first (P i+t) (by constructor <;> linarith [ht.1,ht.2])
    have B := s.first (P j-t) (by constructor <;> linarith [ht.1,ht.2])
    simpa [Function.comp_def,Pi.add_def,sub_eq_add_neg] using
      (A.comp t ((hasDerivAt_id' t).const_add (P i))).add
      (B.comp t ((hasDerivAt_id' t).const_sub (P j)))

theorem shape_positive (s : ShapeCondition f g h) (hp : P ∈ stdSimplex ℝ (Fin q))
    (hm : IsMaxOn (fun X => ∑ i, f (X i)) (stdSimplex ℝ (Fin q)) P)
    (i : Fin q) : P i ∈ Ioc 0 1 := by
  refine ⟨?_, (stdSimplex_subset_Icc ℝ hp).2 i⟩
  by_contra! hi
  have hz := hi.antisymm (hp.1 i)
  obtain ⟨j,hj⟩ : ∃ j, 0 < P j := by
    by_contra! he
    have hh : ∑ k, P k ≤ 0 := Finset.sum_nonpos fun k _ => he k
    linarith [hp.2]
  apply pair_no_gain s hp hm (show i ≠ j by rintro rfl; linarith) hj
  have lim : Tendsto (fun t : ℝ => P j - t) (𝓝[>] 0) (𝓝 (P j)) := by
    have lt : Tendsto (fun t : ℝ => P j - t) (𝓝 0) (𝓝 (P j - 0)) := continuousAt_const.sub continuousAt_id
    simpa using lt.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have l := (s.second (P j) ⟨hj,(stdSimplex_subset_Icc ℝ hp).2 j⟩).continuousAt.tendsto.comp lim
  simp only [hz, zero_add]
  filter_upwards [l.eventually (gt_mem_nhds (lt_add_one (g (P j)))),
    s.boundary.eventually (eventually_gt_atTop (g (P j)+1))] with t ht ht' using lt_trans ht ht'

theorem shape_equal_slope (s : ShapeCondition f g h) (hp : P ∈ stdSimplex ℝ (Fin q))
    (hm : IsMaxOn (fun X => ∑ i, f (X i)) (stdSimplex ℝ (Fin q)) P)
    (i j : Fin q) : g (P i) = g (P j) := by
  suffices aux : ∀ a b, g (P a) ≤ g (P b) from le_antisymm (aux i j) (aux j i)
  intro a b
  by_contra! hl
  apply pair_no_gain s hp hm (show a ≠ b by rintro rfl; exact lt_irrefl _ hl)
    (shape_positive s hp hm b).1
  have A := (s.second _ (shape_positive s hp hm a)).continuousAt
  have B := (s.second _ (shape_positive s hp hm b)).continuousAt
  have CA : ContinuousAt (fun t => g (P a + t)) 0 :=
    A.comp_of_eq (continuousAt_const.add continuousAt_id) (by simp)
  have CB : ContinuousAt (fun t => g (P b - t)) 0 :=
    B.comp_of_eq (continuousAt_const.sub continuousAt_id) (by simp)
  exact (CB.eventually_lt CA (by simpa)).filter_mono nhdsWithin_le_nhds

theorem shape_pair_curvature (s : ShapeCondition f g h) (hp : P ∈ stdSimplex ℝ (Fin q))
    (hm : IsMaxOn (fun X => ∑ i, f (X i)) (stdSimplex ℝ (Fin q)) P)
    {i j : Fin q} (hne : i ≠ j) : h (P i) + h (P j) ≤ 0 := by
  by_contra! hl
  apply pair_no_gain s hp hm hne (shape_positive s hp hm j).1
  have A := s.second _ (shape_positive s hp hm i)
  have B := s.second _ (shape_positive s hp hm j)
  have hd : HasDerivAt (fun t => g (P i + t) - g (P j - t)) (h (P i)+h (P j)) 0 := by
    simpa [Function.comp_def,Pi.sub_def] using
      (A.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add (P i)) (by simp)).sub
      (B.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_sub (P j)) (by simp))
  filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hl),
    self_mem_nhdsWithin] with t ht ht'
  simp only [zero_add,add_zero,sub_zero,shape_equal_slope s hp hm i j,
    sub_self,smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt ht')))

/-- Any maximizer is uniform or has just one coordinate above the minimum. -/
theorem shape_max (s : ShapeCondition f g h) (hp : P ∈ stdSimplex ℝ (Fin q))
    (hm : IsMaxOn (fun X => ∑ i, f (X i)) (stdSimplex ℝ (Fin q)) P) (hq : 0 < q) :
    ∃ a : Fin q, ∃ x ∈ Ico (0:ℝ) 1, ∀ i, P i = (1-x)/q + if i = a then x else 0 := by
  have ne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0,hq⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image _ P ne
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image _ P ne
  have pos := shape_positive s hp hm
  have flat (i : Fin q) (hi : i ≠ a) : P i = P b := by
    by_contra hh
    have ht := lt_of_le_of_ne (hb i (Finset.mem_univ _)) (Ne.symm hh)
    have sub : Icc (P b) (P i) ⊆ Ioc (0:ℝ) 1 :=
      fun _ hy => ⟨(pos b).1.trans_le hy.1, hy.2.trans (pos i).2⟩
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero (f := g) (f' := h) ht
      (fun y hy => (s.second _ (sub hy)).continuousAt.continuousWithinAt)
      (shape_equal_slope s hp hm b i) (fun y hy => s.second _ (sub (Ioo_subset_Icc_self hy)))
    have zp := (pos b).1.trans hz.1
    exact (not_lt_of_ge (shape_pair_curvature s hp hm hi)) (add_pos
      (s.crossing z (P i) zp hz.2 (pos i).2 he)
      (s.crossing z (P a) zp (hz.2.trans_le (ha i (Finset.mem_univ _))) (pos a).2 he))
  let x := P a - P b
  have rep (i : Fin q) : P i = P b + if i = a then x else 0 := by
    by_cases hi : i = a
    · simp [hi,x]
    · simp [hi, flat i hi]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => rep i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,hp.2] at sum
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have eq : (1-x)/q = P b := (div_eq_iff qp.ne').mpr (by linarith)
  refine ⟨a,x,⟨sub_nonneg.mpr (hb a (Finset.mem_univ _)), ?_⟩,fun i => ?_⟩
  · dsimp [x]; linarith [(pos a).2,(pos b).1]
  · rw [eq]; exact rep i


/-- Either of the paper's curvature tests suffices. The function H here
extends z f''(z) to zero independently of the chosen value h(0). -/
theorem shape_crossing {K : ℝ → ℝ}
    (scale : ∀ x ∈ Ioc (0:ℝ) 1, K x = x * h x)
    (curv : (ConcaveOn ℝ (Icc 0 1) K ∧ 0 < K 1) ∨
            (ConvexOn ℝ (Icc 0 1) K ∧ K 0 < 0))
    (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) (hz : h x = 0) :
    0 < h y := by
  have kx : K x = 0 := by rw [scale x ⟨hx,hxy.le.trans hy⟩,hz,mul_zero]
  have yp := hx.trans hxy
  suffices ky : 0 < K y by
    rw [scale y ⟨yp,hy⟩] at ky
    exact pos_of_mul_pos_right ky yp.le
  rcases curv with ⟨hc,hk⟩ | ⟨hc,hk⟩
  · rcases hy.eq_or_lt with rfl | hy'
    · exact hk
    have sl := hc.slope_anti_adjacent ⟨hx.le,hxy.le.trans hy⟩
      (right_mem_Icc.mpr zero_le_one) hxy hy'
    by_contra! hn
    exact (not_lt.mpr sl) (lt_of_le_of_lt
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hn.trans kx.ge))
        (sub_nonneg.mpr hxy.le))
      (div_pos (sub_pos.mpr (hn.trans_lt hk)) (sub_pos.mpr hy')))
  · have sl := hc.slope_mono_adjacent (left_mem_Icc.mpr zero_le_one) ⟨yp.le,hy⟩ hx hxy
    rw [kx,sub_zero,sub_zero] at sl
    have ht := (div_pos (sub_pos.mpr hk) hx).trans_le sl
    simpa using (lt_div_iff₀ (sub_pos.mpr hxy)).mp ht

/-- Reduction to one distinguished coordinate, including the uniform vector.
No attainment assumption for a ratio on a punctured simplex is needed. -/
theorem shape_bound (s : ShapeCondition f g h) (hq : 0 < q) (hp : P ∈ stdSimplex ℝ (Fin q))
    {B : ℝ} (test : ∀ x ∈ Ico (0:ℝ) 1, f ((1-x)/q + x) + (q-1 : ℝ) * f ((1-x)/q) ≤ B) :
    ∑ i, f (P i) ≤ B := by
  have hc : ContinuousOn (fun X : Fin q → ℝ => ∑ i, f (X i)) (stdSimplex ℝ (Fin q)) := by
    apply continuousOn_finsetSum
    intro i _
    exact s.cont.comp (continuous_apply i).continuousOn
      (fun X hx => ⟨hx.1 i,(stdSimplex_subset_Icc ℝ hx).2 i⟩)
  obtain ⟨X,hX,hm⟩ := (isCompact_stdSimplex ℝ (Fin q)).exists_isMaxOn ⟨P,hp⟩ hc
  obtain ⟨a,x,hx,rep⟩ := shape_max s hX hm hq
  let b := (1-x)/(q:ℝ)
  calc
    _ ≤ ∑ i, f (X i) := hm hp
    _ = ∑ i : Fin q, (f b + if i = a then f (b+x) - f b else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rep]
      split <;> simp [b]
    _ = f (b+x) + (q-1:ℝ)*f b := by simp [Finset.sum_add_distrib]; ring
    _ ≤ B := test x hx

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for n in #[``shape_bound, ``shape_crossing] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
