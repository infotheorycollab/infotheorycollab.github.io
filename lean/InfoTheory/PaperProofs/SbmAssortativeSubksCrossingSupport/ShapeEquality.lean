import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.PositiveEdge
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeApply
/-! One-heavy witnesses, including a limiting witness at the uniform law. -/
open Set
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section
set_option linter.deprecated false

variable {q : ℕ} {c p t x : ℝ}

def heavy (i : Fin q) (x : ℝ) (j : Fin q) := (1-x)/q + if j = i then x else 0

theorem heavy_simplex (hq : 3 ≤ q) (i : Fin q) (hx : x ∈ Icc (0:ℝ) 1) :
    heavy i x ∈ stdSimplex ℝ (Fin q) := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  constructor
  · intro j
    apply add_nonneg (div_nonneg (sub_nonneg.mpr hx.2) qp.le)
    split
    · exact hx.1
    · exact le_rfl
  · simp [heavy,Finset.sum_add_distrib,mul_div_cancel₀ _ qp.ne']

theorem heavy_ne (hq : 3 ≤ q) (i : Fin q) (hx : 0 < x) :
    heavy i x ≠ fun _ => 1 / (q:ℝ) := by
  intro he
  have hh := congrFun he i
  simp [heavy] at hh
  have qp := q_gt (show 2 ≤ q by omega)
  have qpos : 0 < (q:ℝ) := by linarith
  field_simp at hh
  nlinarith

theorem heavy_potts (hq : 3 ≤ q) (i : Fin q) (x : ℝ) :
    hybrid c (potts t (heavy i x)) = hybridF q c (t*x) := by
  have qp : 0 < q := by omega
  rw [hybrid_potts qp]
  let z := (1-x)/(q:ℝ)
  let f := phi q c t
  calc
    _ = ∑ j : Fin q, (f z + if j = i then f (z+x) - f z else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [heavy,f,z,h]
    _ = f (z+x) + (q-1:ℝ)*f z := by simp [Finset.sum_add_distrib]; ring
    _ = _ := phi_heavy qp x

theorem heavy_ratio (hq : 3 ≤ q) (hc : 0 ≤ c) (i : Fin q) (hx : x ∈ Ioc (0:ℝ) 1) :
    pathD c p t (heavy i x) / hybrid c (heavy i x) = pathR q c p t x := by
  have one := heavy_potts (t := 1) (c := c) hq i x
  rw [show potts 1 (heavy i x) = heavy i x by ext; simp [potts],one_mul] at one
  rw [pathD,one,← tsum_div_const,pathR]
  apply tsum_congr
  intro k
  rw [heavy_potts hq i x,mul_div_assoc,R_original hx.1.ne']
  unfold hybridF
  rw [mul_pow,mul_assoc (c * _ / 2)]

def ratios (q : ℕ) (c p t : ℝ) : Set ℝ :=
  (fun P => pathD c p t P / hybrid c P) ''
    {P ∈ stdSimplex ℝ (Fin q) | P ≠ fun _ => 1 / (q:ℝ)}

theorem oneHeavy_lub (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t < 1) (hl : -1 ≤ (q-1:ℝ)*t) (hne : t ≠ 0) (edge : 0 < t → Edge q c) :
    IsLUB (ratios q c p t) (maxR q c p t) := by
  have d : t ∈ domain q := (domain_iff (by omega)).mpr ⟨hl,by linarith⟩
  constructor
  · rintro _ ⟨P,⟨hP,hu⟩,rfl⟩
    exact (div_le_iff₀ (hybrid_pos hq hc hP hu)).mpr
      (pathD_bound hq hc hp hp' ht hl hne edge hP hu)
  · intro b hb
    have closed := (isClosed_Icc (a := (0:ℝ)) (b := 1)).isClosed_le
      (pathR_continuous hq hc hp hp' d) (continuousOn_const (c := b))
    have sub : Ioc (0:ℝ) 1 ⊆ {x ∈ Icc (0:ℝ) 1 | pathR q c p t x ≤ b} := by
      intro y hy
      have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2⟩
      let i : Fin q := ⟨0,by omega⟩
      exact ⟨hy',hb ⟨heavy i y,⟨heavy_simplex hq i hy',heavy_ne hq i hy.1⟩,
        heavy_ratio hq hc i hy⟩⟩
    obtain ⟨x,hx,he⟩ := maxR_attained hq hc hp hp' d
    have sub' := closure_minimal sub closed
    rw [closure_Ioc zero_ne_one] at sub'
    rw [← he]
    exact (sub' hx).2

theorem oneHeavy_of_edge (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t < 1) (hl : -1 ≤ (q-1:ℝ)*t) (hne : t ≠ 0) (edge : 0 < t → Edge q c) :
    sSup (ratios q c p t) = maxR q c p t := by
  have i : Fin q := ⟨0,by omega⟩
  have ne : (ratios q c p t).Nonempty := ⟨_,heavy i 1,
    ⟨heavy_simplex hq i (by simp),heavy_ne hq i zero_lt_one⟩,rfl⟩
  exact (oneHeavy_lub hq hc hp hp' ht hl hne edge).csSup_eq ne

theorem oneHeavy_negative (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t < 0) (hl : -1 / (q-1:ℝ) ≤ t) :
    sSup (ratios q c p t) = maxR q c p t := by
  have hlt := (div_le_iff₀ (sub_pos.mpr (q_gt (show 2 ≤ q by omega)))).mp hl
  exact oneHeavy_of_edge hq hc hp hp' (ht.trans zero_lt_one) (by linarith)
    ht.ne (fun h => (not_lt.mpr ht.le h).elim)

/-- Theorem 5, with attainment of the maximum on the right. -/
theorem oneHeavy (hq : 3 ≤ q) (hc : 0 ≤ c) (hc' : c ≤ cSym q) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ Ico (-1 / (q-1:ℝ)) 1) (hne : t ≠ 0) :
    sSup (ratios q c p t) = maxR q c p t ∧
      ∃ x ∈ Icc (0:ℝ) 1, pathR q c p t x = maxR q c p t := by
  have d : t ∈ domain q := ⟨ht.1,ht.2.le⟩
  have hl := ((domain_iff (show 2 ≤ q by omega)).mp d).1
  exact ⟨oneHeavy_of_edge hq hc hp hp' ht.2 hl hne
    (fun _ _ hu hu' _ hy => positive_edge hq hc hc' ⟨hu,hu'⟩ hy),
    maxR_attained hq hc hp hp' d⟩

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for n in #[``oneHeavy, ``oneHeavy_negative] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
