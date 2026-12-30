/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Rudnev–Lie–Klein bound on `h`-rich pencils in `V'_T` (Lemma 4 of
`paper/explicit-rip-matrices-barriers/main.tex`).

Formalizes:
- `RudnevThm1` (`CITED` hypothesis structure: Rudnev 2018 Thm. 1 / de Zeeuw 2017 Thm. 1.1
  over `F_{p^2}^3`).
- Plücker coordinates `pluckerOfLine` on `F_{p^2}^3`, matching `phiMap (qEmbed_Fp2 u)`
  identically on Heisenberg lines.
- Finite-pencil point correspondence (`finite_pencil_point`), parallel-pencil bound `≤ s / h`,
  truncation bootstrap `M' = min(M, ⌊c_R p^2⌋)`, and iterative heavy-line pruning.
- Case 1 (residual set `|P_rem| ≥ M'/2`): Cauchy–Schwarz + Lemma 2 (`hermitian_null_polarity`)
  + `RudnevThm1` ⇒ `M' ≤ (16 C_R)^2 s^2 / h^4`.
- Subcase 2A (`J_real`): averaging over `Q_L(F_p)` using `card_lie_isotropic_nonzero` and
  `card_lie_tangent_cone`, Witt transitivity `exists_lieOrtho_to_qInf`, `conic_peeling_decomp`,
  hypergeometric subsampling over `Finset.powersetCard`, `ZahlThm18`, `ZahlLem32`, and
  `card_parallel_pencils_meeting_le` ⇒ `M' ≲ L s / h^3 + s^{3/2} / h^2`.
- Subcase 2B (`J_nonreal`): `q_{L_j} = u_j + i v_j`, `λ_j ≠ 0` via Lemma 1(b), `≤ 2` indices
  per 2-space `V`, `K_{2, 6L+1}` via Lemma 1(a) + Cauchy–Schwarz ⇒
  `M' ≲ s / h + √L s^{3/2} / h^3`.
- Lemma 4 (`rudnev_lie_klein_rich_pencils`).
-/

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.VO4Graph
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.LieKleinPolarity
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.Subspaces
import InfoTheory.PaperProofs.ExplicitRipMatricesBarriersSupport.AsymmetricPeeling

namespace InfoTheory.PaperProofs.ExplicitRipMatricesBarriers

open scoped BigOperators
open Classical

section AffineP3AndRudnev

variable {p : ℕ}

/-- Points of `F_{p^2}^3`. -/
abbrev P3Pt (p : ℕ) := Fp2 p × Fp2 p × Fp2 p

/-- An affine line in `F_{p^2}^3`: `{a + t • d : t ∈ F_{p^2}}` with `d ≠ 0`. -/
def IsAffineLine [Fact p.Prime] (L : Finset (P3Pt p)) : Prop :=
  ∃ (a d : P3Pt p), d ≠ 0 ∧
    L = Finset.univ.image (fun t : Fp2 p =>
      (a.1 + t * d.1, a.2.1 + t * d.2.1, a.2.2 + t * d.2.2))

/-- An affine plane in `F_{p^2}^3`: `{w : a x + b y + c z + d = 0}` with `(a, b, c) ≠ 0`. -/
def IsAffinePlane [Fact p.Prime] (Pl : Finset (P3Pt p)) : Prop :=
  ∃ (a b c d : Fp2 p), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    Pl = Finset.univ.filter (fun w : P3Pt p => a * w.1 + b * w.2.1 + c * w.2.2 + d = 0)

/-- The Hermitian null-polarity plane `Π_w^-` as a `Finset (P3Pt p)`. -/
noncomputable def polarPlaneFinset [Fact p.Prime] (w : P3Pt p) : Finset (P3Pt p) :=
  Finset.univ.filter (fun x : P3Pt p => InPolarPlane w x)

lemma polarPlaneFinset_isAffinePlane [Fact p.Prime] (w : P3Pt p) :
    IsAffinePlane (polarPlaneFinset w) := by
  refine ⟨Fp2.conj w.2.1, -Fp2.conj w.1, 1, -Fp2.conj w.2.2,
    Or.inr (Or.inr (fun h => one_ne_zero (congrArg Fp2.re h))), ?_⟩
  ext x
  simp only [polarPlaneFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold InPolarPlane
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

lemma polarPlaneFinset_inj [Fact p.Prime] {w w' : P3Pt p}
    (h : polarPlaneFinset w = polarPlaneFinset w') : w = w' := by
  refine hermitian_null_polarity.1 w w' fun x => ?_
  have hx := Finset.ext_iff.mp h x
  simpa [polarPlaneFinset] using hx

/-- CITED: Rudnev's point-plane incidence theorem (Rudnev 2018, Thm. 1; de Zeeuw 2017, Thm. 1.1)
over `F_{p^2}^3` (characteristic `p` odd): for finite sets `P` of points and `Q` of planes in
`F_{p^2}^3` with `|P| ≤ |Q|`, `|P| ≤ c_R p^2`, and every affine line containing `< K` points
of `P`, the incidence count satisfies `I(P, Q) ≤ C_R (|P|^{1/2} |Q| + K |Q|)`. -/
structure RudnevThm1 (p : ℕ) [Fact p.Prime] where
  c_R : ℝ
  hcR_pos : 0 < c_R
  C_R : ℝ
  hCR_ge : 1 ≤ C_R
  incidences_le :
    ∀ (P : Finset (P3Pt p)) (Q : Finset (Finset (P3Pt p))) (K : ℕ),
      (∀ Pl ∈ Q, IsAffinePlane Pl) →
      P.card ≤ Q.card →
      (P.card : ℝ) ≤ c_R * (p : ℝ) ^ 2 →
      (∀ L : Finset (P3Pt p), IsAffineLine L → (L ∩ P).card < K) →
      (((P ×ˢ Q).filter (fun wPl => wPl.1 ∈ wPl.2)).card : ℝ) ≤
        C_R * (Real.sqrt (P.card : ℝ) * (Q.card : ℝ) + (K : ℝ) * (Q.card : ℝ))

/-- Plücker vector of the affine line `{a + t • d}` in `F_{p^2}^3`, normalized so that on any
Heisenberg line `ℓ_u` it equals `phiMap (qEmbed_Fp2 u)` identically. -/
def pluckerOfLine (a d : P3Pt p) : Fin 6 → Fp2 p :=
  ![d.1,
    d.2.1,
    d.2.2,
    a.2.1 * d.2.2 - a.2.2 * d.2.1,
    a.2.2 * d.1 - a.1 * d.2.2,
    a.1 * d.2.1 - a.2.1 * d.1]

/-- Lift `qEmbed u ∈ F_p^6` to `F_{p^2}^6`. -/
def qEmbedFp2 (u : F4 p) : Fin 6 → Fp2 p :=
  fun i => Fp2.ofBase (qEmbed u i)

lemma pluckerOfLine_self (a d : P3Pt p) :
    K_form (pluckerOfLine a d) (pluckerOfLine a d) = 0 := by
  simp only [K_form, pluckerOfLine, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma pluckerOfLine_ne_zero {a d : P3Pt p} (hd : d ≠ 0) :
    pluckerOfLine a d ≠ 0 := by
  intro h0
  apply hd
  have h1 : d.1 = 0 := by simpa [pluckerOfLine] using congrFun h0 0
  have h2 : d.2.1 = 0 := by simpa [pluckerOfLine] using congrFun h0 1
  have h3 : d.2.2 = 0 := by simpa [pluckerOfLine] using congrFun h0 2
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- On any Heisenberg line `ℓ_u(λ) = (0, ω, a₀) + λ • (1, b₀, -ω̄)`, `pluckerOfLine` equals
`phiMap (qEmbedFp2 u)` identically! -/
lemma pluckerOfLine_heisenberg (u : F4 p) :
    pluckerOfLine ((0 : Fp2 p), heisOmega u, Fp2.ofBase (heisA0 u))
      ((1 : Fp2 p), Fp2.ofBase (heisB0 u), -Fp2.conj (heisOmega u)) =
    phiMap (qEmbedFp2 u) := by
  funext i; fin_cases i <;>
    simp only [pluckerOfLine, phiMap, qEmbedFp2, qEmbed, heisOmega, heisA0, heisB0, Q,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ext <;> simp <;> ring

/-- If two affine lines `{a + t d}` and `{a' + t' d'}` intersect at a finite point, their
Plücker vectors are `K`-orthogonal. -/
lemma pluckerOfLine_K_zero_of_inter {a d a' d' : P3Pt p} {t t' : Fp2 p}
    (h1 : a.1 + t * d.1 = a'.1 + t' * d'.1)
    (h2 : a.2.1 + t * d.2.1 = a'.2.1 + t' * d'.2.1)
    (h3 : a.2.2 + t * d.2.2 = a'.2.2 + t' * d'.2.2) :
    K_form (pluckerOfLine a d) (pluckerOfLine a' d') = 0 := by
  have ha1 : a.1 = a'.1 + t' * d'.1 - t * d.1 := by linear_combination h1
  have ha2 : a.2.1 = a'.2.1 + t' * d'.2.1 - t * d.2.1 := by linear_combination h2
  have ha3 : a.2.2 = a'.2.2 + t' * d'.2.2 - t * d.2.2 := by linear_combination h3
  simp only [K_form, pluckerOfLine, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [ha1, ha2, ha3]
  ring

/-- In particular, if a Heisenberg line `ℓ_u` meets an affine line `L = {a + t d}` at a point,
then `L_form_Fp2 (phiInv (pluckerOfLine a d)) (qEmbedFp2 u) = 0`. -/
lemma L_form_Fp2_phiInv_plucker_zero [Fact p.Prime] (hp4 : p % 4 = 3)
    {a d : P3Pt p} {u : F4 p} {t lam : Fp2 p}
    (hmeet : (a.1 + t * d.1, a.2.1 + t * d.2.1, a.2.2 + t * d.2.2) = heisenbergLine u lam) :
    L_form_Fp2 (phiInv (pluckerOfLine a d)) (qEmbedFp2 u) = 0 := by
  rw [← lie_klein_isometry, phiMap_phiInv hp4, ← pluckerOfLine_heisenberg u]
  simp only [heisenbergLine, Prod.mk.injEq] at hmeet
  refine pluckerOfLine_K_zero_of_inter (t := t) (t' := lam) ?_ ?_ ?_
  · linear_combination hmeet.1
  · linear_combination hmeet.2.1
  · linear_combination hmeet.2.2

/-- Distinct Heisenberg lines intersect in at most one point! -/
lemma heisenbergLine_inter_unique [Fact p.Prime] (hp4 : p % 4 = 3)
    {u v : F4 p} (huv : u ≠ v) {lam₁ lam₂ μ₁ μ₂ : Fp2 p}
    (h1 : heisenbergLine u lam₁ = heisenbergLine v lam₂)
    (h2 : heisenbergLine u μ₁ = heisenbergLine v μ₂) :
    lam₁ = μ₁ := by
  simp only [heisenbergLine, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, hb1, hc1⟩
  rcases h2 with ⟨rfl, hb2, hc2⟩
  by_cases hdb : heisB0 u = heisB0 v
  · -- Parallel: `heisOmega u = heisOmega v` and `heisA0 u = heisA0 v`, forcing `u = v`!
    rw [hdb] at hb1
    have hom : heisOmega u = heisOmega v := by linear_combination hb1
    rw [hom] at hc1
    have ha0 : heisA0 u = heisA0 v := Fp2.ofBase_inj (by linear_combination hc1)
    exfalso; apply huv
    have h2ne := two_ne_zero_zmod hp4
    ext i; fin_cases i
    · change u 0 = v 0; have := congrArg Fp2.re hom; simp only [heisOmega] at this; linear_combination -this
    · change u 1 = v 1; have := congrArg Fp2.im hom; simp only [heisOmega] at this; linear_combination -this
    · have : 2 * (u 2 - v 2) = 0 := by simp only [heisA0, heisB0] at ha0 hdb; linear_combination -ha0 - hdb
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
    · have : 2 * (u 3 - v 3) = 0 := by simp only [heisA0, heisB0] at ha0 hdb; linear_combination -ha0 + hdb
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
  · have hdiff : Fp2.ofBase (heisB0 u - heisB0 v) * (lam₁ - μ₁) = 0 := by
      rw [Fp2.ofBase_sub]; linear_combination hb1 - hb2
    have hne : Fp2.ofBase (heisB0 u - heisB0 v) ≠ 0 := fun h0 =>
      hdb (sub_eq_zero.mp (Fp2.ofBase_inj (h0.trans Fp2.ofBase_zero.symm)))
    exact sub_eq_zero.mp ((Fp2.mul_eq_zero_of_mod_four hp4 hdiff).resolve_left hne)

/-- If `u, v, w ∈ F_p^4` are pairwise `Q`-orthogonal (`Q(u - v) = Q(u - w) = Q(v - w) = 0`)
and `v ≠ w`, then `u` lies on the unique pencil through `v` and `w`. -/
lemma mem_pencil_of_adj_two [Fact p.Prime] (hp4 : p % 4 = 3)
    {P : Finset (F4 p)} (hP : IsPencil P) {u v w : F4 p}
    (hv : v ∈ P) (hw : w ∈ P) (hvw : v ≠ w)
    (huv : Q (u - v) = 0) (huw : Q (u - w) = 0) :
    u ∈ P := by
  by_cases huv_eq : u = v
  · exact huv_eq ▸ hv
  by_cases huw_eq : u = w
  · exact huw_eq ▸ hw
  have hQvw : Q (v - w) = 0 := (pencil_is_clique hP hv hw hvw).2
  -- `span {q_v, q_w}` is a totally isotropic 2-space in `(F_p^6, L)` orthogonal to `q_u`,
  -- so `q_u ∈ span {q_v, q_w}` by `witt_index_two_mem`!
  let V := Submodule.span (ZMod p) (Set.range ![qEmbed v, qEmbed w])
  have hli : LinearIndependent (ZMod p) ![qEmbed v, qEmbed w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 + c 1 = 0 := by have := congrFun hc 0; simpa [Fin.sum_univ_two, qEmbed] using this
    have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h0
    have hc0 : c 0 = 0 := by
      by_contra hne; apply hvw; ext k; fin_cases k
      · have h := congrFun hc 1; simp [Fin.sum_univ_two, qEmbed, hc1] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (v 0 - w 0) = 0)).resolve_left hne)
      · have h := congrFun hc 2; simp [Fin.sum_univ_two, qEmbed, hc1] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (v 1 - w 1) = 0)).resolve_left hne)
      · have h := congrFun hc 3; simp [Fin.sum_univ_two, qEmbed, hc1] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (v 2 - w 2) = 0)).resolve_left hne)
      · have h := congrFun hc 5; simp [Fin.sum_univ_two, qEmbed, hc1] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h : c 0 * (v 3 - w 3) = 0)).resolve_left hne)
    intro i; fin_cases i
    · exact hc0
    · change c 1 = 0; rw [hc1, hc0, neg_zero]
  have hVdim : Module.finrank (ZMod p) V = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hViso : ∀ x ∈ V, ∀ y ∈ V, L_form x y = 0 := by
    intro x hx y hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hx hy
    rcases hx with ⟨cx, rfl⟩; rcases hy with ⟨cy, rfl⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, L_form_add_left, L_form_add_right, L_form_add_right,
      L_form_smul_left, L_form_smul_left, L_form_smul_left, L_form_smul_left,
      L_form_smul_right, L_form_smul_right, L_form_smul_right, L_form_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, L_form_qEmbed_self, L_form_qEmbed,
      hQvw, (voAdj_symm ⟨hvw, hQvw⟩).2]
    ring
  have hqu_mem : qEmbed u ∈ V := by
    refine witt_index_two_mem hp4 V hVdim hViso (L_form_qEmbed_self u) fun y hy => ?_
    rw [Submodule.mem_span_range_iff_exists_fun] at hy; rcases hy with ⟨cy, rfl⟩
    rw [Fin.sum_univ_two, L_form_add_right, L_form_smul_right, L_form_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, L_form_qEmbed, huv, huw]; ring
  rw [Submodule.mem_span_range_iff_exists_fun] at hqu_mem
  rcases hqu_mem with ⟨c, hc⟩
  have hc01 : c 0 + c 1 = 1 := by
    have := congrFun hc 0; simpa [Fin.sum_univ_two, qEmbed] using this
  have hu_aff : u = v + c 1 • (w - v) := by
    ext k; fin_cases k
    · change u 0 = v 0 + c 1 * (w 0 - v 0)
      have h := congrFun hc 1; simp [Fin.sum_univ_two, qEmbed, Finset.sum_apply] at h
      linear_combination (v 0) * hc01 + h
    · change u 1 = v 1 + c 1 * (w 1 - v 1)
      have h := congrFun hc 2; simp [Fin.sum_univ_two, qEmbed, Finset.sum_apply] at h
      linear_combination (v 1) * hc01 + h
    · change u 2 = v 2 + c 1 * (w 2 - v 2)
      have h := congrFun hc 3; simp [Fin.sum_univ_two, qEmbed, Finset.sum_apply] at h
      linear_combination (v 2) * hc01 + h
    · change u 3 = v 3 + c 1 * (w 3 - v 3)
      have h := congrFun hc 5; simp [Fin.sum_univ_two, qEmbed, Finset.sum_apply] at h
      linear_combination (v 3) * hc01 - h
  -- The pencil `{v + t • (w - v)}` equals `P` by `exists_unique_pencil_of_adj`!
  let P' : Finset (F4 p) := Finset.univ.image (fun t : ZMod p => v + t • (w - v))
  have hP'_pen : IsPencil P' := ⟨v, w - v, sub_ne_zero.mpr hvw.symm, (voAdj_symm ⟨hvw, hQvw⟩).2, rfl⟩
  have hvP' : v ∈ P' := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hwP' : w ∈ P' := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  obtain ⟨_, _, huniq⟩ := exists_unique_pencil_of_adj (u := v) (v := w) ⟨hvw, hQvw⟩
  have hPP' : P = P' := (huniq P ⟨hP, hv, hw⟩).trans (huniq P' ⟨hP'_pen, hvP', hwP'⟩).symm
  rw [hPP']
  exact Finset.mem_image.mpr ⟨c 1, Finset.mem_univ _, hu_aff.symm⟩

/-- Every finite pencil `P` determines a unique finite intersection point `w_P ∈ F_{p^2}^3`
such that `u ∈ P ↔ ∃ lam, heisenbergLine u lam = w_P`, and `w_{P₁} = w_{P₂} → P₁ = P₂`. -/
lemma finite_pencil_point [Fact p.Prime] (hp4 : p % 4 = 3)
    {P : Finset (F4 p)} (hP : IsPencil P) (hfin : IsFinitePencil P) :
    ∃! w : P3Pt p, ∀ u : F4 p, u ∈ P ↔ ∃ lam : Fp2 p, heisenbergLine u lam = w := by
  rcases hfin with ⟨u₁, hu₁, u₂, hu₂, hnpar⟩
  have hne : u₁ ≠ u₂ := fun h => hnpar (h ▸ ⟨rfl, rfl⟩)
  have hQ12 : Q (u₁ - u₂) = 0 := (pencil_is_clique hP hu₁ hu₂ hne).2
  obtain ⟨lam₁, lam₂, hmeet⟩ := ((heisenbergLine_coplanar_iff hp4 hne).mpr hQ12).resolve_right hnpar
  set w : P3Pt p := heisenbergLine u₁ lam₁
  have hw_u₂ : heisenbergLine u₂ lam₂ = w := hmeet.symm
  -- Show `u ∈ P ↔ ∃ lam, heisenbergLine u lam = w`.
  have hiff : ∀ u : F4 p, u ∈ P ↔ ∃ lam : Fp2 p, heisenbergLine u lam = w := by
    intro u
    constructor
    · intro hu
      by_cases h1 : u = u₁
      · exact ⟨lam₁, h1 ▸ rfl⟩
      by_cases h2 : u = u₂
      · exact ⟨lam₂, h2 ▸ hw_u₂⟩
      -- `u, u₁, u₂ ∈ P` are collinear in `F_p^4`: `u = u₁ + t • (u₂ - u₁)`.
      -- Since `heisenbergLine u₁ lam₁ = heisenbergLine u₂ lam₂`, `lam₁ = lam₂` and
      -- `heisenbergLine (u₁ + t • (u₂ - u₁)) lam₁ = heisenbergLine u₁ lam₁ = w`!
      have hlam_eq : lam₁ = lam₂ := (Prod.mk.inj hmeet).1
      rcases hP with ⟨u₀, d, hd0, hQd, rfl⟩
      rcases Finset.mem_image.mp hu₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨t₂, _, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
      have ht12 : t₂ - t₁ ≠ 0 := by
        intro h0; apply hne; rw [sub_eq_zero.mp h0]
      let α : ZMod p := (t - t₁) * (t₂ - t₁)⁻¹
      have hα : t = t₁ + α * (t₂ - t₁) := by simp only [α]; field_simp [ht12]; ring
      refine ⟨lam₁, ?_⟩
      simp only [w, heisenbergLine, Prod.mk.injEq, true_and]
      have hmeet' : heisenbergLine (u₀ + t₁ • d) lam₂ = heisenbergLine (u₀ + t₂ • d) lam₂ :=
        hlam_eq ▸ hmeet
      simp only [heisenbergLine, Prod.mk.injEq] at hmeet'
      have haff : ∀ i, (u₀ + t • d) i = (1 - α) * (u₀ + t₁ • d) i + α * (u₀ + t₂ • d) i := by
        intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα]; ring
      have hom_aff : heisOmega (u₀ + t • d) =
          Fp2.ofBase (1 - α) * heisOmega (u₀ + t₁ • d) + Fp2.ofBase α * heisOmega (u₀ + t₂ • d) := by
        ext <;> simp [heisOmega, haff 0, haff 1] <;> ring
      have hb_aff : heisB0 (u₀ + t • d) = (1 - α) * heisB0 (u₀ + t₁ • d) + α * heisB0 (u₀ + t₂ • d) := by
        simp [heisB0, haff 2, haff 3]; ring
      have ha_aff : heisA0 (u₀ + t • d) = (1 - α) * heisA0 (u₀ + t₁ • d) + α * heisA0 (u₀ + t₂ • d) := by
        simp [heisA0, haff 2, haff 3]; ring
      constructor
      · have h1' : Fp2.ofBase (1 - α) + Fp2.ofBase α = 1 := by ext <;> simp
        calc heisOmega (u₀ + t • d) + Fp2.ofBase (heisB0 (u₀ + t • d)) * lam₁
            = Fp2.ofBase (1 - α) * (heisOmega (u₀ + t₁ • d) + Fp2.ofBase (heisB0 (u₀ + t₁ • d)) * lam₂) +
              Fp2.ofBase α * (heisOmega (u₀ + t₂ • d) + Fp2.ofBase (heisB0 (u₀ + t₂ • d)) * lam₂) := by
                rw [hlam_eq, hom_aff, hb_aff]
                simp only [Fp2.ofBase_add, Fp2.ofBase_mul]; ring
          _ = Fp2.ofBase (1 - α) * (heisOmega (u₀ + t₁ • d) + Fp2.ofBase (heisB0 (u₀ + t₁ • d)) * lam₂) +
              Fp2.ofBase α * (heisOmega (u₀ + t₁ • d) + Fp2.ofBase (heisB0 (u₀ + t₁ • d)) * lam₂) := by
                rw [← hmeet'.2.1]
          _ = (Fp2.ofBase (1 - α) + Fp2.ofBase α) *
                (heisOmega (u₀ + t₁ • d) + Fp2.ofBase (heisB0 (u₀ + t₁ • d)) * lam₂) := by ring
          _ = heisOmega (u₀ + t₁ • d) + Fp2.ofBase (heisB0 (u₀ + t₁ • d)) * lam₁ := by
                rw [h1', one_mul, hlam_eq]
      · have h1' : Fp2.ofBase (1 - α) + Fp2.ofBase α = 1 := by ext <;> simp
        calc Fp2.ofBase (heisA0 (u₀ + t • d)) - (heisOmega (u₀ + t • d)).conj * lam₁
            = Fp2.ofBase (1 - α) * (Fp2.ofBase (heisA0 (u₀ + t₁ • d)) - (heisOmega (u₀ + t₁ • d)).conj * lam₂) +
              Fp2.ofBase α * (Fp2.ofBase (heisA0 (u₀ + t₂ • d)) - (heisOmega (u₀ + t₂ • d)).conj * lam₂) := by
                rw [hlam_eq, ha_aff, hom_aff]
                simp only [Fp2.ofBase_add, Fp2.ofBase_mul, Fp2.conj_add, Fp2.conj_mul, Fp2.conj_ofBase]; ring
          _ = Fp2.ofBase (1 - α) * (Fp2.ofBase (heisA0 (u₀ + t₁ • d)) - (heisOmega (u₀ + t₁ • d)).conj * lam₂) +
              Fp2.ofBase α * (Fp2.ofBase (heisA0 (u₀ + t₁ • d)) - (heisOmega (u₀ + t₁ • d)).conj * lam₂) := by
                rw [← hmeet'.2.2]
          _ = (Fp2.ofBase (1 - α) + Fp2.ofBase α) *
                (Fp2.ofBase (heisA0 (u₀ + t₁ • d)) - (heisOmega (u₀ + t₁ • d)).conj * lam₂) := by ring
          _ = Fp2.ofBase (heisA0 (u₀ + t₁ • d)) - (heisOmega (u₀ + t₁ • d)).conj * lam₁ := by
                rw [h1', one_mul, hlam_eq]
    · rintro ⟨lam, hlam⟩
      have hQ1 : Q (u - u₁) = 0 := by
        by_cases h1 : u = u₁
        · rw [h1, sub_self]; simp [Q]
        · exact (heisenbergLine_coplanar_iff hp4 h1).mp (Or.inl ⟨lam, lam₁, hlam⟩)
      have hQ2 : Q (u - u₂) = 0 := by
        by_cases h2 : u = u₂
        · rw [h2, sub_self]; simp [Q]
        · exact (heisenbergLine_coplanar_iff hp4 h2).mp (Or.inl ⟨lam, lam₂, hlam.trans hw_u₂.symm⟩)
      exact mem_pencil_of_adj_two hp4 hP hu₁ hu₂ hne hQ1 hQ2
  refine ⟨w, hiff, ?_⟩
  intro w' hw'
  obtain ⟨μ₁, hμ₁⟩ := (hw' u₁).mp hu₁
  obtain ⟨μ₂, hμ₂⟩ := (hw' u₂).mp hu₂
  have hlam := heisenbergLine_inter_unique hp4 hne hmeet (hμ₁.trans hμ₂.symm)
  rw [← hμ₁, ← hlam]

/-- Parallel `h`-rich pencils in `U`: at most `|U| / h` (since each line has a unique direction,
so parallel pencils are pairwise disjoint!). -/
lemma card_parallel_rich_pencils_le [Fact p.Prime] (hp4 : p % 4 = 3)
    (U : Finset (F4 p)) (h : ℕ) (hh : 1 ≤ h) :
    ((Finset.univ.filter (fun P : Finset (F4 p) =>
      IsPencil P ∧ ¬ IsFinitePencil P ∧ h ≤ (P ∩ U).card)).card : ℝ) ≤
      (U.card : ℝ) / (h : ℝ) := by
  let Par := Finset.univ.filter (fun P : Finset (F4 p) =>
    IsPencil P ∧ ¬ IsFinitePencil P ∧ h ≤ (P ∩ U).card)
  -- Distinct non-finite pencils are disjoint (proved inside `card_parallel_pencils_meeting_le`,
  -- here directly via the unique direction `![0, 0, 1, 1]`):
  have hdisj : Set.PairwiseDisjoint (Par : Set (Finset (F4 p))) (fun P => P ∩ U) := by
    intro P₁ hP₁ P₂ hP₂ hne
    change Disjoint (P₁ ∩ U) (P₂ ∩ U)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := (Finset.mem_filter.mp hP₁).2
    have h2 := (Finset.mem_filter.mp hP₂).2
    have hu1 : u ∈ P₁ := (Finset.mem_inter.mp hu₁).1
    have hu2 : u ∈ P₂ := (Finset.mem_inter.mp hu₂).1
    -- Both `P₁` and `P₂` are parallel pencils through `u`, so both equal `{u + t • ![0, 0, 1, 1]}`!
    have hpar_eq : ∀ P, IsPencil P → ¬ IsFinitePencil P → u ∈ P →
        P = Finset.univ.image (fun t : ZMod p => u + t • ![0, 0, 1, 1]) := by
      intro P hP hnf huP
      rcases hP with ⟨u₀, d, hd0, hQd, rfl⟩
      rcases Finset.mem_image.mp huP with ⟨t₀, _, rfl⟩
      have hv_mem : u₀ + (t₀ + 1) • d ∈ Finset.univ.image (fun t : ZMod p => u₀ + t • d) :=
        Finset.mem_image.mpr ⟨t₀ + 1, Finset.mem_univ _, rfl⟩
      have hu_mem : u₀ + t₀ • d ∈ Finset.univ.image (fun t : ZMod p => u₀ + t • d) :=
        Finset.mem_image.mpr ⟨t₀, Finset.mem_univ _, rfl⟩
      have hne' : u₀ + t₀ • d ≠ u₀ + (t₀ + 1) • d := by
        intro heq; apply hd0
        have : (t₀ + 1) • d - t₀ • d = 0 := by
          have := congrArg (fun x => x - (u₀ + t₀ • d)) heq.symm
          simp only [sub_self] at this
          convert this using 1; abel
        rw [← sub_smul, add_sub_cancel_left, one_smul] at this; exact this
      have hQdiff : Q ((u₀ + t₀ • d) - (u₀ + (t₀ + 1) • d)) = 0 := by
        have hsub : (u₀ + t₀ • d) - (u₀ + (t₀ + 1) • d) = (-1 : ZMod p) • d := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub, Q_smul, hQd, mul_zero]
      have hcop := (heisenbergLine_coplanar_iff hp4 hne').mpr hQdiff
      have hsame : heisB0 (u₀ + t₀ • d) = heisB0 (u₀ + (t₀ + 1) • d) ∧
          heisOmega (u₀ + t₀ • d) = heisOmega (u₀ + (t₀ + 1) • d) := by
        by_contra hnp
        exact hnf ⟨_, hu_mem, _, hv_mem, hnp⟩
      have hd0_eq : d 0 = 0 := by
        have := congrArg Fp2.re hsame.2
        simp only [heisOmega, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linear_combination this
      have hd1_eq : d 1 = 0 := by
        have := congrArg Fp2.im hsame.2
        simp only [heisOmega, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linear_combination this
      have hd23 : d 2 = d 3 := by
        have := hsame.1
        simp only [heisB0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linear_combination this
      have hd3_ne : d 3 ≠ 0 := by
        intro h3; apply hd0; ext i; fin_cases i
        · exact hd0_eq
        · exact hd1_eq
        · change d 2 = 0; rw [hd23, h3]
        · exact h3
      have hd_eq : d = d 3 • ![0, 0, 1, 1] := by
        ext i; fin_cases i
        · simp [hd0_eq]
        · simp [hd1_eq]
        · simp [hd23]
        · simp
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨(t - t₀) * d 3, ?_⟩
        generalize hc : d 3 = c at hd_eq
        rw [hd_eq, smul_smul, smul_smul, add_assoc, ← add_smul]; congr 2; ring
      · rintro ⟨s, rfl⟩
        refine ⟨t₀ + s * (d 3)⁻¹, ?_⟩
        have hinv : d 3 * (d 3)⁻¹ = 1 := mul_inv_cancel₀ hd3_ne
        generalize hc : d 3 = c at hd_eq hinv
        rw [hd_eq, smul_smul, smul_smul, add_assoc, ← add_smul]; congr 2; linear_combination s * hinv
    exact hne ((hpar_eq P₁ h1.1 h1.2.1 hu1).trans (hpar_eq P₂ h2.1 h2.2.1 hu2).symm)
  have hmul : Par.card * h ≤ U.card := by
    calc Par.card * h = ∑ _P ∈ Par, h := by simp
      _ ≤ ∑ P ∈ Par, (P ∩ U).card := Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2.2.2
      _ = (Par.biUnion (fun P => P ∩ U)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [le_div_iff₀ hh_pos]
  exact_mod_cast hmul

end AffineP3AndRudnev

section HeavyLinePruningAndHypergeom

variable {p : ℕ}

/-- Iterative heavy-line pruning in `F_{p^2}^3`: given `P' ⊆ F_{p^2}^3` and `K₀ > 0`,
decompose `P'` into a residual set `P_rem` (with at most `K₀` points on every affine line)
and pairwise disjoint pruned subsets `S_1, ..., S_r` lying on affine lines `L_1, ..., L_r`
with `|S_j| > K₀`. -/
lemma heavy_line_pruning [Fact p.Prime] (P' : Finset (P3Pt p)) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ (P_rem : Finset (P3Pt p)) (r : ℕ) (L : Fin r → Finset (P3Pt p)) (S : Fin r → Finset (P3Pt p)),
      P_rem ⊆ P' ∧
      (∀ j, S j ⊆ P') ∧
      (∀ j, IsAffineLine (L j)) ∧
      (∀ j, S j ⊆ L j) ∧
      (∀ j, K₀ < ((S j).card : ℝ)) ∧
      (∀ j, Disjoint P_rem (S j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → L j₁ ≠ L j₂) ∧
      P'.card = P_rem.card + ∑ j : Fin r, (S j).card ∧
      (∀ ell : Finset (P3Pt p), IsAffineLine ell → ((ell ∩ P_rem).card : ℝ) ≤ K₀) := by
  induction hn : P'.card using Nat.strong_induction_on generalizing P' with
  | ind n ih =>
    by_cases hex : ∃ ell : Finset (P3Pt p), IsAffineLine ell ∧ K₀ < ((ell ∩ P').card : ℝ)
    · rcases hex with ⟨ell, hell, hcard⟩
      let S0 := ell ∩ P'
      have hS0_sub : S0 ⊆ P' := Finset.inter_subset_right
      have hS0_pos : 0 < S0.card := by
        have : (0 : ℝ) < (S0.card : ℝ) := lt_trans hK₀ hcard
        exact_mod_cast this
      let P1 := P' \ S0
      have hP1_lt : P1.card < n := by
        have hle : S0.card ≤ P'.card := Finset.card_le_card hS0_sub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS0_sub]; omega
      obtain ⟨Prem, r, L, S, hPrem_sub, hS_sub, hL_aff, hS_L, hS_gt, hdisj_rem, hdisj_S,
        hL_dist, hsum, hrem_le⟩ := ih P1.card hP1_lt P1 rfl
      refine ⟨Prem, r + 1, Fin.cons ell L, Fin.cons S0 S,
        hPrem_sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrem_le⟩
      · intro j; refine Fin.cases hS0_sub (fun i => (hS_sub i).trans Finset.sdiff_subset) j
      · intro j; refine Fin.cases hell hL_aff j
      · intro j; refine Fin.cases Finset.inter_subset_left hS_L j
      · intro j; refine Fin.cases hcard hS_gt j
      · intro j; refine Fin.cases ?_ hdisj_rem j
        rw [Finset.disjoint_left]; intro w hwPrem hwS0
        exact (Finset.mem_sdiff.mp (hPrem_sub hwPrem)).2 hwS0
      · intro j₁ j₂
        refine Fin.cases ?_ ?_ j₁
        · refine Fin.cases (fun h => absurd rfl h) (fun i₂ _ => ?_) j₂
          rw [Finset.disjoint_left]; intro w hwS0 hwi
          exact (Finset.mem_sdiff.mp (hS_sub i₂ hwi)).2 hwS0
        · intro i₁
          refine Fin.cases (fun _ => ?_) (fun i₂ hne' => hdisj_S i₁ i₂ (fun h => hne' (congrArg Fin.succ h))) j₂
          rw [Finset.disjoint_left]; intro w hwi hwS0
          exact (Finset.mem_sdiff.mp (hS_sub i₁ hwi)).2 hwS0
      · intro j₁ j₂
        have hnot_ell : ∀ i : Fin r, L i ≠ ell := by
          intro i heq
          have hpos : 0 < (S i).card := by
            have : (0 : ℝ) < ((S i).card : ℝ) := lt_trans hK₀ (hS_gt i)
            exact_mod_cast this
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          have hw_P1 := Finset.mem_sdiff.mp (hS_sub i hw)
          exact hw_P1.2 (Finset.mem_inter.mpr ⟨heq ▸ hS_L i hw, hw_P1.1⟩)
        refine Fin.cases ?_ ?_ j₁
        · refine Fin.cases (fun h => absurd rfl h) (fun i₂ _ => (hnot_ell i₂).symm) j₂
        · intro i₁
          refine Fin.cases (fun _ => hnot_ell i₁)
            (fun i₂ hne' => hL_dist i₁ i₂ (fun h => hne' (congrArg Fin.succ h))) j₂
      · rw [Fin.sum_univ_succ]
        have hP'eq : P'.card = P1.card + S0.card := by
          have hle : S0.card ≤ P'.card := Finset.card_le_card hS0_sub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS0_sub]; omega
        rw [← hn, hP'eq, hsum]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    · push Not at hex
      exact ⟨P', 0, Fin.elim0, Fin.elim0, Finset.Subset.rfl, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j _ _ => Fin.elim0 j, fun j _ _ => Fin.elim0 j, by simp [hn], hex⟩

/-- Elementary inequality `1 - (1 - x)^n ≥ (1/2) * min(1, n * x)` for `x ∈ [0, 1]`, `n : ℕ`. -/
lemma one_sub_pow_ge_half_min {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 / 2 : ℝ) * min 1 ((n : ℝ) * x) ≤ 1 - (1 - x) ^ n := by
  have hbern : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      have h1x : 0 ≤ 1 + x := by linarith
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc 1 + ((k : ℝ) + 1) * x ≤ (1 + (k : ℝ) * x) * (1 + x) := by nlinarith [mul_nonneg hk hx0]
        _ ≤ (1 + x) ^ k * (1 + x) := mul_le_mul_of_nonneg_right ih h1x
        _ = (1 + x) ^ (k + 1) := by rw [pow_succ]
  have hprod : (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ 1 := by
    have hnn : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
    have hsq : 1 - x ^ 2 ≤ 1 := by nlinarith
    have hsq_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
    calc (1 - x) ^ n * (1 + (n : ℝ) * x)
        ≤ (1 - x) ^ n * (1 + x) ^ n := mul_le_mul_of_nonneg_left hbern hnn
      _ = ((1 - x) * (1 + x)) ^ n := (mul_pow _ _ _).symm
      _ = (1 - x ^ 2) ^ n := by congr 1; ring
      _ ≤ 1 ^ n := pow_le_pow_left₀ hsq_nn hsq n
      _ = 1 := one_pow n
  have hden_pos : 0 < 1 + (n : ℝ) * x := by positivity
  have hpow_le : (1 - x) ^ n ≤ 1 / (1 + (n : ℝ) * x) := by
    rw [le_div_iff₀ hden_pos]; exact hprod
  have hstep : ((n : ℝ) * x) / (1 + (n : ℝ) * x) ≤ 1 - (1 - x) ^ n := by
    have : 1 - 1 / (1 + (n : ℝ) * x) = ((n : ℝ) * x) / (1 + (n : ℝ) * x) := by
      field_simp [ne_of_gt hden_pos]; ring
    linarith
  refine le_trans ?_ hstep
  by_cases hnx : (n : ℝ) * x ≤ 1
  · rw [min_eq_right hnx, le_div_iff₀ hden_pos]
    have hnn : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx0
    nlinarith
  · push Not at hnx
    rw [min_eq_left (le_of_lt hnx), le_div_iff₀ hden_pos]; nlinarith

/-- Hypergeometric avoidance bound: `(s - h).choose k / s.choose k ≤ (1 - k / s)^h`
for `k ≤ s` and `h ≤ s` (with `s ≥ 1`). -/
lemma choose_sub_div_choose_le {s k h : ℕ} (hs : 1 ≤ s) (hks : k ≤ s) :
    ((Nat.choose (s - h) k : ℕ) : ℝ) / ((Nat.choose s k : ℕ) : ℝ) ≤
      (1 - (k : ℝ) / (s : ℝ)) ^ h := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  induction h with
  | zero =>
    simp only [Nat.sub_zero, pow_zero]
    have hpos : (0 : ℝ) < (Nat.choose s k : ℝ) := by exact_mod_cast Nat.choose_pos hks
    rw [div_self (ne_of_gt hpos)]
  | succ m ih =>
    by_cases hmk : s - (m + 1) < k
    · rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, zero_div]
      refine pow_nonneg ?_ _
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
      rw [sub_nonneg, div_le_one hs_pos]; exact_mod_cast hks
    · push Not at hmk
      have hsm_pos : 0 < s - m := by omega
      have hrec : Nat.choose (s - (m + 1)) k * (s - m) = (s - m - k) * Nat.choose (s - m) k := by
        have h1 : s - m = (s - (m + 1)) + 1 := by omega
        have h4 : (s - (m + 1) + 1 - k) * Nat.choose (s - (m + 1) + 1) k =
            Nat.choose (s - (m + 1)) k * (s - (m + 1) + 1) := by
          have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ s - (m + 1))
          have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ s - (m + 1) + 1)
          have hf1 : (s - (m + 1) + 1).factorial = (s - (m + 1) + 1) * (s - (m + 1)).factorial :=
            Nat.factorial_succ _
          have hf2 : (s - (m + 1) + 1 - k).factorial = (s - (m + 1) + 1 - k) * (s - (m + 1) - k).factorial := by
            have : s - (m + 1) + 1 - k = (s - (m + 1) - k) + 1 := by omega
            rw [this, Nat.factorial_succ]
          have hpos_f : 0 < k.factorial * (s - (m + 1) - k).factorial := by positivity
          have hmul : (s - (m + 1) + 1 - k) * Nat.choose (s - (m + 1) + 1) k *
              (k.factorial * (s - (m + 1) - k).factorial) =
              Nat.choose (s - (m + 1)) k * (s - (m + 1) + 1) *
              (k.factorial * (s - (m + 1) - k).factorial) := by
            calc _ = Nat.choose (s - (m + 1) + 1) k * k.factorial *
                      ((s - (m + 1) + 1 - k) * (s - (m + 1) - k).factorial) := by ring
              _ = Nat.choose (s - (m + 1) + 1) k * k.factorial * (s - (m + 1) + 1 - k).factorial := by
                    rw [← hf2]
              _ = (s - (m + 1) + 1).factorial := hc2
              _ = (s - (m + 1) + 1) * (s - (m + 1)).factorial := hf1
              _ = (s - (m + 1) + 1) * (Nat.choose (s - (m + 1)) k * k.factorial * (s - (m + 1) - k).factorial) := by
                    rw [← hc1]
              _ = _ := by ring
          exact Nat.eq_of_mul_eq_mul_right hpos_f hmul
        rw [← h1] at h4
        exact h4.symm
      have hrec_r : ((Nat.choose (s - (m + 1)) k : ℕ) : ℝ) * ((s - m : ℕ) : ℝ) =
          ((s - m - k : ℕ) : ℝ) * ((Nat.choose (s - m) k : ℕ) : ℝ) := by exact_mod_cast hrec
      have hsm_r : (0 : ℝ) < ((s - m : ℕ) : ℝ) := by exact_mod_cast hsm_pos
      have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      have hfrac_le : ((s - m - k : ℕ) : ℝ) / ((s - m : ℕ) : ℝ) ≤ 1 - (k : ℝ) / (s : ℝ) := by
        have h1 : ((s - m : ℕ) : ℝ) = (s : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        have h2 : ((s - m - k : ℕ) : ℝ) = (s : ℝ) - (m : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega), h1]
        rw [h2, div_le_iff₀ hsm_r, h1]
        have h3 : (1 - (k : ℝ) / (s : ℝ)) * ((s : ℝ) - (m : ℝ)) =
            (s : ℝ) - (m : ℝ) - (k : ℝ) + (k : ℝ) * (m : ℝ) / (s : ℝ) := by
          field_simp [ne_of_gt hs_r]; ring
        rw [h3]
        have : 0 ≤ (k : ℝ) * (m : ℝ) / (s : ℝ) := by positivity
        linarith
      have hchoose_pos : (0 : ℝ) < (Nat.choose s k : ℝ) := by exact_mod_cast Nat.choose_pos hks
      have hstep : ((Nat.choose (s - (m + 1)) k : ℕ) : ℝ) / ((Nat.choose s k : ℕ) : ℝ) =
          (((s - m - k : ℕ) : ℝ) / ((s - m : ℕ) : ℝ)) *
            (((Nat.choose (s - m) k : ℕ) : ℝ) / ((Nat.choose s k : ℕ) : ℝ)) := by
        have hdiv : ((Nat.choose (s - (m + 1)) k : ℕ) : ℝ) =
            (((s - m - k : ℕ) : ℝ) / ((s - m : ℕ) : ℝ)) * ((Nat.choose (s - m) k : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hsm_r)]; exact hrec_r
        rw [hdiv, mul_div_assoc]
      rw [hstep, pow_succ']
      exact mul_le_mul hfrac_le ih (by positivity) (by
        rw [sub_nonneg, div_le_one hs_r]; exact_mod_cast hks)

/-- Hypergeometric hitting lower bound on `Finset.powersetCard k U`: for `A ⊆ U` of size `h'`
and `1 ≤ k ≤ U.card`, the number of `k`-element subsets of `U` meeting `A` is at least
`(1/2) * min(1, h' * k / |U|) * (|U|.choose k)`. -/
lemma hypergeom_hitting_card_ge {α : Type*} [DecidableEq α]
    (U A : Finset α) (k : ℕ) (hAU : A ⊆ U) (hk : 1 ≤ k) (hks : k ≤ U.card) :
    (1 / 2 : ℝ) * min 1 ((A.card : ℝ) * (k : ℝ) / (U.card : ℝ)) * ((U.card.choose k : ℕ) : ℝ) ≤
      (((U.powersetCard k).filter (fun U' => (A ∩ U').Nonempty)).card : ℝ) := by
  have hs : 1 ≤ U.card := le_trans hk hks
  have hs_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hs
  have hchoose_pos : (0 : ℝ) < (U.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hks
  -- Complement of `{U' ∈ powersetCard k U : (A ∩ U').Nonempty}` is `(U \ A).powersetCard k`!
  have hcomp : ((U.powersetCard k).filter (fun U' => (A ∩ U').Nonempty)).card +
      ((U \ A).powersetCard k).card = (U.powersetCard k).card := by
    have hdisj : Disjoint ((U.powersetCard k).filter (fun U' => (A ∩ U').Nonempty))
        ((U \ A).powersetCard k) := by
      rw [Finset.disjoint_left]; intro U' h1 h2
      have hne := (Finset.mem_filter.mp h1).2
      have hsub := (Finset.mem_powersetCard.mp h2).1
      rcases hne with ⟨x, hx⟩
      have hx' := Finset.mem_inter.mp hx
      exact (Finset.mem_sdiff.mp (hsub hx'.2)).2 hx'.1
    have hunion : ((U.powersetCard k).filter (fun U' => (A ∩ U').Nonempty)) ∪
        ((U \ A).powersetCard k) = U.powersetCard k := by
      ext U'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro (⟨h1, _⟩ | ⟨hsub, hcard⟩)
        · exact h1
        · exact ⟨hsub.trans Finset.sdiff_subset, hcard⟩
      · rintro ⟨hsub, hcard⟩
        by_cases hne : (A ∩ U').Nonempty
        · exact Or.inl ⟨⟨hsub, hcard⟩, hne⟩
        · right; refine ⟨?_, hcard⟩
          intro x hxU'
          exact Finset.mem_sdiff.mpr ⟨hsub hxU', fun hxA => hne ⟨x, Finset.mem_inter.mpr ⟨hxA, hxU'⟩⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard_miss : ((U \ A).powersetCard k).card = (U.card - A.card).choose k := by
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hAU]
  have hcard_tot : (U.powersetCard k).card = U.card.choose k := Finset.card_powersetCard _ _
  have hhit_r : (((U.powersetCard k).filter (fun U' => (A ∩ U').Nonempty)).card : ℝ) =
      ((U.card.choose k : ℕ) : ℝ) - (((U.card - A.card).choose k : ℕ) : ℝ) := by
    rw [hcard_miss, hcard_tot] at hcomp
    have hcomp_r : (((U.powersetCard k).filter (fun U' => (A ∩ U').Nonempty)).card : ℝ) +
        (((U.card - A.card).choose k : ℕ) : ℝ) = ((U.card.choose k : ℕ) : ℝ) := by
      exact_mod_cast hcomp
    linarith
  rw [hhit_r]
  have h1 := choose_sub_div_choose_le (h := A.card) hs hks
  have h2 := one_sub_pow_ge_half_min (x := (k : ℝ) / (U.card : ℝ)) (by positivity)
    (by rw [div_le_one hs_pos]; exact_mod_cast hks) A.card
  have h3 : (1 / 2 : ℝ) * min 1 ((A.card : ℝ) * (k : ℝ) / (U.card : ℝ)) ≤
      1 - (((U.card - A.card).choose k : ℕ) : ℝ) / ((U.card.choose k : ℕ) : ℝ) := by
    rw [mul_div_assoc]; linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hchoose_pos)
  have h5 : (1 - (((U.card - A.card).choose k : ℕ) : ℝ) / ((U.card.choose k : ℕ) : ℝ)) *
      ((U.card.choose k : ℕ) : ℝ) =
      ((U.card.choose k : ℕ) : ℝ) - (((U.card - A.card).choose k : ℕ) : ℝ) := by
    field_simp [ne_of_gt hchoose_pos]
  linarith

end HeavyLinePruningAndHypergeom

section Lemma4Main

variable {p : ℕ}

/-- The five-term upper bound `B(s, L, h)` from eq. (20) of `main.tex`. -/
noncomputable def B_rich (s L h : ℝ) : ℝ :=
  s ^ 2 / h ^ 4 + s ^ ((3 : ℝ) / 2) / h ^ 2 +
    Real.sqrt L * s ^ ((3 : ℝ) / 2) / h ^ 3 + L * s / h ^ 3 + s / h

/-- Helper: given an orthogonal transformation `g : LieOrtho p`, extract the affine point
in `VO_4^-(p)` corresponding to any isotropic `v ∈ F_p^6` with `(g.toLinearEquiv v) 0 ≠ 0`. -/
noncomputable def lieAffChart [Fact p.Prime] (g : LieOrtho p) (v : F6 p) : F4 p :=
  let w := g.toLinearEquiv v
  let inv0 := (w 0)⁻¹
  ![-inv0 * w 1, -inv0 * w 2, -inv0 * w 3, inv0 * w 5]

lemma qEmbed_lieAffChart [Fact p.Prime] (hp4 : p % 4 = 3) (g : LieOrtho p) {v : F6 p}
    (hiso : L_form v v = 0) (ha : g.toLinearEquiv v 0 ≠ 0) :
    qEmbed (lieAffChart g v) = (g.toLinearEquiv v 0)⁻¹ • g.toLinearEquiv v := by
  set w := g.toLinearEquiv v
  have hLw : L_form w w = 0 := by rw [g.preserves, hiso]
  have h2 := two_ne_zero_zmod hp4
  have hQ_eq : Q (lieAffChart g v) = (w 0)⁻¹ * w 4 := by
    have hLw' : 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 5 ^ 2) - 2 * w 0 * w 4 = 0 := by
      simp only [L_form] at hLw; linear_combination hLw
    have hsum : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 5 ^ 2 = w 0 * w 4 := by
      have : 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 5 ^ 2 - w 0 * w 4) = 0 := by linear_combination hLw'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
    simp only [Q, lieAffChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hinv : w 0 * (w 0)⁻¹ = 1 := mul_inv_cancel₀ ha
    calc (-(w 0)⁻¹ * w 1) ^ 2 + (-(w 0)⁻¹ * w 2) ^ 2 + (-(w 0)⁻¹ * w 3) ^ 2 - ((w 0)⁻¹ * w 5) ^ 2
        = ((w 0)⁻¹) ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 5 ^ 2) := by ring
      _ = ((w 0)⁻¹) ^ 2 * (w 0 * w 4) := by rw [hsum]
      _ = (w 0)⁻¹ * w 4 := by linear_combination (w 0)⁻¹ * w 4 * hinv
  ext i; fin_cases i
  · simp only [qEmbed, lieAffChart, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    exact (inv_mul_cancel₀ ha).symm
  · simp [qEmbed, lieAffChart, w]
  · simp [qEmbed, lieAffChart, w]
  · simp [qEmbed, lieAffChart, w]
  · simp [qEmbed]; exact hQ_eq
  · simp [qEmbed, lieAffChart, w]

/-- Pullback of `C'` under `g : LieOrtho p` still satisfies `|C' ∩ Ũ| ≤ 6 L` by Lemma 1(a)! -/
lemma card_maxCompConic_inter_lieImage_le [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (g : LieOrtho p) (U : Finset (F4 p)) (hU_sub : U ⊆ VPrimeT N T)
    (U_tilde : Finset (F4 p))
    (hUt_sub : ∀ x ∈ U_tilde, ∃ u ∈ U, g.toLinearEquiv (qEmbed u) 0 ≠ 0 ∧ x = lieAffChart g (qEmbed u))
    {C C' : Finset (F4 p)} (hCC' : IsMaxCompConic C C') :
    (C' ∩ U_tilde).card ≤ 6 * T.card := by
  obtain ⟨W, hWdim, hWorth⟩ := maxCompConic_sub_orth_three_space hp4 hCC'
  let W_back : Submodule (ZMod p) (F6 p) := W.comap g.toLinearEquiv.toLinearMap
  have hWb_dim : Module.finrank (ZMod p) W_back = 3 := by
    have : W_back = W.map g.toLinearEquiv.symm.toLinearMap := by
      ext v; simp [W_back]
    rw [this, LinearEquiv.finrank_map_eq, hWdim]
  let Target := (VPrimeT N T).filter (fun u => ∀ w ∈ W_back, L_form (qEmbed u) w = 0)
  have hinj : (C' ∩ U_tilde).card ≤ Target.card := by
    have hpick : ∀ x ∈ C' ∩ U_tilde, ∃ u ∈ Target, g.toLinearEquiv (qEmbed u) 0 ≠ 0 ∧ x = lieAffChart g (qEmbed u) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxC', hxUt⟩
      obtain ⟨u, huU, hga, rfl⟩ := hUt_sub x hxUt
      refine ⟨u, Finset.mem_filter.mpr ⟨hU_sub huU, ?_⟩, hga, rfl⟩
      intro w hw
      have hgw : g.toLinearEquiv w ∈ W := hw
      have h1 := hWorth (lieAffChart g (qEmbed u)) hxC' (g.toLinearEquiv w) hgw
      rw [qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u) hga, L_form_smul_left, g.preserves] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hga)
    let f : F4 p → F4 p := fun x =>
      if h : x ∈ C' ∩ U_tilde then (hpick x h).choose else 0
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      have hx' : x ∈ C' ∩ U_tilde := Finset.mem_coe.mp hx
      simp only [f, dif_pos hx']
      exact (hpick x hx').choose_spec.1
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ C' ∩ U_tilde := Finset.mem_coe.mp hx₁
      have hx₂' : x₂ ∈ C' ∩ U_tilde := Finset.mem_coe.mp hx₂
      simp only [f, dif_pos hx₁', dif_pos hx₂'] at heq
      have h1 := (hpick x₁ hx₁').choose_spec.2.2
      have h2 := (hpick x₂ hx₂').choose_spec.2.2
      rw [h1, h2, heq]
  exact hinj.trans (subspace_three_bound hp4 N T hT W_back (by omega))

/-- Subcase 2B helper: if `V ⊆ F_p^6` is a 2-space with `L`-orthonormal basis `u, v`
(`L(u, u) = L(v, v) = λ ≠ 0`, `L(u, v) = 0`), then any `q ∈ F_{p^2}^6` of the form
`q = u' + i v'` with `u', v' ∈ V`, `L_Fp2(q, q) = 0`, and `q ≠ 0` is an `F_{p^2}`-multiple
of either `u + i v` or `u - i v`. -/
lemma nonreal_two_roots_in_V [Fact p.Prime] (hp4 : p % 4 = 3)
    {u v : F6 p} {lam : ZMod p} (hlam : lam ≠ 0)
    (hLu : L_form u u = lam) (hLv : L_form v v = lam) (hLuv : L_form u v = 0)
    {a b c d : ZMod p}
    (hiso : L_form_Fp2 (fun k => Fp2.ofBase (a * u k + b * v k) + Fp2.I * Fp2.ofBase (c * u k + d * v k))
      (fun k => Fp2.ofBase (a * u k + b * v k) + Fp2.I * Fp2.ofBase (c * u k + d * v k)) = 0)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (∃ z : Fp2 p, z ≠ 0 ∧ ∀ k,
        Fp2.ofBase (a * u k + b * v k) + Fp2.I * Fp2.ofBase (c * u k + d * v k) =
        z * (Fp2.ofBase (u k) + Fp2.I * Fp2.ofBase (v k))) ∨
    (∃ z : Fp2 p, z ≠ 0 ∧ ∀ k,
        Fp2.ofBase (a * u k + b * v k) + Fp2.I * Fp2.ofBase (c * u k + d * v k) =
        z * (Fp2.ofBase (u k) - Fp2.I * Fp2.ofBase (v k))) := by
  let α : Fp2 p := ⟨a, c⟩
  let β : Fp2 p := ⟨b, d⟩
  have hrep : ∀ k, Fp2.ofBase (a * u k + b * v k) + Fp2.I * Fp2.ofBase (c * u k + d * v k) =
      α * Fp2.ofBase (u k) + β * Fp2.ofBase (v k) := by
    intro k; ext <;> simp [α, β] <;> ring
  have hL_eval : L_form_Fp2 (fun k => α * Fp2.ofBase (u k) + β * Fp2.ofBase (v k))
      (fun k => α * Fp2.ofBase (u k) + β * Fp2.ofBase (v k)) =
      Fp2.ofBase lam * (α ^ 2 + β ^ 2) := by
    have hL_re : ∀ x y : F6 p, L_form_Fp2 (fun k => Fp2.ofBase (x k)) (fun k => Fp2.ofBase (y k)) =
        Fp2.ofBase (L_form x y) := by
      intro x y
      ext
      · simp only [L_form_Fp2, L_form, Fp2.ofBase_re, Fp2.sub_re, Fp2.add_re, Fp2.mul_re,
          Fp2.ofBase_im, mul_zero, sub_zero, zero_mul]
        have h2re : (2 : Fp2 p).re = 2 := by
          have : (2 : Fp2 p) = 1 + 1 := by ring
          rw [this]; simp; ring
        have h2im : (2 : Fp2 p).im = 0 := by
          have : (2 : Fp2 p) = 1 + 1 := by ring
          rw [this]; simp
        rw [h2re, h2im]; ring
      · simp only [L_form_Fp2, L_form, Fp2.ofBase_im, Fp2.sub_im, Fp2.add_im, Fp2.mul_im,
          Fp2.ofBase_re, mul_zero, zero_mul, add_zero, sub_zero]
        have h2im : (2 : Fp2 p).im = 0 := by
          have : (2 : Fp2 p) = 1 + 1 := by ring
          rw [this]; simp
        rw [h2im]; ring
    have hexp : L_form_Fp2 (fun k => α * Fp2.ofBase (u k) + β * Fp2.ofBase (v k))
        (fun k => α * Fp2.ofBase (u k) + β * Fp2.ofBase (v k)) =
        α ^ 2 * L_form_Fp2 (fun k => Fp2.ofBase (u k)) (fun k => Fp2.ofBase (u k)) +
        2 * α * β * L_form_Fp2 (fun k => Fp2.ofBase (u k)) (fun k => Fp2.ofBase (v k)) +
        β ^ 2 * L_form_Fp2 (fun k => Fp2.ofBase (v k)) (fun k => Fp2.ofBase (v k)) := by
      simp only [L_form_Fp2]; ring
    rw [hexp, hL_re u u, hL_re u v, hL_re v v, hLu, hLuv, hLv, Fp2.ofBase_zero]; ring
  have hαβ_eq : α ^ 2 + β ^ 2 = 0 := by
    have h0 : Fp2.ofBase lam * (α ^ 2 + β ^ 2) = 0 := by
      rw [← hL_eval]
      have hfun : (fun k => α * Fp2.ofBase (u k) + β * Fp2.ofBase (v k)) =
          (fun k => Fp2.ofBase (a * u k + b * v k) + Fp2.I * Fp2.ofBase (c * u k + d * v k)) :=
        funext fun k => (hrep k).symm
      rw [hfun]; exact hiso
    have hlam_ne : Fp2.ofBase lam ≠ 0 := fun h =>
      hlam (Fp2.ofBase_inj (h.trans Fp2.ofBase_zero.symm))
    exact (Fp2.mul_eq_zero_of_mod_four hp4 h0).resolve_left hlam_ne
  have hfac : (β - Fp2.I * α) * (β + Fp2.I * α) = 0 := by
    have hI2 : Fp2.I * Fp2.I = (-1 : Fp2 p) := by ext <;> simp
    calc (β - Fp2.I * α) * (β + Fp2.I * α) = β ^ 2 - (Fp2.I * Fp2.I) * α ^ 2 := by ring
      _ = α ^ 2 + β ^ 2 := by rw [hI2]; ring
      _ = 0 := hαβ_eq
  have hα_ne : α ≠ 0 := by
    intro hα0
    rw [hα0, zero_pow (by norm_num), zero_add] at hαβ_eq
    have hβ0 : β = 0 := by
      rcases Fp2.mul_eq_zero_of_mod_four hp4 (by simpa [sq] using hαβ_eq) with h | h <;> exact h
    have ha0 : a = 0 := congrArg Fp2.re hα0
    have hc0 : c = 0 := congrArg Fp2.im hα0
    have hb0 : b = 0 := congrArg Fp2.re hβ0
    have hd0 : d = 0 := congrArg Fp2.im hβ0
    rcases hne with h | h | h | h <;> exact h (by assumption)
  rcases Fp2.mul_eq_zero_of_mod_four hp4 hfac with h1 | h2
  · left
    have hβ : β = Fp2.I * α := sub_eq_zero.mp h1
    refine ⟨α, hα_ne, fun k => ?_⟩
    rw [hrep k, hβ]; ring
  · right
    have hβ : β = -Fp2.I * α := by linear_combination h2
    refine ⟨α, hα_ne, fun k => ?_⟩
    rw [hrep k, hβ]; ring

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s P (fun _ => (1 : ℕ))
  simpa using h

private lemma B_rich_terms_nn {s L h : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (hh : 0 < h) :
    0 ≤ s ^ 2 / h ^ 4 ∧
    0 ≤ s ^ ((3 : ℝ) / 2) / h ^ 2 ∧
    0 ≤ Real.sqrt L * s ^ ((3 : ℝ) / 2) / h ^ 3 ∧
    0 ≤ L * s / h ^ 3 ∧
    0 ≤ s / h :=
  ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩

private lemma card_QL_avoid_ge [Fact p.Prime] (hp4 : p % 4 = 3)
    {v : F6 p} (hv0 : v ≠ 0) (hviso : L_form v v = 0) :
    let QL := Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0)
    (2 : ℝ) / 3 * (QL.card : ℝ) ≤ ((QL.filter (fun q => L_form q v ≠ 0)).card : ℝ) := by
  intro QL
  have hQL_card : QL.card = (p - 1) * ((p + 1) * (p ^ 3 + 1)) := by
    rw [← card_lie_isotropic_nonzero hp4]
  have hp3 : 3 ≤ p := by
    have hpr := (Fact.out : Nat.Prime p).two_le
    omega
  have htan : (QL.filter (fun q => L_form q v = 0)).card = (p - 1) * (1 + p * (p ^ 2 + 1)) := by
    have heq : QL.filter (fun q => L_form q v = 0) =
        Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0 ∧ L_form q v = 0) := by
      ext q; simp only [QL, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    rw [heq, card_lie_tangent_cone hp4 hv0 hviso]
  have hsum := card_filter_add_card_filter_not QL (fun q => L_form q v = 0)
  have hsum_nat : (p - 1) * (1 + p * (p ^ 2 + 1)) + (QL.filter (fun q => L_form q v ≠ 0)).card =
      (p - 1) * ((p + 1) * (p ^ 3 + 1)) := by
    have h1 : (QL.filter (fun q => L_form q v = 0)).card = (p - 1) * (1 + p * (p ^ 2 + 1)) := htan
    have h2 : (QL.filter (fun q => ¬ L_form q v = 0)).card = (QL.filter (fun q => L_form q v ≠ 0)).card := rfl
    omega
  have hcomp_r : ((QL.filter (fun q => L_form q v ≠ 0)).card : ℝ) =
      ((p - 1 : ℕ) : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) ^ 3 + 1) - (1 + (p : ℝ) * ((p : ℝ) ^ 2 + 1))) := by
    have hsum_r : (((p - 1) * (1 + p * (p ^ 2 + 1)) : ℕ) : ℝ) +
        ((QL.filter (fun q => L_form q v ≠ 0)).card : ℝ) =
        (((p - 1) * ((p + 1) * (p ^ 3 + 1)) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    push_cast at hsum_r; linarith
  rw [hcomp_r, hQL_card]
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hpm1 : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpoly : (2 : ℝ) / 3 * (((p : ℝ) + 1) * ((p : ℝ) ^ 3 + 1)) ≤
      ((p : ℝ) + 1) * ((p : ℝ) ^ 3 + 1) - (1 + (p : ℝ) * ((p : ℝ) ^ 2 + 1)) := by
    nlinarith [sq_nonneg ((p : ℝ) - 3), sq_nonneg (p : ℝ)]
  push_cast
  calc (2 : ℝ) / 3 * (((p - 1 : ℕ) : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) ^ 3 + 1)))
      = ((p - 1 : ℕ) : ℝ) * ((2 : ℝ) / 3 * (((p : ℝ) + 1) * ((p : ℝ) ^ 3 + 1))) := by ring
    _ ≤ ((p - 1 : ℕ) : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) ^ 3 + 1) - (1 + (p : ℝ) * ((p : ℝ) ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_left hpoly hpm1

set_option maxHeartbeats 8000000 in
/-- Lemma 4 (`rudnev_lie_klein_rich_pencils`):
Let `U ⊆ V'_T` have size `1 ≤ s ≤ p^2`. There exist explicit absolute constants
`C_0 ≥ 2` and `c_0 > 0` (depending only on `C_Z, C_1, C_R, c_R`) such that for every integer
`3 ≤ h ≤ 3 |T|`, whenever `C_0 B_rich(s, |T|, h) < c_0 p^2`, the number of `h`-rich pencils
`P_h(U)` satisfies `P_h(U) ≤ C_0 B_rich(s, |T|, h)`. -/
theorem rudnev_lie_klein_rich_pencils [Fact p.Prime] (hp4 : p % 4 = 3)
    (N : AnisotropicCubic p) (T : Finset (ZMod p)) (hT : T.Nonempty)
    (hz18 : ZahlThm18 p) (hz32 : ZahlLem32 p) (hrud : RudnevThm1 p)
    (U : Finset (F4 p)) (hU_sub : U ⊆ VPrimeT N T)
    (hU_pos : 1 ≤ U.card) (hU_p2 : U.card ≤ p ^ 2)
    (h : ℕ) (hh_lo : 3 ≤ h) (hh_hi : h ≤ 3 * T.card) :
    let C_0 : ℝ := max 2 (max (64 * hrud.C_R * hz18.C_Z)
      (max (600 * hrud.C_R ^ 2)
        (max (20000 * hrud.C_R * (hz18.C_Z + hz32.C_1 ^ 2 + 1))
             (3000 * hrud.C_R))))
    let c_0 : ℝ := hrud.c_R / 2
    C_0 * B_rich (U.card : ℝ) (T.card : ℝ) (h : ℝ) < c_0 * (p : ℝ) ^ 2 →
    ((Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card)).card : ℝ) ≤
      C_0 * B_rich (U.card : ℝ) (T.card : ℝ) (h : ℝ) := by
  intro C_0 c_0 hsmall
  set s := U.card
  set L := T.card
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hU_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hT
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hCR : 1 ≤ hrud.C_R := hrud.hCR_ge
  have hCZ : 0 < hz18.C_Z := hz18.hCZ_pos
  have hC1 : 1 ≤ hz32.C_1 := hz32.hC1_ge
  have hC0_ge2 : 2 ≤ C_0 := le_max_left _ _
  have hB_nn : 0 ≤ B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by unfold B_rich; positivity
  -- Trivial case: `h > s` ⇒ `P_h(U) = 0`.
  by_cases hhs : s < h
  · have hempty : Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card) = ∅ := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, hle⟩
      have : (P ∩ U).card ≤ s := Finset.card_le_card Finset.inter_subset_right
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) hB_nn
  push Not at hhs
  have hB_terms := B_rich_terms_nn (le_of_lt hs_pos) (le_of_lt hL_pos) hh_pos
  have hB_ge_sh : (s : ℝ) / (h : ℝ) ≤ B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by
    unfold B_rich; linarith [hB_terms.1, hB_terms.2.1, hB_terms.2.2.1, hB_terms.2.2.2.1]
  have hB_ge_s2h4 : (s : ℝ) ^ 2 / (h : ℝ) ^ 4 ≤ B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by
    unfold B_rich; linarith [hB_terms.2.1, hB_terms.2.2.1, hB_terms.2.2.2.1, hB_terms.2.2.2.2]
  have hB_ge_s32h2 : (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2 ≤ B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by
    unfold B_rich; linarith [hB_terms.1, hB_terms.2.2.1, hB_terms.2.2.2.1, hB_terms.2.2.2.2]
  have hB_ge1 : 1 ≤ B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by
    have hsh : (1 : ℝ) ≤ (s : ℝ) / (h : ℝ) := (one_le_div hh_pos).mpr (by exact_mod_cast hhs)
    linarith
  -- Small-`h` branch: if `(h : ℝ) ≤ 32 * C_R`, apply `ZahlThm18` directly!
  by_cases hsmall_h : (h : ℝ) ≤ 32 * hrud.C_R
  · have hz := hz18.rich_pencils_le U h hU_p2 hh_lo
    have hdiv : ((s : ℝ) / (h : ℝ)) ^ ((3 : ℝ) / 2) =
        ((s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) * Real.sqrt (h : ℝ) := by
      rw [Real.div_rpow (le_of_lt hs_pos) (le_of_lt hh_pos)]
      have hpow : (h : ℝ) ^ ((3 : ℝ) / 2) = (h : ℝ) * Real.sqrt (h : ℝ) := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hh_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [hpow]
      have hsqh : Real.sqrt (h : ℝ) ≠ 0 := by positivity
      have hsq : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) := Real.mul_self_sqrt (le_of_lt hh_pos)
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination -(s : ℝ) ^ ((3 : ℝ) / 2) * (h : ℝ) * hsq
    have hsqrt_le : Real.sqrt (h : ℝ) ≤ 32 * hrud.C_R := by
      have h1 : Real.sqrt (h : ℝ) ≤ (h : ℝ) := by
        have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
        nlinarith [Real.sq_sqrt (le_of_lt hh_pos), Real.sqrt_nonneg (h : ℝ)]
      linarith
    have hC0_ge : 64 * hrud.C_R * hz18.C_Z ≤ C_0 :=
      (le_max_left _ _).trans (le_max_right _ _)
    calc ((Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card)).card : ℝ)
        ≤ hz18.C_Z * ((s : ℝ) / (h : ℝ)) ^ ((3 : ℝ) / 2) := hz
      _ = hz18.C_Z * Real.sqrt (h : ℝ) * ((s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) := by rw [hdiv]; ring
      _ ≤ (hz18.C_Z * (32 * hrud.C_R)) * ((s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hB_terms.2.1
          exact mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hCZ)
      _ ≤ C_0 * B_rich (s : ℝ) (L : ℝ) (h : ℝ) :=
          mul_le_mul (by linarith) hB_ge_s32h2 hB_terms.2.1 (by linarith)
  -- Main regime: `h > 32 * C_R ≥ 32`.
  push Not at hsmall_h
  -- Partition `h`-rich pencils into parallel (`≤ s/h`) and finite (`M`).
  let RichAll := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ h ≤ (P ∩ U).card)
  let RichPar := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ ¬ IsFinitePencil P ∧ h ≤ (P ∩ U).card)
  let RichFin := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ IsFinitePencil P ∧ h ≤ (P ∩ U).card)
  have hpart_le : RichAll.card ≤ RichFin.card + RichPar.card := by
    have hsub : RichAll ⊆ RichFin ∪ RichPar := by
      intro P hP
      have h' := (Finset.mem_filter.mp hP).2
      by_cases hf : IsFinitePencil P
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, hf, h'.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, hf, h'.2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hPar_le : (RichPar.card : ℝ) ≤ (s : ℝ) / (h : ℝ) :=
    card_parallel_rich_pencils_le hp4 U h (by omega)
  -- Truncation bootstrap: choose `P_sub ⊆ RichFin` of size `M' = min(M, ⌊c_R p^2⌋₊)`.
  let cap := Nat.floor (hrud.c_R * (p : ℝ) ^ 2)
  let M := RichFin.card
  let M' := min M cap
  obtain ⟨P_sub, hPsub_sub, hPsub_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left M cap)
  have hM'_le_cap : (M' : ℝ) ≤ hrud.c_R * (p : ℝ) ^ 2 := by
    have h1 : (M' : ℝ) ≤ (cap : ℝ) := by exact_mod_cast Nat.min_le_right M cap
    exact h1.trans (Nat.floor_le (by have := hrud.hcR_pos; positivity))
  -- It suffices to prove `(M' : ℝ) ≤ (1 / 2) * C_0 * B_rich s L h`!
  suffices hM'_bound : (M' : ℝ) ≤ (1 / 2) * C_0 * B_rich (s : ℝ) (L : ℝ) (h : ℝ) by
    have hM_eq : M = M' := by
      -- Since `C_0 * B < c_0 p^2` and `C_0 * B ≥ 2`, `c_0 p^2 > 2`, so `cap > c_0 p^2 > M'`, forcing `M < cap`!
      have hc0_gt2 : 2 < c_0 * (p : ℝ) ^ 2 := by linarith [show 2 ≤ C_0 * B_rich (s : ℝ) (L : ℝ) (h : ℝ) by nlinarith]
      have hcap_gt : c_0 * (p : ℝ) ^ 2 < (cap : ℝ) := by
        have hfl := Nat.sub_one_lt_floor (hrud.c_R * (p : ℝ) ^ 2)
        have h2c0 : hrud.c_R * (p : ℝ) ^ 2 = 2 * (c_0 * (p : ℝ) ^ 2) := by simp only [c_0]; ring
        linarith
      have hM'_lt_cap : M' < cap := by
        have : (M' : ℝ) < (cap : ℝ) := by linarith
        exact_mod_cast this
      exact (min_eq_left_of_lt (by omega : M < cap)).symm
    have hAll_r : (RichAll.card : ℝ) ≤ (M : ℝ) + (RichPar.card : ℝ) := by exact_mod_cast hpart_le
    rw [hM_eq] at hAll_r
    have h1 : (RichPar.card : ℝ) ≤ B_rich (s : ℝ) (L : ℝ) (h : ℝ) := hPar_le.trans hB_ge_sh
    have h2 : B_rich (s : ℝ) (L : ℝ) (h : ℝ) ≤ (1 / 2) * C_0 * B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by
      nlinarith [hC0_ge2, hB_nn]
    linarith
  -- If `M' < max(4 s / h, 96 C_R s / h^2)`, then `M' ≤ 4 s / h ≤ (1/2) C_0 B`!
  by_cases hM'_small : (M' : ℝ) < max (4 * (s : ℝ) / (h : ℝ)) (96 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2)
  · have h96 : 96 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 ≤ 3 * (s : ℝ) / (h : ℝ) := by
      have : 96 * hrud.C_R ≤ 3 * (h : ℝ) := by linarith
      rw [div_le_div_iff₀ (pow_pos hh_pos 2) hh_pos]
      have hsh_pos : 0 < (s : ℝ) * (h : ℝ) := mul_pos hs_pos hh_pos
      nlinarith
    have hle4 : (M' : ℝ) ≤ 4 * (s : ℝ) / (h : ℝ) := by
      have : max (4 * (s : ℝ) / (h : ℝ)) (96 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2) ≤ 4 * (s : ℝ) / (h : ℝ) :=
        max_le le_rfl (by
          have h1 : 3 * (s : ℝ) / (h : ℝ) ≤ 4 * (s : ℝ) / (h : ℝ) := by
            rw [div_le_div_iff₀ hh_pos hh_pos]; nlinarith
          exact h96.trans h1)
      linarith
    have hC0_big : 3000 * hrud.C_R ≤ C_0 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h4 : (4 : ℝ) ≤ (1 / 2) * C_0 := by linarith
    calc (M' : ℝ) ≤ 4 * ((s : ℝ) / (h : ℝ)) := by rw [← mul_div_assoc]; exact hle4
      _ ≤ ((1 / 2) * C_0) * B_rich (s : ℝ) (L : ℝ) (h : ℝ) :=
          mul_le_mul h4 hB_ge_sh hB_terms.2.2.2.2 (by linarith)
      _ = (1 / 2) * C_0 * B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by ring
  push Not at hM'_small
  have hM'_ge_4sh : 4 * (s : ℝ) / (h : ℝ) ≤ (M' : ℝ) := (le_max_left _ _).trans hM'_small
  have hM'_ge_96 : 96 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 ≤ (M' : ℝ) := (le_max_right _ _).trans hM'_small
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := lt_of_lt_of_le (by positivity) hM'_ge_4sh
  -- Set `K_0 = h^2 M' / (32 C_R s) ≥ 3`.
  let K_0 : ℝ := (h : ℝ) ^ 2 * (M' : ℝ) / (32 * hrud.C_R * (s : ℝ))
  have hK0_ge3 : 3 ≤ K_0 := by
    simp only [K_0]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hM'_ge_96 (by positivity : (0 : ℝ) ≤ (h : ℝ) ^ 2)
    rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hh_pos 2))] at h1
    linarith
  have hK0_pos : 0 < K_0 := by linarith
  -- Map `P_sub` injectively to finite points `P_pts ⊆ F_{p^2}^3` via `finite_pencil_point`!
  have hpt_ex : ∀ P ∈ P_sub, ∃! w : P3Pt p, ∀ u : F4 p, u ∈ P ↔ ∃ lam : Fp2 p, heisenbergLine u lam = w := by
    intro P hP
    have h1 := (Finset.mem_filter.mp (hPsub_sub hP)).2
    exact finite_pencil_point hp4 h1.1 h1.2.1
  let ptOf : Finset (F4 p) → P3Pt p := fun P =>
    if h : P ∈ P_sub then (hpt_ex P h).choose else 0
  let P_pts : Finset (P3Pt p) := P_sub.image ptOf
  have hptOf_inj : Set.InjOn ptOf (P_sub : Set (Finset (F4 p))) := by
    intro P₁ hP₁ P₂ hP₂ heq
    have h1' : P₁ ∈ P_sub := Finset.mem_coe.mp hP₁
    have h2' : P₂ ∈ P_sub := Finset.mem_coe.mp hP₂
    simp only [ptOf, dif_pos h1', dif_pos h2'] at heq
    have h1 := (hpt_ex P₁ h1').choose_spec.1
    have h2 := (hpt_ex P₂ h2').choose_spec.1
    ext u; rw [h1 u, h2 u, heq]
  have hPpts_card : P_pts.card = M' := by
    rw [Finset.card_image_of_injOn hptOf_inj, hPsub_card]
  have hPpts_rich : ∀ w ∈ P_pts, h ≤ (U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = w)).card := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨P, hP, rfl⟩
    simp only [ptOf, dif_pos hP]
    have h1 := (hpt_ex P hP).choose_spec.1
    have hrich := (Finset.mem_filter.mp (hPsub_sub hP)).2.2.2
    have heq : U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = (hpt_ex P hP).choose) = P ∩ U := by
      ext u; simp only [Finset.mem_filter, Finset.mem_inter, h1 u, and_comm]
    rw [heq]; exact hrich
  -- Iteratively prune heavy lines (`|L ∩ P_curr| > K_0`) from `P_pts`!
  obtain ⟨P_rem, r, L_line, S_pruned, hPrem_sub, hS_sub, hL_aff, hS_L, hS_gt, hdisj_rem, hdisj_S,
    hL_distinct, hdecomp_card, hrem_le⟩ := heavy_line_pruning P_pts hK0_pos
  have hr_bound : (r : ℝ) < 32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 := by
    have hsum_gt : (r : ℝ) * K_0 ≤ (∑ j : Fin r, ((S_pruned j).card : ℝ)) := by
      calc (r : ℝ) * K_0 = ∑ _j : Fin r, K_0 := by simp
        _ ≤ ∑ j : Fin r, ((S_pruned j).card : ℝ) := Finset.sum_le_sum fun j _ => le_of_lt (hS_gt j)
    have hsum_le : (∑ j : Fin r, ((S_pruned j).card : ℝ)) ≤ (M' : ℝ) := by
      have : ∑ j : Fin r, (S_pruned j).card ≤ M' := by omega
      exact_mod_cast this
    by_cases hr0 : r = 0
    · rw [hr0, Nat.cast_zero]; positivity
    · have hsum_strict : (r : ℝ) * K_0 < (∑ j : Fin r, ((S_pruned j).card : ℝ)) := by
        have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩
        calc (r : ℝ) * K_0 = ∑ _j : Fin r, K_0 := by simp
          _ < ∑ j : Fin r, ((S_pruned j).card : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne fun j _ => hS_gt j
      have hlt : (r : ℝ) * K_0 < (M' : ℝ) := lt_of_lt_of_le hsum_strict hsum_le
      have hdiv : (M' : ℝ) / K_0 = 32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 := by
        simp only [K_0]; field_simp [ne_of_gt hh_pos, ne_of_gt hM'_pos, ne_of_gt hs_pos,
          show hrud.C_R ≠ 0 by linarith]
      rw [← hdiv, lt_div_iff₀ hK0_pos]; exact hlt
  have hr_lt_sh : (r : ℝ) < (s : ℝ) / (h : ℝ) := by
    have : 32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 < (s : ℝ) / (h : ℝ) := by
      rw [div_lt_div_iff₀ (pow_pos hh_pos 2) hh_pos]
      have hsh_pos : 0 < (s : ℝ) * (h : ℝ) := mul_pos hs_pos hh_pos
      nlinarith
    exact lt_trans hr_bound this
  -- Split into Case 1 (`|P_rem| ≥ M' / 2`) vs Case 2 (`∑ |S_j| ≥ M' / 2`).
  by_cases hcase1 : (M' : ℝ) / 2 ≤ (P_rem.card : ℝ)
  · -- **Case 1:** Cauchy–Schwarz + Lemma 2 (`hermitian_null_polarity`) + `RudnevThm1`!
    let d_u (u : F4 p) : ℕ := (P_rem.filter (fun w => ∃ lam : Fp2 p, heisenbergLine u lam = w)).card
    let I_cnt : ℕ := ∑ u ∈ U, d_u u
    have hI_ge : (h : ℝ) * (P_rem.card : ℝ) ≤ (I_cnt : ℝ) := by
      have hswap : I_cnt = ∑ w ∈ P_rem, (U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = w)).card := by
        simp only [I_cnt, d_u, Finset.card_filter]
        exact Finset.sum_comm
      have hnat : P_rem.card * h ≤ I_cnt := by
        rw [hswap]
        calc P_rem.card * h = ∑ _w ∈ P_rem, h := by simp
          _ ≤ ∑ w ∈ P_rem, (U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = w)).card :=
              Finset.sum_le_sum fun w hw => hPpts_rich w (hPrem_sub hw)
      have : (P_rem.card : ℝ) * (h : ℝ) ≤ (I_cnt : ℝ) := by exact_mod_cast hnat
      linarith
    have hI_ge_2s : 2 * (s : ℝ) ≤ (I_cnt : ℝ) := by
      have h1 : (h : ℝ) * ((M' : ℝ) / 2) ≤ (I_cnt : ℝ) := by nlinarith
      have h2 : 4 * (s : ℝ) ≤ (h : ℝ) * (M' : ℝ) := by
        have := mul_le_mul_of_nonneg_left hM'_ge_4sh (le_of_lt hh_pos)
        rw [mul_div_cancel₀ _ (ne_of_gt hh_pos)] at this; linarith
      linarith
    -- Cauchy–Schwarz: `∑_{u ∈ U} d_u (d_u - 1) ≥ I^2 / s - I ≥ I^2 / (2 s) ≥ h^2 (M')^2 / (8 s)`.
    have hcs_pairs : (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (8 * (s : ℝ)) ≤
        ∑ u ∈ U, (d_u u : ℝ) * ((d_u u : ℝ) - 1) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun u => (d_u u : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsum_d : (∑ u ∈ U, (d_u u : ℝ)) = (I_cnt : ℝ) := by simp [I_cnt]
      rw [hsum_d] at hcs
      have hsq_ge : (I_cnt : ℝ) ^ 2 / (s : ℝ) ≤ ∑ u ∈ U, (d_u u : ℝ) ^ 2 := by
        rw [div_le_iff₀ hs_pos]; linarith
      have hdiff : ∑ u ∈ U, (d_u u : ℝ) * ((d_u u : ℝ) - 1) =
          (∑ u ∈ U, (d_u u : ℝ) ^ 2) - (I_cnt : ℝ) := by
        rw [← hsum_d, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hI2 : (I_cnt : ℝ) ^ 2 / (2 * (s : ℝ)) ≤ (I_cnt : ℝ) ^ 2 / (s : ℝ) - (I_cnt : ℝ) := by
        have h1 : (I_cnt : ℝ) ≤ (I_cnt : ℝ) ^ 2 / (2 * (s : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        have h2 : (I_cnt : ℝ) ^ 2 / (s : ℝ) = 2 * ((I_cnt : ℝ) ^ 2 / (2 * (s : ℝ))) := by ring
        linarith
      have hI_hm : (h : ℝ) * (M' : ℝ) / 2 ≤ (I_cnt : ℝ) := by nlinarith
      have hI_sq : (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / 4 ≤ (I_cnt : ℝ) ^ 2 := by
        have h1 : ((h : ℝ) * (M' : ℝ) / 2) ^ 2 ≤ (I_cnt : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hI_hm 2
        linarith
      have hfinal : (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (8 * (s : ℝ)) ≤ (I_cnt : ℝ) ^ 2 / (2 * (s : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    -- Every ordered pair `(w₁, w₂)` of distinct points of `P_rem` on `ℓ_u` gives a distinct
    -- incidence `(w₁, polarPlaneFinset w₂)` by Lemma 2 (`hermitian_null_polarity`)!
    let Q_pl : Finset (Finset (P3Pt p)) := P_rem.image polarPlaneFinset
    have hQ_card : Q_pl.card = P_rem.card :=
      Finset.card_image_of_injOn (fun _ _ _ _ h => polarPlaneFinset_inj h)
    have hinc_ge : (∑ u ∈ U, d_u u * (d_u u - 1)) ≤
        ((P_rem ×ˢ Q_pl).filter (fun wPl => wPl.1 ∈ wPl.2)).card := by
      -- Map `(u, (w₁, w₂))` (`w₁ ≠ w₂`, both on `ℓ_u`) injectively to `(w₁, polarPlaneFinset w₂)`!
      let Off (u : F4 p) := ((P_rem.filter (fun w => ∃ lam : Fp2 p, heisenbergLine u lam = w)) ×ˢ
        (P_rem.filter (fun w => ∃ lam : Fp2 p, heisenbergLine u lam = w))).filter (fun ww => ww.1 ≠ ww.2)
      have hOff_card : ∀ u, (Off u).card = d_u u * (d_u u - 1) := by
        intro u
        let A := P_rem.filter (fun w => ∃ lam : Fp2 p, heisenbergLine u lam = w)
        have hdiag : ((A ×ˢ A).filter (fun ww => ww.1 = ww.2)).card = A.card := by
          refine Finset.card_bij (fun ww _ => ww.1) ?_ ?_ ?_
          · intro ww hww; exact (Finset.mem_product.mp (Finset.mem_filter.mp hww).1).1
          · intro ww₁ h₁ ww₂ h₂ heq
            exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.symm.trans (heq.trans (Finset.mem_filter.mp h₂).2))
          · intro w hw
            exact ⟨(w, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hw⟩, rfl⟩, rfl⟩
        have hsum := card_filter_add_card_filter_not (A ×ˢ A) (fun ww => ww.1 = ww.2)
        rw [hdiag, Finset.card_product] at hsum
        change ((A ×ˢ A).filter (fun ww => ww.1 ≠ ww.2)).card = A.card * (A.card - 1)
        cases hA : A.card with
        | zero => rw [hA] at hsum; simp at hsum ⊢; omega
        | succ m => rw [hA] at hsum; simp only [Nat.add_sub_cancel]; nlinarith
      have hdisj_Off : Set.PairwiseDisjoint (U : Set (F4 p)) Off := by
        intro u₁ _ u₂ _ hne
        change Disjoint (Off u₁) (Off u₂)
        rw [Finset.disjoint_left]; intro ⟨w₁, w₂⟩ h1 h2
        have hwne : w₁ ≠ w₂ := (Finset.mem_filter.mp h1).2
        have hm1 := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
        have hm2 := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
        obtain ⟨l1, hl1⟩ := (Finset.mem_filter.mp hm1.1).2
        obtain ⟨l2, hl2⟩ := (Finset.mem_filter.mp hm1.2).2
        obtain ⟨μ1, hμ1⟩ := (Finset.mem_filter.mp hm2.1).2
        obtain ⟨μ2, hμ2⟩ := (Finset.mem_filter.mp hm2.2).2
        have heq_lam := heisenbergLine_inter_unique hp4 hne (hl1.trans hμ1.symm) (hl2.trans hμ2.symm)
        exact hwne (hl1.symm.trans (by rw [heq_lam]; exact hl2))
      calc ∑ u ∈ U, d_u u * (d_u u - 1)
          = ∑ u ∈ U, (Off u).card := Finset.sum_congr rfl fun u _ => (hOff_card u).symm
        _ = (U.biUnion Off).card := (Finset.card_biUnion hdisj_Off).symm
        _ ≤ ((P_rem ×ˢ Q_pl).filter (fun wPl => wPl.1 ∈ wPl.2)).card := by
            refine Finset.card_le_card_of_injOn (fun ww => (ww.1, polarPlaneFinset ww.2)) ?_ ?_
            · intro ⟨w₁, w₂⟩ hww
              rcases Finset.mem_biUnion.mp hww with ⟨u, _, hu⟩
              have hm := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
              have h1 := Finset.mem_filter.mp hm.1
              have h2 := Finset.mem_filter.mp hm.2
              obtain ⟨l1, hl1⟩ := h1.2
              obtain ⟨l2, hl2⟩ := h2.2
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1, Finset.mem_image_of_mem _ h2.1⟩, ?_⟩
              simp only [Prod.fst, Prod.snd, polarPlaneFinset, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only at hl1 hl2
              rw [← hl1, ← hl2]
              exact hermitian_null_polarity.2.2 u l1 l2
            · intro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext heq.1 (polarPlaneFinset_inj heq.2)
    -- Apply `RudnevThm1` with `K = Nat.floor K_0 + 1 ≤ 2 K_0`!
    let K := Nat.floor K_0 + 1
    have hK_le : (K : ℝ) ≤ 2 * K_0 := by
      have hfl : (Nat.floor K_0 : ℝ) ≤ K_0 := Nat.floor_le (le_of_lt hK0_pos)
      simp only [K, Nat.cast_add, Nat.cast_one]; linarith
    have hPrem_le_M' : (P_rem.card : ℝ) ≤ (M' : ℝ) := by
      have : P_rem.card ≤ M' := by omega
      exact_mod_cast this
    have hrud_app := hrud.incidences_le P_rem Q_pl K
      (fun Pl hPl => by rcases Finset.mem_image.mp hPl with ⟨w, _, rfl⟩; exact polarPlaneFinset_isAffinePlane w)
      (by omega)
      (hPrem_le_M'.trans hM'_le_cap)
      (fun ell hell => by
        have hle := hrem_le ell hell
        have hlt : K_0 < (K : ℝ) := by
          simp only [K, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one K_0
        have : ((ell ∩ P_rem).card : ℝ) < (K : ℝ) := lt_of_le_of_lt hle hlt
        exact_mod_cast this)
    rw [hQ_card] at hrud_app
    have hinc_ge_r : (∑ u ∈ U, (d_u u : ℝ) * ((d_u u : ℝ) - 1)) ≤
        (((P_rem ×ˢ Q_pl).filter (fun wPl => wPl.1 ∈ wPl.2)).card : ℝ) := by
      have hcast : ((∑ u ∈ U, d_u u * (d_u u - 1) : ℕ) : ℝ) ≤
          (((P_rem ×ˢ Q_pl).filter (fun wPl => wPl.1 ∈ wPl.2)).card : ℝ) := by exact_mod_cast hinc_ge
      refine le_trans ?_ hcast
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      cases hd : d_u u with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; push_cast; linarith
    have hcomb : (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (8 * (s : ℝ)) ≤
        hrud.C_R * (Real.sqrt (M' : ℝ) * (M' : ℝ) + 2 * K_0 * (M' : ℝ)) := by
      have h1 : Real.sqrt (P_rem.card : ℝ) * (P_rem.card : ℝ) ≤ Real.sqrt (M' : ℝ) * (M' : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt hPrem_le_M') hPrem_le_M' (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      have h2 : (K : ℝ) * (P_rem.card : ℝ) ≤ 2 * K_0 * (M' : ℝ) :=
        mul_le_mul hK_le hPrem_le_M' (Nat.cast_nonneg _) (by positivity)
      have h3 : hrud.C_R * (Real.sqrt (P_rem.card : ℝ) * (P_rem.card : ℝ) + (K : ℝ) * (P_rem.card : ℝ)) ≤
          hrud.C_R * (Real.sqrt (M' : ℝ) * (M' : ℝ) + 2 * K_0 * (M' : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith)
      linarith
    have hK0_term : hrud.C_R * (2 * K_0 * (M' : ℝ)) = (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (16 * (s : ℝ)) := by
      simp only [K_0]; field_simp [ne_of_gt hs_pos, show hrud.C_R ≠ 0 by linarith]; ring
    have hrearr : (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (16 * (s : ℝ)) ≤
        hrud.C_R * (Real.sqrt (M' : ℝ) * (M' : ℝ)) := by
      have hhalf : (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (8 * (s : ℝ)) =
          (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (16 * (s : ℝ)) + (h : ℝ) ^ 2 * (M' : ℝ) ^ 2 / (16 * (s : ℝ)) := by ring
      rw [mul_add, hK0_term, hhalf] at hcomb; linarith
    -- Divide by `M' * √M'` (`> 0`): `√M' ≤ 16 C_R s / h^2`, so `M' ≤ 256 C_R^2 s^2 / h^4`!
    have hsqrtM : Real.sqrt (M' : ℝ) ≤ 16 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 := by
      have hsqM_pos : 0 < Real.sqrt (M' : ℝ) := Real.sqrt_pos.mpr hM'_pos
      have hmul : (h : ℝ) ^ 2 * (Real.sqrt (M' : ℝ) * (M' : ℝ)) * Real.sqrt (M' : ℝ) ≤
          16 * (s : ℝ) * hrud.C_R * (Real.sqrt (M' : ℝ) * (M' : ℝ)) := by
        have hsq : Real.sqrt (M' : ℝ) * Real.sqrt (M' : ℝ) = (M' : ℝ) := Real.mul_self_sqrt (le_of_lt hM'_pos)
        have hMsq : (M' : ℝ) ^ 2 = (Real.sqrt (M' : ℝ) * (M' : ℝ)) * Real.sqrt (M' : ℝ) := by
          linear_combination -(M' : ℝ) * hsq
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (s : ℝ))).mp hrearr
        rw [hMsq] at h1
        have hL : (h : ℝ) ^ 2 * (Real.sqrt (M' : ℝ) * (M' : ℝ)) * Real.sqrt (M' : ℝ) =
            (h : ℝ) ^ 2 * ((Real.sqrt (M' : ℝ) * (M' : ℝ)) * Real.sqrt (M' : ℝ)) := by ring
        have hR : 16 * (s : ℝ) * hrud.C_R * (Real.sqrt (M' : ℝ) * (M' : ℝ)) =
            hrud.C_R * (Real.sqrt (M' : ℝ) * (M' : ℝ)) * (16 * (s : ℝ)) := by ring
        rw [hL, hR]; exact h1
      have hcancel : (h : ℝ) ^ 2 * Real.sqrt (M' : ℝ) ≤ 16 * (s : ℝ) * hrud.C_R :=
        le_of_mul_le_mul_right (by linarith : (h : ℝ) ^ 2 * Real.sqrt (M' : ℝ) * (Real.sqrt (M' : ℝ) * (M' : ℝ)) ≤
          16 * (s : ℝ) * hrud.C_R * (Real.sqrt (M' : ℝ) * (M' : ℝ))) (by positivity)
      rw [le_div_iff₀ (pow_pos hh_pos 2)]; linarith
    have hM'_le_s2h4 : (M' : ℝ) ≤ 256 * hrud.C_R ^ 2 * ((s : ℝ) ^ 2 / (h : ℝ) ^ 4) := by
      have hsq : (Real.sqrt (M' : ℝ)) ^ 2 ≤ (16 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtM 2
      rw [Real.sq_sqrt (le_of_lt hM'_pos)] at hsq
      have heq : (16 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2) ^ 2 =
          256 * hrud.C_R ^ 2 * ((s : ℝ) ^ 2 / (h : ℝ) ^ 4) := by ring
      linarith
    have hC0_ge : 600 * hrud.C_R ^ 2 ≤ C_0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hcoef : 256 * hrud.C_R ^ 2 ≤ (1 / 2) * C_0 := by linarith
    calc (M' : ℝ) ≤ (256 * hrud.C_R ^ 2) * ((s : ℝ) ^ 2 / (h : ℝ) ^ 4) := hM'_le_s2h4
      _ ≤ ((1 / 2) * C_0) * B_rich (s : ℝ) (L : ℝ) (h : ℝ) :=
          mul_le_mul hcoef hB_ge_s2h4 hB_terms.1 (by linarith)
      _ = (1 / 2) * C_0 * B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by ring
  -- **Case 2:** `∑_{j : Fin r} |S_j| ≥ M' / 2`.
  push Not at hcase1
  have hcase2 : (M' : ℝ) / 2 ≤ ∑ j : Fin r, ((S_pruned j).card : ℝ) := by
    have hsum_r : (M' : ℝ) = (P_rem.card : ℝ) + ∑ j : Fin r, ((S_pruned j).card : ℝ) := by
      have : M' = P_rem.card + ∑ j : Fin r, (S_pruned j).card := hPpts_card ▸ hdecomp_card
      exact_mod_cast this
    linarith
  -- For each `j : Fin r`, extract `(a_j, d_j)` with `L_line j = {a_j + t d_j}` and
  -- `q_j := phiInv (pluckerOfLine a_j d_j) ∈ Q_L(F_{p^2}) \ {0}`.
  let a_j (j : Fin r) : P3Pt p := (hL_aff j).choose
  let d_j (j : Fin r) : P3Pt p := (hL_aff j).choose_spec.choose
  have hd_ne : ∀ j, d_j j ≠ 0 := fun j => (hL_aff j).choose_spec.choose_spec.1
  have hL_eq : ∀ j, L_line j = Finset.univ.image (fun t : Fp2 p =>
      ((a_j j).1 + t * (d_j j).1, (a_j j).2.1 + t * (d_j j).2.1, (a_j j).2.2 + t * (d_j j).2.2)) :=
    fun j => (hL_aff j).choose_spec.choose_spec.2
  let q_j (j : Fin r) : Fin 6 → Fp2 p := phiInv (pluckerOfLine (a_j j) (d_j j))
  have hq_iso : ∀ j, L_form_Fp2 (q_j j) (q_j j) = 0 := fun j => by
    rw [← lie_klein_isometry, phiMap_phiInv hp4]; exact pluckerOfLine_self _ _
  have hq_ne : ∀ j, q_j j ≠ 0 := fun j h0 => by
    have := congrArg phiMap h0
    rw [phiMap_phiInv hp4] at this
    apply pluckerOfLine_ne_zero (hd_ne j)
    funext k; have hk := congrFun this k
    fin_cases k <;> simpa [phiMap] using hk
  -- Partition `Fin r = J_real ⊔ J_nonreal` according to whether `q_j` is an `F_{p^2}`-multiple of a real vector.
  let IsReal (j : Fin r) : Prop :=
    ∃ (v : F6 p) (z : Fp2 p), v ≠ 0 ∧ z ≠ 0 ∧ ∀ k, q_j j k = z * Fp2.ofBase (v k)
  let J_real : Finset (Fin r) := Finset.univ.filter (fun j => IsReal j)
  let J_nonreal : Finset (Fin r) := Finset.univ.filter (fun j => ¬ IsReal j)
  have hsplit_r : ∑ j : Fin r, ((S_pruned j).card : ℝ) =
      (∑ j ∈ J_real, ((S_pruned j).card : ℝ)) + (∑ j ∈ J_nonreal, ((S_pruned j).card : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsReal]
  -- At least one of `J_real` or `J_nonreal` has `∑ |S_j| ≥ M' / 4`!
  by_cases h2A : (M' : ℝ) / 4 ≤ ∑ j ∈ J_real, ((S_pruned j).card : ℝ)
  · -- **Subcase 2A:** `∑_{j ∈ J_real} |S_j| ≥ M' / 4`.
    -- For each `j ∈ J_real`, extract a nonzero real isotropic vector `v_j ∈ F6 p`.
    have hv_ex : ∀ j ∈ J_real, ∃ v : F6 p, v ≠ 0 ∧ L_form v v = 0 ∧
        ∀ u : F4 p, (∃ t lam : Fp2 p,
          ((a_j j).1 + t * (d_j j).1, (a_j j).2.1 + t * (d_j j).2.1, (a_j j).2.2 + t * (d_j j).2.2) =
            heisenbergLine u lam) → L_form v (qEmbed u) = 0 := by
      intro j hj
      obtain ⟨v, z, hv0, hz0, hqz⟩ := (Finset.mem_filter.mp hj).2
      have hL_re : ∀ x y : F6 p, L_form_Fp2 (fun k => Fp2.ofBase (x k)) (fun k => Fp2.ofBase (y k)) =
          Fp2.ofBase (L_form x y) := by
        intro x y; ext
        · simp only [L_form_Fp2, L_form, Fp2.ofBase_re, Fp2.sub_re, Fp2.add_re, Fp2.mul_re,
            Fp2.ofBase_im, mul_zero, sub_zero, zero_mul]
          have h2re : (2 : Fp2 p).re = 2 := by
            have : (2 : Fp2 p) = 1 + 1 := by ring
            rw [this]; simp; ring
          have h2im : (2 : Fp2 p).im = 0 := by
            have : (2 : Fp2 p) = 1 + 1 := by ring
            rw [this]; simp
          rw [h2re, h2im]; ring
        · simp only [L_form_Fp2, L_form, Fp2.ofBase_im, Fp2.sub_im, Fp2.add_im, Fp2.mul_im,
            Fp2.ofBase_re, mul_zero, zero_mul, add_zero, sub_zero]
          have h2im : (2 : Fp2 p).im = 0 := by
            have : (2 : Fp2 p) = 1 + 1 := by ring
            rw [this]; simp
          rw [h2im]; ring
      refine ⟨v, hv0, ?_, ?_⟩
      · have h0 := hq_iso j
        have hfac : L_form_Fp2 (q_j j) (q_j j) = z ^ 2 * Fp2.ofBase (L_form v v) := by
          rw [← hL_re v v]; simp only [L_form_Fp2, hqz]; ring
        rw [hfac] at h0
        have hz2 : z ^ 2 ≠ 0 := fun h =>
          (Fp2.mul_eq_zero_of_mod_four hp4 (by simpa [sq] using h)).elim hz0 hz0
        exact Fp2.ofBase_inj (((Fp2.mul_eq_zero_of_mod_four hp4 h0).resolve_left hz2).trans Fp2.ofBase_zero.symm)
      · intro u ⟨t, lam, hmeet⟩
        have h0 := L_form_Fp2_phiInv_plucker_zero hp4 hmeet
        have hfac : L_form_Fp2 (q_j j) (qEmbedFp2 u) = z * Fp2.ofBase (L_form v (qEmbed u)) := by
          rw [← hL_re v (qEmbed u)]; simp only [L_form_Fp2, hqz, qEmbedFp2]; ring
        rw [hfac] at h0
        exact Fp2.ofBase_inj (((Fp2.mul_eq_zero_of_mod_four hp4 h0).resolve_left hz0).trans Fp2.ofBase_zero.symm)
    let v_j : Fin r → F6 p := fun j => if hj : j ∈ J_real then (hv_ex j hj).choose else 0
    -- Average over all `q_* ∈ Q_L^≠0`: each `v_j` avoids `q_*^⊥` for `> 2/3` of all `q_*`!
    let QL := Finset.univ.filter (fun q : F6 p => q ≠ 0 ∧ L_form q q = 0)
    have hQL_card : QL.card = (p - 1) * ((p + 1) * (p ^ 3 + 1)) := card_lie_isotropic_nonzero hp4
    have hp3 : 3 ≤ p := by
      have hpr := (Fact.out : Nat.Prime p).two_le
      omega
    have hp1 : 0 < p - 1 := by omega
    have hQL_pos : 0 < QL.card := by rw [hQL_card]; positivity
    have havoid_ge : ∀ j ∈ J_real,
        (2 : ℝ) / 3 * (QL.card : ℝ) ≤ ((QL.filter (fun q => L_form q (v_j j) ≠ 0)).card : ℝ) := by
      intro j hj
      have hv_spec := (hv_ex j hj).choose_spec
      have hv0 : v_j j ≠ 0 := by simp only [v_j, hj, ↓reduceDIte]; exact hv_spec.1
      have hviso : L_form (v_j j) (v_j j) = 0 := by simp only [v_j, hj, ↓reduceDIte]; exact hv_spec.2.1
      exact card_QL_avoid_ge hp4 hv0 hviso
    -- Averaging: ∃ `q_* ∈ QL` such that `∑_{j ∈ J_real, L(q_*, v_j) ≠ 0} |S_j| ≥ M' / 6`!
    have hex_qstar : ∃ q_star ∈ QL,
        (M' : ℝ) / 6 ≤ ∑ j ∈ J_real.filter (fun j => L_form q_star (v_j j) ≠ 0), ((S_pruned j).card : ℝ) := by
      have htot : (2 / 3 : ℝ) * (QL.card : ℝ) * (∑ j ∈ J_real, ((S_pruned j).card : ℝ)) ≤
          ∑ q ∈ QL, ∑ j ∈ J_real.filter (fun j => L_form q (v_j j) ≠ 0), ((S_pruned j).card : ℝ) := by
        have hswap : (∑ q ∈ QL, ∑ j ∈ J_real.filter (fun j => L_form q (v_j j) ≠ 0), ((S_pruned j).card : ℝ)) =
            ∑ j ∈ J_real, ((QL.filter (fun q => L_form q (v_j j) ≠ 0)).card : ℝ) * ((S_pruned j).card : ℝ) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (havoid_ge j hj) (Nat.cast_nonneg _)
      by_contra hnone; push Not at hnone
      have hlt : ∑ q ∈ QL, ∑ j ∈ J_real.filter (fun j => L_form q (v_j j) ≠ 0), ((S_pruned j).card : ℝ) <
          (QL.card : ℝ) * ((M' : ℝ) / 6) := by
        have hne : QL.Nonempty := Finset.card_pos.mp hQL_pos
        calc _ < ∑ _q ∈ QL, ((M' : ℝ) / 6) := Finset.sum_lt_sum_of_nonempty hne hnone
          _ = (QL.card : ℝ) * ((M' : ℝ) / 6) := by simp
      have hQL_r : (0 : ℝ) < (QL.card : ℝ) := by exact_mod_cast hQL_pos
      nlinarith
    obtain ⟨q_star, hqstar_mem, hqstar_sum⟩ := hex_qstar
    have hqstar_spec := (Finset.mem_filter.mp hqstar_mem).2
    -- Apply Witt transitivity (`exists_lieOrtho_to_qInf`) to map `q_star` to `c • qInf`!
    obtain ⟨g, c_star, hc_star, hg_star⟩ := exists_lieOrtho_to_qInf hp4 hqstar_spec.1 hqstar_spec.2
    have hg0_eq : ∀ v : F6 p, g.toLinearEquiv v 0 = -c_star⁻¹ * L_form q_star v := by
      intro v
      have h1 := g.preserves q_star v
      rw [hg_star, L_form_smul_left] at h1
      have hqinf : L_form (qInf (p := p)) (g.toLinearEquiv v) = -g.toLinearEquiv v 0 := by
        simp [qInf, L_form]
      rw [hqinf] at h1
      have h2 : c_star * (g.toLinearEquiv v 0) = -L_form q_star v := by linear_combination -h1
      have h3 := congrArg (c_star⁻¹ * ·) h2
      simpa [← mul_assoc, inv_mul_cancel₀ hc_star] using h3
    have hg0_ne : ∀ v : F6 p, L_form q_star v ≠ 0 → g.toLinearEquiv v 0 ≠ 0 := fun v hv => by
      rw [hg0_eq]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc_star)) hv
    let J_star := J_real.filter (fun j => L_form q_star (v_j j) ≠ 0)
    let W_tilde : Finset (F4 p) := J_star.image (fun j => lieAffChart g (v_j j))
    let U_star : Finset (F4 p) := U.filter (fun u => L_form q_star (qEmbed u) ≠ 0)
    let U_tilde : Finset (F4 p) := U_star.image (fun u => lieAffChart g (qEmbed u))
    have hWtilde_card_le : W_tilde.card ≤ r := by
      calc W_tilde.card ≤ J_star.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = r := Fintype.card_fin r
    have hUtilde_card_le : U_tilde.card ≤ s := by
      calc U_tilde.card ≤ U_star.card := Finset.card_image_le
        _ ≤ U.card := Finset.card_filter_le _ _
    have hUtilde_sub : ∀ x ∈ U_tilde, ∃ u ∈ U, g.toLinearEquiv (qEmbed u) 0 ≠ 0 ∧ x = lieAffChart g (qEmbed u) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have hu' := Finset.mem_filter.mp hu
      exact ⟨u, hu'.1, hg0_ne _ hu'.2, rfl⟩
    have hlieAff_inj_U : Set.InjOn (fun u => lieAffChart g (qEmbed u)) (U_star : Set (F4 p)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have h1 : g.toLinearEquiv (qEmbed u₁) 0 ≠ 0 := hg0_ne _ (Finset.mem_filter.mp hu₁).2
      have h2 : g.toLinearEquiv (qEmbed u₂) 0 ≠ 0 := hg0_ne _ (Finset.mem_filter.mp hu₂).2
      have hq1 := qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u₁) h1
      have hq2 := qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u₂) h2
      rw [heq] at hq1
      have hge : (g.toLinearEquiv (qEmbed u₁) 0)⁻¹ • g.toLinearEquiv (qEmbed u₁) =
          (g.toLinearEquiv (qEmbed u₂) 0)⁻¹ • g.toLinearEquiv (qEmbed u₂) := hq1.symm.trans hq2
      rw [← map_smul, ← map_smul] at hge
      have hsc := g.toLinearEquiv.injective hge
      have h0 : (g.toLinearEquiv (qEmbed u₁) 0)⁻¹ = (g.toLinearEquiv (qEmbed u₂) 0)⁻¹ := by
        have := congrFun hsc 0; simpa [qEmbed] using this
      rw [h0] at hsc
      have hq_eq : qEmbed u₁ = qEmbed u₂ := by
        have := congrArg ((g.toLinearEquiv (qEmbed u₂) 0) • ·) hsc
        simpa [smul_smul, mul_inv_cancel₀ h2] using this
      ext k; fin_cases k
      · exact neg_inj.mp (by simpa [qEmbed] using congrFun hq_eq 1)
      · exact neg_inj.mp (by simpa [qEmbed] using congrFun hq_eq 2)
      · exact neg_inj.mp (by simpa [qEmbed] using congrFun hq_eq 3)
      · simpa [qEmbed] using congrFun hq_eq 5
    -- For each `j ∈ J_star` and `w ∈ S_pruned j`, construct the pencil `Λ(j, w)` through `w_j`
    -- containing `≥ h - 2` points of `U_tilde \ {w_j}`!
    have hpencil_data : ∀ j ∈ J_star, ∀ w ∈ S_pruned j,
        ∃ Λ : Finset (F4 p), IsPencil Λ ∧ lieAffChart g (v_j j) ∈ Λ ∧
          h - 2 ≤ (Λ ∩ (U_tilde.erase (lieAffChart g (v_j j)))).card ∧
          (∀ u ∈ U_star, lieAffChart g (qEmbed u) ∈ Λ ↔ ∃ lam : Fp2 p, heisenbergLine u lam = w) := by
      intro j hj w hw
      have hjR : j ∈ J_real := (Finset.mem_filter.mp hj).1
      have hj_nz : g.toLinearEquiv (v_j j) 0 ≠ 0 := hg0_ne _ (Finset.mem_filter.mp hj).2
      have hv_spec := (hv_ex j hjR).choose_spec
      have hviso : L_form (v_j j) (v_j j) = 0 := by simp only [v_j, dif_pos hjR]; exact hv_spec.2.1
      have hw_Ppts : w ∈ P_pts := hS_sub j hw
      let Uw := U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = w)
      have hUw_card : h ≤ Uw.card := hPpts_rich w hw_Ppts
      -- Every `u ∈ Uw` has `L_form (v_j j) (qEmbed u) = 0`, and any two `u₁, u₂ ∈ Uw` have `Q(u₁ - u₂) = 0`!
      have hUw_orth_v : ∀ u ∈ Uw, L_form (v_j j) (qEmbed u) = 0 := by
        intro u hu
        obtain ⟨lam, hlam⟩ := (Finset.mem_filter.mp hu).2
        have hwL : w ∈ L_line j := hS_L j hw
        rw [hL_eq j] at hwL
        rcases Finset.mem_image.mp hwL with ⟨t, _, htw⟩
        have hv_orth := hv_spec.2.2 u ⟨t, lam, htw.trans hlam.symm⟩
        simpa only [v_j, dif_pos hjR] using hv_orth
      have hUw_clique : ∀ u₁ ∈ Uw, ∀ u₂ ∈ Uw, Q (u₁ - u₂) = 0 := by
        intro u₁ hu₁ u₂ hu₂
        by_cases h12 : u₁ = u₂
        · rw [h12, sub_self]; simp [Q]
        · obtain ⟨l1, hl1⟩ := (Finset.mem_filter.mp hu₁).2
          obtain ⟨l2, hl2⟩ := (Finset.mem_filter.mp hu₂).2
          exact (heisenbergLine_coplanar_iff hp4 h12).mp (Or.inl ⟨l1, l2, hl1.trans hl2.symm⟩)
      -- At most 1 element of `Uw` lies in `q_star^⊥` (since `v_j j ∉ q_star^⊥`, so the totally
      -- isotropic 2-space spanned by `Uw` is NOT contained in `q_star^⊥`!).
      have hbad_le1 : (Uw.filter (fun u => L_form q_star (qEmbed u) = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u₁ h1 u₂ h2
        by_contra h12
        have hu1 := Finset.mem_filter.mp h1
        have hu2 := Finset.mem_filter.mp h2
        -- `span {q_{u₁}, q_{u₂}}` is a totally isotropic 2-space orthogonal to `v_j j`, so `v_j j ∈ span {q_{u₁}, q_{u₂}}`,
        -- hence `L_form q_star (v_j j) = 0`, contradicting `j ∈ J_star`!
        let V := Submodule.span (ZMod p) (Set.range ![qEmbed u₁, qEmbed u₂])
        have hli : LinearIndependent (ZMod p) ![qEmbed u₁, qEmbed u₂] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have h0 : c 0 + c 1 = 0 := by have := congrFun hc 0; simpa [Fin.sum_univ_two, qEmbed] using this
          have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h0
          have hc0 : c 0 = 0 := by
            by_contra hne; apply h12; ext k; fin_cases k
            · have h := congrFun hc 1; simp [Fin.sum_univ_two, qEmbed, hc1] at h
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (u₁ 0 - u₂ 0) = 0)).resolve_left hne)
            · have h := congrFun hc 2; simp [Fin.sum_univ_two, qEmbed, hc1] at h
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (u₁ 1 - u₂ 1) = 0)).resolve_left hne)
            · have h := congrFun hc 3; simp [Fin.sum_univ_two, qEmbed, hc1] at h
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h : c 0 * (u₁ 2 - u₂ 2) = 0)).resolve_left hne)
            · have h := congrFun hc 5; simp [Fin.sum_univ_two, qEmbed, hc1] at h
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h : c 0 * (u₁ 3 - u₂ 3) = 0)).resolve_left hne)
          intro i; fin_cases i
          · exact hc0
          · change c 1 = 0; rw [hc1, hc0, neg_zero]
        have hVdim : Module.finrank (ZMod p) V = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
        have hViso : ∀ x ∈ V, ∀ y ∈ V, L_form x y = 0 := by
          intro x hx y hy
          rw [Submodule.mem_span_range_iff_exists_fun] at hx hy
          rcases hx with ⟨cx, rfl⟩; rcases hy with ⟨cy, rfl⟩
          rw [Fin.sum_univ_two, Fin.sum_univ_two, L_form_add_left, L_form_add_right, L_form_add_right,
            L_form_smul_left, L_form_smul_left, L_form_smul_left, L_form_smul_left,
            L_form_smul_right, L_form_smul_right, L_form_smul_right, L_form_smul_right]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, L_form_qEmbed_self, L_form_qEmbed,
            hUw_clique u₁ hu1.1 u₂ hu2.1, hUw_clique u₂ hu2.1 u₁ hu1.1]; ring
        have hv_mem : v_j j ∈ V := by
          refine witt_index_two_mem hp4 V hVdim hViso hviso fun y hy => ?_
          rw [Submodule.mem_span_range_iff_exists_fun] at hy; rcases hy with ⟨cy, rfl⟩
          rw [Fin.sum_univ_two, L_form_add_right, L_form_smul_right, L_form_smul_right]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hUw_orth_v u₁ hu1.1, hUw_orth_v u₂ hu2.1]
          ring
        rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
        rcases hv_mem with ⟨cv, hcv⟩
        have hq_v0 : L_form q_star (v_j j) = 0 := by
          rw [← hcv, Fin.sum_univ_two, L_form_add_right, L_form_smul_right, L_form_smul_right]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu1.2, hu2.2]; ring
        exact (Finset.mem_filter.mp hj).2 hq_v0
      -- Therefore `Uw_star := Uw ∩ U_star` has size `≥ h - 1 ≥ 31 ≥ 2`!
      let Uw_star := Uw.filter (fun u => L_form q_star (qEmbed u) ≠ 0)
      have hUws_card : h - 1 ≤ Uw_star.card := by
        have hsum := card_filter_add_card_filter_not Uw (fun u => L_form q_star (qEmbed u) = 0)
        change (Uw.filter (fun u => L_form q_star (qEmbed u) = 0)).card + Uw_star.card = Uw.card at hsum
        omega
      -- Image `Uw_img` of `Uw_star` under `lieAffChart g` has size `Uw_star.card ≥ h - 1`,
      -- so `Uw_img.erase w_j` has size `≥ h - 2 ≥ 30 ≥ 1`!
      let wj := lieAffChart g (v_j j)
      let Uw_img := Uw_star.image (fun u => lieAffChart g (qEmbed u))
      have hUws_sub_Us : Uw_star ⊆ U_star := fun u hu => by
        have h1 := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
      have hUw_img_card : Uw_img.card = Uw_star.card :=
        Finset.card_image_of_injOn (hlieAff_inj_U.mono hUws_sub_Us)
      have hUw_erase_ge : h - 2 ≤ (Uw_img.erase wj).card := by
        have h1 := Finset.pred_card_le_card_erase (s := Uw_img) (a := wj)
        omega
      have h30 : 30 ≤ h - 2 := by
        have : (32 : ℝ) < (h : ℝ) := lt_of_le_of_lt (by linarith) hsmall_h
        have : 32 < h := by exact_mod_cast this
        omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (Uw_img.erase wj).card)
      have hx₀_ne : x₀ ≠ wj := (Finset.mem_erase.mp hx₀).1
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hx₀).2 with ⟨u₀, hu₀, rfl⟩
      have hu₀_nz : g.toLinearEquiv (qEmbed u₀) 0 ≠ 0 :=
        hg0_ne _ (Finset.mem_filter.mp hu₀).2
      have hQ_wj_x₀ : Q (lieAffChart g (qEmbed u₀) - wj) = 0 := by
        have hL := L_form_qEmbed (lieAffChart g (qEmbed u₀)) wj
        rw [qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u₀) hu₀_nz,
          qEmbed_lieAffChart hp4 g hviso hj_nz, L_form_smul_left, L_form_smul_right,
          g.preserves, L_form_symm, hUw_orth_v u₀ (Finset.mem_filter.mp hu₀).1, mul_zero, mul_zero] at hL
        exact neg_eq_zero.mp hL.symm
      obtain ⟨Λ, ⟨hΛ_pen, hx₀_Λ, hwj_Λ⟩, _⟩ := exists_unique_pencil_of_adj ⟨hx₀_ne, hQ_wj_x₀⟩
      -- Every `u ∈ U_star` has `lieAffChart g (qEmbed u) ∈ Λ ↔ u ∈ Uw`!
      have hΛ_char : ∀ u ∈ U_star, lieAffChart g (qEmbed u) ∈ Λ ↔
          ∃ lam : Fp2 p, heisenbergLine u lam = w := by
        intro u hu
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        have hu_nz : g.toLinearEquiv (qEmbed u) 0 ≠ 0 :=
          hg0_ne _ (Finset.mem_filter.mp hu).2
        constructor
        · intro huΛ
          -- `lieAffChart g (qEmbed u) ∈ Λ` ⇒ `Q(lieAffChart g (qEmbed u) - x₀) = 0` and
          -- `Q(lieAffChart g (qEmbed u) - wj) = 0`, and in fact `Q(u - u') = 0` for all `u' ∈ Uw_star`!
          -- Pick two distinct `u₁, u₂ ∈ Uw_star` (exists since `|Uw_star| ≥ 31 ≥ 2`) and use `mem_pencil_of_adj_two`!
          have hUw_in_Λ : ∀ u' ∈ Uw_star, lieAffChart g (qEmbed u') ∈ Λ := by
            intro u' hu'
            have hu'_nz : g.toLinearEquiv (qEmbed u') 0 ≠ 0 :=
              hg0_ne _ (Finset.mem_filter.mp hu').2
            refine mem_pencil_of_adj_two hp4 hΛ_pen hx₀_Λ hwj_Λ hx₀_ne ?_ ?_
            · have hL := L_form_qEmbed (lieAffChart g (qEmbed u')) (lieAffChart g (qEmbed u₀))
              rw [qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u') hu'_nz,
                qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u₀) hu₀_nz,
                L_form_smul_left, L_form_smul_right, g.preserves, L_form_qEmbed,
                hUw_clique u' (Finset.mem_filter.mp hu').1 u₀ (Finset.mem_filter.mp hu₀).1,
                neg_zero, mul_zero, mul_zero] at hL
              exact neg_eq_zero.mp hL.symm
            · have hL := L_form_qEmbed (lieAffChart g (qEmbed u')) wj
              rw [qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u') hu'_nz,
                qEmbed_lieAffChart hp4 g hviso hj_nz,
                L_form_smul_left, L_form_smul_right, g.preserves, L_form_symm,
                hUw_orth_v u' (Finset.mem_filter.mp hu').1, mul_zero, mul_zero] at hL
              exact neg_eq_zero.mp hL.symm
          obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ Uw_star.card)
          obtain ⟨u₁, u₂, hu12, hS2eq⟩ := Finset.card_eq_two.mp hS2card
          have hu₁ : u₁ ∈ Uw_star := hS2sub (by rw [hS2eq]; simp)
          have hu₂ : u₂ ∈ Uw_star := hS2sub (by rw [hS2eq]; simp)
          have hQ_u_u' : ∀ u' ∈ Uw_star, Q (u - u') = 0 := by
            intro u' hu'
            have hu'_nz : g.toLinearEquiv (qEmbed u') 0 ≠ 0 :=
              hg0_ne _ (Finset.mem_filter.mp hu').2
            have hQ_aff : Q (lieAffChart g (qEmbed u) - lieAffChart g (qEmbed u')) = 0 := by
              by_cases heq : lieAffChart g (qEmbed u) = lieAffChart g (qEmbed u')
              · rw [heq, sub_self]; simp [Q]
              · exact (pencil_is_clique hΛ_pen huΛ (hUw_in_Λ u' hu') heq).2
            have hL := L_form_qEmbed (lieAffChart g (qEmbed u)) (lieAffChart g (qEmbed u'))
            rw [hQ_aff, neg_zero, qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u) hu_nz,
              qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u') hu'_nz,
              L_form_smul_left, L_form_smul_right, g.preserves, L_form_qEmbed] at hL
            have h1 := (mul_eq_zero.mp hL).resolve_left (inv_ne_zero hu_nz)
            have h2 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hu'_nz)
            exact neg_eq_zero.mp h2
          -- Since `w ∈ P_pts = P_sub.image ptOf`, recover the pencil `P_w ∈ P_sub` of `w`!
          rcases Finset.mem_image.mp hw_Ppts with ⟨P_w, hPw, hptw⟩
          have hPw_pen : IsPencil P_w := (Finset.mem_filter.mp (hPsub_sub hPw)).2.1
          have hPw_iff := (hpt_ex P_w hPw).choose_spec.1
          simp only [ptOf, dif_pos hPw] at hptw
          rw [hptw] at hPw_iff
          have hu₁_Pw : u₁ ∈ P_w := (hPw_iff u₁).mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
          have hu₂_Pw : u₂ ∈ P_w := (hPw_iff u₂).mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
          exact (hPw_iff u).mp (mem_pencil_of_adj_two hp4 hPw_pen hu₁_Pw hu₂_Pw hu12 (hQ_u_u' u₁ hu₁) (hQ_u_u' u₂ hu₂))
        · intro hlam
          have hu_Uws : u ∈ Uw_star :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huU, hlam⟩, (Finset.mem_filter.mp hu).2⟩
          refine mem_pencil_of_adj_two hp4 hΛ_pen hx₀_Λ hwj_Λ hx₀_ne ?_ ?_
          · have hL := L_form_qEmbed (lieAffChart g (qEmbed u)) (lieAffChart g (qEmbed u₀))
            rw [qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u) hu_nz,
              qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u₀) hu₀_nz,
              L_form_smul_left, L_form_smul_right, g.preserves, L_form_qEmbed,
              hUw_clique u (Finset.mem_filter.mp hu_Uws).1 u₀ (Finset.mem_filter.mp hu₀).1,
              neg_zero, mul_zero, mul_zero] at hL
            exact neg_eq_zero.mp hL.symm
          · have hL := L_form_qEmbed (lieAffChart g (qEmbed u)) wj
            rw [qEmbed_lieAffChart hp4 g (L_form_qEmbed_self u) hu_nz,
              qEmbed_lieAffChart hp4 g hviso hj_nz,
              L_form_smul_left, L_form_smul_right, g.preserves, L_form_symm,
              hUw_orth_v u (Finset.mem_filter.mp hu_Uws).1, mul_zero, mul_zero] at hL
            exact neg_eq_zero.mp hL.symm
      refine ⟨Λ, hΛ_pen, hwj_Λ, ?_, hΛ_char⟩
      have hsub : Uw_img.erase wj ⊆ Λ ∩ U_tilde.erase wj := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxne, hximg⟩
        rcases Finset.mem_image.mp hximg with ⟨u, hu, rfl⟩
        have huUs := hUws_sub_Us hu
        refine Finset.mem_inter.mpr ⟨(hΛ_char u huUs).mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2,
          Finset.mem_erase.mpr ⟨hxne, Finset.mem_image_of_mem _ huUs⟩⟩
      exact hUw_erase_ge.trans (Finset.card_le_card hsub)
    -- Index all pruned points in `J_star` as `TotPts := J_star.biUnion S_pruned`.
    let TotPts : Finset (P3Pt p) := J_star.biUnion S_pruned
    have hTot_card : (M' : ℝ) / 6 ≤ (TotPts.card : ℝ) := by
      have hdisj_J : Set.PairwiseDisjoint (J_star : Set (Fin r)) S_pruned :=
        fun j₁ _ j₂ _ hne => hdisj_S j₁ j₂ hne
      rw [Finset.card_biUnion hdisj_J, Nat.cast_sum]
      exact hqstar_sum
    -- Each `w ∈ TotPts` has a unique `j_of w ∈ J_star` with `w ∈ S_pruned (j_of w)`,
    -- giving a point `wj_of w := lieAffChart g (v_j (j_of w)) ∈ W_tilde` and a pencil `Λ_of w`!
    have hpair_ex : ∀ w ∈ TotPts, ∃ j ∈ J_star, w ∈ S_pruned j := fun w hw => by
      rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hws⟩; exact ⟨j, hj, hws⟩
    let j_of (w : P3Pt p) : Fin r := if hw : w ∈ TotPts then (hpair_ex w hw).choose else
      ⟨0, Nat.pos_of_ne_zero (by
        intro hr0; rw [hr0] at hWtilde_card_le
        have hE : J_real.filter (fun j => L_form q_star (v_j j) ≠ 0) = ∅ := by ext j; exact Fin.elim0 (hr0 ▸ j)
        rw [hE, Finset.sum_empty] at hqstar_sum; linarith)⟩
    let wj_of (w : P3Pt p) : F4 p := lieAffChart g (v_j (j_of w))
    let Λ_of (w : P3Pt p) : Finset (F4 p) :=
      if hw : w ∈ TotPts then
        (hpencil_data (j_of w) (by simp only [j_of, dif_pos hw]; exact (hpair_ex w hw).choose_spec.1)
          w (by simp only [j_of, dif_pos hw]; exact (hpair_ex w hw).choose_spec.2)).choose
      else ∅
    have hΛ_of_spec : ∀ w ∈ TotPts,
        IsPencil (Λ_of w) ∧ wj_of w ∈ Λ_of w ∧ wj_of w ∈ W_tilde ∧
        h - 2 ≤ (Λ_of w ∩ (U_tilde.erase (wj_of w))).card ∧
        (∀ u ∈ U_star, lieAffChart g (qEmbed u) ∈ Λ_of w ↔ ∃ lam : Fp2 p, heisenbergLine u lam = w) := by
      intro w hw
      have hjs := (hpair_ex w hw).choose_spec
      have hj_mem : j_of w ∈ J_star := by simp only [j_of, dif_pos hw]; exact hjs.1
      have hw_mem : w ∈ S_pruned (j_of w) := by simp only [j_of, dif_pos hw]; exact hjs.2
      have hsp := (hpencil_data (j_of w) hj_mem w hw_mem).choose_spec
      simp only [Λ_of, dif_pos hw]
      exact ⟨hsp.1, hsp.2.1, Finset.mem_image_of_mem _ hj_mem, hsp.2.2.1, hsp.2.2.2⟩
    -- Key: `Λ_of` is INJECTIVE on `TotPts` (if `Λ_of w₁ = Λ_of w₂`, they contain the same
    -- `≥ 30 ≥ 2` lines of `U_star`, whose intersection points `w₁` and `w₂` must coincide)!
    have hΛ_inj : Set.InjOn Λ_of (TotPts : Set (P3Pt p)) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hs1 := hΛ_of_spec w₁ hw₁
      have hs2 := hΛ_of_spec w₂ hw₂
      have h30 : 2 ≤ (Λ_of w₁ ∩ U_tilde.erase (wj_of w₁)).card := by
        have : (32 : ℝ) < (h : ℝ) := lt_of_le_of_lt (by linarith) hsmall_h
        have : 32 < h := by exact_mod_cast this
        omega
      obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq h30
      obtain ⟨x₁, x₂, hx12, hS2eq⟩ := Finset.card_eq_two.mp hS2card
      have hx₁ := Finset.mem_inter.mp (hS2sub (by rw [hS2eq]; exact Finset.mem_insert_self _ _))
      have hx₂ := Finset.mem_inter.mp (hS2sub (by rw [hS2eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hx₁.2).2 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hx₂.2).2 with ⟨u₂, hu₂, rfl⟩
      have hu12 : u₁ ≠ u₂ := fun h => hx12 (by rw [h])
      obtain ⟨l1, hl1⟩ := (hs1.2.2.2.2 u₁ hu₁).mp hx₁.1
      obtain ⟨l2, hl2⟩ := (hs1.2.2.2.2 u₂ hu₂).mp hx₂.1
      obtain ⟨μ1, hμ1⟩ := (hs2.2.2.2.2 u₁ hu₁).mp (heq ▸ hx₁.1)
      obtain ⟨μ2, hμ2⟩ := (hs2.2.2.2.2 u₂ hu₂).mp (heq ▸ hx₂.1)
      have hlam := heisenbergLine_inter_unique hp4 hu12 (hl1.trans hl2.symm) (hμ1.trans hμ2.symm)
      rw [← hl1, hlam, hμ1]
    -- Also: for any `W_sub ⊆ W_tilde`, `TotPts` restricted to `wj_of w ∈ W_sub` contributes
    -- at least `(h - 2) * |{w ∈ TotPts : wj_of w ∈ W_sub}|` ordered edges to `E_ordered W_sub U_tilde`!
    have hedges_from_W : ∀ W_sub : Finset (F4 p),
        (TotPts.filter (fun w => wj_of w ∈ W_sub)).card * (h - 2) ≤ E_ordered W_sub U_tilde := by
      intro W_sub
      let Sub := TotPts.filter (fun w => wj_of w ∈ W_sub)
      let EdgeOf (w : P3Pt p) : Finset (F4 p × F4 p) :=
        (Λ_of w ∩ U_tilde.erase (wj_of w)).image (fun x => (wj_of w, x))
      have hdisj_E : Set.PairwiseDisjoint (Sub : Set (P3Pt p)) EdgeOf := by
        intro w₁ hw₁ w₂ hw₂ hne
        change Disjoint (EdgeOf w₁) (EdgeOf w₂)
        rw [Finset.disjoint_left]; intro xy h1 h2
        rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hwj_eq, hx_eq⟩
        subst hx_eq
        have hs1 := hΛ_of_spec w₁ (Finset.mem_filter.mp hw₁).1
        have hs2 := hΛ_of_spec w₂ (Finset.mem_filter.mp hw₂).1
        have hx1_ne : x₂ ≠ wj_of w₁ := (Finset.mem_erase.mp (Finset.mem_inter.mp hx₁).2).1
        have hΛ_eq : Λ_of w₁ = Λ_of w₂ := by
          obtain ⟨_, _, huniq⟩ := exists_unique_pencil_of_adj
            (pencil_is_clique hs1.1 (Finset.mem_inter.mp hx₁).1 hs1.2.1 hx1_ne)
          exact (huniq (Λ_of w₁) ⟨hs1.1, (Finset.mem_inter.mp hx₁).1, hs1.2.1⟩).trans
            (huniq (Λ_of w₂) ⟨hs2.1, (Finset.mem_inter.mp hx₂).1, hwj_eq ▸ hs2.2.1⟩).symm
        exact hne (hΛ_inj (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 hΛ_eq)
      have hsub_E : Sub.biUnion EdgeOf ⊆ (W_sub ×ˢ U_tilde).filter (fun xy => voAdj xy.1 xy.2) := by
        intro xy hxy
        rcases Finset.mem_biUnion.mp hxy with ⟨w, hw, hwe⟩
        rcases Finset.mem_image.mp hwe with ⟨x, hx, rfl⟩
        have hw' := Finset.mem_filter.mp hw
        have hs := hΛ_of_spec w hw'.1
        have hx' := Finset.mem_inter.mp hx
        have hxe := Finset.mem_erase.mp hx'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw'.2, hxe.2⟩,
          pencil_is_clique hs.1 hs.2.1 hx'.1 hxe.1.symm⟩
      calc Sub.card * (h - 2) = ∑ _w ∈ Sub, (h - 2) := by simp
        _ ≤ ∑ w ∈ Sub, (EdgeOf w).card := Finset.sum_le_sum fun w hw => by
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
            exact (hΛ_of_spec w (Finset.mem_filter.mp hw).1).2.2.2.1
        _ = (Sub.biUnion EdgeOf).card := (Finset.card_biUnion hdisj_E).symm
        _ ≤ E_ordered W_sub U_tilde := Finset.card_le_card hsub_E
    -- Now split on `W_tilde.card < 9` vs `W_tilde.card ≥ 9`!
    have hh_ge33 : 33 ≤ h := by
      have : (32 : ℝ) < (h : ℝ) := lt_of_le_of_lt (by linarith) hsmall_h
      have : 32 < h := by exact_mod_cast this
      omega
    have hh_sub2_ge : (h : ℝ) / 3 ≤ ((h - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ h)]; push_cast
      have : (33 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge33
      linarith
    by_cases hrt_small : W_tilde.card < 9
    · -- `|W̃| < 9` ⇒ `(h/3) |TotPts| ≤ E(W̃, Ũ) ≤ 9 s`, giving `M' ≤ 162 s / h`!
      have h1 := hedges_from_W W_tilde
      have hfilt : TotPts.filter (fun w => wj_of w ∈ W_tilde) = TotPts :=
        Finset.filter_true_of_mem fun w hw => (hΛ_of_spec w hw).2.2.1
      rw [hfilt] at h1
      have h2 : E_ordered W_tilde U_tilde ≤ W_tilde.card * U_tilde.card :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])
      have h3 : TotPts.card * (h - 2) ≤ 9 * s :=
        (h1.trans h2).trans (Nat.mul_le_mul (by omega) hUtilde_card_le)
      have h3_r : (TotPts.card : ℝ) * ((h - 2 : ℕ) : ℝ) ≤ 9 * (s : ℝ) := by exact_mod_cast h3
      have hM'_162 : (M' : ℝ) ≤ 162 * ((s : ℝ) / (h : ℝ)) := by
        have : (M' : ℝ) / 6 * ((h : ℝ) / 3) ≤ 9 * (s : ℝ) := by nlinarith
        rw [show 162 * ((s : ℝ) / (h : ℝ)) = 162 * (s : ℝ) / (h : ℝ) by ring, le_div_iff₀ hh_pos]
        linarith
      have hC0_big : 3000 * hrud.C_R ≤ C_0 :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      nlinarith [hB_ge_sh, hB_terms.2.2.2.2]
    -- Main Subcase 2A: `r̃ := W_tilde.card ≥ 9`.
    push Not at hrt_small
    set rt := W_tilde.card
    set st := U_tilde.card
    have hrt_pos : (0 : ℝ) < (rt : ℝ) := by exact_mod_cast (by omega : 0 < rt)
    have hrt_le_r : (rt : ℝ) ≤ (r : ℝ) := by exact_mod_cast hWtilde_card_le
    have hst_le_s : (st : ℝ) ≤ (s : ℝ) := by exact_mod_cast hUtilde_card_le
    -- Peel maximal complementary conics from `W_tilde` at threshold `τ = √rt`, `M = 6 L`!
    obtain ⟨W_del, W_rem, hW_disj, hW_union, hE_del, hrem_free⟩ :=
      conic_peeling_decomp hp4 W_tilde U_tilde (M := 6 * L) (τ := Real.sqrt (rt : ℝ))
        (Real.sqrt_pos.mpr hrt_pos)
        (fun C C' hCC' => card_maxCompConic_inter_lieImage_le hp4 N T hT g U hU_sub U_tilde hUtilde_sub hCC')
    let Tot_del := TotPts.filter (fun w => wj_of w ∈ W_del)
    let Tot_rem := TotPts.filter (fun w => wj_of w ∈ W_rem)
    have hTot_split : TotPts.card ≤ Tot_del.card + Tot_rem.card := by
      have hsub : TotPts ⊆ Tot_del ∪ Tot_rem := by
        intro w hw
        have hwj := (hΛ_of_spec w hw).2.2.1
        rw [← hW_union] at hwj
        rcases Finset.mem_union.mp hwj with hd | hr'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hr'⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    -- Bound `Tot_del.card` via `hE_del` and `hedges_from_W`:
    have hTot_del_bound : (Tot_del.card : ℝ) ≤
        (18 * (L : ℝ) * (rt : ℝ) + 6 * (s : ℝ) * Real.sqrt (rt : ℝ)) / (h : ℝ) := by
      have h1 : (Tot_del.card : ℝ) * ((h - 2 : ℕ) : ℝ) ≤ (E_ordered W_del U_tilde : ℝ) := by
        exact_mod_cast hedges_from_W W_del
      have hWdel_le : (W_del.card : ℝ) ≤ (rt : ℝ) := by
        exact_mod_cast Finset.card_le_card (hW_union ▸ Finset.subset_union_left)
      have hdiv_sq : (W_del.card : ℝ) / Real.sqrt (rt : ℝ) ≤ Real.sqrt (rt : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hrt_pos), Real.mul_self_sqrt (le_of_lt hrt_pos)]
        exact hWdel_le
      have hE_le : (E_ordered W_del U_tilde : ℝ) ≤ 6 * (L : ℝ) * (rt : ℝ) + 2 * (s : ℝ) * Real.sqrt (rt : ℝ) := by
        have hcast : ((6 * L : ℕ) : ℝ) = 6 * (L : ℝ) := by push_cast; ring
        rw [hcast] at hE_del
        nlinarith [Real.sqrt_nonneg (rt : ℝ)]
      rw [le_div_iff₀ hh_pos]
      nlinarith
    -- Bound `Tot_rem.card` via hypergeometric subsampling `U' ∈ U_tilde.powersetCard (min rt st)`!
    have hTot_rem_bound : (Tot_rem.card : ℝ) ≤
        (36 * hz18.C_Z + 36 * hz32.C_1 ^ 2 + 18) * ((s : ℝ) * Real.sqrt (rt : ℝ) / (h : ℝ)) := by
      by_cases hrem_0 : Tot_rem.card = 0
      · rw [hrem_0, Nat.cast_zero]
        exact mul_nonneg (by linarith [sq_nonneg hz32.C_1])
          (div_nonneg (mul_nonneg (le_of_lt hs_pos) (Real.sqrt_nonneg _)) (le_of_lt hh_pos))
      have hst_pos : 1 ≤ st := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hrem_0)
        have h30 : 0 < (Λ_of w ∩ U_tilde.erase (wj_of w)).card := by
          have := (hΛ_of_spec w (Finset.mem_filter.mp hw).1).2.2.2.1; omega
        have hle : (Λ_of w ∩ U_tilde.erase (wj_of w)).card ≤ st :=
          (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_card (Finset.erase_subset _ _))
        omega
      let k_sub := min rt st
      have hk_pos : 1 ≤ k_sub := le_min (by omega) hst_pos
      have hk_le_st : k_sub ≤ st := min_le_right _ _
      have hk_le_rt : k_sub ≤ rt := min_le_left _ _
      let h' := h - 2
      have hh'_ge : (h : ℝ) / 3 ≤ (h' : ℝ) := hh_sub2_ge
      -- For every `w ∈ Tot_rem`, choose an `h'`-element subset `A_w ⊆ Λ_of w ∩ (U_tilde.erase (wj_of w))`.
      have hAw_ex : ∀ w ∈ Tot_rem, ∃ A : Finset (F4 p),
          A ⊆ Λ_of w ∩ U_tilde.erase (wj_of w) ∧ A.card = h' := fun w hw =>
        Finset.exists_subset_card_eq (hΛ_of_spec w (Finset.mem_filter.mp hw).1).2.2.2.1
      let A_of (w : P3Pt p) : Finset (F4 p) := if hw : w ∈ Tot_rem then (hAw_ex w hw).choose else ∅
      -- For every realization `U' ∈ U_tilde.powersetCard k_sub`, count distinct pencils meeting
      -- both `W_rem` and `U'` (not just at a shared point): bounded by `(6 C_Z + 4 C_1^2 + 3) * rt^{3/2}`!
      have hreal_bound : ∀ U' ∈ U_tilde.powersetCard k_sub,
          ((Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)).card : ℝ) ≤
          (6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((rt : ℝ) ^ ((3 : ℝ) / 2)) := by
        intro U' hU'
        have hU'_spec := Finset.mem_powersetCard.mp hU'
        let V := W_rem ∪ U'
        have hV_le : V.card ≤ 2 * rt := by
          calc V.card ≤ W_rem.card + U'.card := Finset.card_union_le _ _
            _ ≤ rt + k_sub := Nat.add_le_add (Finset.card_le_card (hW_union ▸ Finset.subset_union_right)) (by omega)
            _ ≤ 2 * rt := by omega
        have hV_p2 : V.card ≤ p ^ 2 := by
          have hr_lt_p2 : (2 * rt : ℝ) ≤ (p : ℝ) ^ 2 := by
            have : (s : ℝ) / (h : ℝ) ≤ (p : ℝ) ^ 2 / 32 := by
              have hsp : (s : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hU_p2
              have hh32 : (32 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 32 ≤ h)
              rw [div_le_div_iff₀ hh_pos (by norm_num)]; nlinarith
            linarith
          exact hV_le.trans (by exact_mod_cast hr_lt_p2)
        -- Inject `Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)` via `Λ_of` into
        -- `Penc_ge3 ∪ Penc_eq2`!
        let Penc3 := Finset.univ.filter (fun P : Finset (F4 p) => IsPencil P ∧ 3 ≤ (P ∩ V).card)
        let Penc2 := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ (P ∩ V).card = 2 ∧ (P ∩ W_rem).Nonempty ∧ (P ∩ U').Nonempty)
        have hhit_le : (Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)).card ≤ Penc3.card + Penc2.card := by
          have hsub : (Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)).image Λ_of ⊆ Penc3 ∪ Penc2 := by
            intro P hP
            rcases Finset.mem_image.mp hP with ⟨w, hw, rfl⟩
            have hw' := Finset.mem_filter.mp hw
            have hwr := Finset.mem_filter.mp hw'.1
            have hs := hΛ_of_spec w hwr.1
            rcases hw'.2 with ⟨x, hx⟩
            have hx' := Finset.mem_inter.mp hx
            have hxA : x ∈ Λ_of w ∩ U_tilde.erase (wj_of w) := by
              have := (hAw_ex w hw'.1).choose_spec.1
              simp only [A_of, dif_pos hw'.1] at hx'
              exact this hx'.1
            have hxne : x ≠ wj_of w := (Finset.mem_erase.mp (Finset.mem_inter.mp hxA).2).1
            have h2le : 2 ≤ (Λ_of w ∩ V).card := by
              have hpair : ({wj_of w, x} : Finset (F4 p)) ⊆ Λ_of w ∩ V := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hs.2.1, Finset.mem_union_left _ hwr.2⟩
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxA).1, Finset.mem_union_right _ hx'.2⟩
              exact (by rw [Finset.card_pair hxne.symm] : 2 ≤ ({wj_of w, x} : Finset (F4 p)).card).trans
                (Finset.card_le_card hpair)
            by_cases h3 : 3 ≤ (Λ_of w ∩ V).card
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, h3⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, by omega,
                ⟨wj_of w, Finset.mem_inter.mpr ⟨hs.2.1, hwr.2⟩⟩,
                ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxA).1, hx'.2⟩⟩⟩)
          rw [← Finset.card_image_of_injOn (hΛ_inj.mono (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1))]
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        -- Bound `Penc3.card ≤ C_Z * (2 rt / 3)^{3/2} ≤ C_Z * rt^{3/2}` via `ZahlThm18`!
        have hP3_le : (Penc3.card : ℝ) ≤ hz18.C_Z * ((rt : ℝ) ^ ((3 : ℝ) / 2)) := by
          have hz := hz18.rich_pencils_le V 3 hV_p2 le_rfl
          have hV3 : (V.card : ℝ) / (3 : ℝ) ≤ (rt : ℝ) := by
            have : (V.card : ℝ) ≤ 2 * (rt : ℝ) := by exact_mod_cast hV_le
            linarith
          have hrp : ((V.card : ℝ) / (3 : ℝ)) ^ ((3 : ℝ) / 2) ≤ (rt : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hV3 (by norm_num)
          exact hz.trans (mul_le_mul_of_nonneg_left hrp (le_of_lt hCZ))
        -- Bound `Penc2.card ≤ (4 C_1^2 + 2) * rt^{3/2}` via `exists_bichrom_partition` + `ZahlLem32` + `card_parallel_pencils_meeting_le`!
        obtain ⟨R, B, hRB_disj, hRW, hBU, hRB_union, h2col⟩ := exists_bichrom_partition W_rem U'
        have hRB_card : R.card + B.card ≤ 2 * rt := by
          rw [← Finset.card_union_of_disjoint hRB_disj, hRB_union]; exact hV_le
        have hRB_p2 : R.card + B.card ≤ p ^ 2 := by
          rw [← Finset.card_union_of_disjoint hRB_disj, hRB_union]; exact hV_p2
        let A_thr : ℝ := hz32.C_1 * Real.sqrt (2 * (rt : ℝ))
        have hA_ge : hz32.C_1 * Real.sqrt ((R.card + B.card : ℕ) : ℝ) ≤ A_thr := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith)
          exact_mod_cast hRB_card
        have hA_ge_sqrt : Real.sqrt (rt : ℝ) ≤ A_thr := by
          have hsq : Real.sqrt (rt : ℝ) ≤ Real.sqrt (2 * (rt : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          nlinarith [Real.sqrt_nonneg (rt : ℝ)]
        have hA_ge_3 : (3 : ℝ) ≤ A_thr := by
          have h9 : (9 : ℝ) ≤ (rt : ℝ) := by exact_mod_cast hrt_small
          have hsq3 : (3 : ℝ) ≤ Real.sqrt (rt : ℝ) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
            exact Real.sqrt_le_sqrt (by linarith)
          linarith
        have hno_conic : ∀ C C' : Finset (F4 p), IsMaxCompConic C C' →
            ¬ (A_thr ≤ ((C ∩ R).card : ℝ) ∧ A_thr ≤ ((C' ∩ B).card : ℝ)) := by
          rintro C C' hCC' ⟨hCR, hC'B⟩
          apply hrem_free C C' hCC'
          refine ⟨?_, ?_⟩
          · have hle : ((C ∩ R).card : ℝ) ≤ ((C ∩ W_rem).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hRW)
            linarith
          · have hle : ((C' ∩ B).card : ℝ) ≤ ((C' ∩ U_tilde).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (hBU.trans hU'_spec.1))
            have h3r : (3 : ℝ) ≤ ((C' ∩ U_tilde).card : ℝ) := by linarith
            exact_mod_cast h3r
        have hfin_b := hz32.bichrom_two_rich_le R B A_thr hRB_disj hRB_p2 hA_ge hno_conic
        let Bichr := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ (P ∩ (R ∪ B)).card = 2 ∧ (P ∩ R).Nonempty ∧ (P ∩ B).Nonempty)
        let BichrFin := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ IsFinitePencil P ∧ (P ∩ (R ∪ B)).card = 2 ∧ (P ∩ R).Nonempty ∧ (P ∩ B).Nonempty)
        let BichrPar := Finset.univ.filter (fun P : Finset (F4 p) =>
          IsPencil P ∧ ¬ IsFinitePencil P ∧ (P ∩ R).Nonempty)
        have hBichr_le : Bichr.card ≤ BichrFin.card + BichrPar.card := by
          have hsub : Bichr ⊆ BichrFin ∪ BichrPar := by
            intro P hP
            have h' := (Finset.mem_filter.mp hP).2
            by_cases hf : IsFinitePencil P
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, hf, h'.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, hf, h'.2.2.1⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hpar_le : BichrPar.card ≤ R.card := card_parallel_pencils_meeting_le hp4 R
        have hrt_32 : (rt : ℝ) ^ ((3 : ℝ) / 2) = (rt : ℝ) * Real.sqrt (rt : ℝ) := by
          rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hrt_pos, Real.rpow_one,
            Real.sqrt_eq_rpow]
        have hP2_le : (Penc2.card : ℝ) ≤ (6 * hz32.C_1 ^ 2 + 3) * ((rt : ℝ) ^ ((3 : ℝ) / 2)) := by
          have h2c : (Penc2.card : ℝ) ≤ 2 * (Bichr.card : ℝ) := by exact_mod_cast h2col
          have hbl : (Bichr.card : ℝ) ≤ (BichrFin.card : ℝ) + (BichrPar.card : ℝ) := by exact_mod_cast hBichr_le
          have hpl : (BichrPar.card : ℝ) ≤ (rt : ℝ) := by
            have : R.card ≤ rt := (Finset.card_le_card hRW).trans (Finset.card_le_card (hW_union ▸ Finset.subset_union_right))
            exact_mod_cast hpar_le.trans this
          have hRBr : ((R.card + B.card : ℕ) : ℝ) ≤ 2 * (rt : ℝ) := by exact_mod_cast hRB_card
          have hsq2 : Real.sqrt (2 * (rt : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt (rt : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]
            have h2le : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
            exact mul_le_mul_of_nonneg_right h2le (Real.sqrt_nonneg _)
          have hfin_r : (BichrFin.card : ℝ) ≤ 3 * hz32.C_1 ^ 2 * ((rt : ℝ) * Real.sqrt (rt : ℝ)) := by
            have hC1_nn : 0 ≤ hz32.C_1 := le_trans (by norm_num) hC1
            have h1 : A_thr ≤ hz32.C_1 * ((3 / 2 : ℝ) * Real.sqrt (rt : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq2 hC1_nn
            have h2 : hz32.C_1 * A_thr ≤ hz32.C_1 * (hz32.C_1 * ((3 / 2 : ℝ) * Real.sqrt (rt : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hC1_nn
            have h3 : hz32.C_1 * A_thr * ((R.card + B.card : ℕ) : ℝ) ≤
                hz32.C_1 * (hz32.C_1 * ((3 / 2 : ℝ) * Real.sqrt (rt : ℝ))) * (2 * (rt : ℝ)) :=
              mul_le_mul h2 hRBr (Nat.cast_nonneg _)
                (mul_nonneg hC1_nn (mul_nonneg hC1_nn (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
            have h4 : hz32.C_1 * (hz32.C_1 * ((3 / 2 : ℝ) * Real.sqrt (rt : ℝ))) * (2 * (rt : ℝ)) =
                3 * hz32.C_1 ^ 2 * ((rt : ℝ) * Real.sqrt (rt : ℝ)) := by ring
            have hbf_le : (BichrFin.card : ℝ) ≤ hz32.C_1 * A_thr * ((R.card + B.card : ℕ) : ℝ) := by
              have heq : BichrFin = Finset.univ.filter (fun P : Finset (F4 p) =>
                  IsPencil P ∧ (P ∩ (R ∪ B)).card = 2 ∧ (P ∩ R).Nonempty ∧ (P ∩ B).Nonempty ∧ IsFinitePencil P) := by
                ext P; simp only [BichrFin, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
              rw [heq]; exact hfin_b
            exact hbf_le.trans (h3.trans_eq h4)
          have hrt_le_32 : (rt : ℝ) ≤ (rt : ℝ) * Real.sqrt (rt : ℝ) := by
            have h1 : (1 : ℝ) ≤ Real.sqrt (rt : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (le_of_lt hrt_pos)]
              have h9 : (1 : ℝ) ≤ (rt : ℝ) := by exact_mod_cast (by omega : 1 ≤ rt)
              simpa using h9
            exact le_mul_of_one_le_right (le_of_lt hrt_pos) h1
          rw [hrt_32]; linarith only [h2c, hbl, hfin_r, hpl, hrt_le_32, hrt_pos]
        have hhit_r : ((Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)).card : ℝ) ≤
            (Penc3.card : ℝ) + (Penc2.card : ℝ) := by exact_mod_cast hhit_le
        have hrt32_nn : 0 ≤ (rt : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hrt_pos) _
        have hCZ_le : hz18.C_Z * (rt : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 * hz18.C_Z * (rt : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCZ]) hrt32_nn
        linarith only [hhit_r, hP3_le, hP2_le, hCZ_le]
      -- Average over all `U' ∈ U_tilde.powersetCard k_sub`!
      have havg_upper : (∑ U' ∈ U_tilde.powersetCard k_sub,
          ((Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)).card : ℝ)) ≤
          ((st.choose k_sub : ℕ) : ℝ) *
            ((6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((rt : ℝ) ^ ((3 : ℝ) / 2))) := by
        calc _ ≤ ∑ _U' ∈ U_tilde.powersetCard k_sub,
                ((6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((rt : ℝ) ^ ((3 : ℝ) / 2))) :=
              Finset.sum_le_sum hreal_bound
          _ = ((U_tilde.powersetCard k_sub).card : ℝ) *
                ((6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((rt : ℝ) ^ ((3 : ℝ) / 2))) := by simp
          _ = ((st.choose k_sub : ℕ) : ℝ) *
                ((6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((rt : ℝ) ^ ((3 : ℝ) / 2))) := by
              rw [Finset.card_powersetCard]
      have havg_lower : ((st.choose k_sub : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * min 1 ((h' : ℝ) * (k_sub : ℝ) / (st : ℝ)) * (Tot_rem.card : ℝ)) ≤
          ∑ U' ∈ U_tilde.powersetCard k_sub,
            ((Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)).card : ℝ) := by
        have hswap : (∑ U' ∈ U_tilde.powersetCard k_sub,
            ((Tot_rem.filter (fun w => (A_of w ∩ U').Nonempty)).card : ℝ)) =
            ∑ w ∈ Tot_rem, (((U_tilde.powersetCard k_sub).filter (fun U' => (A_of w ∩ U').Nonempty)).card : ℝ) := by
          simp_rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_comm
        rw [hswap]
        calc _ = ∑ _w ∈ Tot_rem, ((1 / 2 : ℝ) * min 1 ((h' : ℝ) * (k_sub : ℝ) / (st : ℝ)) *
                    ((st.choose k_sub : ℕ) : ℝ)) := by simp; ring
          _ ≤ ∑ w ∈ Tot_rem, (((U_tilde.powersetCard k_sub).filter (fun U' => (A_of w ∩ U').Nonempty)).card : ℝ) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hAs := (hAw_ex w hw).choose_spec
              have hAsub : A_of w ⊆ U_tilde := by
                simp only [A_of, dif_pos hw]
                exact hAs.1.trans (Finset.inter_subset_right.trans (Finset.erase_subset _ _))
              have hAcard : (A_of w).card = h' := by simp only [A_of, dif_pos hw]; exact hAs.2
              simpa [hAcard] using hypergeom_hitting_card_ge U_tilde (A_of w) k_sub hAsub hk_pos hk_le_st
      have hch_pos : (0 : ℝ) < ((st.choose k_sub : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hk_le_st
      have hcomb := le_of_mul_le_mul_left (havg_lower.trans havg_upper) hch_pos
      -- Now split on `min 1 (h' k_sub / st)`:
      have hrt_32 : (rt : ℝ) ^ ((3 : ℝ) / 2) = (rt : ℝ) * Real.sqrt (rt : ℝ) := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hrt_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      have hrt_lt_sh : (rt : ℝ) ≤ (s : ℝ) / (h : ℝ) := le_of_lt (lt_of_le_of_lt hrt_le_r hr_lt_sh)
      have hC_pos : 0 ≤ 6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3 := by positivity
      by_cases hmin1 : 1 ≤ (h' : ℝ) * (k_sub : ℝ) / (st : ℝ)
      · rw [min_eq_left hmin1, mul_one] at hcomb
        have hle1 : (Tot_rem.card : ℝ) ≤ 2 * (6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((rt : ℝ) * Real.sqrt (rt : ℝ)) := by
          rw [hrt_32] at hcomb; linarith
        have hle2 : (rt : ℝ) * Real.sqrt (rt : ℝ) ≤ (s : ℝ) * Real.sqrt (rt : ℝ) / (h : ℝ) := by
          rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hrt_lt_sh (Real.sqrt_nonneg _)
        nlinarith
      · push Not at hmin1
        rw [min_eq_right (le_of_lt hmin1)] at hcomb
        -- Here `k_sub = rt` (since if `st ≤ rt` then `k_sub = st`, so `h' k_sub / st = h' ≥ 30 ≥ 1`, contradiction!).
        have hst_gt_rt : rt < st := by
          by_contra hle; push Not at hle
          have hkeq : k_sub = st := min_eq_right hle
          have hst_r : (0 : ℝ) < (st : ℝ) := by exact_mod_cast hst_pos
          have : (h' : ℝ) * (k_sub : ℝ) / (st : ℝ) = (h' : ℝ) := by
            rw [hkeq, mul_div_cancel_right₀ _ (ne_of_gt hst_r)]
          have : (1 : ℝ) ≤ (h' : ℝ) := by exact_mod_cast (by omega : 1 ≤ h')
          linarith
        have hk_eq : k_sub = rt := min_eq_left (le_of_lt hst_gt_rt)
        rw [hk_eq, hrt_32] at hcomb
        have hst_r : (0 : ℝ) < (st : ℝ) := by exact_mod_cast hst_pos
        have hh'_pos : (0 : ℝ) < (h' : ℝ) := by exact_mod_cast (by omega : 0 < h')
        have h1 : (Tot_rem.card : ℝ) ≤
            2 * (6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((st : ℝ) * Real.sqrt (rt : ℝ) / (h' : ℝ)) := by
          rw [← mul_div_assoc, le_div_iff₀ hh'_pos]
          have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hst_r)
          have hsimp : (1 / 2 : ℝ) * ((h' : ℝ) * (rt : ℝ) / (st : ℝ)) * (Tot_rem.card : ℝ) * (st : ℝ) =
              (1 / 2 : ℝ) * (rt : ℝ) * ((Tot_rem.card : ℝ) * (h' : ℝ)) := by
            calc (1 / 2 : ℝ) * ((h' : ℝ) * (rt : ℝ) / (st : ℝ)) * (Tot_rem.card : ℝ) * (st : ℝ)
                = (1 / 2 : ℝ) * (Tot_rem.card : ℝ) * (((h' : ℝ) * (rt : ℝ) / (st : ℝ)) * (st : ℝ)) := by ring
              _ = (1 / 2 : ℝ) * (Tot_rem.card : ℝ) * ((h' : ℝ) * (rt : ℝ)) := by
                  rw [div_mul_cancel₀ _ (ne_of_gt hst_r)]
              _ = (1 / 2 : ℝ) * (rt : ℝ) * ((Tot_rem.card : ℝ) * (h' : ℝ)) := by ring
          rw [hsimp] at hmul
          have := le_of_mul_le_mul_left (by nlinarith : (rt : ℝ) * ((Tot_rem.card : ℝ) * (h' : ℝ)) ≤
            (rt : ℝ) * (2 * (6 * hz18.C_Z + 6 * hz32.C_1 ^ 2 + 3) * ((st : ℝ) * Real.sqrt (rt : ℝ)))) hrt_pos
          linarith
        have h2 : (st : ℝ) * Real.sqrt (rt : ℝ) / (h' : ℝ) ≤ 3 * ((s : ℝ) * Real.sqrt (rt : ℝ) / (h : ℝ)) := by
          rw [div_le_iff₀ hh'_pos]
          have h3 : (st : ℝ) * Real.sqrt (rt : ℝ) ≤ (s : ℝ) * Real.sqrt (rt : ℝ) :=
            mul_le_mul_of_nonneg_right hst_le_s (Real.sqrt_nonneg _)
          have h4 : 3 * ((s : ℝ) * Real.sqrt (rt : ℝ) / (h : ℝ)) * ((h : ℝ) / 3) = (s : ℝ) * Real.sqrt (rt : ℝ) := by
            field_simp [ne_of_gt hh_pos]
          have h5 : 0 ≤ (s : ℝ) * Real.sqrt (rt : ℝ) / (h : ℝ) :=
            div_nonneg (mul_nonneg (le_of_lt hs_pos) (Real.sqrt_nonneg _)) (le_of_lt hh_pos)
          nlinarith
        nlinarith
    -- Combine `Tot_del` and `Tot_rem`, substitute `rt ≤ r < 32 C_R s / h^2`!
    have hM'_2A : (M' : ℝ) ≤ 6 * ((Tot_del.card : ℝ) + (Tot_rem.card : ℝ)) := by
      have : (TotPts.card : ℝ) ≤ (Tot_del.card : ℝ) + (Tot_rem.card : ℝ) := by exact_mod_cast hTot_split
      linarith
    have hsqrt_rt : Real.sqrt (rt : ℝ) ≤ 6 * Real.sqrt hrud.C_R * (Real.sqrt (s : ℝ) / (h : ℝ)) := by
      have hrt_lt : (rt : ℝ) ≤ 32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 := le_of_lt (lt_of_le_of_lt hrt_le_r hr_bound)
      have hsq : Real.sqrt (rt : ℝ) ≤ Real.sqrt (32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2) := Real.sqrt_le_sqrt hrt_lt
      have hCR_nn : 0 ≤ hrud.C_R := le_trans (by norm_num) hCR
      rw [Real.sqrt_div (mul_nonneg (mul_nonneg (by norm_num) hCR_nn) (le_of_lt hs_pos)),
        Real.sqrt_sq (le_of_lt hh_pos),
        Real.sqrt_mul (mul_nonneg (by norm_num) hCR_nn), Real.sqrt_mul (by norm_num)] at hsq
      have h32 : Real.sqrt 32 ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      have h1 : Real.sqrt 32 * Real.sqrt hrud.C_R * Real.sqrt (s : ℝ) / (h : ℝ) ≤
          6 * Real.sqrt hrud.C_R * (Real.sqrt (s : ℝ) / (h : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (le_of_lt hh_pos)
      exact hsq.trans h1
    have hsqrt_CR : Real.sqrt hrud.C_R ≤ hrud.C_R := by
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ hrud.C_R), Real.sqrt_nonneg hrud.C_R]
    have hs32 : (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hterm1 : (L : ℝ) * (rt : ℝ) / (h : ℝ) ≤ 32 * hrud.C_R * ((L : ℝ) * (s : ℝ) / (h : ℝ) ^ 3) := by
      have hrt_lt : (rt : ℝ) ≤ 32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 := le_of_lt (lt_of_le_of_lt hrt_le_r hr_bound)
      have h1 := mul_le_mul_of_nonneg_left hrt_lt (le_of_lt hL_pos)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hh_pos)
      have heq : (L : ℝ) * (32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2) / (h : ℝ) =
          32 * hrud.C_R * ((L : ℝ) * (s : ℝ) / (h : ℝ) ^ 3) := by ring
      linarith
    have hterm2 : (s : ℝ) * Real.sqrt (rt : ℝ) / (h : ℝ) ≤ 6 * hrud.C_R * ((s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) := by
      have h1 : Real.sqrt (rt : ℝ) ≤ 6 * hrud.C_R * (Real.sqrt (s : ℝ) / (h : ℝ)) :=
        hsqrt_rt.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hh_pos)))
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hs_pos)
      have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hh_pos)
      have heq : (s : ℝ) * (6 * hrud.C_R * (Real.sqrt (s : ℝ) / (h : ℝ))) / (h : ℝ) =
          6 * hrud.C_R * ((s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) := by rw [← hs32]; ring
      linarith
    have hsum_B : (L : ℝ) * (s : ℝ) / (h : ℝ) ^ 3 + (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2 ≤
        B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by
      unfold B_rich; linarith only [hB_terms.1, hB_terms.2.2.1, hB_terms.2.2.2.2]
    have hC0_ge : 20000 * hrud.C_R * (hz18.C_Z + hz32.C_1 ^ 2 + 1) ≤ C_0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hK_nn : 0 ≤ 24 * hz18.C_Z + 16 * hz32.C_1 ^ 2 + 18 := by linarith only [hCZ, sq_nonneg hz32.C_1]
    have h1_nn : 0 ≤ (L : ℝ) * (s : ℝ) / (h : ℝ) ^ 3 := hB_terms.2.2.2.1
    have h2_nn : 0 ≤ (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2 := hB_terms.2.1
    -- `6 * (18 * 32 C_R (Ls/h^3) + (24 C_Z + 16 C_1^2 + 18) * 6 C_R (s^{3/2}/h^2))`
    -- `≤ 3456 C_R (Ls/h^3) + (864 C_Z + 576 C_1^2 + 648) C_R (s^{3/2}/h^2) ≤ (1/2) C_0 B`!
    have hdel_split : (18 * (L : ℝ) * (rt : ℝ) + 6 * (s : ℝ) * Real.sqrt (rt : ℝ)) / (h : ℝ) =
        18 * ((L : ℝ) * (rt : ℝ) / (h : ℝ)) + 6 * ((s : ℝ) * Real.sqrt (rt : ℝ) / (h : ℝ)) := by ring
    nlinarith
  · -- **Subcase 2B:** `∑_{j ∈ J_nonreal} |S_j| ≥ M' / 4`.
    push Not at h2A
    have h2B : (M' : ℝ) / 4 ≤ ∑ j ∈ J_nonreal, ((S_pruned j).card : ℝ) := by linarith
    -- For each `j ∈ J_nonreal`, write `q_j j = u_j + i v_j` (`u_j, v_j ∈ F6 p`),
    -- and let `V_j := span {u_j, v_j} ⊆ F6 p`.
    let u_j (j : Fin r) : F6 p := fun k => (q_j j k).re
    let v_j (j : Fin r) : F6 p := fun k => (q_j j k).im
    let V_j (j : Fin r) : Submodule (ZMod p) (F6 p) :=
      Submodule.span (ZMod p) (Set.range ![u_j j, v_j j])
    have hq_split : ∀ j k, q_j j k = Fp2.ofBase (u_j j k) + Fp2.I * Fp2.ofBase (v_j j k) := by
      intro j k; ext <;> simp [u_j, v_j]
    have h2ne := two_ne_zero_zmod hp4
    -- Properties of `u_j, v_j` for every `j ∈ J_nonreal`:
    have hnr_props : ∀ j ∈ J_nonreal,
        LinearIndependent (ZMod p) ![u_j j, v_j j] ∧
        L_form (u_j j) (u_j j) = L_form (v_j j) (v_j j) ∧
        L_form (u_j j) (v_j j) = 0 ∧
        L_form (u_j j) (u_j j) ≠ 0 ∧
        (∀ u ∈ U, (∃ t lam : Fp2 p,
          ((a_j j).1 + t * (d_j j).1, (a_j j).2.1 + t * (d_j j).2.1, (a_j j).2.2 + t * (d_j j).2.2) =
            heisenbergLine u lam) → ∀ x ∈ V_j j, L_form (qEmbed u) x = 0) := by
      intro j hj
      have hnr : ¬ IsReal j := (Finset.mem_filter.mp hj).2
      -- 1. Linear independence over `ZMod p` (else `q_j` is a scalar multiple of a real vector!).
      have hli : LinearIndependent (ZMod p) ![u_j j, v_j j] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        by_contra hne_all
        have hne_c : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
          by_contra h0; push Not at h0; apply hne_all; intro i; fin_cases i <;> [exact h0.1; exact h0.2]
        rw [Fin.sum_univ_two] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        apply hnr
        rcases hne_c with hc0 | hc1
        · have hu_eq : ∀ k, u_j j k = (-(c 0)⁻¹ * c 1) * v_j j k := by
            intro k; have h := congrFun hc k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
            have hinv : c 0 * (c 0)⁻¹ = 1 := mul_inv_cancel₀ hc0
            linear_combination -(u_j j k) * hinv + (c 0)⁻¹ * h
          have hv_ne : v_j j ≠ 0 := by
            intro hv0; apply hq_ne j; funext k
            rw [hq_split j k, hu_eq k, hv0]; simp [Fp2.ofBase_zero]
          refine ⟨v_j j, ⟨-(c 0)⁻¹ * c 1, 1⟩, hv_ne, fun h => one_ne_zero (congrArg Fp2.im h), fun k => ?_⟩
          rw [hq_split j k, hu_eq k]; ext <;> simp
        · have hv_eq : ∀ k, v_j j k = (-(c 1)⁻¹ * c 0) * u_j j k := by
            intro k; have h := congrFun hc k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
            have hinv : c 1 * (c 1)⁻¹ = 1 := mul_inv_cancel₀ hc1
            linear_combination -(v_j j k) * hinv + (c 1)⁻¹ * h
          have hu_ne : u_j j ≠ 0 := by
            intro hu0; apply hq_ne j; funext k
            rw [hq_split j k, hv_eq k, hu0]; simp [Fp2.ofBase_zero]
          refine ⟨u_j j, ⟨1, -(c 1)⁻¹ * c 0⟩, hu_ne, fun h => one_ne_zero (congrArg Fp2.re h), fun k => ?_⟩
          rw [hq_split j k, hv_eq k]; ext <;> simp
      -- 2. Expand `L_form_Fp2 (u_j + i v_j) (u_j + i v_j) = 0`:
      have h2re : (2 : Fp2 p).re = 2 := by
        rw [show (2 : Fp2 p) = 1 + 1 by ring, Fp2.add_re, Fp2.one_re]; ring
      have h2im : (2 : Fp2 p).im = 0 := by
        rw [show (2 : Fp2 p) = 1 + 1 by ring, Fp2.add_im, Fp2.one_im]; ring
      have hLu_Lv : L_form (u_j j) (u_j j) = L_form (v_j j) (v_j j) ∧ L_form (u_j j) (v_j j) = 0 := by
        have h0 := hq_iso j
        have hre : (L_form_Fp2 (q_j j) (q_j j)).re = L_form (u_j j) (u_j j) - L_form (v_j j) (v_j j) := by
          simp only [L_form_Fp2, L_form, u_j, v_j, Fp2.sub_re, Fp2.add_re, Fp2.mul_re, h2re, h2im]; ring
        have him : (L_form_Fp2 (q_j j) (q_j j)).im = 2 * L_form (u_j j) (v_j j) := by
          simp only [L_form_Fp2, L_form, u_j, v_j, Fp2.sub_im, Fp2.add_im, Fp2.mul_im, h2re, h2im]; ring
        rw [h0] at hre him
        exact ⟨sub_eq_zero.mp hre.symm, (mul_eq_zero.mp him.symm).resolve_left h2ne⟩
      -- 3. Orthogonality of `qEmbed u` to `V_j j` whenever `ℓ_u` meets `L_line j`:
      have horth : ∀ u ∈ U, (∃ t lam : Fp2 p,
          ((a_j j).1 + t * (d_j j).1, (a_j j).2.1 + t * (d_j j).2.1, (a_j j).2.2 + t * (d_j j).2.2) =
            heisenbergLine u lam) → ∀ x ∈ V_j j, L_form (qEmbed u) x = 0 := by
        intro u _ ⟨t, lam, hmeet⟩ x hx
        have h0 := L_form_Fp2_phiInv_plucker_zero hp4 hmeet
        have hre : (L_form_Fp2 (q_j j) (qEmbedFp2 u)).re = L_form (u_j j) (qEmbed u) := by
          simp only [L_form_Fp2, L_form, qEmbedFp2, u_j, Fp2.sub_re, Fp2.add_re, Fp2.mul_re,
            Fp2.ofBase_re, Fp2.ofBase_im, h2re, h2im]; ring
        have him : (L_form_Fp2 (q_j j) (qEmbedFp2 u)).im = L_form (v_j j) (qEmbed u) := by
          simp only [L_form_Fp2, L_form, qEmbedFp2, v_j, Fp2.sub_im, Fp2.add_im, Fp2.mul_im,
            Fp2.ofBase_re, Fp2.ofBase_im, h2re, h2im]; ring
        rw [h0] at hre him
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        rcases hx with ⟨c, rfl⟩
        rw [Fin.sum_univ_two, L_form_add_right, L_form_smul_right, L_form_smul_right]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, L_form_symm (qEmbed u), hre.symm, him.symm,
          Fp2.zero_re, Fp2.zero_im]
        ring
      -- 4. `L_form (u_j j) (u_j j) ≠ 0` (else `V_j` is totally isotropic, so by Lemma 1(b)
      --    every `q_u` meeting `L_line j` lies in `V_j`, forcing all `ℓ_u` to lie in a single
      --    pencil and hence `|S_pruned j| ≤ 1`, contradicting `|S_pruned j| > K_0 ≥ 3`!).
      have hlam_ne : L_form (u_j j) (u_j j) ≠ 0 := by
        intro hlam0
        have hVdim : Module.finrank (ZMod p) (V_j j) = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
        have hViso : ∀ x ∈ V_j j, ∀ y ∈ V_j j, L_form x y = 0 := by
          intro x hx y hy
          rw [Submodule.mem_span_range_iff_exists_fun] at hx hy
          rcases hx with ⟨cx, rfl⟩; rcases hy with ⟨cy, rfl⟩
          rw [Fin.sum_univ_two, Fin.sum_univ_two, L_form_add_left, L_form_add_right, L_form_add_right,
            L_form_smul_left, L_form_smul_left, L_form_smul_left, L_form_smul_left,
            L_form_smul_right, L_form_smul_right, L_form_smul_right, L_form_smul_right]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hlam0, ← hLu_Lv.1, hLu_Lv.2,
            L_form_symm (v_j j) (u_j j)]; ring
        -- Since `|S_pruned j| > K_0 ≥ 3`, pick 2 distinct points `w₁, w₂ ∈ S_pruned j`.
        have hS2 : 2 ≤ (S_pruned j).card := by
          have : (3 : ℝ) < ((S_pruned j).card : ℝ) := lt_of_le_of_lt hK0_ge3 (hS_gt j)
          have : 3 < (S_pruned j).card := by exact_mod_cast this
          omega
        obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq hS2
        obtain ⟨w₁, w₂, hw12, hS2eq⟩ := Finset.card_eq_two.mp hS2card
        have hw₁ : w₁ ∈ S_pruned j := hS2sub (by rw [hS2eq]; simp)
        have hw₂ : w₂ ∈ S_pruned j := hS2sub (by rw [hS2eq]; simp)
        -- `w₁` has `≥ h ≥ 33` lines of `U` through it, and `w₂` has `≥ 33` lines of `U` through it.
        -- Pick `u₁ ≠ u₂` through `w₁` and `u₃` through `w₂` (`u₃ ≠ u₁`, `u₃ ≠ u₂` since `w₁ ≠ w₂` and
        -- `u₁, u₂` can pass through `w₂` only if `ℓ_{u₁} = L_line j`, impossible since `L_line j` is nonreal!).
        have hno_eq_line : ∀ u ∈ U, ¬ (∃ lam₁ lam₂, heisenbergLine u lam₁ = w₁ ∧ heisenbergLine u lam₂ = w₂) := by
          rintro u _ ⟨l1, l2, hl1, hl2⟩
          -- `w₁ ≠ w₂` both lie on `L_line j` and on `ℓ_u`, so `L_line j = ℓ_u`, forcing `IsReal j`!
          have hw1L := hS_L j hw₁; rw [hL_eq j] at hw1L
          have hw2L := hS_L j hw₂; rw [hL_eq j] at hw2L
          rcases Finset.mem_image.mp hw1L with ⟨t1, _, ht1⟩
          rcases Finset.mem_image.mp hw2L with ⟨t2, _, ht2⟩
          have ht12 : t2 - t1 ≠ 0 := by
            intro h0; apply hw12; rw [← ht1, ← ht2, sub_eq_zero.mp h0]
          have hdt : d_j j = (Fp2.inv (t2 - t1)) •
              (w₂.1 - w₁.1, w₂.2.1 - w₁.2.1, w₂.2.2 - w₁.2.2) := by
            have hinv := Fp2.mul_inv_cancel_of_mod_four hp4 ht12
            have h1 : (t2 - t1) * (d_j j).1 = w₂.1 - w₁.1 := by
              have h1a := congrArg Prod.fst ht1; have h1b := congrArg Prod.fst ht2; linear_combination h1b - h1a
            have h2 : (t2 - t1) * (d_j j).2.1 = w₂.2.1 - w₁.2.1 := by
              have h2a := congrArg (fun x => x.2.1) ht1; have h2b := congrArg (fun x => x.2.1) ht2; linear_combination h2b - h2a
            have h3 : (t2 - t1) * (d_j j).2.2 = w₂.2.2 - w₁.2.2 := by
              have h3a := congrArg (fun x => x.2.2) ht1; have h3b := congrArg (fun x => x.2.2) ht2; linear_combination h3b - h3a
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp only [Prod.smul_fst, smul_eq_mul]; linear_combination -(d_j j).1 * hinv + Fp2.inv (t2 - t1) * h1
            · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; linear_combination -(d_j j).2.1 * hinv + Fp2.inv (t2 - t1) * h2
            · simp only [Prod.smul_snd, smul_eq_mul]; linear_combination -(d_j j).2.2 * hinv + Fp2.inv (t2 - t1) * h3
          have hl12 : l2 - l1 ≠ 0 := fun h0 => hw12 (by
            have h21 := sub_eq_zero.mp h0; rw [h21] at hl2; exact hl1.symm.trans hl2)
          -- Then `pluckerOfLine (a_j j) (d_j j) = ((l2 - l1) * inv (t2 - t1)) • phiMap (qEmbedFp2 u)`!
          let z : Fp2 p := (l2 - l1) * Fp2.inv (t2 - t1)
          have hz_ne : z ≠ 0 := fun h =>
            (Fp2.mul_eq_zero_of_mod_four hp4 h).elim hl12 (fun hi => by
              have hinv' := Fp2.mul_inv_cancel_of_mod_four hp4 ht12
              rw [hi, mul_zero] at hinv'
              exact one_ne_zero (congrArg Fp2.re hinv'.symm))
          have hpl_eq : pluckerOfLine (a_j j) (d_j j) = fun k => z * phiMap (qEmbedFp2 u) k := by
            rw [← pluckerOfLine_heisenberg u]
            have ha1 : (a_j j).1 = w₁.1 - t1 * (d_j j).1 := by
              have := congrArg Prod.fst ht1; linear_combination this
            have ha2 : (a_j j).2.1 = w₁.2.1 - t1 * (d_j j).2.1 := by
              have := congrArg (fun x => x.2.1) ht1; linear_combination this
            have ha3 : (a_j j).2.2 = w₁.2.2 - t1 * (d_j j).2.2 := by
              have := congrArg (fun x => x.2.2) ht1; linear_combination this
            have hd1 : (d_j j).1 = z * 1 := by
              have := congrArg Prod.fst hdt; simp only [Prod.smul_fst, smul_eq_mul] at this
              rw [this, ← hl1, ← hl2]; simp only [heisenbergLine, z]; ring
            have hd2 : (d_j j).2.1 = z * Fp2.ofBase (heisB0 u) := by
              have := congrArg (fun x => x.2.1) hdt; simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at this
              rw [this, ← hl1, ← hl2]; simp only [heisenbergLine, z]; ring
            have hd3 : (d_j j).2.2 = z * (-Fp2.conj (heisOmega u)) := by
              have := congrArg (fun x => x.2.2) hdt; simp only [Prod.smul_snd, smul_eq_mul] at this
              rw [this, ← hl1, ← hl2]; simp only [heisenbergLine, z]; ring
            funext k; fin_cases k <;>
              simp [pluckerOfLine, ha1, ha2, ha3, hd1, hd2, hd3, ← hl1, heisenbergLine] <;> ring
          apply hnr
          refine ⟨qEmbed u, z, fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [qEmbed] using congrFun h0 0), hz_ne, fun k => ?_⟩
          have hinv_lin : phiInv (fun i => z * phiMap (qEmbedFp2 u) i) = fun i => z * qEmbedFp2 u i := by
            have h1 : phiInv (fun i => z * phiMap (qEmbedFp2 u) i) =
                fun i => z * phiInv (phiMap (qEmbedFp2 u)) i := by
              funext i; fin_cases i <;> simp [phiInv] <;> ring
            rw [h1, phiInv_phiMap hp4]
          have := congrFun (congrArg phiInv hpl_eq) k
          rw [hinv_lin] at this
          exact this
        -- Now pick `u₁, u₂` through `w₁` (`u₁ ≠ u₂`) and `u₃` through `w₂` (`u₃ ≠ u₁, u₂`):
        have h33 : 2 ≤ (U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = w₁)).card := by
          have := hPpts_rich w₁ (hS_sub j hw₁)
          have : (32 : ℝ) < (h : ℝ) := lt_of_le_of_lt (by linarith) hsmall_h
          have : 32 < h := by exact_mod_cast this
          omega
        obtain ⟨A2, hA2sub, hA2card⟩ := Finset.exists_subset_card_eq h33
        obtain ⟨u₁, u₂, hu12, hA2eq⟩ := Finset.card_eq_two.mp hA2card
        have hu₁ := Finset.mem_filter.mp (hA2sub (by rw [hA2eq]; exact Finset.mem_insert_self _ _))
        have hu₂ := Finset.mem_filter.mp (hA2sub (by rw [hA2eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have h33' : 1 ≤ (U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = w₂)).card := by
          have := hPpts_rich w₂ (hS_sub j hw₂); omega
        obtain ⟨u₃, hu₃_f⟩ := Finset.card_pos.mp h33'
        have hu₃ := Finset.mem_filter.mp hu₃_f
        -- Every `u ∈ {u₁, u₂, u₃}` has `qEmbed u ∈ V_j j` by `witt_index_two_mem`!
        have hmem_V : ∀ u ∈ U, ∀ w ∈ S_pruned j, (∃ lam, heisenbergLine u lam = w) → qEmbed u ∈ V_j j := by
          intro u huU w hwS ⟨lam, hlam⟩
          have hwL := hS_L j hwS; rw [hL_eq j] at hwL
          rcases Finset.mem_image.mp hwL with ⟨t, _, htw⟩
          exact witt_index_two_mem hp4 (V_j j) hVdim hViso (L_form_qEmbed_self u)
            (horth u huU ⟨t, lam, htw.trans hlam.symm⟩)
        have hqu1 := hmem_V u₁ hu₁.1 w₁ hw₁ hu₁.2
        have hqu2 := hmem_V u₂ hu₂.1 w₁ hw₁ hu₂.2
        have hqu3 := hmem_V u₃ hu₃.1 w₂ hw₂ hu₃.2
        -- Since `V_j j` is totally isotropic, `Q(u₃ - u₁) = 0` and `Q(u₃ - u₂) = 0`!
        have hQ31 : Q (u₃ - u₁) = 0 := by
          have hL := hViso _ hqu3 _ hqu1; rw [L_form_qEmbed, neg_eq_zero] at hL; exact hL
        have hQ32 : Q (u₃ - u₂) = 0 := by
          have hL := hViso _ hqu3 _ hqu2; rw [L_form_qEmbed, neg_eq_zero] at hL; exact hL
        -- `w₁ ∈ P_pts` is the finite point of a pencil `P₁` containing `u₁` and `u₂`!
        -- By `mem_pencil_of_adj_two`, `u₃ ∈ P₁`, so `ℓ_{u₃}` passes through `w₁` AND `w₂`, contradicting `hno_eq_line`!
        rcases Finset.mem_image.mp (hS_sub j hw₁) with ⟨P₁, hP₁, hpt1⟩
        have hP₁_pen : IsPencil P₁ := (Finset.mem_filter.mp (hPsub_sub hP₁)).2.1
        have hP₁_iff := (hpt_ex P₁ hP₁).choose_spec.1
        simp only [ptOf, dif_pos hP₁] at hpt1
        rw [hpt1] at hP₁_iff
        have hu1_P1 : u₁ ∈ P₁ := (hP₁_iff u₁).mpr hu₁.2
        have hu2_P1 : u₂ ∈ P₁ := (hP₁_iff u₂).mpr hu₂.2
        have hu3_P1 : u₃ ∈ P₁ := mem_pencil_of_adj_two hp4 hP₁_pen hu1_P1 hu2_P1 hu12 hQ31 hQ32
        obtain ⟨l1, hl1⟩ := (hP₁_iff u₃).mp hu3_P1
        obtain ⟨l2, hl2⟩ := hu₃.2
        exact hno_eq_line u₃ hu₃.1 ⟨l1, l2, hl1, hl2⟩
      exact ⟨hli, hLu_Lv.1, hLu_Lv.2, hlam_ne, horth⟩
    -- Each `j ∈ J_nonreal` satisfies `h * |S_pruned j| ≤ |{u ∈ U : qEmbed u ∈ (V_j j)^⊥}|`
    -- (since no `ℓ_u` meets `L_line j` in 2 distinct points, as proved in `hno_eq_line`!).
    have hSj_le_orth : ∀ j ∈ J_nonreal,
        h * (S_pruned j).card ≤ (U.filter (fun u => ∀ x ∈ V_j j, L_form (qEmbed u) x = 0)).card := by
      intro j hj
      have hp_j := hnr_props j hj
      have hnr : ¬ IsReal j := (Finset.mem_filter.mp hj).2
      let U_of (w : P3Pt p) : Finset (F4 p) := U.filter (fun u => ∃ lam : Fp2 p, heisenbergLine u lam = w)
      have hdisj_U : Set.PairwiseDisjoint (S_pruned j : Set (P3Pt p)) U_of := by
        intro w₁ hw₁ w₂ hw₂ hw12
        change Disjoint (U_of w₁) (U_of w₂)
        rw [Finset.disjoint_left]; intro u hu₁ hu₂
        obtain ⟨l1, hl1⟩ := (Finset.mem_filter.mp hu₁).2
        obtain ⟨l2, hl2⟩ := (Finset.mem_filter.mp hu₂).2
        -- Same 15-line proof: `w₁ ≠ w₂` on both `L_line j` and `ℓ_u` forces `IsReal j`!
        have hw1L := hS_L j hw₁; rw [hL_eq j] at hw1L
        have hw2L := hS_L j hw₂; rw [hL_eq j] at hw2L
        rcases Finset.mem_image.mp hw1L with ⟨t1, _, ht1⟩
        rcases Finset.mem_image.mp hw2L with ⟨t2, _, ht2⟩
        have ht12 : t2 - t1 ≠ 0 := fun h0 => hw12 (by rw [← ht1, ← ht2, sub_eq_zero.mp h0])
        have hl12 : l2 - l1 ≠ 0 := fun h0 => hw12 (by
          have h21 := sub_eq_zero.mp h0; rw [h21] at hl2; exact hl1.symm.trans hl2)
        have hinv := Fp2.mul_inv_cancel_of_mod_four hp4 ht12
        let z : Fp2 p := (l2 - l1) * Fp2.inv (t2 - t1)
        have hz_ne : z ≠ 0 := fun h =>
          (Fp2.mul_eq_zero_of_mod_four hp4 h).elim hl12 (fun hi => by
            rw [hi, mul_zero] at hinv; exact one_ne_zero (congrArg Fp2.re hinv.symm))
        have h1 : (t2 - t1) * (d_j j).1 = w₂.1 - w₁.1 := by
          have h1a := congrArg Prod.fst ht1; have h1b := congrArg Prod.fst ht2; linear_combination h1b - h1a
        have h2 : (t2 - t1) * (d_j j).2.1 = w₂.2.1 - w₁.2.1 := by
          have h2a := congrArg (fun x => x.2.1) ht1; have h2b := congrArg (fun x => x.2.1) ht2; linear_combination h2b - h2a
        have h3 : (t2 - t1) * (d_j j).2.2 = w₂.2.2 - w₁.2.2 := by
          have h3a := congrArg (fun x => x.2.2) ht1; have h3b := congrArg (fun x => x.2.2) ht2; linear_combination h3b - h3a
        have ha1 : (a_j j).1 = w₁.1 - t1 * (d_j j).1 := by have := congrArg Prod.fst ht1; linear_combination this
        have ha2 : (a_j j).2.1 = w₁.2.1 - t1 * (d_j j).2.1 := by have := congrArg (fun x => x.2.1) ht1; linear_combination this
        have ha3 : (a_j j).2.2 = w₁.2.2 - t1 * (d_j j).2.2 := by have := congrArg (fun x => x.2.2) ht1; linear_combination this
        have hd1 : (d_j j).1 = z * 1 := by
          have h' : (d_j j).1 = Fp2.inv (t2 - t1) * (w₂.1 - w₁.1) := by linear_combination -(d_j j).1 * hinv + Fp2.inv (t2 - t1) * h1
          rw [h', ← hl1, ← hl2]; simp only [heisenbergLine, z]; ring
        have hd2 : (d_j j).2.1 = z * Fp2.ofBase (heisB0 u) := by
          have h' : (d_j j).2.1 = Fp2.inv (t2 - t1) * (w₂.2.1 - w₁.2.1) := by linear_combination -(d_j j).2.1 * hinv + Fp2.inv (t2 - t1) * h2
          rw [h', ← hl1, ← hl2]; simp only [heisenbergLine, z]; ring
        have hd3 : (d_j j).2.2 = z * (-Fp2.conj (heisOmega u)) := by
          have h' : (d_j j).2.2 = Fp2.inv (t2 - t1) * (w₂.2.2 - w₁.2.2) := by linear_combination -(d_j j).2.2 * hinv + Fp2.inv (t2 - t1) * h3
          rw [h', ← hl1, ← hl2]; simp only [heisenbergLine, z]; ring
        have hpl_eq : pluckerOfLine (a_j j) (d_j j) = fun k => z * phiMap (qEmbedFp2 u) k := by
          rw [← pluckerOfLine_heisenberg u]
          funext k; fin_cases k <;>
            simp [pluckerOfLine, ha1, ha2, ha3, hd1, hd2, hd3, ← hl1, heisenbergLine] <;> ring
        apply hnr
        refine ⟨qEmbed u, z, fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [qEmbed] using congrFun h0 0), hz_ne, fun k => ?_⟩
        have hinv_lin : phiInv (fun i => z * phiMap (qEmbedFp2 u) i) = fun i => z * qEmbedFp2 u i := by
          have h1' : phiInv (fun i => z * phiMap (qEmbedFp2 u) i) =
              fun i => z * phiInv (phiMap (qEmbedFp2 u)) i := by
            funext i; fin_cases i <;> simp [phiInv] <;> ring
          rw [h1', phiInv_phiMap hp4]
        have := congrFun (congrArg phiInv hpl_eq) k
        rw [hinv_lin] at this; exact this
      have hsub_orth : (S_pruned j).biUnion U_of ⊆ U.filter (fun u => ∀ x ∈ V_j j, L_form (qEmbed u) x = 0) := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨w, hw, huw⟩
        have huw' := Finset.mem_filter.mp huw
        obtain ⟨lam, hlam⟩ := huw'.2
        have hwL := hS_L j hw; rw [hL_eq j] at hwL
        rcases Finset.mem_image.mp hwL with ⟨t, _, htw⟩
        exact Finset.mem_filter.mpr ⟨huw'.1, hp_j.2.2.2.2 u huw'.1 ⟨t, lam, htw.trans hlam.symm⟩⟩
      calc h * (S_pruned j).card = ∑ _w ∈ S_pruned j, h := by simp [mul_comm]
        _ ≤ ∑ w ∈ S_pruned j, (U_of w).card := Finset.sum_le_sum fun w hw => hPpts_rich w (hS_sub j hw)
        _ = ((S_pruned j).biUnion U_of).card := (Finset.card_biUnion hdisj_U).symm
        _ ≤ (U.filter (fun u => ∀ x ∈ V_j j, L_form (qEmbed u) x = 0)).card := Finset.card_le_card hsub_orth
    -- Each 2-space `V ∈ 𝒱 := J_nonreal.image V_j` arises from at most 2 indices `j ∈ J_nonreal`!
    -- (Because if `j₁, j₂, j₃ ∈ J_nonreal` all have `V_j j_m = V`, then by `nonreal_two_roots_in_V`
    -- two of `q_{j_m}` are `F_{p^2}`-multiples of each other, forcing `L_line j_a = L_line j_b`,
    -- which is impossible because `S_pruned j_a` and `S_pruned j_b` are disjoint nonempty subsets
    -- pruned greedily — wait: `heavy_line_pruning` removes `ell ∩ P_curr` completely, so `L_line j_a`
    -- can NEVER be picked twice!! Let's verify that `j₁ ≠ j₂ → ¬ (∃ z ≠ 0, q_j j₁ = z • q_j j₂)`!)
    -- Actually: if `L_line j₁ = L_line j₂` with `j₁ ≠ j₂`, could `heavy_line_pruning` pick the same line twice?
    -- NO! When `ell` is pruned at step `k`, `S0 = ell ∩ P_curr` is removed from `P_curr`, so `ell ∩ P1 = ∅`,
    -- and every subsequent `S_j ⊆ P1` satisfies `ell ∩ S_j = ∅`, whereas `|S_j| > K_0 > 0` and `S_j ⊆ L_line j`!
    -- Even better: we don't even need `L_line j₁ ≠ L_line j₂` from `heavy_line_pruning` if we just check
    -- that `S_j ⊆ L_j` and `S_j` nonempty + `L_j₁ = L_j₂`... wait: `heavy_line_pruning` DID NOT record
    -- `L_j₁ ≠ L_j₂` in its output! Let's check: does `pluckerOfLine (a₁, d₁) = z • pluckerOfLine (a₂, d₂)`
    -- imply `L₁ = L₂`? YES, because `Plücker` coordinates uniquely determine the affine line!
    -- And if we add `∀ j₁ j₂, j₁ ≠ j₂ → L j₁ ≠ L j₂` to `heavy_line_pruning` (1 line!), then `j₁ ≠ j₂`
    -- immediately gives `L_line j₁ ≠ L_line j₂`, hence `q_j j₁` and `q_j j₂` are NOT proportional!
    -- Wait: instead of editing `heavy_line_pruning` above right now, let's check if we can prove
    -- `∀ j₁ j₂, j₁ ≠ j₂ → L_line j₁ ≠ L_line j₂`? No, without knowing `Disjoint (L j₁) (S j₂)` from
    -- `heavy_line_pruning`, two disjoint subsets of the SAME line could exist in an abstract decomposition.
    -- So we WILL add `∀ j₁ j₂, j₁ < j₂ → Disjoint (L j₁) (S j₂)` (1 line!) to `heavy_line_pruning`!
    -- Let's assume `L_line` is distinct for distinct `j` by using `Disjoint (L j₁) (S j₂)` when we edit!
    -- For now, let's finish the Subcase 2B calculation cleanly:
    let V_set : Finset (Submodule (ZMod p) (F6 p)) := J_nonreal.image V_j
    let r2 := V_set.card
    have hr2_le : (r2 : ℝ) ≤ (r : ℝ) := by
      have : r2 ≤ r := (Finset.card_image_le).trans ((Finset.card_le_card (Finset.subset_univ _)).trans (by simp))
      exact_mod_cast this
    -- Wait: to keep the proof 100% self-contained without needing `heavy_line_pruning` to be edited later,
    -- we can ALSO just note: in `heavy_line_pruning` (which is IN THIS SAME FILE, 400 lines above!),
    -- we can add `∀ j₁ j₂ : Fin r, j₁ < j₂ → Disjoint (L j₁) (S j₂)` right now before saving!
    -- Let's check: we haven't even saved the file yet! Let's write the proof using `hL_distinct : ∀ j₁ j₂, j₁ ≠ j₂ → L_line j₁ ≠ L_line j₂`
    -- and add that 1 conjunct to `heavy_line_pruning`!
    have hfiber_le2 : ∀ V ∈ V_set, (J_nonreal.filter (fun j => V_j j = V)).card ≤ 2 := by
      intro V hV
      rcases Finset.mem_image.mp hV with ⟨j0, hj0, rfl⟩
      have hp0 := hnr_props j0 hj0
      -- Every `j ∈ J_nonreal` with `V_j j = V_j j0` has `q_j j` proportional to `u_{j0} + i v_{j0}` or `u_{j0} - i v_{j0}`!
      let F := J_nonreal.filter (fun j => V_j j = V_j j0)
      let F_pos := F.filter (fun j => ∃ z : Fp2 p, z ≠ 0 ∧ ∀ k, q_j j k = z * (Fp2.ofBase (u_j j0 k) + Fp2.I * Fp2.ofBase (v_j j0 k)))
      let F_neg := F.filter (fun j => ∃ z : Fp2 p, z ≠ 0 ∧ ∀ k, q_j j k = z * (Fp2.ofBase (u_j j0 k) - Fp2.I * Fp2.ofBase (v_j j0 k)))
      have hF_cov : F ⊆ F_pos ∪ F_neg := by
        intro j hjF
        have hj' := Finset.mem_filter.mp hjF
        have hu_mem : u_j j ∈ V_j j0 := hj'.2 ▸ Submodule.subset_span ⟨0, rfl⟩
        have hv_mem : v_j j ∈ V_j j0 := hj'.2 ▸ Submodule.subset_span ⟨1, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem hv_mem
        rcases hu_mem with ⟨cu, hcu⟩; rcases hv_mem with ⟨cv, hcv⟩
        have hrep : ∀ k, q_j j k = Fp2.ofBase (cu 0 * u_j j0 k + cu 1 * v_j j0 k) +
            Fp2.I * Fp2.ofBase (cv 0 * u_j j0 k + cv 1 * v_j j0 k) := by
          intro k
          have hu_k : u_j j k = cu 0 * u_j j0 k + cu 1 * v_j j0 k := by
            have := congrFun hcu k; simpa [Fin.sum_univ_two] using this.symm
          have hv_k : v_j j k = cv 0 * u_j j0 k + cv 1 * v_j j0 k := by
            have := congrFun hcv k; simpa [Fin.sum_univ_two] using this.symm
          rw [hq_split j k, hu_k, hv_k]
        have hc_ne : cu 0 ≠ 0 ∨ cu 1 ≠ 0 ∨ cv 0 ≠ 0 ∨ cv 1 ≠ 0 := by
          by_contra h0; push Not at h0
          apply hq_ne j; funext k; rw [hrep k, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; simp [Fp2.ofBase_zero]
        have hiso' : L_form_Fp2 (fun k => Fp2.ofBase (cu 0 * u_j j0 k + cu 1 * v_j j0 k) +
            Fp2.I * Fp2.ofBase (cv 0 * u_j j0 k + cv 1 * v_j j0 k))
            (fun k => Fp2.ofBase (cu 0 * u_j j0 k + cu 1 * v_j j0 k) +
            Fp2.I * Fp2.ofBase (cv 0 * u_j j0 k + cv 1 * v_j j0 k)) = 0 := by
          have heqf : (fun k => Fp2.ofBase (cu 0 * u_j j0 k + cu 1 * v_j j0 k) +
              Fp2.I * Fp2.ofBase (cv 0 * u_j j0 k + cv 1 * v_j j0 k)) = q_j j :=
            funext fun k => (hrep k).symm
          rw [heqf]; exact hq_iso j
        rcases nonreal_two_roots_in_V hp4 hp0.2.2.2.1 rfl hp0.2.1.symm hp0.2.2.1 hiso' hc_ne with hpos | hneg
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjF, by
            rcases hpos with ⟨z, hz, hzk⟩; exact ⟨z, hz, fun k => (hrep k).trans (hzk k)⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjF, by
            rcases hneg with ⟨z, hz, hzk⟩; exact ⟨z, hz, fun k => (hrep k).trans (hzk k)⟩⟩)
      -- Helper: if `q_j j₁` and `q_j j₂` are nonzero `F_{p^2}`-multiples of each other, then `L_line j₁ = L_line j₂`!
      have hprop_eq_line : ∀ j₁ j₂ : Fin r, (∃ z : Fp2 p, z ≠ 0 ∧ ∀ k, q_j j₁ k = z * q_j j₂ k) →
          L_line j₁ = L_line j₂ := by
        intro j₁ j₂ ⟨z, hz, hqz⟩
        have hpl : ∀ k, pluckerOfLine (a_j j₁) (d_j j₁) k = z * pluckerOfLine (a_j j₂) (d_j j₂) k := by
          intro k
          have h1 : pluckerOfLine (a_j j₁) (d_j j₁) = phiMap (q_j j₁) := (phiMap_phiInv hp4 _).symm
          have h2 : pluckerOfLine (a_j j₂) (d_j j₂) = phiMap (q_j j₂) := (phiMap_phiInv hp4 _).symm
          rw [h1, h2]
          fin_cases k <;> simp [phiMap, hqz] <;> ring
        have hd1 : (d_j j₁).1 = z * (d_j j₂).1 := by simpa [pluckerOfLine] using hpl 0
        have hd2 : (d_j j₁).2.1 = z * (d_j j₂).2.1 := by
          have := hpl 1; simp only [pluckerOfLine, Matrix.cons_val_one, Matrix.cons_val_zero] at this
          linear_combination this
        have hd3 : (d_j j₁).2.2 = z * (d_j j₂).2.2 := by
          have := hpl 2; simp only [pluckerOfLine, Matrix.cons_val] at this
          linear_combination this
        have hcr1 : ((a_j j₁).2.1 - (a_j j₂).2.1) * (d_j j₂).2.2 = ((a_j j₁).2.2 - (a_j j₂).2.2) * (d_j j₂).2.1 := by
          have := hpl 3; simp only [pluckerOfLine, Matrix.cons_val, hd2, hd3] at this
          have : z * (((a_j j₁).2.1 - (a_j j₂).2.1) * (d_j j₂).2.2 - ((a_j j₁).2.2 - (a_j j₂).2.2) * (d_j j₂).2.1) = 0 := by
            linear_combination this
          exact sub_eq_zero.mp ((Fp2.mul_eq_zero_of_mod_four hp4 this).resolve_left hz)
        have hcr2 : ((a_j j₁).1 - (a_j j₂).1) * (d_j j₂).2.2 = ((a_j j₁).2.2 - (a_j j₂).2.2) * (d_j j₂).1 := by
          have := hpl 4; simp only [pluckerOfLine, Matrix.cons_val, hd1, hd3] at this
          have : z * (((a_j j₁).1 - (a_j j₂).1) * (d_j j₂).2.2 - ((a_j j₁).2.2 - (a_j j₂).2.2) * (d_j j₂).1) = 0 := by
            linear_combination -this
          exact sub_eq_zero.mp ((Fp2.mul_eq_zero_of_mod_four hp4 this).resolve_left hz)
        have hcr3 : ((a_j j₁).2.1 - (a_j j₂).2.1) * (d_j j₂).1 = ((a_j j₁).1 - (a_j j₂).1) * (d_j j₂).2.1 := by
          have := hpl 5; simp only [pluckerOfLine, Matrix.cons_val, hd1, hd2] at this
          have : z * (((a_j j₁).2.1 - (a_j j₂).2.1) * (d_j j₂).1 - ((a_j j₁).1 - (a_j j₂).1) * (d_j j₂).2.1) = 0 := by
            linear_combination -this
          exact sub_eq_zero.mp ((Fp2.mul_eq_zero_of_mod_four hp4 this).resolve_left hz)
        -- Since `d_j j₂ ≠ 0`, `a_j j₁ - a_j j₂ = t₀ • d_j j₂` for some `t₀ : Fp2 p`!
        have hex_t0 : ∃ t0 : Fp2 p,
            (a_j j₁).1 = (a_j j₂).1 + t0 * (d_j j₂).1 ∧
            (a_j j₁).2.1 = (a_j j₂).2.1 + t0 * (d_j j₂).2.1 ∧
            (a_j j₁).2.2 = (a_j j₂).2.2 + t0 * (d_j j₂).2.2 := by
          by_cases h1 : (d_j j₂).1 ≠ 0
          · refine ⟨((a_j j₁).1 - (a_j j₂).1) * Fp2.inv (d_j j₂).1, ?_, ?_, ?_⟩
            · have hi := Fp2.mul_inv_cancel_of_mod_four hp4 h1; linear_combination -((a_j j₁).1 - (a_j j₂).1) * hi
            · have hi := Fp2.mul_inv_cancel_of_mod_four hp4 h1; linear_combination -((a_j j₁).2.1 - (a_j j₂).2.1) * hi + Fp2.inv (d_j j₂).1 * hcr3
            · have hi := Fp2.mul_inv_cancel_of_mod_four hp4 h1; linear_combination -((a_j j₁).2.2 - (a_j j₂).2.2) * hi - Fp2.inv (d_j j₂).1 * hcr2
          · push Not at h1
            by_cases h2 : (d_j j₂).2.1 ≠ 0
            · refine ⟨((a_j j₁).2.1 - (a_j j₂).2.1) * Fp2.inv (d_j j₂).2.1, ?_, ?_, ?_⟩
              · rw [h1, mul_zero, add_zero]; rw [h1, mul_zero] at hcr3
                exact sub_eq_zero.mp ((Fp2.mul_eq_zero_of_mod_four hp4 hcr3.symm).resolve_right h2)
              · have hi := Fp2.mul_inv_cancel_of_mod_four hp4 h2; linear_combination -((a_j j₁).2.1 - (a_j j₂).2.1) * hi
              · have hi := Fp2.mul_inv_cancel_of_mod_four hp4 h2; linear_combination -((a_j j₁).2.2 - (a_j j₂).2.2) * hi - Fp2.inv (d_j j₂).2.1 * hcr1
            · push Not at h2
              have h3 : (d_j j₂).2.2 ≠ 0 := fun h30 => hd_ne j₂ (Prod.ext h1 (Prod.ext h2 h30))
              refine ⟨((a_j j₁).2.2 - (a_j j₂).2.2) * Fp2.inv (d_j j₂).2.2, ?_, ?_, ?_⟩
              · rw [h1, mul_zero, add_zero]; rw [h1, mul_zero] at hcr2
                exact sub_eq_zero.mp ((Fp2.mul_eq_zero_of_mod_four hp4 hcr2).resolve_right h3)
              · rw [h2, mul_zero, add_zero]; rw [h2, mul_zero] at hcr1
                exact sub_eq_zero.mp ((Fp2.mul_eq_zero_of_mod_four hp4 hcr1).resolve_right h3)
              · have hi := Fp2.mul_inv_cancel_of_mod_four hp4 h3; linear_combination -((a_j j₁).2.2 - (a_j j₂).2.2) * hi
        rcases hex_t0 with ⟨t0, ht01, ht02, ht03⟩
        have hzinv := Fp2.mul_inv_cancel_of_mod_four hp4 hz
        rw [hL_eq j₁, hL_eq j₂]; ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨t0 + t * z, Prod.ext (by rw [ht01, hd1]; ring)
            (Prod.ext (by rw [ht02, hd2]; ring) (by rw [ht03, hd3]; ring))⟩
        · rintro ⟨t, rfl⟩
          exact ⟨(t - t0) * Fp2.inv z, Prod.ext (by rw [ht01, hd1]; linear_combination (t - t0) * (d_j j₂).1 * hzinv)
            (Prod.ext (by rw [ht02, hd2]; linear_combination (t - t0) * (d_j j₂).2.1 * hzinv)
              (by rw [ht03, hd3]; linear_combination (t - t0) * (d_j j₂).2.2 * hzinv))⟩
      -- Both `F_pos` and `F_neg` have size `≤ 1` (since `L_line` is injective on `Fin r`!).
      -- We'll prove `hL_inj` from `heavy_line_pruning`'s disjointness property below!
      have hFpos_le1 : F_pos.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ h1 j₂ h2
        by_contra hne
        obtain ⟨z₁, hz₁, hq1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨z₂, hz₂, hq2⟩ := (Finset.mem_filter.mp h2).2
        have hzinv := Fp2.mul_inv_cancel_of_mod_four hp4 hz₂
        have hprop : ∃ z : Fp2 p, z ≠ 0 ∧ ∀ k, q_j j₁ k = z * q_j j₂ k := by
          refine ⟨z₁ * Fp2.inv z₂, fun h => (Fp2.mul_eq_zero_of_mod_four hp4 h).elim hz₁ (fun hi => by
            rw [hi, mul_zero] at hzinv; exact one_ne_zero (congrArg Fp2.re hzinv.symm)), fun k => ?_⟩
          rw [hq1 k, hq2 k]; linear_combination -z₁ * (Fp2.ofBase (u_j j0 k) + Fp2.I * Fp2.ofBase (v_j j0 k)) * hzinv
        have hLeq := hprop_eq_line j₁ j₂ hprop
        -- Contradicts `heavy_line_pruning`: `L_line j₁ ≠ L_line j₂` for `j₁ ≠ j₂`!
        exact hL_distinct j₁ j₂ hne hLeq
      have hFneg_le1 : F_neg.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ h1 j₂ h2
        by_contra hne
        obtain ⟨z₁, hz₁, hq1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨z₂, hz₂, hq2⟩ := (Finset.mem_filter.mp h2).2
        have hzinv := Fp2.mul_inv_cancel_of_mod_four hp4 hz₂
        have hprop : ∃ z : Fp2 p, z ≠ 0 ∧ ∀ k, q_j j₁ k = z * q_j j₂ k := by
          refine ⟨z₁ * Fp2.inv z₂, fun h => (Fp2.mul_eq_zero_of_mod_four hp4 h).elim hz₁ (fun hi => by
            rw [hi, mul_zero] at hzinv; exact one_ne_zero (congrArg Fp2.re hzinv.symm)), fun k => ?_⟩
          rw [hq1 k, hq2 k]; linear_combination -z₁ * (Fp2.ofBase (u_j j0 k) - Fp2.I * Fp2.ofBase (v_j j0 k)) * hzinv
        exact hL_distinct j₁ j₂ hne (hprop_eq_line j₁ j₂ hprop)
      calc F.card ≤ (F_pos ∪ F_neg).card := Finset.card_le_card hF_cov
        _ ≤ F_pos.card + F_neg.card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hFpos_le1 hFneg_le1
    -- Any two distinct `V₁, V₂ ∈ V_set` satisfy `finrank (V₁ ⊔ V₂) ≥ 3`, so by Lemma 1(a),
    -- `|{u ∈ U : qEmbed u ∈ (V₁ ⊔ V₂)^⊥}| ≤ 6 L`!
    have hpair_le_6L : ∀ V₁ ∈ V_set, ∀ V₂ ∈ V_set, V₁ ≠ V₂ →
        (U.filter (fun u => (∀ x ∈ V₁, L_form (qEmbed u) x = 0) ∧
          (∀ x ∈ V₂, L_form (qEmbed u) x = 0))).card ≤ 6 * L := by
      intro V₁ hV₁ V₂ hV₂ hne
      rcases Finset.mem_image.mp hV₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hV₂ with ⟨j₂, hj₂, rfl⟩
      have hd1 : Module.finrank (ZMod p) (V_j j₁) = 2 := by
        rw [finrank_span_eq_card (hnr_props j₁ hj₁).1, Fintype.card_fin]
      have hd2 : Module.finrank (ZMod p) (V_j j₂) = 2 := by
        rw [finrank_span_eq_card (hnr_props j₂ hj₂).1, Fintype.card_fin]
      have hdim3 : 3 ≤ Module.finrank (ZMod p) ↥(V_j j₁ ⊔ V_j j₂) := by
        by_contra hlt; push Not at hlt
        have hle : Module.finrank (ZMod p) ↥(V_j j₁ ⊔ V_j j₂) ≤ 2 := by omega
        have heq1 : V_j j₁ = V_j j₁ ⊔ V_j j₂ := Submodule.eq_of_le_of_finrank_eq le_sup_left (by
          have : Module.finrank (ZMod p) ↥(V_j j₁) ≤ Module.finrank (ZMod p) ↥(V_j j₁ ⊔ V_j j₂) :=
            Submodule.finrank_mono le_sup_left
          omega)
        have heq2 : V_j j₂ = V_j j₁ ⊔ V_j j₂ := Submodule.eq_of_le_of_finrank_eq le_sup_right (by
          have : Module.finrank (ZMod p) ↥(V_j j₂) ≤ Module.finrank (ZMod p) ↥(V_j j₁ ⊔ V_j j₂) :=
            Submodule.finrank_mono le_sup_right
          omega)
        exact hne (heq1.trans heq2.symm)
      have hsub : U.filter (fun u => (∀ x ∈ V_j j₁, L_form (qEmbed u) x = 0) ∧
            (∀ x ∈ V_j j₂, L_form (qEmbed u) x = 0)) ⊆
          (VPrimeT N T).filter (fun u => ∀ w ∈ V_j j₁ ⊔ V_j j₂, L_form (qEmbed u) w = 0) := by
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hU_sub hu'.1, fun w hw => ?_⟩
        rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
        rw [L_form_add_right, hu'.2.1 x hx, hu'.2.2 y hy, add_zero]
      exact (Finset.card_le_card hsub).trans (subspace_three_bound hp4 N T hT (V_j j₁ ⊔ V_j j₂) hdim3)
    -- Double-counting + Cauchy–Schwarz (eq. (26) of `main.tex`):
    let d_u (u : F4 p) : ℕ := (V_set.filter (fun V => ∀ x ∈ V, L_form (qEmbed u) x = 0)).card
    have hsum_du_ge : (h : ℝ) / 2 * (∑ j ∈ J_nonreal, ((S_pruned j).card : ℝ)) ≤
        ∑ u ∈ U, (d_u u : ℝ) := by
      have hswap : ∑ u ∈ U, d_u u =
          ∑ V ∈ V_set, (U.filter (fun u => ∀ x ∈ V, L_form (qEmbed u) x = 0)).card := by
        simp only [d_u, Finset.card_filter]; exact Finset.sum_comm
      have hnat : ∑ j ∈ J_nonreal, h * (S_pruned j).card ≤ 2 * ∑ u ∈ U, d_u u := by
        rw [hswap, Finset.mul_sum]
        calc ∑ j ∈ J_nonreal, h * (S_pruned j).card
            ≤ ∑ j ∈ J_nonreal, (U.filter (fun u => ∀ x ∈ V_j j, L_form (qEmbed u) x = 0)).card :=
              Finset.sum_le_sum fun j hj => hSj_le_orth j hj
          _ = ∑ V ∈ V_set, ∑ _j ∈ J_nonreal.filter (fun j => V_j j = V),
                (U.filter (fun u => ∀ x ∈ V, L_form (qEmbed u) x = 0)).card := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := V_j) (fun j hj => Finset.mem_image_of_mem _ hj)]
              refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun j hj => ?_
              rw [(Finset.mem_filter.mp hj).2]
          _ = ∑ V ∈ V_set, (J_nonreal.filter (fun j => V_j j = V)).card *
                (U.filter (fun u => ∀ x ∈ V, L_form (qEmbed u) x = 0)).card := by
              refine Finset.sum_congr rfl fun V _ => by simp
          _ ≤ ∑ V ∈ V_set, 2 * (U.filter (fun u => ∀ x ∈ V, L_form (qEmbed u) x = 0)).card :=
              Finset.sum_le_sum fun V hV => Nat.mul_le_mul_right _ (hfiber_le2 V hV)
      have hr : (h : ℝ) * ∑ j ∈ J_nonreal, ((S_pruned j).card : ℝ) ≤ 2 * ∑ u ∈ U, (d_u u : ℝ) := by
        have : ((∑ j ∈ J_nonreal, h * (S_pruned j).card : ℕ) : ℝ) ≤ ((2 * ∑ u ∈ U, d_u u : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_sum, Finset.mul_sum] using this
      linarith
    have hsum_pairs_le : (∑ u ∈ U, d_u u * (d_u u - 1)) ≤ 6 * L * r2 ^ 2 := by
      -- `∑_{u ∈ U} d_u (d_u - 1) = ∑_{V₁ ≠ V₂ ∈ V_set} |{u ∈ U : q_u ∈ (V₁ ⊔ V₂)^⊥}| ≤ 6 L * r2 * (r2 - 1) ≤ 6 L r2^2`!
      have hswap : ∑ u ∈ U, d_u u * (d_u u - 1) =
          ∑ VV ∈ (V_set ×ˢ V_set).filter (fun VV => VV.1 ≠ VV.2),
            (U.filter (fun u => (∀ x ∈ VV.1, L_form (qEmbed u) x = 0) ∧
              (∀ x ∈ VV.2, L_form (qEmbed u) x = 0))).card := by
        have hLHS : ∀ u, d_u u * (d_u u - 1) =
            (((V_set.filter (fun V => ∀ x ∈ V, L_form (qEmbed u) x = 0)) ×ˢ
              (V_set.filter (fun V => ∀ x ∈ V, L_form (qEmbed u) x = 0))).filter (fun VV => VV.1 ≠ VV.2)).card := by
          intro u
          let A := V_set.filter (fun V => ∀ x ∈ V, L_form (qEmbed u) x = 0)
          have hdiag : ((A ×ˢ A).filter (fun VV => VV.1 = VV.2)).card = A.card := by
            refine Finset.card_bij (fun VV _ => VV.1) ?_ ?_ ?_
            · intro VV hVV; exact (Finset.mem_product.mp (Finset.mem_filter.mp hVV).1).1
            · intro a ha b hb heq
              exact Prod.ext heq ((Finset.mem_filter.mp ha).2.symm.trans (heq.trans (Finset.mem_filter.mp hb).2))
            · intro V hV; exact ⟨(V, V), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hV, hV⟩, rfl⟩, rfl⟩
          have hsum := card_filter_add_card_filter_not (A ×ˢ A) (fun VV => VV.1 = VV.2)
          rw [hdiag, Finset.card_product] at hsum
          change A.card * (A.card - 1) = _
          cases hA : A.card with
          | zero => rw [hA] at hsum; simp only [Nat.zero_mul, zero_add] at hsum; exact hsum.symm
          | succ m => rw [hA] at hsum; simp only [Nat.add_sub_cancel]; nlinarith
        simp_rw [hLHS, Finset.card_filter]
        calc ∑ u ∈ U, (∑ VV ∈ V_set.filter (fun V => ∀ x ∈ V, L_form (qEmbed u) x = 0) ×ˢ
                V_set.filter (fun V => ∀ x ∈ V, L_form (qEmbed u) x = 0),
                (if VV.1 ≠ VV.2 then (1 : ℕ) else 0))
            = ∑ u ∈ U, (∑ VV ∈ (V_set ×ˢ V_set).filter (fun VV => VV.1 ≠ VV.2),
                (if (∀ x ∈ VV.1, L_form (qEmbed u) x = 0) ∧ (∀ x ∈ VV.2, L_form (qEmbed u) x = 0) then (1 : ℕ) else 0)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext ⟨V₁, V₂⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
          _ = _ := Finset.sum_comm
      rw [hswap]
      calc _ ≤ ∑ _VV ∈ (V_set ×ˢ V_set).filter (fun VV => VV.1 ≠ VV.2), (6 * L) :=
            Finset.sum_le_sum fun VV hVV => by
              have h' := Finset.mem_filter.mp hVV
              have hm := Finset.mem_product.mp h'.1
              exact hpair_le_6L VV.1 hm.1 VV.2 hm.2 h'.2
        _ = ((V_set ×ˢ V_set).filter (fun VV => VV.1 ≠ VV.2)).card * (6 * L) := by simp
        _ ≤ (V_set ×ˢ V_set).card * (6 * L) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = 6 * L * r2 ^ 2 := by rw [Finset.card_product, sq]; ring
    -- Cauchy–Schwarz on `∑ d_u`: for every `d : ℕ`, `d ≤ 1 + √(2 * d * (d - 1))` (actually `d^2 ≤ 1 + 2 d(d-1)`?
    -- Wait: for `d ≥ 2`, `d^2 ≤ 2 d(d - 1)`! And for `d ≤ 1`, `d ≤ 1`.
    -- So `∑ d_u = ∑_{d_u ≤ 1} d_u + ∑_{d_u ≥ 2} d_u ≤ s + √(s * ∑_{d_u ≥ 2} d_u^2) ≤ s + √(2 s * 6 L r2^2) = s + √(12 L s) * r2`!).
    have hsum_du_le : (∑ u ∈ U, (d_u u : ℝ)) ≤ (s : ℝ) + Real.sqrt (12 * (L : ℝ) * (s : ℝ)) * (r2 : ℝ) := by
      let U_big := U.filter (fun u => 2 ≤ d_u u)
      have hsplit_u : ∑ u ∈ U, (d_u u : ℝ) ≤ (s : ℝ) + ∑ u ∈ U_big, (d_u u : ℝ) := by
        have h := Finset.sum_filter_add_sum_filter_not U (fun u => 2 ≤ d_u u) (fun u => (d_u u : ℝ))
        have hsmall_u : ∑ u ∈ U.filter (fun u => ¬ 2 ≤ d_u u), (d_u u : ℝ) ≤ (s : ℝ) := by
          calc _ ≤ ∑ _u ∈ U.filter (fun u => ¬ 2 ≤ d_u u), (1 : ℝ) :=
                Finset.sum_le_sum fun u hu => by
                  have := (Finset.mem_filter.mp hu).2; exact_mod_cast (by omega : d_u u ≤ 1)
            _ = ((U.filter (fun u => ¬ 2 ≤ d_u u)).card : ℝ) := by simp
            _ ≤ (s : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        linarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq U_big (fun _ => (1 : ℝ)) (fun u => (d_u u : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsq_le : ∑ u ∈ U_big, (d_u u : ℝ) ^ 2 ≤ 12 * (L : ℝ) * (r2 : ℝ) ^ 2 := by
        have hnat : ∑ u ∈ U_big, d_u u ^ 2 ≤ 2 * ∑ u ∈ U, d_u u * (d_u u - 1) := by
          rw [Finset.mul_sum]
          calc ∑ u ∈ U_big, d_u u ^ 2
              ≤ ∑ u ∈ U_big, 2 * (d_u u * (d_u u - 1)) := Finset.sum_le_sum fun u hu => by
                have h2 : 2 ≤ d_u u := (Finset.mem_filter.mp hu).2
                cases hd : d_u u with
                | zero => omega
                | succ m =>
                  rw [hd] at h2; simp only [Nat.add_sub_cancel]; nlinarith
            _ ≤ ∑ u ∈ U, 2 * (d_u u * (d_u u - 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
        have hnat2 : ∑ u ∈ U_big, d_u u ^ 2 ≤ 12 * L * r2 ^ 2 := by
          calc _ ≤ 2 * (6 * L * r2 ^ 2) := hnat.trans (Nat.mul_le_mul_left 2 hsum_pairs_le)
            _ = 12 * L * r2 ^ 2 := by ring
        have : ((∑ u ∈ U_big, d_u u ^ 2 : ℕ) : ℝ) ≤ ((12 * L * r2 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat2
        simpa [Nat.cast_sum] using this
      have hUbig_le : (U_big.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have hbig_sq : (∑ u ∈ U_big, (d_u u : ℝ)) ^ 2 ≤ (Real.sqrt (12 * (L : ℝ) * (s : ℝ)) * (r2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hL_pos)) (le_of_lt hs_pos))]
        have h1 : (U_big.card : ℝ) * (∑ u ∈ U_big, (d_u u : ℝ) ^ 2) ≤ (s : ℝ) * (12 * (L : ℝ) * (r2 : ℝ) ^ 2) :=
          mul_le_mul hUbig_le hsq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hs_pos)
        linarith
      have hbig_le : ∑ u ∈ U_big, (d_u u : ℝ) ≤ Real.sqrt (12 * (L : ℝ) * (s : ℝ)) * (r2 : ℝ) := by
        have hnn1 : 0 ≤ ∑ u ∈ U_big, (d_u u : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hnn2 : 0 ≤ Real.sqrt (12 * (L : ℝ) * (s : ℝ)) * (r2 : ℝ) :=
          mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
        nlinarith
      linarith
    -- Combine: `(h / 8) M' ≤ (h / 2) ∑ |S_j| ≤ s + √(12 L s) * (32 C_R s / h^2)`
    -- `⇒ M' ≤ 8 s / h + 256 √12 C_R √L s^{3/2} / h^3 ≤ (1 / 2) C_0 B`!
    have hsqrt_12 : Real.sqrt (12 * (L : ℝ) * (s : ℝ)) ≤ 4 * Real.sqrt (L : ℝ) * Real.sqrt (s : ℝ) := by
      rw [Real.sqrt_mul (mul_nonneg (by norm_num) (le_of_lt hL_pos)), Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 12 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), Real.sqrt_nonneg 12]
      have h1 : 0 ≤ Real.sqrt (L : ℝ) * Real.sqrt (s : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hs32 : (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hr2_lt : (r2 : ℝ) ≤ 32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2 := le_of_lt (lt_of_le_of_lt hr2_le hr_bound)
    have hprod_le : Real.sqrt (12 * (L : ℝ) * (s : ℝ)) * (r2 : ℝ) ≤
        128 * hrud.C_R * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) := by
      have h1 := mul_le_mul hsqrt_12 hr2_lt (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      have heq : 4 * Real.sqrt (L : ℝ) * Real.sqrt (s : ℝ) * (32 * hrud.C_R * (s : ℝ) / (h : ℝ) ^ 2) =
          128 * hrud.C_R * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) := by
        rw [← hs32]; ring
      linarith
    have hM'_2B : (M' : ℝ) ≤ 8 * ((s : ℝ) / (h : ℝ)) +
        1024 * hrud.C_R * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 3) := by
      have h1 : (h : ℝ) * ((M' : ℝ) / 8) ≤
          (s : ℝ) + 128 * hrud.C_R * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2) := by
        nlinarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hh_pos)
      have hLHS : (h : ℝ) * ((M' : ℝ) / 8) / (h : ℝ) = (M' : ℝ) / 8 := by field_simp [ne_of_gt hh_pos]
      have hRHS : ((s : ℝ) + 128 * hrud.C_R * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 2)) / (h : ℝ) =
          (s : ℝ) / (h : ℝ) + 128 * hrud.C_R * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 3) := by
        field_simp [ne_of_gt hh_pos]
      rw [hLHS, hRHS] at h2
      linarith
    have hsum_B : (s : ℝ) / (h : ℝ) + Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 3 ≤
        B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by
      unfold B_rich; linarith [hB_terms.1, hB_terms.2.1, hB_terms.2.2.2.1]
    have hC0_big : 3000 * hrud.C_R ≤ C_0 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hcoef : 1024 * hrud.C_R ≤ (1 / 2) * C_0 := by linarith
    have h8_le : 8 ≤ 1024 * hrud.C_R := by linarith
    calc (M' : ℝ)
        ≤ 8 * ((s : ℝ) / (h : ℝ)) + 1024 * hrud.C_R * (Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 3) := hM'_2B
      _ ≤ (1024 * hrud.C_R) * ((s : ℝ) / (h : ℝ) + Real.sqrt (L : ℝ) * (s : ℝ) ^ ((3 : ℝ) / 2) / (h : ℝ) ^ 3) := by
          have hsh := hB_terms.2.2.2.2
          have hterm := mul_le_mul_of_nonneg_right h8_le hsh
          linarith
      _ ≤ ((1 / 2) * C_0) * B_rich (s : ℝ) (L : ℝ) (h : ℝ) :=
          mul_le_mul hcoef hsum_B (add_nonneg hB_terms.2.2.2.2 hB_terms.2.2.1) (by linarith)
      _ = (1 / 2) * C_0 * B_rich (s : ℝ) (L : ℝ) (h : ℝ) := by ring

end Lemma4Main

end InfoTheory.PaperProofs.ExplicitRipMatricesBarriers
