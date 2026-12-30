import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.Definitions

/-!
# Proposition 2: Fractional Clique-Cover Product Reductions

Formalizes Proposition 2 of the paper:
- `prop_frac_red_alphaStar`: `\alpha_*(G ⊠ H) ≤ \bar{\chi}_f(G) * \alpha_*^{\mathrm{frac}}(H)`
- `prop_frac_red_disjoint`: `\alpha_*(r · H) ≤ r * \alpha_*^{\mathrm{frac}}(H)`
- `prop_frac_red_alphaP`: `\alpha_p(G ⊠ H) ≤ \bar{\chi}_f(G) * \alpha_p(H)`
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

open InfoTheory

/-- Pairwise orthogonal projections sum to at most `I_d`. -/
lemma sum_ortho_proj_le_one {ι : Type*} {d : ℕ} (s : Finset ι)
    (P : ι → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ i ∈ s, (P i).IsHermitian)
    (hI : ∀ i ∈ s, P i * P i = P i)
    (hO : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    (1 - ∑ i ∈ s, P i).PosSemidef := by
  have hS_herm : (∑ i ∈ s, P i).IsHermitian := isHermitian_sum s P hH
  have hS_idemp : (∑ i ∈ s, P i) * (∑ i ∈ s, P i) = ∑ i ∈ s, P i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hI i hi
    · intro j hj hji; exact hO i hi j hj hji.symm
    · intro hni; exact absurd hi hni
  have h1S_herm : (1 - ∑ i ∈ s, P i).IsHermitian := Matrix.isHermitian_one.sub hS_herm
  have h1S_idemp : (1 - ∑ i ∈ s, P i) * (1 - ∑ i ∈ s, P i) = 1 - ∑ i ∈ s, P i := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hS_idemp]
    abel
  exact posSemidef_of_herm_idemp h1S_herm h1S_idemp

/-- Boundedness of `alphaStarFrac G` by `|V|`. -/
lemma alphaStarFrac_code_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {m d : ℕ}
    (C : FracEACode G m d) :
    (∑ i : Fin m, ∑ x : V, (C.S i x).trace.re) / C.H.trace.re ≤ (Fintype.card V : ℝ) := by
  classical
  rw [div_le_iff₀ C.trace_H_pos]
  rw [Finset.sum_comm]
  have h_each : ∀ x : V, ∑ i : Fin m, (C.S i x).trace.re ≤ C.H.trace.re := by
    intro x
    let P : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => suppProj (C.pos i x)
    have hP_pos : ∀ i, (P i).PosSemidef := fun i => suppProj_posSemidef (C.pos i x)
    have hP_le : (1 - ∑ i : Fin m, P i).PosSemidef :=
      sum_ortho_proj_le_one Finset.univ P
        (fun i _ => suppProj_isHermitian (C.pos i x))
        (fun i _ => suppProj_idemp (C.pos i x))
        (fun i _ j _ hij => suppProj_mul_suppProj_eq_zero (C.pos i x) (C.pos j x)
          (C.ortho i j x x hij (Or.inl rfl)))
    have hH_pos : C.H.PosSemidef := by
      have i0 : Fin m := ⟨0, C.hm⟩
      have h1 := C.sum_le i0
      have h2 := posSemidef_sum Finset.univ (fun y => C.S i0 y) (fun y _ => C.pos i0 y)
      have heq : C.H = (C.H - ∑ y : V, C.S i0 y) + ∑ y : V, C.S i0 y := (sub_add_cancel _ _).symm
      rw [heq]; exact h1.add h2
    have hle_i : ∀ i : Fin m, (C.S i x).trace.re ≤ (P i * C.H).trace.re := by
      intro i
      rw [← suppProj_mul_self (C.pos i x)]
      apply trace_mul_le_of_le (hP_pos i)
      have hrest : (∑ y ∈ Finset.univ.erase x, C.S i y).PosSemidef :=
        posSemidef_sum _ (fun y => C.S i y) (fun y _ => C.pos i y)
      have hdiff : C.H - C.S i x = (C.H - ∑ y : V, C.S i y) + ∑ y ∈ Finset.univ.erase x, C.S i y := by
        have hsum := Finset.add_sum_erase Finset.univ (fun y => C.S i y) (Finset.mem_univ x)
        rw [← hsum]; abel
      rw [hdiff]
      exact (C.sum_le i).add hrest
    calc ∑ i : Fin m, (C.S i x).trace.re
        ≤ ∑ i : Fin m, (P i * C.H).trace.re := Finset.sum_le_sum (fun i _ => hle_i i)
      _ = ((∑ i : Fin m, P i) * C.H).trace.re := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
      _ ≤ (1 * C.H).trace.re := trace_mul_le_of_le_left hP_le hH_pos
      _ = C.H.trace.re := by rw [Matrix.one_mul]
  calc ∑ x : V, ∑ i : Fin m, (C.S i x).trace.re
      ≤ ∑ _x : V, C.H.trace.re := Finset.sum_le_sum (fun x _ => h_each x)
    _ = (Fintype.card V : ℝ) * C.H.trace.re := by simp

lemma alphaStarFrac_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { r : ℝ | ∃ (m d : ℕ) (C : FracEACode G m d),
      r = (∑ i : Fin m, ∑ x : V, (C.S i x).trace.re) / C.H.trace.re } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro r ⟨m, d, C, rfl⟩
  exact alphaStarFrac_code_le_card C

lemma alphaStarFrac_nonneg {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 ≤ alphaStarFrac G := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  let C : FracEACode G 1 1 :=
    { hm := Nat.one_pos
      hd := Nat.one_pos
      S := fun _ x => if x = v0 then 1 else 0
      H := 1
      pos := fun _ x => by split_ifs; exact Matrix.PosSemidef.one; exact Matrix.PosSemidef.zero
      sum_le := fun _ => by simp [Matrix.PosSemidef.zero]
      trace_H_pos := by simp
      ortho := fun i j _ _ hij _ => absurd (Subsingleton.elim i j) hij }
  have hmem : (∑ i : Fin 1, ∑ x : V, (C.S i x).trace.re) / C.H.trace.re ∈
      { r : ℝ | ∃ (m d : ℕ) (C : FracEACode G m d),
        r = (∑ i : Fin m, ∑ x : V, (C.S i x).trace.re) / C.H.trace.re } := ⟨1, 1, C, rfl⟩
  have h0 : 0 ≤ (∑ i : Fin 1, ∑ x : V, (C.S i x).trace.re) / C.H.trace.re :=
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ =>
      trace_re_nonneg_of_posSemidef (C.pos i x)) (le_of_lt C.trace_H_pos)
  exact h0.trans (le_csSup (alphaStarFrac_bddAbove G) hmem)

lemma alphaP_code_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (C : ProjPacking G d) :
    (∑ x : V, (C.P x).trace.re) / (d : ℝ) ≤ (Fintype.card V : ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr C.hd
  rw [div_le_iff₀ hd]
  have h_each : ∀ x : V, (C.P x).trace.re ≤ (d : ℝ) := by
    intro x
    have hle : (1 - C.P x).PosSemidef := by
      have h1 := sum_ortho_proj_le_one ({x} : Finset V) C.P
        (fun y _ => C.herm y) (fun y _ => C.idemp y) (fun y hy z hz hyz => by
          simp at hy hz; exact absurd (hy.trans hz.symm) hyz)
      simpa using h1
    have htr := trace_re_nonneg_of_posSemidef hle
    rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [Complex.natCast_re] at htr
    linarith
  calc ∑ x : V, (C.P x).trace.re ≤ ∑ _x : V, (d : ℝ) := Finset.sum_le_sum (fun x _ => h_each x)
    _ = (Fintype.card V : ℝ) * (d : ℝ) := by simp

lemma alphaP_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { r : ℝ | ∃ (d : ℕ) (C : ProjPacking G d),
      r = (∑ x : V, (C.P x).trace.re) / (d : ℝ) } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro r ⟨d, C, rfl⟩
  exact alphaP_code_le_card C

lemma alphaP_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ alphaP G := by
  let C : ProjPacking G 1 :=
    { hd := Nat.one_pos
      P := fun _ => 0
      herm := fun _ => Matrix.isHermitian_zero
      idemp := fun _ => by simp
      ortho := fun _ _ _ => by simp }
  have hmem : (0 : ℝ) ∈ { r : ℝ | ∃ (d : ℕ) (C : ProjPacking G d),
      r = (∑ x : V, (C.P x).trace.re) / (d : ℝ) } := ⟨1, C, by simp [C]⟩
  exact le_csSup (alphaP_bddAbove G) hmem

lemma fracCliqueCoverNumber_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    { s : ℝ | ∃ C : FracCliqueCover G, s = ∑ j : Fin C.numCliques, C.weight j }.Nonempty := by
  let e := Fintype.equivFin V
  let C : FracCliqueCover G :=
    { numCliques := Fintype.card V
      clique := fun j => {e.symm j}
      weight := fun _ => 1
      isClique := fun j => by simp [SimpleGraph.isClique_singleton]
      nonneg := fun _ => zero_le_one
      covers := fun x => by
        have h : ∑ j : Fin (Fintype.card V), (if x ∈ ({e.symm j} : Finset V) then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single (e x)]
          · simp
          · intro j _ hj
            have : x ≠ e.symm j := fun h => hj (by rw [h, e.apply_symm_apply])
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith }
  exact ⟨_, C, rfl⟩

lemma fracCliqueCoverNumber_bddBelow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddBelow { s : ℝ | ∃ C : FracCliqueCover G, s = ∑ j : Fin C.numCliques, C.weight j } := by
  refine ⟨0, ?_⟩
  rintro s ⟨C, rfl⟩
  exact Finset.sum_nonneg fun j _ => C.nonneg j

lemma fracCliqueCoverNumber_bot_le (r : ℕ) :
    fracCliqueCoverNumber (⊥ : SimpleGraph (Fin r)) ≤ (r : ℝ) := by
  let C : FracCliqueCover (⊥ : SimpleGraph (Fin r)) :=
    { numCliques := r
      clique := fun j => {j}
      weight := fun _ => 1
      isClique := fun j => by simp [SimpleGraph.isClique_singleton]
      nonneg := fun _ => zero_le_one
      covers := fun x => by
        have h : ∑ j : Fin r, (if x ∈ ({j} : Finset (Fin r)) then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith }
  have hmem : (r : ℝ) ∈ { s : ℝ | ∃ C' : FracCliqueCover (⊥ : SimpleGraph (Fin r)),
      s = ∑ j : Fin C'.numCliques, C'.weight j } := ⟨C, by simp [C]⟩
  exact csInf_le (fracCliqueCoverNumber_bddBelow _) hmem

/-- Core inequality for Proposition 2: any EA code of size `m` on `G ⊠ H` satisfies
    `m ≤ \bar{\chi}_f(G) * \alpha_*^{\mathrm{frac}}(H)`. -/
theorem eaCode_strongProd_le {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {m d : ℕ}
    (code : EAZeroErrorCode (strongProd G H) m d) :
    (m : ℝ) ≤ fracCliqueCoverNumber G * alphaStarFrac H := by
  have hH_tr : code.H.trace.re = 1 := by rw [code.trace_H]; simp
  have hH_pos : 0 < code.H.trace.re := by linarith
  -- First show `m ≤ (∑ w_t) * alphaStarFrac H` for every fractional clique cover `C` of `G`
  have hcover : ∀ C : FracCliqueCover G,
      (m : ℝ) ≤ (∑ t : Fin C.numCliques, C.weight t) * alphaStarFrac H := by
    intro C
    have h_each : ∀ t : Fin C.numCliques,
        ∑ i : Fin m, ∑ v : W, (∑ u ∈ C.clique t, code.S i (u, v)).trace.re ≤
          alphaStarFrac H := by
      intro t
      let T : Fin m → W → Matrix (Fin d) (Fin d) ℂ :=
        fun i v => ∑ u ∈ C.clique t, code.S i (u, v)
      let fcode : FracEACode H m d :=
        { hm := code.hm
          hd := code.hd
          S := T
          H := code.H
          pos := fun i v => posSemidef_sum (C.clique t) (fun u => code.S i (u, v))
            (fun u _ => code.pos i (u, v))
          sum_le := fun i => by
            have hdiff : code.H - ∑ v : W, T i v =
                ∑ p ∈ Finset.univ.filter (fun p : V × W => p.1 ∉ C.clique t), code.S i p := by
              have hfull : code.H = ∑ p : V × W, code.S i p := (code.sum_eq i).symm
              rw [hfull]
              have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × W))
                (fun p : V × W => p.1 ∈ C.clique t) (fun p => code.S i p)).symm
              have hpart : ∑ p ∈ Finset.univ.filter (fun p : V × W => p.1 ∈ C.clique t), code.S i p =
                  ∑ v : W, T i v := by
                simp only [T]
                rw [Finset.sum_comm]
                rw [← Finset.sum_product']
                apply Finset.sum_congr
                · ext ⟨u, v⟩; simp
                · intro _ _; rfl
              rw [hpart] at hsplit
              rw [hsplit]
              abel
            rw [hdiff]
            exact posSemidef_sum _ (fun p => code.S i p) (fun p _ => code.pos i p)
          trace_H_pos := hH_pos
          ortho := fun i j v v' hij hvv' => by
            simp only [T, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_eq_zero; intro u hu
            apply Finset.sum_eq_zero; intro u' hu'
            apply code.ortho i j (u', v) (u, v') hij
            by_cases heq : (u', v) = (u, v')
            · exact Or.inl heq
            · refine Or.inr ⟨heq, ?_, hvv'⟩
              by_cases huu' : u' = u
              · exact Or.inl huu'
              · exact Or.inr (C.isClique t hu' hu huu') }
      have hle := le_csSup (alphaStarFrac_bddAbove H) ⟨m, d, fcode, rfl⟩
      change (∑ i : Fin m, ∑ v : W, (T i v).trace.re) / code.H.trace.re ≤ alphaStarFrac H at hle
      rwa [hH_tr, div_one] at hle
    have hm_eq : (m : ℝ) = ∑ i : Fin m, ∑ u : V, ∑ v : W, (code.S i (u, v)).trace.re := by
      have h1 : ∀ i : Fin m, ∑ u : V, ∑ v : W, (code.S i (u, v)).trace.re = 1 := by
        intro i
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) (code.sum_eq i)
        rw [Matrix.trace_sum, Complex.re_sum, Fintype.sum_prod_type, hH_tr] at this
        exact this
      simp [h1]
    calc (m : ℝ)
        = ∑ i : Fin m, ∑ u : V, ∑ v : W, (code.S i (u, v)).trace.re := hm_eq
      _ ≤ ∑ i : Fin m, ∑ u : V, (∑ t : Fin C.numCliques, if u ∈ C.clique t then C.weight t else 0) *
            (∑ v : W, (code.S i (u, v)).trace.re) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro u _
          have hnn : 0 ≤ ∑ v : W, (code.S i (u, v)).trace.re :=
            Finset.sum_nonneg fun v _ => trace_re_nonneg_of_posSemidef (code.pos i (u, v))
          nlinarith [C.covers u]
      _ = ∑ t : Fin C.numCliques, C.weight t *
            (∑ i : Fin m, ∑ v : W, (∑ u ∈ C.clique t, code.S i (u, v)).trace.re) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext u
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro t _
          rw [Finset.sum_comm]
          simp only [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          conv_rhs => rw [Finset.sum_comm]
          rw [show C.clique t = Finset.univ.filter (fun u : V => u ∈ C.clique t) by ext u; simp]
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          by_cases hu : u ∈ C.clique t <;> simp [hu]
      _ ≤ ∑ t : Fin C.numCliques, C.weight t * alphaStarFrac H := by
          apply Finset.sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_left (h_each t) (C.nonneg t)
      _ = (∑ t : Fin C.numCliques, C.weight t) * alphaStarFrac H := (Finset.sum_mul _ _ _).symm
  -- Take infimum over all fractional clique covers `C`
  by_cases hα : alphaStarFrac H = 0
  · obtain ⟨s, ⟨C, rfl⟩⟩ := fracCliqueCoverNumber_nonempty G
    have hle := hcover C
    rw [hα, mul_zero] at hle
    rw [hα, mul_zero]; exact hle
  · have hα_pos : 0 < alphaStarFrac H := lt_of_le_of_ne (alphaStarFrac_nonneg H) (Ne.symm hα)
    rw [← div_le_iff₀ hα_pos]
    apply le_csInf (fracCliqueCoverNumber_nonempty G)
    rintro s ⟨C, rfl⟩
    rw [div_le_iff₀ hα_pos]
    exact hcover C

/-- Proposition 2(a): `\alpha_*(G ⊠ H) ≤ \bar{\chi}_f(G) * \alpha_*^{\mathrm{frac}}(H)`. -/
theorem prop_frac_red_alphaStar {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (alphaStar (strongProd G H) : ℝ) ≤ fracCliqueCoverNumber G * alphaStarFrac H := by
  by_cases hne : { m : ℕ | ∃ d : ℕ, Nonempty (EAZeroErrorCode (strongProd G H) m d) }.Nonempty
  · have hbdd : BddAbove { m : ℕ | ∃ d : ℕ, Nonempty (EAZeroErrorCode (strongProd G H) m d) } := by
      refine ⟨Nat.ceil (fracCliqueCoverNumber G * alphaStarFrac H), ?_⟩
      rintro m ⟨d, ⟨code⟩⟩
      exact Nat.cast_le.mp ((eaCode_strongProd_le code).trans (Nat.le_ceil _))
    obtain ⟨d, ⟨code⟩⟩ := Nat.sSup_mem hne hbdd
    exact eaCode_strongProd_le code
  · have h0 : alphaStar (strongProd G H) = 0 := by
      unfold alphaStar
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (le_csInf (fracCliqueCoverNumber_nonempty G) (by
      rintro s ⟨C, rfl⟩; exact Finset.sum_nonneg fun j _ => C.nonneg j)) (alphaStarFrac_nonneg H)

/-- Proposition 2(b): `\alpha_*(r · H) ≤ r * \alpha_*^{\mathrm{frac}}(H)` for `r ≥ 1`. -/
theorem prop_frac_red_disjoint {W : Type*} [Fintype W] [Nonempty W]
    (r : ℕ) (H : SimpleGraph W) :
    (alphaStar (disjointCopies r H) : ℝ) ≤ (r : ℝ) * alphaStarFrac H := by
  calc (alphaStar (disjointCopies r H) : ℝ)
      ≤ fracCliqueCoverNumber (⊥ : SimpleGraph (Fin r)) * alphaStarFrac H :=
        prop_frac_red_alphaStar (⊥ : SimpleGraph (Fin r)) H
    _ ≤ (r : ℝ) * alphaStarFrac H :=
        mul_le_mul_of_nonneg_right (fracCliqueCoverNumber_bot_le r) (alphaStarFrac_nonneg H)

/-- Proposition 2(c): `\alpha_p(G ⊠ H) ≤ \bar{\chi}_f(G) * \alpha_p(H)`. -/
theorem prop_frac_red_alphaP {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    alphaP (strongProd G H) ≤ fracCliqueCoverNumber G * alphaP H := by
  have hne : { r : ℝ | ∃ (d : ℕ) (C : ProjPacking (strongProd G H) d),
      r = (∑ p : V × W, (C.P p).trace.re) / (d : ℝ) }.Nonempty := by
    let C0 : ProjPacking (strongProd G H) 1 :=
      { hd := Nat.one_pos, P := fun _ => 0, herm := fun _ => Matrix.isHermitian_zero,
        idemp := fun _ => by simp, ortho := fun _ _ _ => by simp }
    exact ⟨_, 1, C0, rfl⟩
  apply csSup_le hne
  rintro r ⟨d, code, rfl⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr code.hd
  have hcover : ∀ C : FracCliqueCover G,
      (∑ p : V × W, (code.P p).trace.re) / (d : ℝ) ≤
        (∑ t : Fin C.numCliques, C.weight t) * alphaP H := by
    intro C
    have h_each : ∀ t : Fin C.numCliques,
        (∑ v : W, (∑ u ∈ C.clique t, code.P (u, v)).trace.re) / (d : ℝ) ≤ alphaP H := by
      intro t
      let Q : W → Matrix (Fin d) (Fin d) ℂ := fun v => ∑ u ∈ C.clique t, code.P (u, v)
      let pcode : ProjPacking H d :=
        { hd := code.hd
          P := Q
          herm := fun v => isHermitian_sum (C.clique t) (fun u => code.P (u, v))
            (fun u _ => code.herm (u, v))
          idemp := fun v => by
            simp only [Q, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u hu
            rw [Finset.mul_sum, Finset.sum_eq_single u]
            · exact code.idemp (u, v)
            · intro u' hu' huu'
              apply code.ortho (u, v) (u', v)
              exact ⟨by intro h; exact huu' (congrArg Prod.fst h).symm,
                     Or.inr (C.isClique t hu hu' huu'.symm), Or.inl rfl⟩
            · intro h; exact absurd hu h
          ortho := fun v v' hvv' => by
            simp only [Q, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_eq_zero; intro u hu
            apply Finset.sum_eq_zero; intro u' hu'
            apply code.ortho (u', v) (u, v')
            refine ⟨by intro h; exact H.ne_of_adj hvv' (congrArg Prod.snd h), ?_, Or.inr hvv'⟩
            by_cases huu' : u' = u
            · exact Or.inl huu'
            · exact Or.inr (C.isClique t hu' hu huu') }
      exact le_csSup (alphaP_bddAbove H) ⟨d, pcode, rfl⟩
    rw [div_le_iff₀ hd_pos, Fintype.sum_prod_type]
    calc ∑ u : V, ∑ v : W, (code.P (u, v)).trace.re
        ≤ ∑ u : V, (∑ t : Fin C.numCliques, if u ∈ C.clique t then C.weight t else 0) *
            (∑ v : W, (code.P (u, v)).trace.re) := by
          apply Finset.sum_le_sum; intro u _
          have hnn : 0 ≤ ∑ v : W, (code.P (u, v)).trace.re :=
            Finset.sum_nonneg fun v _ =>
              trace_re_nonneg_of_posSemidef (posSemidef_of_herm_idemp (code.herm (u, v)) (code.idemp (u, v)))
          nlinarith [C.covers u]
      _ = ∑ t : Fin C.numCliques, C.weight t *
            (∑ v : W, (∑ u ∈ C.clique t, code.P (u, v)).trace.re) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro t _
          simp only [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          rw [show C.clique t = Finset.univ.filter (fun u : V => u ∈ C.clique t) by ext u; simp]
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          by_cases hu : u ∈ C.clique t <;> simp [hu]
      _ ≤ ∑ t : Fin C.numCliques, C.weight t * (alphaP H * (d : ℝ)) := by
          apply Finset.sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hd_pos).mp (h_each t)) (C.nonneg t)
      _ = (∑ t : Fin C.numCliques, C.weight t) * alphaP H * (d : ℝ) := by
          rw [← Finset.sum_mul, mul_assoc]
  by_cases hα : alphaP H = 0
  · obtain ⟨s, ⟨C, rfl⟩⟩ := fracCliqueCoverNumber_nonempty G
    have hle := hcover C
    rw [hα, mul_zero] at hle ⊢; exact hle
  · have hα_pos : 0 < alphaP H := lt_of_le_of_ne (alphaP_nonneg H) (Ne.symm hα)
    rw [← div_le_iff₀ hα_pos]
    apply le_csInf (fracCliqueCoverNumber_nonempty G)
    rintro s ⟨C, rfl⟩
    rw [div_le_iff₀ hα_pos]
    exact hcover C

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
