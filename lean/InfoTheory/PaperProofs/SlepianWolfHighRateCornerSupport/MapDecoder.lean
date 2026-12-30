import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.OneSidedConverse

/-!
# MAP Decoder and Bhattacharyya Union Bounds

Reusable finite lemmas for Slepian–Wolf and one-sided side-information achievability proofs:
- `siMapDecoder` and `siCodeError_mapDecoder_le`: for any one-sided encoder `f`,
  `P_e^SI(f, dec_MAP) ≤ ∑_{x} ∑_{x' ≠ x, f x' = f x} ∏_j K_X(x_j, x'_j)`.
- `swMapDecoder` and `swCodeError_mapDecoder_le`: for any two-encoder pair `(f, g)`,
  `P_e(f, g, dec_MAP) ≤ S_i + S_ii + S_iii`, decomposing into `X`-only, `Y`-only,
  and simultaneous shifts via `P^n(x, y) ≤ √(P^n(x, y) P^n(x', y'))`.
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Product probability `P^n(x, y) = ∏_i P(x_i, y_i)`. -/
def prodProb (P : ProbDist (X × Y)) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, P.pmf (x i, y i)

lemma prodProb_nonneg (P : ProbDist (X × Y)) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ prodProb P x y :=
  Finset.prod_nonneg fun i _ => P.nonneg _

lemma le_sqrt_mul_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ≤ Real.sqrt (a * b) := by
  have hb : 0 ≤ b := le_trans ha hab
  rw [Real.le_sqrt ha (mul_nonneg ha hb)]
  nlinarith

/-- One-sided MAP decoder given `(b₁, y^n)`. -/
noncomputable def siMapDecoder [Nonempty X] (P : ProbDist (X × Y)) {n M₁ : ℕ}
    (f : (Fin n → X) → Fin M₁) (by_ : Fin M₁ × (Fin n → Y)) : Fin n → X :=
  let bin := Finset.univ.filter (fun x : Fin n → X => f x = by_.1)
  if h : bin.Nonempty then
    Classical.choose (Finset.exists_max_image bin (fun x => prodProb P x by_.2) h)
  else fun _ => Classical.arbitrary X

/-- **One-sided MAP Bhattacharyya union bound:**
    `siCodeError P n M₁ f (siMapDecoder P f) ≤ ∑ x, ∑ x' ∈ {x' | x' ≠ x ∧ f x' = f x}, ∏_j K_X(x_j, x'_j)`. -/
theorem siCodeError_mapDecoder_le [Nonempty X] (P : ProbDist (X × Y)) {n M₁ : ℕ}
    (f : (Fin n → X) → Fin M₁) :
    siCodeError P n M₁ f (siMapDecoder P f) ≤
      ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        ∏ i : Fin n, bhattKernelX P (x i) (x' i) := by
  unfold siCodeError
  have hpt : ∀ (x : Fin n → X) (y : Fin n → Y),
      (if siMapDecoder P f (f x, y) ≠ x then prodProb P x y else 0) ≤
        ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
          Real.sqrt (prodProb P x y * prodProb P x' y) := by
    intro x y
    by_cases herr : siMapDecoder P f (f x, y) ≠ x
    · rw [if_pos herr]
      let bin := Finset.univ.filter (fun x' : Fin n → X => f x' = f x)
      have hne : bin.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      set x' := siMapDecoder P f (f x, y)
      have hx'_def : x' = Classical.choose (Finset.exists_max_image bin (fun u => prodProb P u y) hne) := by
        dsimp only [x', siMapDecoder]; rw [dif_pos hne]
      have hspec := Classical.choose_spec (Finset.exists_max_image bin (fun u => prodProb P u y) hne)
      rw [← hx'_def] at hspec
      have hx'_mem : x' ∈ Finset.univ.filter (fun u => u ≠ x ∧ f u = f x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, herr, (Finset.mem_filter.mp hspec.1).2⟩
      have hle : prodProb P x y ≤ prodProb P x' y :=
        hspec.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      exact le_trans (le_sqrt_mul_of_le (prodProb_nonneg P x y) hle)
        (Finset.single_le_sum (f := fun u => Real.sqrt (prodProb P x y * prodProb P u y))
          (fun _ _ => Real.sqrt_nonneg _) hx'_mem)
    · rw [if_neg herr]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
  refine le_trans hsum ?_
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x' _ => ?_
  have hfactor : ∀ y : Fin n → Y,
      Real.sqrt (prodProb P x y * prodProb P x' y) =
        ∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x' i, y i)) := fun y => by
    unfold prodProb
    rw [← Finset.prod_mul_distrib]
    have hnn : 0 ≤ ∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x' i, y i)) :=
      Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    have hsq : (∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x' i, y i))) ^ 2 =
        ∏ i : Fin n, (P.pmf (x i, y i) * P.pmf (x' i, y i)) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (P.nonneg _) (P.nonneg _))
    rw [← hsq, Real.sqrt_sq hnn]
  simp_rw [hfactor]
  let g : Fin n → Y → ℝ := fun i yi => Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi))
  rw [(Fintype.prod_sum g).symm]
  exact le_rfl

/-- Two-encoder MAP decoder given `(b₁, b₂)`. -/
noncomputable def swMapDecoder [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) {n M₁ M₂ : ℕ}
    (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂) (b : Fin M₁ × Fin M₂) :
    (Fin n → X) × (Fin n → Y) :=
  let rect := Finset.univ.filter (fun xy : (Fin n → X) × (Fin n → Y) => f xy.1 = b.1 ∧ g xy.2 = b.2)
  if h : rect.Nonempty then
    Classical.choose (Finset.exists_max_image rect (fun xy => prodProb P xy.1 xy.2) h)
  else (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)

/-- **Two-encoder MAP 3-case Bhattacharyya union bound:**
    `swCodeError P n M₁ M₂ f g (swMapDecoder P f g) ≤ S_i + S_ii + S_iii`. -/
theorem swCodeError_mapDecoder_le [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) {n M₁ M₂ : ℕ}
    (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂) :
    swCodeError P n M₁ M₂ f g (swMapDecoder P f g) ≤
      (∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        ∏ i : Fin n, bhattKernelX P (x i) (x' i)) +
      (∑ y : Fin n → Y, ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
        ∏ i : Fin n, bhattKernelY P (y i) (y' i)) +
      (∑ x : Fin n → X, ∑ y : Fin n → Y,
        ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
          Real.sqrt (prodProb P x y * prodProb P x' y')) := by
  unfold swCodeError
  have hpt : ∀ (x : Fin n → X) (y : Fin n → Y),
      (if swMapDecoder P f g (f x, g y) ≠ (x, y) then prodProb P x y else 0) ≤
        (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
          Real.sqrt (prodProb P x y * prodProb P x' y)) +
        (∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
          Real.sqrt (prodProb P x y * prodProb P x y')) +
        (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
         ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
          Real.sqrt (prodProb P x y * prodProb P x' y')) := by
    intro x y
    have hnn1 : 0 ≤ ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        Real.sqrt (prodProb P x y * prodProb P x' y) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
        Real.sqrt (prodProb P x y * prodProb P x y') :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hnn3 : 0 ≤ ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
          Real.sqrt (prodProb P x y * prodProb P x' y') :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    by_cases herr : swMapDecoder P f g (f x, g y) ≠ (x, y)
    · rw [if_pos herr]
      let rect := Finset.univ.filter (fun xy : (Fin n → X) × (Fin n → Y) => f xy.1 = f x ∧ g xy.2 = g y)
      have hne : rect.Nonempty := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
      set xy' := swMapDecoder P f g (f x, g y)
      have hdef : xy' = Classical.choose (Finset.exists_max_image rect (fun p => prodProb P p.1 p.2) hne) := by
        dsimp only [xy', swMapDecoder]; rw [dif_pos hne]
      have hspec := Classical.choose_spec (Finset.exists_max_image rect (fun p => prodProb P p.1 p.2) hne)
      rw [← hdef] at hspec
      have hfx' : f xy'.1 = f x := (Finset.mem_filter.mp hspec.1).2.1
      have hgy' : g xy'.2 = g y := (Finset.mem_filter.mp hspec.1).2.2
      have hle : prodProb P x y ≤ prodProb P xy'.1 xy'.2 :=
        hspec.2 (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
      have hrt := le_sqrt_mul_of_le (prodProb_nonneg P x y) hle
      by_cases hxne : xy'.1 ≠ x
      · by_cases hyne : xy'.2 ≠ y
        · -- Case (iii)
          have hmemx : xy'.1 ∈ Finset.univ.filter (fun u => u ≠ x ∧ f u = f x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, hfx'⟩
          have hmemy : xy'.2 ∈ Finset.univ.filter (fun v => v ≠ y ∧ g v = g y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyne, hgy'⟩
          have h3 : Real.sqrt (prodProb P x y * prodProb P xy'.1 xy'.2) ≤
              ∑ x' ∈ Finset.univ.filter (fun u => u ≠ x ∧ f u = f x),
              ∑ y' ∈ Finset.univ.filter (fun v => v ≠ y ∧ g v = g y),
                Real.sqrt (prodProb P x y * prodProb P x' y') :=
            le_trans
              (Finset.single_le_sum (f := fun v => Real.sqrt (prodProb P x y * prodProb P xy'.1 v))
                (fun _ _ => Real.sqrt_nonneg _) hmemy)
              (Finset.single_le_sum (f := fun u => ∑ v ∈ Finset.univ.filter (fun v => v ≠ y ∧ g v = g y),
                Real.sqrt (prodProb P x y * prodProb P u v))
                (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hmemx)
          linarith
        · -- Case (i)
          push Not at hyne
          rw [hyne] at hrt
          have hmemx : xy'.1 ∈ Finset.univ.filter (fun u => u ≠ x ∧ f u = f x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, hfx'⟩
          have h1 : Real.sqrt (prodProb P x y * prodProb P xy'.1 y) ≤
              ∑ x' ∈ Finset.univ.filter (fun u => u ≠ x ∧ f u = f x),
                Real.sqrt (prodProb P x y * prodProb P x' y) :=
            Finset.single_le_sum (f := fun u => Real.sqrt (prodProb P x y * prodProb P u y))
              (fun _ _ => Real.sqrt_nonneg _) hmemx
          linarith
      · -- Case (ii)
        push Not at hxne
        have hyne : xy'.2 ≠ y := fun hy => herr (Prod.ext hxne hy)
        rw [hxne] at hrt
        have hmemy : xy'.2 ∈ Finset.univ.filter (fun v => v ≠ y ∧ g v = g y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyne, hgy'⟩
        have h2 : Real.sqrt (prodProb P x y * prodProb P x xy'.2) ≤
            ∑ y' ∈ Finset.univ.filter (fun v => v ≠ y ∧ g v = g y),
              Real.sqrt (prodProb P x y * prodProb P x y') :=
          Finset.single_le_sum (f := fun v => Real.sqrt (prodProb P x y * prodProb P x v))
            (fun _ _ => Real.sqrt_nonneg _) hmemy
        linarith
    · rw [if_neg herr]; linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
  simp_rw [Finset.sum_add_distrib] at hsum
  refine le_trans hsum ?_
  have hS1 : (∑ x : Fin n → X, ∑ y : Fin n → Y,
      ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        Real.sqrt (prodProb P x y * prodProb P x' y)) =
      ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        ∏ i : Fin n, bhattKernelX P (x i) (x' i) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have hfac : ∀ y : Fin n → Y,
        Real.sqrt (prodProb P x y * prodProb P x' y) =
          ∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x' i, y i)) := fun y => by
      unfold prodProb; rw [← Finset.prod_mul_distrib]
      have hsq : (∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x' i, y i))) ^ 2 =
          ∏ i : Fin n, (P.pmf (x i, y i) * P.pmf (x' i, y i)) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (P.nonneg _) (P.nonneg _))
      rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]
    simp_rw [hfac]
    exact (Fintype.prod_sum (fun i yi => Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi)))).symm
  have hS2 : (∑ x : Fin n → X, ∑ y : Fin n → Y,
      ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
        Real.sqrt (prodProb P x y * prodProb P x y')) =
      ∑ y : Fin n → Y, ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g y' = g y),
        ∏ i : Fin n, bhattKernelY P (y i) (y' i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    have hfac : ∀ x : Fin n → X,
        Real.sqrt (prodProb P x y * prodProb P x y') =
          ∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x i, y' i)) := fun x => by
      unfold prodProb; rw [← Finset.prod_mul_distrib]
      have hsq : (∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x i, y' i))) ^ 2 =
          ∏ i : Fin n, (P.pmf (x i, y i) * P.pmf (x i, y' i)) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (P.nonneg _) (P.nonneg _))
      rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]
    simp_rw [hfac]
    exact (Fintype.prod_sum (fun i xi => Real.sqrt (P.pmf (xi, y i) * P.pmf (xi, y' i)))).symm
  rw [hS1, hS2]

/-- Pigeonhole lower bound on `swMinError` for strictly positive sources whenever `M₁ * M₂ < |X|^n * |Y|^n`. -/
lemma swMinError_ge_min_pmf_pow {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hP_pos : ∀ x y, 0 < P.pmf (x, y))
    (n M₁ M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hlt : M₁ * M₂ < (Fintype.card X) ^ n * (Fintype.card Y) ^ n) :
    (Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)) ^ n ≤
      swMinError P n M₁ M₂ := by
  set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)
  have hpmin_pos : 0 < pmin := by
    rw [Finset.lt_inf'_iff]; intro p _; exact hP_pos p.1 p.2
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  unfold swMinError
  refine le_csInf ?_ ?_
  · exact ⟨swCodeError P n M₁ M₂ (fun _ : Fin n → X => (⟨0, hM₁⟩ : Fin M₁)) (fun _ : Fin n → Y => (⟨0, hM₂⟩ : Fin M₂))
        (fun _ => (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)),
      ⟨_, _, _, rfl⟩⟩
  · rintro _ ⟨f, g, d, rfl⟩
    have hcard_lt : Fintype.card (Fin M₁ × Fin M₂) < Fintype.card ((Fin n → X) × (Fin n → Y)) := by
      simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hlt
    obtain ⟨p₁, p₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun p : (Fin n → X) × (Fin n → Y) => (f p.1, g p.2)) hcard_lt
    have herr : d (f p₁.1, g p₁.2) ≠ p₁ ∨ d (f p₂.1, g p₂.2) ≠ p₂ := by
      by_contra h
      push Not at h
      exact hne (h.1.symm.trans ((congrArg d heq).trans h.2))
    have hpick : ∃ p : (Fin n → X) × (Fin n → Y), d (f p.1, g p.2) ≠ p :=
      herr.elim (fun h => ⟨p₁, h⟩) (fun h => ⟨p₂, h⟩)
    obtain ⟨⟨x₀, y₀⟩, herr0⟩ := hpick
    unfold swCodeError
    have hge_term : prodProb P x₀ y₀ ≤
        ∑ x : Fin n → X, ∑ y : Fin n → Y, if d (f x, g y) ≠ (x, y) then prodProb P x y else 0 := by
      have h1 : prodProb P x₀ y₀ ≤ ∑ y : Fin n → Y, if d (f x₀, g y) ≠ (x₀, y) then prodProb P x₀ y else 0 := by
        calc prodProb P x₀ y₀
            = if d (f x₀, g y₀) ≠ (x₀, y₀) then prodProb P x₀ y₀ else 0 := (if_pos herr0).symm
          _ ≤ ∑ y : Fin n → Y, if d (f x₀, g y) ≠ (x₀, y) then prodProb P x₀ y else 0 :=
              Finset.single_le_sum (f := fun y : Fin n → Y => if d (f x₀, g y) ≠ (x₀, y) then prodProb P x₀ y else 0)
                (fun y _ => by split_ifs; exact prodProb_nonneg P x₀ y; exact le_rfl)
                (Finset.mem_univ y₀)
      exact le_trans h1 (Finset.single_le_sum
        (f := fun x : Fin n → X => ∑ y : Fin n → Y, if d (f x, g y) ≠ (x, y) then prodProb P x y else 0)
        (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exact prodProb_nonneg P x y; exact le_rfl)
        (Finset.mem_univ x₀))
    have hprod_ge : pmin ^ n ≤ prodProb P x₀ y₀ := by
      unfold prodProb
      calc pmin ^ n = ∏ _i : Fin n, pmin := by simp
        _ ≤ ∏ i : Fin n, P.pmf (x₀ i, y₀ i) := by
          gcongr with i
          exact Finset.inf'_le (fun p : X × Y => P.pmf p) (Finset.mem_univ _)
    exact le_trans hprod_ge hge_term

/-- Reusable conversion: if `swMinError P n M₁(n) M₂(n) ≤ C * 2^(-n * E)` eventually and
    `R₁ < log₂ |X|` or `R₂ < log₂ |Y|` (with `R₁ + R₂ < log₂ |X| + log₂ |Y|`), then
    `E ≤ slepianWolfErrorExponent P R₁ R₂`. -/
lemma slepianWolfErrorExponent_ge_of_eventually_le {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hP_pos : ∀ x y, 0 < P.pmf (x, y))
    {R₁ R₂ C E : ℝ} (hR₁_nn : 0 ≤ R₁) (hR₂_nn : 0 ≤ R₂)
    (hR_lt : R₁ + R₂ < log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ))
    (hC : 0 < C)
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      swMinError P n (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))))
        (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))) ≤ C * (2 : ℝ) ^ (-(n : ℝ) * E)) :
    E ≤ slepianWolfErrorExponent P R₁ R₂ := by
  set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)
  have hpmin_pos : 0 < pmin := by rw [Finset.lt_inf'_iff]; intro p _; exact hP_pos p.1 p.2
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- For large `n`, `M₁(n) * M₂(n) < |X|^n * |Y|^n`
  set gap := log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) - (R₁ + R₂)
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have ht_gap : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * gap)) Filter.atTop (nhds 0) := by
    have hb : (2 : ℝ) ^ (-gap) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -gap < 0)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧
      max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) * max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) <
        (Fintype.card X) ^ n * (Fintype.card Y) ^ n := by
    have h1 := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_gap (1 : ℝ) zero_lt_one)).mono
      fun n hn => by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn
    refine (h1.and (Filter.eventually_ge_atTop 1)).mono ?_
    rintro n ⟨hgap_lt, hn1⟩
    refine ⟨by omega, ?_⟩
    have hM1_le : (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.one_le_rpow one_le_two (by positivity)
      exact max_le hge1 (Nat.floor_le (by positivity))
    have hM2_le : (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := Real.one_le_rpow one_le_two (by positivity)
      exact max_le hge1 (Nat.floor_le (by positivity))
    have hprod_lt : (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) : ℝ) *
        (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) : ℝ) <
        ((Fintype.card X : ℝ) ^ n) * ((Fintype.card Y : ℝ) ^ n) := by
      have hXn : (Fintype.card X : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) := by
        conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hX_pos, ← Real.rpow_mul two_pos.le, mul_comm]
      have hYn : (Fintype.card Y : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card Y : ℝ)) := by
        conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hY_pos, ← Real.rpow_mul two_pos.le, mul_comm]
      rw [hXn, hYn, ← Real.rpow_add two_pos]
      calc (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) : ℝ) *
            (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂) :=
            mul_le_mul hM1_le hM2_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-(n : ℝ) * gap) *
              (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ) + (n : ℝ) * log2 (Fintype.card Y : ℝ)) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; dsimp [gap]; ring
        _ < 1 * (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ) + (n : ℝ) * log2 (Fintype.card Y : ℝ)) :=
            mul_lt_mul_of_pos_right hgap_lt (by positivity)
        _ = _ := one_mul _
    exact_mod_cast hprod_lt
  unfold slepianWolfErrorExponent
  refine le_csSup ?_ ?_
  · -- `BddAbove`: every achievable `E'` satisfies `E' ≤ -log2 pmin`
    refine ⟨-log2 pmin, ?_⟩
    intro E' hE'
    by_contra hgt
    push Not at hgt
    set ε := (E' - (-log2 pmin)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N₁, hN₁⟩ := hE' ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_lt
    set n := max N₁ N₂
    have h1 := hN₁ n (le_max_left _ _)
    have ⟨hn_pos, hlt⟩ := hN₂ n (le_max_right _ _)
    have hpe_ge := swMinError_ge_min_pmf_pow P hP_pos n _ _
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hlt
    have hle : pmin ^ n ≤ (2 : ℝ) ^ (-(n : ℝ) * (E' - ε)) := le_trans hpe_ge h1
    have hpmin_eq : pmin ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 pmin) := by
      conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hpmin_pos, ← Real.rpow_mul two_pos.le, mul_comm]
    rw [hpmin_eq] at hle
    have hexp_le : (n : ℝ) * log2 pmin ≤ -(n : ℝ) * (E' - ε) :=
      (Real.rpow_le_rpow_left_iff one_lt_two).mp hle
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have : log2 pmin ≤ -(E' - ε) := by nlinarith
    dsimp [ε] at this; linarith
  · -- `E ∈ S`: for every `ε > 0`, eventually `C * 2^(-n * ε) ≤ 1`
    intro ε hε
    have ht_eps : Filter.Tendsto (fun n : ℕ => C * (2 : ℝ) ^ (-(n : ℝ) * ε)) Filter.atTop (nhds 0) := by
      have hb : (2 : ℝ) ^ (-ε) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -ε < 0)
      simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring).const_mul C
    have hev_c := (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_eps 1 zero_lt_one)).mono fun n hn => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hn.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev.and hev_c)
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hpe, hc⟩
    calc swMinError P n (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))))
          (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))))
        ≤ C * (2 : ℝ) ^ (-(n : ℝ) * E) := hpe
      _ = (C * (2 : ℝ) ^ (-(n : ℝ) * ε)) * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := by
          rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
      _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := one_mul _

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
