import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Primal

/-!
# Lemma 1 applied conditionally (proof of Theorem 1, Step 1, first half)

On a finite probability space `(Ω, w)` carrying `U`, a key `Z` and a block `X ∈ {0,1}^B`, let
`Y = X ⊕ N` with an independent noise block `N ~ Bern(p)^{⊗B}` (space `Ω × {0,1}^B`). Then
`E[E[U|Z,Y]^2] - E[E[U|Z]^2] ≤ Σ_j β_j (E[E[U|Z,X_1^{j+1}]^2] - E[E[U|Z,X_1^j]^2])`,
i.e. inequality (primal-op) conditionally on `Z` and averaged (eq. (cond-var)).
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

section fibre

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [DecidableEq κ]

theorem fden_eq_fnum_one (w : Ω → ℝ) (K : Ω → κ) (k : κ) :
    fden w K k = fnum w (fun _ => 1) K k := by
  unfold fden fnum; simp only [mul_one]

theorem fnum_null {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (U : Ω → ℝ) (K : Ω → κ) (k : κ)
    (h0 : fden w K k = 0) : fnum w U K k = 0 := by
  unfold fden at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by
    split_ifs
    · exact hw ω
    · exact le_rfl)).mp h0
  unfold fnum
  refine Finset.sum_eq_zero fun ω hω => ?_
  have := h ω hω
  split_ifs at this ⊢ with hk
  · rw [this, zero_mul]
  · rfl

theorem T1 (a b : ℝ) : a * (b / a) ^ 2 = b ^ 2 / a := by
  by_cases ha : a = 0
  · simp [ha]
  · have h := mul_inv_cancel₀ ha
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (b ^ 2 * a⁻¹) * h

theorem T2 {m : ℝ} (hm : m ≠ 0) (A C : ℝ) : (A / m) ^ 2 / (C / m) = A ^ 2 / C / m := by
  have h := mul_inv_cancel₀ hm
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
  linear_combination (A ^ 2 * C⁻¹ * m⁻¹) * h

variable [Fintype κ]

/-- Fibre decomposition: `E[E[U|K]^2] = Σ_k fnum(k)^2 / fden(k)`. -/
theorem sum_sq_cexp (w U : Ω → ℝ) (K : Ω → κ) :
    ∑ ω, w ω * cexp w U K ω ^ 2 = ∑ k, fnum w U K k ^ 2 / fden w K k := by
  have h1 : ∑ ω, w ω * cexp w U K ω ^ 2 =
      ∑ k, ∑ ω, if K ω = k then w ω * (fnum w U K k / fden w K k) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, cexp]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (∑ ω, if K ω = k then w ω * (fnum w U K k / fden w K k) ^ 2 else 0)
      = fden w K k * (fnum w U K k / fden w K k) ^ 2 := by
    unfold fden
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [this, T1]

end fibre

/-- Product noise weight `Π_i Pr[N_i = n_i]`, `N_i ~ Bern(p)`. -/
noncomputable def noiseW (p : ℝ) {ι : Type*} [Fintype ι] (n : ι → Bool) : ℝ :=
  ∏ i, if n i then p else 1 - p

/-- Coordinatewise XOR. -/
def xorW {B : ℕ} (x n : Word B) : Word B := fun i => xor (x i) (n i)

theorem noiseW_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [Fintype ι] (n : ι → Bool) :
    0 ≤ noiseW p n :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem sum_noiseW (p : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ n : ι → Bool, noiseW p n = 1 := by
  unfold noiseW
  rw [sum_prod_bool (fun _ b => if b then p else 1 - p)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Fintype.sum_bool]

theorem sum_noise_xor (p : ℝ) {B : ℕ} (x y : Word B) :
    ∑ n : Word B, (if xorW x n = y then noiseW p n else 0) = bscProd p x y := by
  have hiff : ∀ n : Word B, xorW x n = y ↔ n = xorW x y := by
    intro n; constructor
    · rintro rfl; funext i; simp only [xorW]; cases x i <;> cases n i <;> rfl
    · rintro rfl; funext i; simp only [xorW]; cases x i <;> cases y i <;> rfl
  rw [Finset.sum_eq_single (xorW x y)]
  · rw [if_pos ((hiff _).mpr rfl)]
    unfold noiseW bscProd xorW
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> simp
  · intro n _ hn; rw [if_neg (fun h => hn ((hiff n).mp h))]
  · intro h; exact absurd (Finset.mem_univ _) h

section cond

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] [DecidableEq κ] {B : ℕ}

/-- The weight on `Ω × {0,1}^B` (independent noise block). -/
noncomputable def W2 (p : ℝ) (w : Ω → ℝ) {ι : Type*} [Fintype ι] (q : Ω × (ι → Bool)) : ℝ :=
  w q.1 * noiseW p q.2

/-- The key `(Z, Y)` with `Y = X ⊕ N`. -/
def KY (Z : Ω → κ) (X : Ω → Word B) (q : Ω × Word B) : κ × Word B :=
  (Z q.1, xorW (X q.1) q.2)

/-- The key `(Z, X_1^l)`. -/
def KL (Z : Ω → κ) (X : Ω → Word B) (l : ℕ) (ω : Ω) : κ × Word B := (Z ω, mask l (X ω))

/-- `E_Z,X` numerator `ν(z, x) = E[U ; Z = z, X = x]`. -/
noncomputable def nuf (w U : Ω → ℝ) (Z : Ω → κ) (X : Ω → Word B) (z : κ) (x : Word B) : ℝ :=
  fnum w U (fun ω => (Z ω, X ω)) (z, x)

/-- `μ(z, x) = Pr[Z = z, X = x]`. -/
noncomputable def muf (w : Ω → ℝ) (Z : Ω → κ) (X : Ω → Word B) (z : κ) (x : Word B) : ℝ :=
  fden w (fun ω => (Z ω, X ω)) (z, x)

theorem fiber_X (Z : Ω → κ) (X : Ω → Word B) (G : Ω → Word B → ℝ) (z : κ) :
    ∑ x, ∑ ω, (if (Z ω, X ω) = (z, x) then G ω x else 0) =
      ∑ ω, if Z ω = z then G ω (X ω) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hz : Z ω = z
  · rw [if_pos hz, Finset.sum_eq_single (X ω)]
    · rw [if_pos (show (Z ω, X ω) = (z, X ω) by rw [hz])]
    · intro x _ hx; rw [if_neg (fun h => hx (Prod.mk.inj h).2.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hz]
    exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hz (Prod.mk.inj h).1)

theorem fnum_KY (p : ℝ) (w U : Ω → ℝ) (Z : Ω → κ) (X : Ω → Word B) (z : κ) (y : Word B) :
    fnum (W2 p w) (fun q => U q.1) (KY Z X) (z, y) = ∑ x, nuf w U Z X z x * bscProd p x y := by
  unfold nuf fnum
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [fiber_X Z X (fun ω x => w ω * U ω * bscProd p x y) z]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [KY, W2]
  by_cases hz : Z ω = z
  · rw [if_pos hz, ← sum_noise_xor p (X ω) y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hy : xorW (X ω) n = y
    · simp only [hz, hy, eq_self_iff_true, if_true]; ring
    · simp [hy]
  · rw [if_neg hz]
    exact Finset.sum_eq_zero fun n _ => by simp [hz]

theorem fden_KY (p : ℝ) (w : Ω → ℝ) (Z : Ω → κ) (X : Ω → Word B) (z : κ) (y : Word B) :
    fden (W2 p w) (KY Z X) (z, y) = ∑ x, muf w Z X z x * bscProd p x y := by
  rw [fden_eq_fnum_one]
  have := fnum_KY p w (fun _ => 1) Z X z y
  simp only [nuf] at this
  simp only [muf, fden_eq_fnum_one]
  exact this

theorem fnum_KL (w U : Ω → ℝ) (Z : Ω → κ) (X : Ω → Word B) (l : ℕ) (z : κ) (u : Word B) :
    fnum w U (KL Z X l) (z, u) = ∑ x, if mask l x = u then nuf w U Z X z x else 0 := by
  have e : ∀ x, (if mask l x = u then nuf w U Z X z x else 0) =
      ∑ ω, if (Z ω, X ω) = (z, x) then (if mask l x = u then w ω * U ω else 0) else 0 := by
    intro x
    unfold nuf fnum
    by_cases hx : mask l x = u
    · rw [if_pos hx]; simp only [hx, if_true]
    · rw [if_neg hx]; simp only [hx, if_false, ite_self, Finset.sum_const_zero]
  simp_rw [e]
  rw [fiber_X Z X (fun ω x => if mask l x = u then w ω * U ω else 0) z]
  unfold fnum
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [KL]
  by_cases hz : Z ω = z
  · rw [if_pos hz]
    by_cases hu : mask l (X ω) = u
    · simp only [hz, hu, eq_self_iff_true, if_true]
    · simp [hu]
  · rw [if_neg hz]; simp [hz]

theorem fden_KL (w : Ω → ℝ) (Z : Ω → κ) (X : Ω → Word B) (l : ℕ) (z : κ) (u : Word B) :
    fden w (KL Z X l) (z, u) = ∑ x, if mask l x = u then muf w Z X z x else 0 := by
  rw [fden_eq_fnum_one, fnum_KL]
  simp only [nuf, muf, fden_eq_fnum_one]

/-- `Σ_u (Σ_{x : x_1^l = u} ν(x))^2 / Σ_{x : x_1^l = u} μ(x)`. -/
noncomputable def Ehom (μ ν : Word B → ℝ) (l : ℕ) : ℝ :=
  ∑ u, (∑ x, if mask l x = u then ν x else 0) ^ 2 / ∑ x, if mask l x = u then μ x else 0

/-- **Lemma 1**, homogeneous form (for an unnormalized measure `μ` and `ν = U dμ`). -/
theorem primal_hom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j)
    (hD : DualOp p β) (μ ν : Word B → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hnull : ∀ x, μ x = 0 → ν x = 0) :
    (∑ y, (∑ x, ν x * bscProd p x y) ^ 2 / ∑ x, μ x * bscProd p x y) - Ehom μ ν 0 ≤
      ∑ j : Fin B, β j * (Ehom μ ν ((j : ℕ) + 1) - Ehom μ ν j) := by
  by_cases hm : ∑ x, μ x = 0
  · have hμ0 : ∀ x, μ x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hμ x)).mp hm x (Finset.mem_univ x)
    have hν0 : ∀ x, ν x = 0 := fun x => hnull x (hμ0 x)
    simp [Ehom, hμ0, hν0]
  have hmpos : 0 < ∑ x, μ x := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hμ x) (Ne.symm hm)
  obtain ⟨m, hmdef⟩ : ∃ m, m = ∑ x, μ x := ⟨_, rfl⟩
  rw [← hmdef] at hm hmpos
  obtain ⟨P, hPdef⟩ : ∃ P : Word B → ℝ, P = fun x => μ x / m := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : Word B → ℝ, f = fun x => ν x / μ x := ⟨_, rfl⟩
  have hPx : ∀ x, P x = μ x / m := fun x => by rw [hPdef]
  have hPf : ∀ x, P x * f x = ν x / m := by
    intro x
    rw [hPx, hfdef]
    by_cases hx : μ x = 0
    · simp [hx, hnull x hx]
    · have h := mul_inv_cancel₀ hx
      simp only [div_eq_mul_inv]
      linear_combination (ν x * m⁻¹) * h
  have hPdist : IsDist P := by
    refine ⟨fun x => by rw [hPx]; exact div_nonneg (hμ x) hmpos.le, ?_⟩
    simp only [hPx]
    rw [← Finset.sum_div, ← hmdef, div_self hm]
  have hprim := primal hp0 hp1 hβ hD hPdist f
  -- the prefix second moments
  have hE : ∀ l, ∑ x, P x * cexp P f (mask l) x ^ 2 = Ehom μ ν l / m := by
    intro l
    rw [sum_sq_cexp]
    unfold Ehom
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : fnum P f (mask l) u = (∑ x, if mask l x = u then ν x else 0) / m := by
      unfold fnum
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · exact hPf x
      · rw [zero_div]
    have h2 : fden P (mask l) u = (∑ x, if mask l x = u then μ x else 0) / m := by
      unfold fden
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · exact hPx x
      · rw [zero_div]
    rw [h1, h2, T2 hm]
  have hE0 : (∑ x, P x * f x) ^ 2 = Ehom μ ν 0 / m := by
    rw [← hE 0]
    have hc : ∀ x, cexp P f (mask 0) x = ∑ x, P x * f x := fun x => by
      rw [cexp_mask_zero, hPdist.2, div_one]
    simp only [hc]
    rw [← Finset.sum_mul, hPdist.2, one_mul]
  have hout : ∀ y, outDist p P y = (∑ x, μ x * bscProd p x y) / m := by
    intro y
    unfold outDist
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hPx]; ring
  have hnum : ∀ y, ∑ x, P x * bscProd p x y * f x = (∑ x, ν x * bscProd p x y) / m := by
    intro y
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : P x * bscProd p x y * f x = (P x * f x) * bscProd p x y := by ring
    rw [this, hPf]; ring
  have hL : ∑ y, outDist p P y * gpost p P f y ^ 2 =
      (∑ y, (∑ x, ν x * bscProd p x y) ^ 2 / ∑ x, μ x * bscProd p x y) / m := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold gpost
    rw [T1, hout, hnum, T2 hm]
  rw [hL, hE0] at hprim
  simp only [hE] at hprim
  have hR : ∑ j : Fin B, β j * (Ehom μ ν ((j : ℕ) + 1) / m - Ehom μ ν j / m) =
      (∑ j : Fin B, β j * (Ehom μ ν ((j : ℕ) + 1) - Ehom μ ν j)) / m := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hR, ← sub_div] at hprim
  have := mul_le_mul_of_nonneg_left hprim hmpos.le
  rwa [mul_div_cancel₀ _ hmpos.ne', mul_div_cancel₀ _ hmpos.ne'] at this

/-- **Conditional primal inequality** (eq. (cond-var), before using causality). -/
theorem cond_primal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j)
    (hD : DualOp p β) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (U : Ω → ℝ) (Z : Ω → κ)
    (X : Ω → Word B) :
    (∑ q, W2 p w q * cexp (W2 p w) (fun q => U q.1) (KY Z X) q ^ 2) -
        ∑ ω, w ω * cexp w U (KL Z X 0) ω ^ 2 ≤
      ∑ j : Fin B, β j * ((∑ ω, w ω * cexp w U (KL Z X ((j : ℕ) + 1)) ω ^ 2) -
        ∑ ω, w ω * cexp w U (KL Z X (j : ℕ)) ω ^ 2) := by
  have hKY : ∑ q, W2 p w q * cexp (W2 p w) (fun q => U q.1) (KY Z X) q ^ 2 =
      ∑ z, ∑ y, (∑ x, nuf w U Z X z x * bscProd p x y) ^ 2 /
        ∑ x, muf w Z X z x * bscProd p x y := by
    rw [sum_sq_cexp, Fintype.sum_prod_type]
    simp only [fnum_KY, fden_KY]
  have hKL : ∀ l, ∑ ω, w ω * cexp w U (KL Z X l) ω ^ 2 =
      ∑ z, Ehom (muf w Z X z) (nuf w U Z X z) l := by
    intro l
    rw [sum_sq_cexp, Fintype.sum_prod_type]
    simp only [fnum_KL, fden_KL, Ehom]
  rw [hKY]
  simp only [hKL]
  rw [← Finset.sum_sub_distrib]
  calc ∑ z, ((∑ y, (∑ x, nuf w U Z X z x * bscProd p x y) ^ 2 /
          ∑ x, muf w Z X z x * bscProd p x y) - Ehom (muf w Z X z) (nuf w U Z X z) 0)
      ≤ ∑ z, ∑ j : Fin B, β j * (Ehom (muf w Z X z) (nuf w U Z X z) ((j : ℕ) + 1) -
          Ehom (muf w Z X z) (nuf w U Z X z) j) :=
        Finset.sum_le_sum fun z _ => primal_hom hp0 hp1 hβ hD _ _
          (fun x => fden_nonneg hw _ _) (fun x h0 => fnum_null hw U _ _ h0)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]

end cond

end InfoTheory.PaperProofs.InformationVelocityBscTandem
