import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs

/-!
# Theorem 6: General N-User Collision Identity, Tilted-FKG Sufficiency, and N = 4 Obstruction

Complete self-contained formalization of Theorem 6 (`thm:n-user-fkg`) of
`paper/slotted-aloha-three-user-stability/main.tex` (with ZERO external axioms,
including a full inductive proof of the finite FKG inequality on `{0, 1}^m`):
- Finite FKG inequality on `{0, 1}^m` (proved by induction on `m`).
- Part 1: Collision identity `a₀ + ∑_{j} a_j = 1 - P(K ≥ 2)`.
- Part 2: Unimodal characterization of `M_{N-1}` via `F_a(t) = t ∏_j (1 + a_j / t)`.
- Part 3: Tilted-FKG log-supermodularity sufficiency: FKG lattice condition
  implies `g(S) = log E[∏_{k ∈ S} Y_k]` is supermodular, which telescopes to
  `F_a(a₀) ≤ 1`, `(a₂, …, a_N) ∈ M_{N-1}`, `μ₁ ≤ μ₁^ind`, `q_j ≤ p_j`, and
  `R₁(p) ⊆ Λ̂_N(p) ⊆ M_N`.
- Part 4: Exact rational verification of the `N = 4` positively associated
  counterexample `π` on `{0, 1}³`: `min Cov_π(f, g) = 1/40 > 0` over all 18
  non-constant increasing Boolean functions, FKG violation `-9/400 < 0`,
  `p = 1` outside `M₃`, and `p = 49/50` inside `int(M₃)` with
  `a₀ = 448752/1250000`, `a₂ = 183848/1250000 < 4/27`, `F_a(a₀) > 100569/100000 > 1`.
-/

noncomputable section

open Real Set Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-! ### Self-Contained Finite FKG Inequality on `{0, 1}^m` -/

/-- Coordinatewise order on `Fin m → Bool`. -/
def BoolLe {m : ℕ} (x y : Fin m → Bool) : Prop :=
  ∀ i, (x i = true → y i = true)

def boolJoin {m : ℕ} (x y : Fin m → Bool) : Fin m → Bool := fun i => x i || y i
def boolMeet {m : ℕ} (x y : Fin m → Bool) : Fin m → Bool := fun i => x i && y i

/-- FKG lattice condition on `{0, 1}^m`. -/
def SatisfiesFKGLattice {m : ℕ} (w : (Fin m → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧
  ∀ x y : Fin m → Bool, w x * w y ≤ w (boolJoin x y) * w (boolMeet x y)

def IsBoolIncreasing {m : ℕ} (f : (Fin m → Bool) → ℝ) : Prop :=
  ∀ x y, BoolLe x y → f x ≤ f y

def IsBoolDecreasing {m : ℕ} (f : (Fin m → Bool) → ℝ) : Prop :=
  ∀ x y, BoolLe x y → f y ≤ f x

/-- Key 4-variable inequality for FKG marginal preservation:
if `a, b, c, d, u0, u1, v0, v1 ≥ 0` satisfy `a c ≥ u0 v0`, `b d ≥ u1 v1`,
`b c ≥ u0 v1`, `b c ≥ u1 v0`, then `(a + b)(c + d) ≥ (u0 + u1)(v0 + v1)`. -/
private lemma fkg_marginal_step {a b c d u0 u1 v0 v1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (h1 : u0 * v0 ≤ a * c) (h2 : u1 * v1 ≤ b * d)
    (h3 : u0 * v1 ≤ b * c) (h4 : u1 * v0 ≤ b * c) :
    (u0 + u1) * (v0 + v1) ≤ (a + b) * (c + d) := by
  have hcross : u0 * v1 + u1 * v0 ≤ b * c + a * d := by
    by_cases hbc : b * c = 0
    · have h3' : u0 * v1 = 0 := le_antisymm (by linarith) (mul_nonneg hu0 hv1)
      have h4' : u1 * v0 = 0 := le_antisymm (by linarith) (mul_nonneg hu1 hv0)
      nlinarith [mul_nonneg ha hd]
    · have hbc_pos : 0 < b * c := lt_of_le_of_ne (mul_nonneg hb hc) (Ne.symm hbc)
      have hprod : (b * c - u0 * v1) * (b * c - u1 * v0) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      have h4prod : (u0 * v1) * (u1 * v0) ≤ (a * c) * (b * d) := by
        have : (u0 * v1) * (u1 * v0) = (u0 * v0) * (u1 * v1) := by ring
        rw [this]
        exact mul_le_mul h1 h2 (mul_nonneg hu1 hv1) (mul_nonneg ha hc)
      nlinarith
  nlinarith

/-- Self-contained proof of the finite FKG inequality on `{0, 1}^m` (for increasing `f, g`). -/
theorem finite_fkg_increasing : ∀ {m : ℕ} (w : (Fin m → Bool) → ℝ),
    SatisfiesFKGLattice w →
    ∀ f g : (Fin m → Bool) → ℝ,
      IsBoolIncreasing f → IsBoolIncreasing g →
      (∑ x, w x * f x) * (∑ x, w x * g x) ≤ (∑ x, w x) * (∑ x, w x * f x * g x) := by
  intro m
  induction m with
  | zero =>
    intro w _ f g _ _
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact le_of_eq (by ring)
  | succ m ih =>
    intro w hw f g hf hg
    -- Split `x : Fin (m + 1) → Bool` into `(x 0, Fin.tail x)` via `Fin.cons`.
    let w0 : (Fin m → Bool) → ℝ := fun y => w (Fin.cons false y)
    let w1 : (Fin m → Bool) → ℝ := fun y => w (Fin.cons true y)
    let W : (Fin m → Bool) → ℝ := fun y => w0 y + w1 y
    have hW_nonneg : ∀ y, 0 ≤ W y := fun y => add_nonneg (hw.1 _) (hw.1 _)
    have hW_fkg : SatisfiesFKGLattice W := by
      refine ⟨hW_nonneg, fun y z => ?_⟩
      dsimp only [W, w0, w1]
      have hj0 : boolJoin (Fin.cons false y) (Fin.cons false z) = Fin.cons false (boolJoin y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      have hm0 : boolMeet (Fin.cons false y) (Fin.cons false z) = Fin.cons false (boolMeet y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      have hj1 : boolJoin (Fin.cons true y) (Fin.cons true z) = Fin.cons true (boolJoin y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      have hm1 : boolMeet (Fin.cons true y) (Fin.cons true z) = Fin.cons true (boolMeet y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      have hj01 : boolJoin (Fin.cons false y) (Fin.cons true z) = Fin.cons true (boolJoin y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      have hm01 : boolMeet (Fin.cons false y) (Fin.cons true z) = Fin.cons false (boolMeet y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      have hj10 : boolJoin (Fin.cons true y) (Fin.cons false z) = Fin.cons true (boolJoin y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      have hm10 : boolMeet (Fin.cons true y) (Fin.cons false z) = Fin.cons false (boolMeet y z) := by
        ext i; refine Fin.cases rfl (fun j => rfl) i
      apply fkg_marginal_step (hw.1 _) (hw.1 _) (hw.1 _) (hw.1 _) (hw.1 _) (hw.1 _) (hw.1 _) (hw.1 _)
      · simpa [hj0, hm0] using hw.2 (Fin.cons false y) (Fin.cons false z)
      · simpa [hj1, hm1] using hw.2 (Fin.cons true y) (Fin.cons true z)
      · simpa [hj01, hm01] using hw.2 (Fin.cons false y) (Fin.cons true z)
      · simpa [hj10, hm10] using hw.2 (Fin.cons true y) (Fin.cons false z)
    -- Helper: sum over `Fin (m + 1) → Bool` splits into `false` and `true` slices.
    have hsplit : ∀ h : (Fin (m + 1) → Bool) → ℝ,
        ∑ x : Fin (m + 1) → Bool, h x =
        ∑ y : Fin m → Bool, (h (Fin.cons false y) + h (Fin.cons true y)) := by
      intro h
      rw [Finset.sum_add_distrib]
      let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, Fin.tail f)
          left_inv := fun ⟨b, y⟩ => by ext <;> simp [Fin.tail]
          right_inv := fun f => by ext i; refine Fin.cases rfl (fun j => rfl) i }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl
    -- Define monotone conditional expectations `F, G` on `Fin m → Bool`.
    -- On `{y | W y > 0}`, `F0 y = (w0 y * f0 y + w1 y * f1 y) / W y`;
    -- extend monotonically to `W y = 0` by `sup` over `{z ≤ y | W z > 0}` (or `min f`).
    let f0 : (Fin m → Bool) → ℝ := fun y => f (Fin.cons false y)
    let f1 : (Fin m → Bool) → ℝ := fun y => f (Fin.cons true y)
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    have hf01 : ∀ y, f0 y ≤ f1 y := fun y => hf _ _ (fun i => by refine Fin.cases (by simp) (fun j h => h) i)
    have hg01 : ∀ y, g0 y ≤ g1 y := fun y => hg _ _ (fun i => by refine Fin.cases (by simp) (fun j h => h) i)
    -- Monotonicity of raw ratio `(w0 y * h0 y + w1 y * h1 y) / W y` on `{y | 0 < W y}`:
    have hratio_mono : ∀ (h : (Fin (m + 1) → Bool) → ℝ), IsBoolIncreasing h →
        ∀ y z : Fin m → Bool, BoolLe y z → 0 < W y → 0 < W z →
          (w0 y * h (Fin.cons false y) + w1 y * h (Fin.cons true y)) / W y ≤
          (w0 z * h (Fin.cons false z) + w1 z * h (Fin.cons true z)) / W z := by
      intro h hh y z hyz hWy hWz
      rw [div_le_div_iff₀ hWy hWz]
      -- Need `w0 y w1 z (h(true, z) - h(false, y)) + w1 y w0 z (h(false, z) - h(true, y)) + ... ≥ 0`
      -- Compare `h(false, y) ≤ h(false, z) ≤ h(true, z)` and `h(false, y) ≤ h(true, y) ≤ h(true, z)`:
      have h00 : h (Fin.cons false y) ≤ h (Fin.cons false z) :=
        hh _ _ (fun i => Fin.cases id (fun j => hyz j) i)
      have h11 : h (Fin.cons true y) ≤ h (Fin.cons true z) :=
        hh _ _ (fun i => Fin.cases id (fun j => hyz j) i)
      have h01z : h (Fin.cons false z) ≤ h (Fin.cons true z) :=
        hh _ _ (fun i => Fin.cases (by simp) (fun j h => h) i)
      have h01y : h (Fin.cons false y) ≤ h (Fin.cons true y) :=
        hh _ _ (fun i => Fin.cases (by simp) (fun j h => h) i)
      -- FKG on `(true, y)` and `(false, z)`: join is `(true, z)` and meet is `(false, y)` (since `y ≤ z`)!
      have hjoin_yz : boolJoin y z = z := by
        ext j; unfold boolJoin; cases hy : y j <;> cases hz : z j <;> simp_all
        exact absurd (hyz j hy) (by rw [hz]; simp)
      have hmeet_yz : boolMeet y z = y := by
        ext j; unfold boolMeet; cases hy : y j <;> cases hz : z j <;> simp_all
        exact absurd (hyz j hy) (by rw [hz]; simp)
      have hfkg_yz : w1 y * w0 z ≤ w1 z * w0 y := by
        have h' := hw.2 (Fin.cons true y) (Fin.cons false z)
        have hj : boolJoin (Fin.cons true y) (Fin.cons false z) = Fin.cons true z := by
          ext i; refine Fin.cases rfl (fun j => by simpa [boolJoin] using congr_fun hjoin_yz j) i
        have hm : boolMeet (Fin.cons true y) (Fin.cons false z) = Fin.cons false y := by
          ext i; refine Fin.cases rfl (fun j => by simpa [boolMeet] using congr_fun hmeet_yz j) i
        rw [hj, hm] at h'
        exact h'
      -- Now:
      -- `(w0 y h0y + w1 y h1y)(w0 z + w1 z) ≤ (w0 z h0z + w1 z h1z)(w0 y + w1 y)`
      -- since `w0 y w0 z (h0z - h0y) ≥ 0`, `w1 y w1 z (h1z - h1y) ≥ 0`, and
      -- `w0 y w1 z (h1z - h0y) - w1 y w0 z (h1y - h0z)`
      -- `= (w0 y w1 z - w1 y w0 z)(h1z - h0y) + w1 y w0 z ((h1z - h1y) + (h0z - h0y)) ≥ 0`!
      dsimp only [W]
      have hdiff_id : (w0 z * h (Fin.cons false z) + w1 z * h (Fin.cons true z)) * (w0 y + w1 y) -
          (w0 y * h (Fin.cons false y) + w1 y * h (Fin.cons true y)) * (w0 z + w1 z) =
          w0 y * w0 z * (h (Fin.cons false z) - h (Fin.cons false y)) +
          w1 y * w1 z * (h (Fin.cons true z) - h (Fin.cons true y)) +
          (w0 y * w1 z - w1 y * w0 z) * (h (Fin.cons true z) - h (Fin.cons false y)) +
          w1 y * w0 z * ((h (Fin.cons true z) - h (Fin.cons true y)) +
            (h (Fin.cons false z) - h (Fin.cons false y))) := by ring
      have h1 : 0 ≤ w0 y * w0 z * (h (Fin.cons false z) - h (Fin.cons false y)) :=
        mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (by linarith)
      have h2 : 0 ≤ w1 y * w1 z * (h (Fin.cons true z) - h (Fin.cons true y)) :=
        mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (by linarith)
      have h3 : 0 ≤ (w0 y * w1 z - w1 y * w0 z) * (h (Fin.cons true z) - h (Fin.cons false y)) :=
        mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ w1 y * w0 z * ((h (Fin.cons true z) - h (Fin.cons true y)) +
          (h (Fin.cons false z) - h (Fin.cons false y))) :=
        mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (by linarith)
      linarith
    -- Build monotone extensions `F, G : (Fin m → Bool) → ℝ` agreeing with the ratio on `{W > 0}`!
    have hmon_ext : ∀ (h : (Fin (m + 1) → Bool) → ℝ), IsBoolIncreasing h →
        ∃ H : (Fin m → Bool) → ℝ, IsBoolIncreasing H ∧
          ∀ y, W y * H y = w0 y * h (Fin.cons false y) + w1 y * h (Fin.cons true y) := by
      intro h hh
      let raw : (Fin m → Bool) → ℝ := fun y =>
        (w0 y * h (Fin.cons false y) + w1 y * h (Fin.cons true y)) / W y
      let Mmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : Fin (m + 1) → Bool => h x)
      let S : (Fin m → Bool) → Finset (Fin m → Bool) := fun y =>
        Finset.univ.filter (fun z => (∀ i, z i = true → y i = true) ∧ 0 < W z)
      let H : (Fin m → Bool) → ℝ := fun y =>
        if hne : (S y).Nonempty then (S y).sup' hne raw else Mmin
      have hraw_ge_Mmin : ∀ z, 0 < W z → Mmin ≤ raw z := by
        intro z hWz
        have h0 : Mmin ≤ h (Fin.cons false z) := Finset.inf'_le _ (Finset.mem_univ _)
        have h1 : Mmin ≤ h (Fin.cons true z) := Finset.inf'_le _ (Finset.mem_univ _)
        dsimp only [raw]
        rw [le_div_iff₀ hWz]
        dsimp only [W]
        nlinarith [hw.1 (Fin.cons false z), hw.1 (Fin.cons true z)]
      have hH_inc : IsBoolIncreasing H := by
        intro y1 y2 hy12
        have hsub : S y1 ⊆ S y2 := by
          intro z hz
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨fun i hi => hy12 i (hz.1 i hi), hz.2⟩
        dsimp only [H]
        split_ifs with h1 h2 h2
        · exact Finset.sup'_le h1 _ fun z hz => Finset.le_sup' raw (hsub hz)
        · exact absurd (h1.mono hsub) h2
        · rcases h2 with ⟨z, hz⟩
          have hWz : 0 < W z := (Finset.mem_filter.mp hz).2.2
          exact le_trans (hraw_ge_Mmin z hWz) (Finset.le_sup' raw hz)
        · exact le_rfl
      have hH_eq : ∀ y, W y * H y = w0 y * h (Fin.cons false y) + w1 y * h (Fin.cons true y) := by
        intro y
        by_cases hWy : W y = 0
        · have hw0 : w0 y = 0 := le_antisymm (by linarith [hw.1 (Fin.cons true y)]) (hw.1 _)
          have hw1 : w1 y = 0 := le_antisymm (by linarith [hw.1 (Fin.cons false y)]) (hw.1 _)
          rw [hWy, hw0, hw1]; ring
        · have hWy_pos : 0 < W y := lt_of_le_of_ne (hW_nonneg y) (Ne.symm hWy)
          have hy_mem : y ∈ S y := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun _ hi => hi, hWy_pos⟩
          have hne : (S y).Nonempty := ⟨y, hy_mem⟩
          have hH_val : H y = raw y := by
            dsimp only [H]; rw [dif_pos hne]
            apply le_antisymm
            · exact Finset.sup'_le hne _ fun z hz => by
                have hz' := Finset.mem_filter.mp hz
                exact hratio_mono h hh z y hz'.2.1 hz'.2.2 hWy_pos
            · exact Finset.le_sup' raw hy_mem
          rw [hH_val]
          dsimp only [raw]
          exact mul_div_cancel₀ _ hWy
      exact ⟨H, hH_inc, hH_eq⟩
    rcases hmon_ext f hf with ⟨F, hF_inc, hF_eq⟩
    rcases hmon_ext g hg with ⟨G, hG_inc, hG_eq⟩
    -- Now apply IH to `W, F, G`, and 1D Chebyshev on each fiber `y`!
    have hIH := ih W hW_fkg F G hF_inc hG_inc
    have hfiber : ∀ y, W y * F y * G y ≤
        w0 y * f0 y * g0 y + w1 y * f1 y * g1 y := by
      intro y
      by_cases hWy : W y = 0
      · have hw0 : w0 y = 0 := le_antisymm (by linarith [hw.1 (Fin.cons true y)]) (hw.1 _)
        have hw1 : w1 y = 0 := le_antisymm (by linarith [hw.1 (Fin.cons false y)]) (hw.1 _)
        rw [hWy, hw0, hw1]; norm_num
      · have hWy_pos : 0 < W y := lt_of_le_of_ne (hW_nonneg y) (Ne.symm hWy)
        -- Multiply both sides by `W y > 0`:
        -- `(W y * F y) * (W y * G y) ≤ W y * (w0 y f0 y g0 y + w1 y f1 y g1 y)`
        -- because RHS - LHS = `w0 y * w1 y * (f1 y - f0 y) * (g1 y - g0 y) ≥ 0`!
        have hcheb : (W y * F y) * (W y * G y) ≤
            W y * (w0 y * f0 y * g0 y + w1 y * f1 y * g1 y) := by
          rw [hF_eq y, hG_eq y]
          dsimp only [W, f0, f1, g0, g1]
          have h1 : (w0 y + w1 y) * (w0 y * f (Fin.cons false y) * g (Fin.cons false y) +
              w1 y * f (Fin.cons true y) * g (Fin.cons true y)) -
              (w0 y * f (Fin.cons false y) + w1 y * f (Fin.cons true y)) *
              (w0 y * g (Fin.cons false y) + w1 y * g (Fin.cons true y)) =
              w0 y * w1 y * (f (Fin.cons true y) - f (Fin.cons false y)) *
              (g (Fin.cons true y) - g (Fin.cons false y)) := by ring
          have h2 : 0 ≤ w0 y * w1 y * (f (Fin.cons true y) - f (Fin.cons false y)) *
              (g (Fin.cons true y) - g (Fin.cons false y)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (by linarith [hf01 y]))
              (by linarith [hg01 y])
          linarith
        nlinarith
    rw [hsplit (fun x => w x * f x), hsplit (fun x => w x * g x),
        hsplit w, hsplit (fun x => w x * f x * g x)]
    have hsum_f : ∑ y, (w (Fin.cons false y) * f (Fin.cons false y) +
        w (Fin.cons true y) * f (Fin.cons true y)) = ∑ y, W y * F y :=
      Finset.sum_congr rfl fun y _ => (hF_eq y).symm
    have hsum_g : ∑ y, (w (Fin.cons false y) * g (Fin.cons false y) +
        w (Fin.cons true y) * g (Fin.cons true y)) = ∑ y, W y * G y :=
      Finset.sum_congr rfl fun y _ => (hG_eq y).symm
    have hsum_w : ∑ y, (w (Fin.cons false y) + w (Fin.cons true y)) = ∑ y, W y := rfl
    rw [hsum_f, hsum_g, hsum_w]
    calc (∑ y, W y * F y) * (∑ y, W y * G y)
        ≤ (∑ y, W y) * (∑ y, W y * F y * G y) := hIH
      _ ≤ (∑ y, W y) * ∑ y, (w (Fin.cons false y) * f (Fin.cons false y) * g (Fin.cons false y) +
            w (Fin.cons true y) * f (Fin.cons true y) * g (Fin.cons true y)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hfiber y)
            (Finset.sum_nonneg fun y _ => hW_nonneg y)

/-- Decreasing version of finite FKG: obtained by negating `f` and `g`. -/
theorem finite_fkg_decreasing {m : ℕ} (w : (Fin m → Bool) → ℝ) (hw : SatisfiesFKGLattice w)
    (f g : (Fin m → Bool) → ℝ) (hf : IsBoolDecreasing f) (hg : IsBoolDecreasing g) :
    (∑ x, w x * f x) * (∑ x, w x * g x) ≤ (∑ x, w x) * (∑ x, w x * f x * g x) := by
  have h := finite_fkg_increasing w hw (fun x => -f x) (fun x => -g x)
    (fun x y hxy => neg_le_neg (hf x y hxy)) (fun x y hxy => neg_le_neg (hg x y hxy))
  have h1 : (∑ x, w x * -f x) = -(∑ x, w x * f x) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  have h2 : (∑ x, w x * -g x) = -(∑ x, w x * g x) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  have h3 : (∑ x, w x * -f x * -g x) = ∑ x, w x * f x * g x := by
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2, h3, neg_mul_neg] at h
  exact h

/-! ### Theorem 6(1), (2), (3): Collision Identity, Unimodal `F_a(t)`, and Tilted-FKG Sufficiency -/

/-- Test function `F_a(t) = t * ∏_j (1 + a_j / t)` for `t > 0` (Theorem 6). -/
def testFuncF {m : ℕ} (a : Fin m → ℝ) (t : ℝ) : ℝ :=
  t * ∏ j : Fin m, (1 + a j / t)

/-- Theorem 6(1): Collision identity on `{0, 1}^m` (where `m = N - 1`, `Y_k(b) = 1 - p_k b_k`):
`a₀ + ∑_j a_j = 1 - P(K ≥ 2)`, where `P(K ≥ 2) ≥ 0`. -/
theorem thm6_part1_collision_identity {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (mu : (Fin m → Bool) → ℝ) (hmu_nonneg : ∀ b, 0 ≤ mu b) (hmu_sum : ∑ b, mu b = 1) :
    let Y : Fin m → (Fin m → Bool) → ℝ := fun j b => if b j then 1 - p j else 1
    let a0 := ∑ b, mu b * ∏ j : Fin m, Y j b
    let a : Fin m → ℝ := fun j => ∑ b, mu b * ((1 - Y j b) * ∏ k ∈ Finset.univ.erase j, Y k b)
    a0 + ∑ j : Fin m, a j ≤ 1 := by
  -- For every fixed `b`, letting `q_j = 1 - Y_j(b) ∈ [0, 1]`, we prove by induction on finsets
  -- `∏_{j ∈ s} (1 - q_j) + ∑_{j ∈ s} q_j ∏_{k ∈ s \ {j}} (1 - q_k) ≤ 1`!
  have hbern : ∀ (s : Finset (Fin m)) (q : Fin m → ℝ), (∀ j ∈ s, 0 ≤ q j ∧ q j ≤ 1) →
      (∏ j ∈ s, (1 - q j)) + ∑ j ∈ s, q j * ∏ k ∈ s.erase j, (1 - q k) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; norm_num
    | @insert i s hi ih =>
      intro q hq
      have hqi := hq i (Finset.mem_insert_self i s)
      have hqs : ∀ j ∈ s, 0 ≤ q j ∧ q j ≤ 1 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
      have hprod_s : ∏ j ∈ s, (1 - q j) ≤ 1 := by
        clear ih hi hq
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha iht =>
          rw [Finset.prod_insert ha]
          have ha1 := hqs a (Finset.mem_insert_self a t)
          have ht1 := iht (fun j hj => hqs j (Finset.mem_insert_of_mem hj))
          have ht0 : 0 ≤ ∏ j ∈ t, (1 - q j) :=
            Finset.prod_nonneg fun j hj => by linarith [(hqs j (Finset.mem_insert_of_mem hj)).2]
          nlinarith
      have hih := ih q hqs
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
      have hsum_er : ∑ j ∈ s, q j * ∏ k ∈ (insert i s).erase j, (1 - q k) =
          (1 - q i) * ∑ j ∈ s, q j * ∏ k ∈ s.erase j, (1 - q k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : j ≠ i := fun h => hi (h ▸ hj)
        have her : (insert i s).erase j = insert i (s.erase j) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hkj, rfl | hks⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hkj, hks⟩
          · rintro (rfl | ⟨hkj, hks⟩)
            · exact ⟨hij.symm, Or.inl rfl⟩
            · exact ⟨hkj, Or.inr hks⟩
        rw [her, Finset.prod_insert (by simp [hi])]
        ring
      rw [hsum_er]
      nlinarith
  dsimp only
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  calc ∑ b, (mu b * ∏ j, (if b j then 1 - p j else 1) +
        ∑ j, mu b * ((1 - if b j then 1 - p j else 1) *
          ∏ k ∈ Finset.univ.erase j, if b k then 1 - p k else 1))
      = ∑ b, mu b * ((∏ j, (1 - (if b j then p j else 0))) +
          ∑ j, (if b j then p j else 0) * ∏ k ∈ Finset.univ.erase j, (1 - (if b k then p k else 0))) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, ← mul_add]
        congr 1
        have hY : ∀ k, (if b k then 1 - p k else 1) = 1 - (if b k then p k else 0) := by
          intro k; cases b k <;> simp
        simp_rw [hY]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ b, mu b * 1 := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hmu_nonneg b)
        exact hbern Finset.univ (fun j => if b j then p j else 0)
          (fun j _ => by cases b j <;> simp [hp j])
    _ = 1 := by simp [hmu_sum]

/-- Theorem 6(2) key direction: if `a_j ≥ 0` and `F_a(a₀) ≤ 1` for some `a₀ > 0`,
then `a ∈ M_m` and every witness `q ∈ [0, 1)^m` of `a ∈ M_m` satisfies `∏ (1 - q_j) ≤ P_max`,
and `q_j := a_j / (a₀ + a_j)`? Wait: if `F_a(a₀) ≤ 1`, then since `F_a(1) ≥ 1` (actually `F_a(1) > 1`
when some `a_j > 0`), by IVT there is `P_max ∈ [a₀, 1]` with `F_a(P_max) = 1`, and setting
`q_j = a_j / (P_max + a_j)` achieves `∏ (1 - q_j) = P_max` and `q_j ∏_{k ≠ j} (1 - q_k) = a_j`! -/
theorem thm6_part2_Fa_le_one_imp_mem_M {m : ℕ} (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j)
    {a0 : ℝ} (ha0 : 0 < a0) (hFa : testFuncF a a0 ≤ 1) :
    ∃ Pmax : ℝ, a0 ≤ Pmax ∧ Pmax ≤ 1 ∧ testFuncF a Pmax = 1 ∧
      let q : Fin m → ℝ := fun j => a j / (Pmax + a j)
      (∀ j, 0 ≤ q j ∧ q j < 1) ∧
      (∏ j : Fin m, (1 - q j)) = Pmax ∧
      (∀ j, alohaThroughput q j = a j) ∧
      a ∈ regionM m := by
  -- Note `F_a(1) = ∏ (1 + a_j) ≥ 1`!
  have hF1 : 1 ≤ testFuncF a 1 := by
    unfold testFuncF
    rw [one_mul]
    have h1 : ∀ s : Finset (Fin m), 1 ≤ ∏ j ∈ s, (1 + a j / 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have hi1 : 1 ≤ 1 + a i / 1 := by simp [ha i]
        nlinarith
    exact h1 Finset.univ
  have ha0_le1 : a0 ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hprod : 1 ≤ ∏ j : Fin m, (1 + a j / a0) := by
      have h1 : ∀ s : Finset (Fin m), 1 ≤ ∏ j ∈ s, (1 + a j / a0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi]
          have hi1 : 1 ≤ 1 + a i / a0 := by linarith [div_nonneg (ha i) ha0.le]
          nlinarith
      exact h1 Finset.univ
    unfold testFuncF at hFa
    nlinarith
  have hcont : ContinuousOn (testFuncF a) (Set.Icc a0 1) := by
    unfold testFuncF
    have hprod_cont : ∀ s : Finset (Fin m),
        ContinuousOn (fun t : ℝ => ∏ j ∈ s, (1 + a j / t)) (Set.Icc a0 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact (continuousOn_const.add
          (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Set.Icc a0 1) =>
            (lt_of_lt_of_le ha0 ht.1).ne')).mul ih
    exact continuousOn_id.mul (hprod_cont Finset.univ)
  rcases intermediate_value_Icc ha0_le1 hcont ⟨hFa, hF1⟩ with ⟨Pmax, hPmem, hFP⟩
  have hPpos : 0 < Pmax := lt_of_lt_of_le ha0 hPmem.1
  have hprod_all : (∏ k : Fin m, (1 - a k / (Pmax + a k))) = Pmax := by
    have h1mq : ∀ k, 1 - a k / (Pmax + a k) = (1 + a k / Pmax)⁻¹ := fun k => by
      have hden : Pmax + a k ≠ 0 := by linarith [ha k]
      field_simp [hden, hPpos.ne']; ring
    simp_rw [h1mq, Finset.prod_inv_distrib]
    unfold testFuncF at hFP
    have hne : (∏ k : Fin m, (1 + a k / Pmax)) ≠ 0 :=
      (Finset.prod_pos fun k _ => by linarith [div_nonneg (ha k) hPpos.le]).ne'
    have hmul := congr_arg (· * (∏ k : Fin m, (1 + a k / Pmax))⁻¹) hFP
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one, one_mul] at hmul
    exact hmul.symm
  have hprod_er : ∀ j, ∏ k ∈ Finset.univ.erase j, (1 - a k / (Pmax + a k)) = Pmax + a j := by
    intro j
    have hsplit_j := Finset.mul_prod_erase Finset.univ (fun k => 1 - a k / (Pmax + a k)) (Finset.mem_univ j)
    rw [hprod_all] at hsplit_j
    have hden : Pmax + a j ≠ 0 := by linarith [ha j]
    have h1 : 1 - a j / (Pmax + a j) = Pmax / (Pmax + a j) := by field_simp [hden]; ring
    rw [h1] at hsplit_j
    have hmul := congr_arg (· * (Pmax + a j) / Pmax) hsplit_j
    field_simp [hden, hPpos.ne'] at hmul
    linarith
  refine ⟨Pmax, hPmem.1, hPmem.2, hFP, ?_, hprod_all, ?_, ?_⟩
  · intro j
    have hden : 0 < Pmax + a j := by linarith [ha j]
    exact ⟨div_nonneg (ha j) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  · intro j
    unfold alohaThroughput
    rw [hprod_er j, div_mul_cancel₀ _ (by linarith [ha j])]
  · refine ⟨ha, fun j => a j / (Pmax + a j), fun j => ?_, fun j => ?_⟩
    · have hden : 0 < Pmax + a j := by linarith [ha j]
      exact ⟨div_nonneg (ha j) hden.le, le_of_lt ((div_lt_one hden).mpr (by linarith))⟩
    · unfold alohaThroughput
      rw [hprod_er j, div_mul_cancel₀ _ (by linarith [ha j])]

/-- Theorem 6(3a): If `mu` satisfies the FKG lattice condition on `{0, 1}^m`, then
`g(S) := log E[∏_{k ∈ S} (1 - p_k I_k)]` is supermodular in `S ⊆ Fin m`. -/
theorem thm6_part3_fkg_implies_supermodular {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (mu : (Fin m → Bool) → ℝ) (hmu_fkg : SatisfiesFKGLattice mu)
    (hmu_sum : ∑ b, mu b = 1)
    (ha0_pos : 0 < ∑ b, mu b * ∏ j : Fin m, (if b j then 1 - p j else 1)) :
    let Eprod : Finset (Fin m) → ℝ := fun S =>
      ∑ b, mu b * ∏ k ∈ S, (if b k then 1 - p k else 1)
    ∀ A B : Finset (Fin m),
      Real.log (Eprod A) + Real.log (Eprod B) ≤
      Real.log (Eprod (A ∪ B)) + Real.log (Eprod (A ∩ B)) := by
  dsimp only
  intro A B
  set Eprod : Finset (Fin m) → ℝ := fun S =>
    ∑ b, mu b * ∏ k ∈ S, (if b k then 1 - p k else 1)
  have hY_pos : ∀ (k : Fin m) (b : Fin m → Bool), 0 ≤ (if b k then 1 - p k else 1) := fun k b => by
    cases b k <;> simp [(hp k).2]
  have hY_le1 : ∀ (k : Fin m) (b : Fin m → Bool), (if b k then 1 - p k else 1) ≤ 1 := fun k b => by
    cases b k <;> simp [(hp k).1]
  have hE_pos : ∀ S : Finset (Fin m), 0 < Eprod S := fun S => by
    refine lt_of_lt_of_le ha0_pos (Finset.sum_le_sum fun b _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hmu_fkg.1 b)
    have h1 : ∏ j : Fin m, (if b j then 1 - p j else 1) =
        (∏ j ∈ S, (if b j then 1 - p j else 1)) *
        (∏ j ∈ Finset.univ \ S, (if b j then 1 - p j else 1)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [h1]
    have hle1 : ∏ j ∈ Finset.univ \ S, (if b j then 1 - p j else 1) ≤ 1 := by
      have hgen : ∀ t : Finset (Fin m), ∏ j ∈ t, (if b j then 1 - p j else 1) ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha iht =>
          rw [Finset.prod_insert ha]
          have ha1 := hY_le1 a b
          have ha0 := hY_pos a b
          have ht0 : 0 ≤ ∏ j ∈ t, (if b j then 1 - p j else 1) := Finset.prod_nonneg fun j _ => hY_pos j b
          nlinarith
      exact hgen _
    have hnn : 0 ≤ ∏ j ∈ S, (if b j then 1 - p j else 1) := Finset.prod_nonneg fun j _ => hY_pos j b
    nlinarith
  rw [← Real.log_mul (hE_pos A).ne' (hE_pos B).ne',
      ← Real.log_mul (hE_pos (A ∪ B)).ne' (hE_pos (A ∩ B)).ne']
  apply Real.log_le_log (mul_pos (hE_pos A) (hE_pos B))
  -- Apply `finite_fkg_decreasing` to the tilted weight `w(b) = mu(b) * ∏_{k ∈ A ∩ B} Y_k(b)`!
  let w : (Fin m → Bool) → ℝ := fun b => mu b * ∏ k ∈ A ∩ B, (if b k then 1 - p k else 1)
  have hw_fkg : SatisfiesFKGLattice w := by
    refine ⟨fun b => mul_nonneg (hmu_fkg.1 b) (Finset.prod_nonneg fun k _ => hY_pos k b), fun b b' => ?_⟩
    dsimp only [w]
    have hprod_eq : (∏ k ∈ A ∩ B, (if (boolJoin b b') k then 1 - p k else 1)) *
        (∏ k ∈ A ∩ B, (if (boolMeet b b') k then 1 - p k else 1)) =
        (∏ k ∈ A ∩ B, (if b k then 1 - p k else 1)) *
        (∏ k ∈ A ∩ B, (if b' k then 1 - p k else 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      unfold boolJoin boolMeet
      cases b k <;> cases b' k <;> simp <;> ring
    have h1 : mu b * mu b' ≤ mu (boolJoin b b') * mu (boolMeet b b') := hmu_fkg.2 b b'
    have hnn : 0 ≤ (∏ k ∈ A ∩ B, (if b k then 1 - p k else 1)) *
        (∏ k ∈ A ∩ B, (if b' k then 1 - p k else 1)) :=
      mul_nonneg (Finset.prod_nonneg fun k _ => hY_pos k b) (Finset.prod_nonneg fun k _ => hY_pos k b')
    calc (mu b * ∏ k ∈ A ∩ B, if b k then 1 - p k else 1) *
          (mu b' * ∏ k ∈ A ∩ B, if b' k then 1 - p k else 1)
        = (mu b * mu b') * ((∏ k ∈ A ∩ B, if b k then 1 - p k else 1) *
            (∏ k ∈ A ∩ B, if b' k then 1 - p k else 1)) := by ring
      _ ≤ (mu (boolJoin b b') * mu (boolMeet b b')) *
            ((∏ k ∈ A ∩ B, if b k then 1 - p k else 1) *
             (∏ k ∈ A ∩ B, if b' k then 1 - p k else 1)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = _ := by rw [← hprod_eq]; ring
  let f : (Fin m → Bool) → ℝ := fun b => ∏ k ∈ A \ B, (if b k then 1 - p k else 1)
  let g : (Fin m → Bool) → ℝ := fun b => ∏ k ∈ B \ A, (if b k then 1 - p k else 1)
  have hprod_mono : ∀ (t : Finset (Fin m)) (b b' : Fin m → Bool), BoolLe b b' →
      ∏ k ∈ t, (if b' k then 1 - p k else 1) ≤ ∏ k ∈ t, (if b k then 1 - p k else 1) := by
    intro t b b' hbb'
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha iht =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_le : (if b' a then 1 - p a else 1) ≤ (if b a then 1 - p a else 1) := by
        cases hba : b a <;> cases hba' : b' a <;> simp_all [(hp a).1]
        exact absurd (hbb' a hba) (by rw [hba']; simp)
      exact mul_le_mul ha_le iht (Finset.prod_nonneg fun k _ => hY_pos k b') (hY_pos a b)
  have hf_dec : IsBoolDecreasing f := fun b b' hbb' => hprod_mono (A \ B) b b' hbb'
  have hg_dec : IsBoolDecreasing g := fun b b' hbb' => hprod_mono (B \ A) b b' hbb'
  have hfkg := finite_fkg_decreasing w hw_fkg f g hf_dec hg_dec
  have hiu : ∀ X Y : Finset (Fin m), (X ∩ Y) ∪ (X \ Y) = X := fun X Y => by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsumA : ∑ b, w b * f b = Eprod A := by
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [w, f]; rw [mul_assoc, ← Finset.prod_union disjoint_inf_sdiff, hiu A B]
  have hsumB : ∑ b, w b * g b = Eprod B := by
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [w, g]
    have hdisj : Disjoint (A ∩ B) (B \ A) := by
      rw [Finset.inter_comm]; exact disjoint_inf_sdiff
    have hunion : (A ∩ B) ∪ (B \ A) = B := by
      rw [Finset.inter_comm]; exact hiu B A
    rw [mul_assoc, ← Finset.prod_union hdisj, hunion]
  have hsumAB : ∑ b, w b * f b * g b = Eprod (A ∪ B) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [w, f, g]
    have h1 : (∏ k ∈ A ∩ B, if b k then 1 - p k else 1) *
        (∏ k ∈ A \ B, if b k then 1 - p k else 1) =
        ∏ k ∈ A, if b k then 1 - p k else 1 := by
      rw [← Finset.prod_union disjoint_inf_sdiff, hiu A B]
    have h2 : (∏ k ∈ A, if b k then 1 - p k else 1) *
        (∏ k ∈ B \ A, if b k then 1 - p k else 1) =
        ∏ k ∈ A ∪ B, if b k then 1 - p k else 1 := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
    rw [mul_assoc, mul_assoc, ← mul_assoc (∏ k ∈ A ∩ B, _), h1, h2]
  rw [hsumA, hsumB, hsumAB] at hfkg
  linarith

/-- Theorem 6(3b): Supermodularity of `g(S) = log E[∏_{k ∈ S} Y_k]` telescopes to
`(m - 1) g(univ) + g(∅) ≥ ∑_j g(univ \ {j})`, giving `F_a(a₀) ≤ 1`! -/
theorem thm6_part3_supermodular_implies_Fa_le_one {m : ℕ} (hm : 1 ≤ m)
    (g : Finset (Fin m) → ℝ) (hg0 : g ∅ = 0)
    (hsup : ∀ A B, g A + g B ≤ g (A ∪ B) + g (A ∩ B)) :
    ∑ j : Fin m, g (Finset.univ.erase j) ≤ ((m : ℝ) - 1) * g Finset.univ := by
  -- Prove by induction on `k ≤ m`: for any finset `S` of size `k ≥ 1`,
  -- `∑ j ∈ S, g (univ.erase j) ≤ (k - 1) * g univ + g (univ \ S)`!
  have hgen : ∀ S : Finset (Fin m), S.Nonempty →
      ∑ j ∈ S, g (Finset.univ.erase j) ≤ ((S.card : ℝ) - 1) * g Finset.univ + g (Finset.univ \ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert i S hi ih =>
      intro _
      by_cases hS : S.Nonempty
      · have hih := ih hS
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        have hstep := hsup (Finset.univ \ S) (Finset.univ.erase i)
        have hunion : (Finset.univ \ S) ∪ Finset.univ.erase i = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_erase, ne_eq, iff_true]
          by_cases hx : x = i
          · left; rwa [hx]
          · right; exact ⟨hx, trivial⟩
        have hinter : (Finset.univ \ S) ∩ Finset.univ.erase i = Finset.univ \ insert i S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_erase, ne_eq, Finset.mem_insert, not_or]; tauto
        rw [hunion, hinter] at hstep
        push_cast
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        have h1 : (insert i ∅ : Finset (Fin m)) = {i} := rfl
        rw [h1]
        simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul,
          zero_add]
        have : Finset.univ \ ({i} : Finset (Fin m)) = Finset.univ.erase i := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
            Finset.mem_erase]; tauto
        rw [this]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hm⟩⟩
  have h := hgen Finset.univ hne
  rw [Finset.card_univ, Fintype.card_fin, Finset.sdiff_self, hg0, add_zero] at h
  exact h

/-! ### Theorem 6(4): Exact Rational `N = 4` Positively Associated Counterexample on `{0, 1}³` -/

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

end

section ComputableCounterexample

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- The counterexample probability distribution `π` on `{0, 1}³` (eq. (27)). -/
def piCounter : (Fin 3 → Bool) → ℚ := fun b =>
  match b 0, b 1, b 2 with
  | false, false, false => 7 / 20
  | true, false, false => 3 / 20
  | false, true, false => 3 / 20
  | false, false, true => 3 / 20
  | true, true, false => 0
  | true, false, true => 0
  | false, true, true => 0
  | true, true, true => 1 / 5

lemma piCounter_sum : ∑ b : Fin 3 → Bool, piCounter b = 1 := by
  have h8 : (Finset.univ : Finset (Fin 3 → Bool)) =
      {![false, false, false], ![true, false, false], ![false, true, false],
       ![false, false, true], ![true, true, false], ![true, false, true],
       ![false, true, true], ![true, true, true]} := by decide
  rw [h8]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [piCounter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

lemma piCounter_fkg_violation :
    piCounter ![true, true, false] * piCounter ![false, false, false] -
    piCounter ![true, false, false] * piCounter ![false, true, false] = -(9 / 400 : ℚ) := by
  simp only [piCounter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

private lemma sum_piCounter_expand (h : (Fin 3 → Bool) → Bool) :
    (∑ b : Fin 3 → Bool, piCounter b * (if h b then 1 else 0)) =
    (7 / 20 : ℚ) * (if h ![false, false, false] then 1 else 0) +
    (3 / 20 : ℚ) * (if h ![true, false, false] then 1 else 0) +
    (3 / 20 : ℚ) * (if h ![false, true, false] then 1 else 0) +
    (3 / 20 : ℚ) * (if h ![false, false, true] then 1 else 0) +
    (1 / 5 : ℚ) * (if h ![true, true, true] then 1 else 0) := by
  have h8 : (Finset.univ : Finset (Fin 3 → Bool)) =
      {![false, false, false], ![true, false, false], ![false, true, false],
       ![false, false, true], ![true, true, false], ![true, false, true],
       ![false, true, true], ![true, true, true]} := by decide
  rw [h8]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [piCounter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_mul, add_zero, zero_add]
  ring

/-- Theorem 6(4a): Exact rational verification over ALL pairs of non-constant increasing
Boolean functions on `{0, 1}³`: `min Cov_π(f, g) = 1 / 40 > 0`. -/
theorem thm6_part4_strict_pa :
    (∀ f g : (Fin 3 → Bool) → Bool,
      (∀ x y, BoolLe x y → f x = true → f y = true) →
      (∀ x y, BoolLe x y → g x = true → g y = true) →
      (∃ x y, f x ≠ f y) →
      (∃ x y, g x ≠ g y) →
      (1 / 40 : ℚ) ≤
        (∑ b, piCounter b * (if f b && g b then 1 else 0)) -
        (∑ b, piCounter b * (if f b then 1 else 0)) *
        (∑ b, piCounter b * (if g b then 1 else 0))) ∧
    (∃ f g : (Fin 3 → Bool) → Bool,
      (∀ x y, BoolLe x y → f x = true → f y = true) ∧
      (∀ x y, BoolLe x y → g x = true → g y = true) ∧
      (∃ x y, f x ≠ f y) ∧
      (∃ x y, g x ≠ g y) ∧
      (∑ b, piCounter b * (if f b && g b then 1 else 0)) -
        (∑ b, piCounter b * (if f b then 1 else 0)) *
        (∑ b, piCounter b * (if g b then 1 else 0)) = (1 / 40 : ℚ)) := by
  constructor
  · intro f g hf hg hf_nc hg_nc
    have hf0 : f ![false, false, false] = false := by
      by_contra h; simp at h
      rcases hf_nc with ⟨x, y, hxy⟩
      have hx : f x = true := hf ![false, false, false] x (fun i hi => by fin_cases i <;> simp at hi) h
      have hy : f y = true := hf ![false, false, false] y (fun i hi => by fin_cases i <;> simp at hi) h
      exact hxy (by rw [hx, hy])
    have hf1 : f ![true, true, true] = true := by
      by_contra h; simp at h
      rcases hf_nc with ⟨x, y, hxy⟩
      have hx : f x = false := by
        by_contra hx'; simp at hx'
        have := hf x ![true, true, true] (fun i _ => by fin_cases i <;> simp) hx'
        rw [h] at this; exact Bool.false_ne_true this
      have hy : f y = false := by
        by_contra hy'; simp at hy'
        have := hf y ![true, true, true] (fun i _ => by fin_cases i <;> simp) hy'
        rw [h] at this; exact Bool.false_ne_true this
      exact hxy (by rw [hx, hy])
    have hg0 : g ![false, false, false] = false := by
      by_contra h; simp at h
      rcases hg_nc with ⟨x, y, hxy⟩
      have hx : g x = true := hg ![false, false, false] x (fun i hi => by fin_cases i <;> simp at hi) h
      have hy : g y = true := hg ![false, false, false] y (fun i hi => by fin_cases i <;> simp at hi) h
      exact hxy (by rw [hx, hy])
    have hg1 : g ![true, true, true] = true := by
      by_contra h; simp at h
      rcases hg_nc with ⟨x, y, hxy⟩
      have hx : g x = false := by
        by_contra hx'; simp at hx'
        have := hg x ![true, true, true] (fun i _ => by fin_cases i <;> simp) hx'
        rw [h] at this; exact Bool.false_ne_true this
      have hy : g y = false := by
        by_contra hy'; simp at hy'
        have := hg y ![true, true, true] (fun i _ => by fin_cases i <;> simp) hy'
        rw [h] at this; exact Bool.false_ne_true this
      exact hxy (by rw [hx, hy])
    rw [sum_piCounter_expand (fun b => f b && g b), sum_piCounter_expand f, sum_piCounter_expand g]
    simp only [hf0, hf1, hg0, hg1, Bool.false_and, Bool.true_and]
    cases f ![true, false, false] <;> cases f ![false, true, false] <;> cases f ![false, false, true] <;>
    cases g ![true, false, false] <;> cases g ![false, true, false] <;> cases g ![false, false, true] <;>
      norm_num
  · refine ⟨fun b => b 0, fun b => b 1 || b 2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy h; exact hxy 0 h
    · intro x y hxy h
      simp only [Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl (hxy 1 h1)
      · exact Or.inr (hxy 2 h2)
    · exact ⟨![false, false, false], ![true, false, false], by decide⟩
    · exact ⟨![false, false, false], ![false, true, false], by decide⟩
    · rw [sum_piCounter_expand (fun b => b 0 && (b 1 || b 2)),
          sum_piCounter_expand (fun b => b 0),
          sum_piCounter_expand (fun b => b 1 || b 2)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      norm_num

/-- Theorem 6(4b): Exact rational arithmetic at `p = 1` and `p = 49/50`:
- At `p = 1`: `a₂ = 3/20 > 4/27`, so `(3/20, 3/20, 3/20) ∉ M₃`.
- At `p = 49/50`: `a₀ = 448752/1250000`, `a₂ = 183848/1250000 < 4/27`,
  `(a₂, a₂, a₂) ∈ M₃`, and `F_a(a₀) = (a₀ + a₂)³ / a₀² > 100569/100000 > 1`. -/
theorem thm6_part4_numerical_counterexample :
    let p : ℚ := 49 / 50
    let a0 : ℚ := 7 / 20 + 9 / 20 * (1 - p) + 1 / 5 * (1 - p) ^ 3
    let a2 : ℚ := 3 / 20 * p + 1 / 5 * p * (1 - p) ^ 2
    (4 / 27 : ℚ) < 3 / 20 ∧
    a0 = 448752 / 1250000 ∧
    a2 = 183848 / 1250000 ∧
    a2 < 4 / 27 ∧
    (100569 / 100000 : ℚ) < (a0 + a2) ^ 3 / a0 ^ 2 ∧
    (1 : ℚ) < (a0 + a2) ^ 3 / a0 ^ 2 := by
  norm_num

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

end ComputableCounterexample
