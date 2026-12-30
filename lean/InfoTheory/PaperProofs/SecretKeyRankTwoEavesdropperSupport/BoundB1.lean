import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Transport

/-!
# The Gohari–Anantharam bound `B₁` and Theorem 1, (v) ⇒ (vi)

`B₁(X;Y‖Z) = inf_{P_{J|XYZ}} [ I(X;Y|J) + max_{U,V} (I(U;J|V) − I(U;Z|V)) ]`
([GGK, eq. (31)]), the maximum over finite `(U, V)` with `(U, V) − (X, Y) − (Z, J)`.

`boundB1_eq_zero_of_certificate`: a less-noisy decoupling certificate gives `B₁ = 0`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

/-- The law of `(X, Y, J)` when `J` is produced from `(X, Y, Z)` by `V`. -/
def lawXYJ (P : ProbDist (X × Y × Z)) (V : DMC (X × Y × Z) J) : ProbDist (X × Y × J) where
  pmf w := ∑ z, P.pmf (w.1, w.2.1, z) * V.trans (w.1, w.2.1, z) w.2.2
  nonneg w := Finset.sum_nonneg fun z _ => mul_nonneg (P.nonneg _) (V.nonneg _ _)
  sum_one := by
    rw [← P.sum_one, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, V.sum_one, mul_one]

/-- The law of `(U, O, V')` when `(X, Y, Z) ~ P`, `(U, V')` is produced from `(X, Y)` by `Q`, and
    `O` is produced from `(X, Y, Z)` by `T`: the chain `(U, V') − (X, Y) − (Z, O)` holds. -/
def lawUOV {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (X × Y × Z))
    (Q : DMC (X × Y) (A × B)) (T : DMC (X × Y × Z) J) : ProbDist (A × J × B) where
  pmf w := ∑ x, ∑ y, ∑ z, P.pmf (x, y, z) * Q.trans (x, y) (w.1, w.2.2) * T.trans (x, y, z) w.2.1
  nonneg w := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (P.nonneg _) (Q.nonneg _ _)) (T.nonneg _ _)
  sum_one := by
    have hQ : ∀ s, ∑ a, ∑ b, Q.trans s (a, b) = 1 := fun s => by
      rw [← Fintype.sum_prod_type']; exact Q.sum_one s
    calc ∑ w : A × J × B, ∑ x, ∑ y, ∑ z,
          P.pmf (x, y, z) * Q.trans (x, y) (w.1, w.2.2) * T.trans (x, y, z) w.2.1
        = ∑ x, ∑ y, ∑ z, ∑ w : A × J × B,
          P.pmf (x, y, z) * Q.trans (x, y) (w.1, w.2.2) * T.trans (x, y, z) w.2.1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ x, ∑ y, ∑ z, P.pmf (x, y, z) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]
          have : ∀ a, ∑ j, ∑ b, P.pmf (x, y, z) * Q.trans (x, y) (a, b) * T.trans (x, y, z) j =
              P.pmf (x, y, z) * ∑ b, Q.trans (x, y) (a, b) := by
            intro a
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum, T.sum_one, mul_one]
          simp only [this, ← Finset.mul_sum, hQ, mul_one]
      _ = 1 := by
          rw [← P.sum_one, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type]

/-- The channel `(X, Y, Z) → Z` that outputs `Z`. -/
noncomputable def outZ (X Y Z : Type*) [Fintype X] [Fintype Y] [Fintype Z] :
    DMC (X × Y × Z) Z := by
  classical
  exact
    { trans := fun s z => if z = s.2.2 then 1 else 0
      nonneg := fun s j => by split_ifs <;> norm_num
      sum_one := fun s => by simp }

/-- The set of values `I(U;J|V) − I(U;Z|V)`, `(U, V) − (X, Y) − (Z, J)`, `U, V` finite. -/
def innerSet (P : ProbDist (X × Y × Z)) (V : DMC (X × Y × Z) J) : Set ℝ :=
  {r | ∃ (kU kV : ℕ) (Q : DMC (X × Y) (Fin kU × Fin kV)),
    r = condMutualInfo (lawUOV P Q V) - condMutualInfo (lawUOV P Q (outZ X Y Z))}

/-- **The Gohari–Anantharam bound `B₁`** ([GGK, eq. (31)]). -/
noncomputable def boundB1 (P : ProbDist (X × Y × Z)) : ℝ :=
  sInf {r | ∃ (kJ : ℕ) (V : DMC (X × Y × Z) (Fin kJ)),
    r = condMutualInfo (lawXYJ P V) + sSup (innerSet P V)}

/-! ## Column formula -/

lemma cmi_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (R : ProbDist (A × B × C)) :
    condMutualInfo R = (shannonEntropy (R.map fun t => (t.1, t.2.2)) -
      shannonEntropy (R.map fun t => t.2.2)) - ∑ b, ∑ c, colEnt (fun a => R.pmf (a, b, c)) := by
  have h1 := ivsk_condEntropy_eq R
  rw [Fintype.sum_prod_type] at h1
  rw [← h1]
  have h2 : R.snd = R.map (fun t => (t.2.1, t.2.2)) := by
    classical
    refine Known.Operational.probDist_eq_of_pmf fun ⟨b, c⟩ => ?_
    rw [ivsk_map_yz]; rfl
  unfold condMutualInfo condEntropy
  rw [h2]
  dsimp only
  ring

lemma lawUOV_uv {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (X × Y × Z))
    (Q : DMC (X × Y) (A × B)) (T : DMC (X × Y × Z) J) (a : A) (b : B) :
    ((lawUOV P Q T).map fun t => (t.1, t.2.2)).pmf (a, b) =
      ∑ x, ∑ y, ∑ z, P.pmf (x, y, z) * Q.trans (x, y) (a, b) := by
  classical
  rw [ivsk_map_xz]
  show ∑ j, ∑ x, ∑ y, ∑ z, _ = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [← Finset.mul_sum, T.sum_one, mul_one]

/-- `I(U;J|V) − I(U;Z|V) = H(U|Z,V) − H(U|J,V)`. -/
lemma cmi_diff {A B J' : Type*} [Fintype A] [Fintype B] [Fintype J'] (P : ProbDist (X × Y × Z))
    (Q : DMC (X × Y) (A × B)) (T : DMC (X × Y × Z) J) (T' : DMC (X × Y × Z) J') :
    condMutualInfo (lawUOV P Q T) - condMutualInfo (lawUOV P Q T') =
      (∑ j, ∑ b, colEnt fun a => (lawUOV P Q T').pmf (a, j, b)) -
        ∑ j, ∑ b, colEnt fun a => (lawUOV P Q T).pmf (a, j, b) := by
  have h1 : (lawUOV P Q T).map (fun t => (t.1, t.2.2)) =
      (lawUOV P Q T').map (fun t => (t.1, t.2.2)) :=
    Known.Operational.probDist_eq_of_pmf fun ⟨a, b⟩ => by rw [lawUOV_uv, lawUOV_uv]
  have h2 : (lawUOV P Q T).map (fun t => t.2.2) = (lawUOV P Q T').map (fun t => t.2.2) := by
    have e1 : (lawUOV P Q T).map (fun t => t.2.2) =
        ((lawUOV P Q T).map fun t => (t.1, t.2.2)).map Prod.snd := by rw [map_comp_eq]; rfl
    have e2 : (lawUOV P Q T').map (fun t => t.2.2) =
        ((lawUOV P Q T').map fun t => (t.1, t.2.2)).map Prod.snd := by rw [map_comp_eq]; rfl
    rw [e1, e2, h1]
  rw [cmi_eq, cmi_eq, h1, h2]
  ring

lemma colEnt_subsingleton {A : Type*} [Fintype A] [Subsingleton A] (v : A → ℝ) :
    colEnt v = 0 := by
  unfold colEnt
  rcases isEmpty_or_nonempty A with h | ⟨⟨a⟩⟩
  · simp [negPLogP]
  · have : Unique A := ⟨⟨a⟩, fun b => Subsingleton.elim _ _⟩
    simp

/-- The inner supremum is nonnegative (constant `U`). -/
lemma innerSet_sSup_nonneg (P : ProbDist (X × Y × Z)) (V : DMC (X × Y × Z) J) :
    0 ≤ sSup (innerSet P V) := by
  refine Real.sSup_nonneg' ⟨0, ⟨1, 1, ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩, ?_⟩,
    le_rfl⟩
  rw [cmi_diff]
  simp only [colEnt_subsingleton, Finset.sum_const_zero, sub_self]

theorem boundB1_nonneg (P : ProbDist (X × Y × Z)) : 0 ≤ boundB1 P := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨kJ, V, rfl⟩
  exact add_nonneg (condMutualInfo_nonneg _) (innerSet_sSup_nonneg P V)

/-! ## Certificates give `B₁ = 0` -/

/-- `V : X × Y → J` viewed as a channel that ignores `Z`. -/
def ignoreZ (Z : Type*) [Fintype Z] (V : DMC (X × Y) J) : DMC (X × Y × Z) J where
  trans s := V.trans (s.1, s.2.1)
  nonneg s := V.nonneg _
  sum_one s := V.sum_one _

lemma lawUOV_ignoreZ {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (X × Y × Z))
    (Q : DMC (X × Y) (A × B)) (V : DMC (X × Y) J) (a : A) (j : J) (b : B) :
    (lawUOV P Q (ignoreZ Z V)).pmf (a, j, b) =
      ∑ s : X × Y, (pxy P s * Q.trans s (a, b)) * V.trans s j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold pxy
  rw [Finset.sum_mul, Finset.sum_mul]
  rfl

lemma lawUOV_outZ {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (X × Y × Z))
    {W : DMC (X × Y) Z} (hW : IsEveChannel P W) (Q : DMC (X × Y) (A × B)) (a : A) (z : Z) (b : B) :
    (lawUOV P Q (outZ X Y Z)).pmf (a, z, b) =
      ∑ s : X × Y, (pxy P s * Q.trans s (a, b)) * W.trans s z := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  show ∑ z', P.pmf (x, y, z') * Q.trans (x, y) (a, b) * (if z = z' then 1 else 0) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hW]; ring

/-- **Theorem 1, (v) ⇒ (vi).** A less-noisy decoupling certificate gives `B₁(X;Y‖Z) = 0`. -/
theorem boundB1_eq_zero_of_certificate (P : ProbDist (X × Y × Z)) {k : ℕ}
    (V : DMC (X × Y) (Fin k)) (hV : IsCertificate P V) : boundB1 P = 0 := by
  classical
  obtain ⟨W, hW, hLN, hD⟩ := hV
  refine le_antisymm ?_ (boundB1_nonneg P)
  have hmem : ∀ (kJ : ℕ) (V' : DMC (X × Y × Z) (Fin kJ)),
      boundB1 P ≤ condMutualInfo (lawXYJ P V') + sSup (innerSet P V') := by
    intro kJ V'
    unfold boundB1
    refine csInf_le ⟨0, ?_⟩ (by exact ⟨kJ, V', rfl⟩)
    rintro r ⟨kJ', V'', rfl⟩
    exact add_nonneg (condMutualInfo_nonneg _) (innerSet_sSup_nonneg P V'')
  refine (hmem k (ignoreZ Z V)).trans ?_
  have h1 : condMutualInfo (lawXYJ P (ignoreZ Z V)) = 0 := by
    have hlaw : ∀ x y j, (lawXYJ P (ignoreZ Z V)).pmf (x, y, j) = certJoint P V x y j := by
      intro x y j
      show ∑ z, P.pmf (x, y, z) * V.trans (x, y) j = _
      rw [← Finset.sum_mul]; rfl
    rw [condMutualInfo_eq_zero_iff]
    refine Known.Operational.probDist_eq_of_pmf fun ⟨x, y, j⟩ => ?_
    rw [ivsk_condIndep_pmf]
    simp only [hlaw]
    unfold ivskCI
    split_ifs with hm
    · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => Finset.sum_nonneg fun y' _ =>
        certJoint_nonneg P V x' y' j)).1 hm x (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => certJoint_nonneg P V x y' j)).1 h1 y
        (Finset.mem_univ _)
    · rw [eq_div_iff hm]; exact hD x y j
  have h2 : sSup (innerSet P (ignoreZ Z V)) ≤ 0 := by
    refine Real.sSup_nonpos ?_
    rintro r ⟨kU, kV, Q, rfl⟩
    rw [cmi_diff, sub_nonpos, Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin k))]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [lawUOV_ignoreZ, lawUOV_outZ P hW]
    refine lessNoisyOn_column hLN (Fin kU) (fun a s => pxy P s * Q.trans s (a, b))
      (fun a s => mul_nonneg (pxy_nonneg P s) (Q.nonneg _ _)) (fun a s hs => ?_)
    rw [le_antisymm (not_lt.mp hs) (pxy_nonneg P s), zero_mul]
  rw [h1]; linarith

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
