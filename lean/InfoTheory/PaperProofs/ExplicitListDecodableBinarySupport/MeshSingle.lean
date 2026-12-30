import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshBalls
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterScale

/-! Matching construction for every sufficiently large pair of lengths.
Over an alphabet of size q the output bound per pass is q^(q-1), so
q=o(N) suffices for subexponential lists in the binary length. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set Pass Outer

variable {R p r : ℝ} {m N : ℕ}

lemma ball_slack (B : Plan p 0 1 r)
    (hw : 2*log 2+1 ≤ (r-R)*m*log 2)
    (hr : 0 < r) (hR : 0 < R) (j : Fin B.n) :
    slack (2^m) N ((2^m)^⌊R*N⌋₊) (size m (node B.w j.val)) ⌈B.a j*N⌉₊ := by
  apply slack_of_loss (R:=R) B (fun i => size m (node B.w i.val)) (δ:=0) le_rfl
    _ (by simpa using hw) _ hr.le
  · rw [log_size]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hR.le (Nat.cast_nonneg N)))
      (mul_nonneg (Nat.cast_nonneg m) ln2.le)).trans_eq (by ring)
  · intro i
    have ht := Ioc_subset_Icc_self (B.ball i)
    have hc := c_strict.antitoneOn (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num) ht ht.1
    rw [c_zero] at hc
    rw [min_eq_left hc,sub_zero,sub_zero]
    exact size_bound m ht

abbrev Messages (F : Type) (R : ℝ) (N : ℕ) := Fin ⌊R*N⌋₊ → F

def Achieves (B : Plan p 0 1 r) (R : ℝ) (m N : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2^m →
    ∃ X : Messages F R N →ₗ[F] (Fin N → F),
      Function.Injective X ∧ Uniform X ⌊R/3*N⌋₊ ∧
      (∀ j : Fin B.n, admissible X (size m (node B.w j.val)) ⌈B.a j*N⌉₊
        ((2^m)^(2^m-1))) ∧
      ∀ (E : F ≃ Bits m) (x : Messages F R N) (y : Fin N → Bits m),
        (distance (fun _ => E) (X x) y:ℝ) ≤ p*m*N →
        ∃ j : Fin B.n, Hits (ball E (node B.w j.val) (B.a j) N).rule (X x) y

lemma single_finite (B : Plan p 0 1 r) (hw : 2*log 2+1 ≤ (r-R)*m*log 2)
    (hr : 0 < r) (hR : 0 < R) (h : Outer.Large R B.n m N) : Achieves B R m N := by
  intro F _ _ hF
  have hC : Fintype.card (Messages F R N) = (2^m)^⌊R*N⌋₊ := by
    change Fintype.card (Fin ⌊R*N⌋₊ → F) = _
    rw [Fintype.card_fun,Fintype.card_fin,hF]
  obtain ⟨X,hX,hu,ha⟩ := linear_outer F (Messages F R N) (Fin N) ⌊R/3*N⌋₊
    (fun i : Fin B.n => size m (node B.w i.val)) (fun i => ⌈B.a i*N⌉₊)
    (fun _ => size_pos _ _) (fun j => by rw [hF,hC,Fintype.card_fin];exact ball_slack B hw hr hR j)
    (by rw [hF,hC,Fintype.card_fin,Fintype.card_fin];exact h.failure)
  rw [hF] at ha
  exact ⟨X,hX,hu,ha,fun E x y => ball_cover B E (lt_of_lt_of_le (by decide) h.length)
    h.width (X x) y⟩

theorem single (hR : R ∈ Ioo (0:ℝ) 1) (hp : p < P R) :
    ∃ r ∈ Ioo R 1, ∃ B : Plan p 0 1 r, ∃ k : ℕ, ∀ m N,
      k ≤ m → k ≤ N → Achieves B R m N := by
  obtain ⟨r,hr,⟨B⟩⟩ := plan (show Window R 0 1 from ⟨le_rfl,le_rfl,hR.1,by simpa using hR.2⟩)
    (by rwa [Q_full hR])
  rw [sub_zero] at hr
  obtain ⟨k,hk⟩ := eventually_large hR B.n
  obtain ⟨l,hl⟩ := exists_nat_gt ((2*log 2+1)/((r-R)*log 2))
  refine ⟨r,hr,B,k+l,?_⟩
  intro m N hm hN
  refine single_finite B ?_ (hR.1.trans hr.1) hR.1 (hk _ _ (by omega) (by omega))
  have ht := (div_lt_iff₀ (mul_pos (sub_pos.mpr hr.1) ln2)).mp
    (hl.trans_le (Nat.cast_le.mpr (show l ≤ m by omega)))
  exact ht.le.trans_eq (by ring)

open Lean in
run_cmd do
  for n in #[``ball_slack, ``Messages, ``Achieves, ``single_finite, ``single] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
