import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Floors
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Coloring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}


theorem msg_upper {R : ℝ} {L : ℕ} (hr : 0 ≤ R) (hL : t*R ≤ (L:ℝ)) :
    msgCount t R ≤ 2^L := by
  apply max_le (Nat.one_le_pow _ _ (by decide))
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (by positivity)).trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hL)

theorem blocks {p b M : ℕ} {R : ℝ} (hr : 0 < R) (hb : 0 < b) (hM : 0 < M)
    (hs : log2 M / b < p/R) :
    ∃ L : ℕ, 0 < L ∧ ∀ t : ℕ, L ≤ t → ∃ k : ℕ,
      msgCount t R ≤ (2^b)^k ∧ M^k ≤ (2^t)^p := by
  let r := log2 M / b
  have hp : 0 < p - r*R := sub_pos.mpr ((lt_div_iff₀ hr).mp hs)
  obtain ⟨L,hL⟩ := exists_nat_gt (log2 M / (p-r*R))
  refine ⟨L+1,by omega,fun t ht => ?_⟩
  let k := ⌈t*R/b⌉₊
  have hk : t*R/b ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) < t*R/b + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb' : (0:ℝ) < b := by positivity
  refine ⟨k,?_,?_⟩
  · rw [← pow_mul]
    apply msg_upper hr.le
    rw [Nat.cast_mul,mul_comm (b:ℝ)]
    exact (div_le_iff₀ hb').mp hk
  have hx := (div_lt_iff₀ hp).mp (hL.trans_le
    (by exact_mod_cast (show L ≤ t by omega) : (L:ℝ) ≤ t))
  have hy := mul_le_mul_of_nonneg_right hu.le
    (log2_nonneg_of_one_le (Nat.one_le_cast.mpr hM))
  have he : t*R/b * log2 M = t*(r*R) := by unfold r; ring
  rw [add_mul,he,one_mul] at hy
  by_contra! h
  have hc : ((2:ℝ)^t)^p < (M:ℝ)^k := by exact_mod_cast h
  have hf := bits_strict (by positivity) hc
  rw [← pow_mul,log2_two_pow,Nat.cast_mul,bits_power] at hf
  linarith

theorem find_separator (G : IndexCodingInstance n) {r : ℝ} (h : indexCodingBroadcastRate G < r) :
    ∃ b M : ℕ, 0 < b ∧ 0 < M ∧ log2 M/b < r ∧
      ∃ f : TupleOf n b → Fin M, Separates G f := by
  obtain ⟨_,⟨b,M,hb,hM,f,d,hs,hd,rfl⟩,hr⟩ :=
    exists_lt_of_csInf_lt (betaSet_nonempty G) h
  refine ⟨b,M,hb,hM,hr,f,fun i x y he hv => ?_⟩
  exact (hd x i).symm.trans ((hs i (f x) x y hv).trans (by rw [he,hd]))

open Lean in
run_cmd do
  for n in #[``msg_upper, ``blocks, ``find_separator] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
