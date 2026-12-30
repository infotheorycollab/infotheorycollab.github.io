import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Roots

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {q n r s d : ℕ}

theorem root_product (hq : 6 ≤ q) (hrs : r < s)
    (hr : L q n r = 0) (hs : L q n s = 0) :
    (q:ℤ)^2 * r * s = L q n 0 := by
  have h := root_sum hq hrs.ne hr hs
  unfold L A at hr ⊢
  push_cast
  linear_combination (q:ℤ)*r*h - hr

theorem gap_square (hq : 6 ≤ q) (hrs : r < s)
    (hr : L q n r = 0) (hs : L q n s = 0) (hd : s = r+d) :
    (q:ℤ)^2 * ((d:ℤ)^2-1) = 4*(q-1:ℤ)*(n-2:ℤ) := by
  have h := root_sum hq hrs.ne hr hs
  have p := root_product hq hrs hr hs
  unfold L A at p
  subst s
  push_cast at h p
  linear_combination
    ((q:ℤ)*(2*r+d:ℤ) + (2*(q-1:ℤ)*(n-2:ℤ)+3*q))*h - 4*p

theorem ratio (hq : 6 ≤ q) (hn : 3 ≤ n)
    (e : (q:ℤ)^2 * ((d:ℤ)^2-1) = 4*(q-1:ℤ)*(n-2:ℤ)) :
    ∃ k : ℕ, 1 ≤ k ∧ (k:ℤ)*q^2 = 4*(n-2:ℤ) ∧ (d:ℤ)^2 = (k:ℤ)*(q-1:ℤ)+1 := by
  let j := 4*(n-2:ℤ) - ((d:ℤ)^2-1)*(q+1:ℤ)
  have h : j*(q:ℤ)^2 = 4*(n-2:ℤ) := by
    unfold j
    linear_combination -((q:ℤ)+1)*e
  have hp : 0 < j := pos_of_mul_pos_left (h.symm ▸ (by omega : 0 < 4*(n-2:ℤ))) (sq_nonneg _)
  refine ⟨j.toNat,by omega, ?_,?_⟩
  · rwa [Int.toNat_of_nonneg hp.le]
  rw [Int.toNat_of_nonneg hp.le]
  apply mul_left_cancel₀ (show (q:ℤ)^2 ≠ 0 from pow_ne_zero _ (by omega))
  linear_combination e - ((q:ℤ)-1)*h

theorem length_params (hq : 6 ≤ q) (hn : 3 ≤ n) (hrs : r < s)
    (hr : L q n r = 0) (hs : L q n s = 0) (hd : s = r+d) :
    ∃ k : ℕ, 1 ≤ k ∧ (k:ℤ)*q^2 = 4*(n-2:ℤ) ∧ (d:ℤ)^2 = (k:ℤ)*(q-1:ℤ)+1 ∧
      4*(r:ℤ) = (k:ℤ)*q*(q-1:ℤ)+6-2*d ∧ 4*(s:ℤ) = (k:ℤ)*q*(q-1:ℤ)+6+2*d := by
  obtain ⟨k,hk,hkn,hkd⟩ := ratio hq hn (gap_square hq hrs hr hs hd)
  have h := root_sum hq hrs.ne hr hs
  subst s
  refine ⟨k,hk,hkn,hkd,?_⟩
  push_cast at h ⊢
  constructor <;> apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by omega) <;>
    linear_combination 2*h - ((q:ℤ)-1)*hkn

open Lean in
run_cmd do
  for n in #[``root_product, ``gap_square, ``ratio, ``length_params] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
