import Mathlib

/-!
# Bernstein certificate for `R*(1) ≤ 16/7` (Appendix A of the paper)

`Ppoly y b` is the polynomial `P(y, b)` of eq. (P-poly).  On each of the three `b`-intervals
`[-1,-1/3]`, `[-1/3,0]`, `[0,1]` it is written in the degree-(4,6) Bernstein basis with
nonnegative rational coefficients, which proves `P ≥ 0` on `[0,1] × [-1,1]`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

/-- The polynomial `P(y, b)` of eq. (P-poly) (integer coefficients). -/
def Ppoly (y b : ℝ) : ℝ :=
  (4) * y^0 * b^0 + (24) * y^0 * b^1 + (36) * y^0 * b^2 + (-10) * y^1 * b^0 + (-86) * y^1 * b^1 + (-122) * y^1 * b^2 + (6) * y^1 * b^3 + (36) * y^1 * b^4 + (15) * y^2 * b^0 + (128) * y^2 * b^1 + (196) * y^2 * b^2 + (2) * y^2 * b^3 + (-99) * y^2 * b^4 + (-18) * y^2 * b^5 + (-16) * y^3 * b^0 + (-94) * y^3 * b^1 + (-145) * y^3 * b^2 + (-8) * y^3 * b^3 + (114) * y^3 * b^4 + (46) * y^3 * b^5 + (-9) * y^3 * b^6 + (7) * y^4 * b^0 + (28) * y^4 * b^1 + (35) * y^4 * b^2 + (-35) * y^4 * b^4 + (-28) * y^4 * b^5 + (-7) * y^4 * b^6

theorem term_nonneg (c y u t s : ℝ) (r k l m : ℕ) (hc : 0 ≤ c) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ c * (y ^ r * u ^ k * t ^ l * s ^ m) := by
  have := pow_nonneg hy r; have := pow_nonneg hu k; have := pow_nonneg ht l
  have := pow_nonneg hs m
  positivity

set_option maxHeartbeats 4000000 in
theorem Ppoly_bern_I1 (y t : ℝ) :
    Ppoly y ((-1) + (2/3) * t) =
      (16) * (y^0 * (1-y)^4 * t^0 * (1-t)^6) + (64) * (y^0 * (1-y)^4 * t^1 * (1-t)^5) + (96) * (y^0 * (1-y)^4 * t^2 * (1-t)^4) + (64) * (y^0 * (1-y)^4 * t^3 * (1-t)^3) + (16) * (y^0 * (1-y)^4 * t^4 * (1-t)^2) + (48) * (y^1 * (1-y)^3 * t^0 * (1-t)^6) + (544/3) * (y^1 * (1-y)^3 * t^1 * (1-t)^5) + (2560/9) * (y^1 * (1-y)^3 * t^2 * (1-t)^4) + (2192/9) * (y^1 * (1-y)^3 * t^3 * (1-t)^3) + (1120/9) * (y^1 * (1-y)^3 * t^4 * (1-t)^2) + (112/3) * (y^1 * (1-y)^3 * t^5 * (1-t)^1) + (16/3) * (y^1 * (1-y)^3 * t^6 * (1-t)^0) + (48) * (y^2 * (1-y)^2 * t^0 * (1-t)^6) + (192) * (y^2 * (1-y)^2 * t^1 * (1-t)^5) + (3040/9) * (y^2 * (1-y)^2 * t^2 * (1-t)^4) + (8992/27) * (y^2 * (1-y)^2 * t^3 * (1-t)^3) + (192) * (y^2 * (1-y)^2 * t^4 * (1-t)^2) + (1664/27) * (y^2 * (1-y)^2 * t^5 * (1-t)^1) + (80/9) * (y^2 * (1-y)^2 * t^6 * (1-t)^0) + (16) * (y^3 * (1-y)^1 * t^0 * (1-t)^6) + (96) * (y^3 * (1-y)^1 * t^1 * (1-t)^5) + (192) * (y^3 * (1-y)^1 * t^2 * (1-t)^4) + (560/3) * (y^3 * (1-y)^1 * t^3 * (1-t)^3) + (7792/81) * (y^3 * (1-y)^1 * t^4 * (1-t)^2) + (6032/243) * (y^3 * (1-y)^1 * t^5 * (1-t)^1) + (608/243) * (y^3 * (1-y)^1 * t^6 * (1-t)^0) + (64/3) * (y^4 * (1-y)^0 * t^1 * (1-t)^5) + (128/3) * (y^4 * (1-y)^0 * t^2 * (1-t)^4) + (896/27) * (y^4 * (1-y)^0 * t^3 * (1-t)^3) + (1024/81) * (y^4 * (1-y)^0 * t^4 * (1-t)^2) + (64/27) * (y^4 * (1-y)^0 * t^5 * (1-t)^1) + (128/729) * (y^4 * (1-y)^0 * t^6 * (1-t)^0) := by
  unfold Ppoly; ring

set_option maxHeartbeats 1000000 in
theorem Ppoly_nonneg_I1 (y t : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Ppoly y ((-1) + (2/3) * t) := by
  rw [Ppoly_bern_I1]
  have h1 : 0 ≤ 1 - y := by linarith
  have h2 : 0 ≤ 1 - t := by linarith
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (term_nonneg (16) y (1-y) t (1-t) 0 4 0 6 (by norm_num) hy0 h1 ht0 h2) (term_nonneg (64) y (1-y) t (1-t) 0 4 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (96) y (1-y) t (1-t) 0 4 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (64) y (1-y) t (1-t) 0 4 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (16) y (1-y) t (1-t) 0 4 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (48) y (1-y) t (1-t) 1 3 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (544/3) y (1-y) t (1-t) 1 3 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (2560/9) y (1-y) t (1-t) 1 3 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (2192/9) y (1-y) t (1-t) 1 3 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (1120/9) y (1-y) t (1-t) 1 3 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (112/3) y (1-y) t (1-t) 1 3 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (16/3) y (1-y) t (1-t) 1 3 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (48) y (1-y) t (1-t) 2 2 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (192) y (1-y) t (1-t) 2 2 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (3040/9) y (1-y) t (1-t) 2 2 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (8992/27) y (1-y) t (1-t) 2 2 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (192) y (1-y) t (1-t) 2 2 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (1664/27) y (1-y) t (1-t) 2 2 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (80/9) y (1-y) t (1-t) 2 2 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (16) y (1-y) t (1-t) 3 1 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (96) y (1-y) t (1-t) 3 1 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (192) y (1-y) t (1-t) 3 1 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (560/3) y (1-y) t (1-t) 3 1 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (7792/81) y (1-y) t (1-t) 3 1 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (6032/243) y (1-y) t (1-t) 3 1 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (608/243) y (1-y) t (1-t) 3 1 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (64/3) y (1-y) t (1-t) 4 0 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (128/3) y (1-y) t (1-t) 4 0 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (896/27) y (1-y) t (1-t) 4 0 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (1024/81) y (1-y) t (1-t) 4 0 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (64/27) y (1-y) t (1-t) 4 0 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (128/729) y (1-y) t (1-t) 4 0 6 0 (by norm_num) hy0 h1 ht0 h2))

set_option maxHeartbeats 4000000 in
theorem Ppoly_bern_I2 (y t : ℝ) :
    Ppoly y ((-1/3) + (1/3) * t) =
      (4) * (y^0 * (1-y)^4 * t^2 * (1-t)^4) + (16) * (y^0 * (1-y)^4 * t^3 * (1-t)^3) + (24) * (y^0 * (1-y)^4 * t^4 * (1-t)^2) + (16) * (y^0 * (1-y)^4 * t^5 * (1-t)^1) + (4) * (y^0 * (1-y)^4 * t^6 * (1-t)^0) + (16/3) * (y^1 * (1-y)^3 * t^0 * (1-t)^6) + (88/3) * (y^1 * (1-y)^3 * t^1 * (1-t)^5) + (640/9) * (y^1 * (1-y)^3 * t^2 * (1-t)^4) + (866/9) * (y^1 * (1-y)^3 * t^3 * (1-t)^3) + (682/9) * (y^1 * (1-y)^3 * t^4 * (1-t)^2) + (98/3) * (y^1 * (1-y)^3 * t^5 * (1-t)^1) + (6) * (y^1 * (1-y)^3 * t^6 * (1-t)^0) + (80/9) * (y^2 * (1-y)^2 * t^0 * (1-t)^6) + (1328/27) * (y^2 * (1-y)^2 * t^1 * (1-t)^5) + (1052/9) * (y^2 * (1-y)^2 * t^2 * (1-t)^4) + (4132/27) * (y^2 * (1-y)^2 * t^3 * (1-t)^3) + (1051/9) * (y^2 * (1-y)^2 * t^4 * (1-t)^2) + (148/3) * (y^2 * (1-y)^2 * t^5 * (1-t)^1) + (9) * (y^2 * (1-y)^2 * t^6 * (1-t)^0) + (608/243) * (y^3 * (1-y)^1 * t^0 * (1-t)^6) + (2456/243) * (y^3 * (1-y)^1 * t^1 * (1-t)^5) + (416/27) * (y^3 * (1-y)^1 * t^2 * (1-t)^4) + (286/27) * (y^3 * (1-y)^1 * t^3 * (1-t)^3) + (25/9) * (y^3 * (1-y)^1 * t^4 * (1-t)^2) + (128/729) * (y^4 * (1-y)^0 * t^0 * (1-t)^6) + (32/81) * (y^4 * (1-y)^0 * t^1 * (1-t)^5) + (16/81) * (y^4 * (1-y)^0 * t^2 * (1-t)^4) := by
  unfold Ppoly; ring

set_option maxHeartbeats 1000000 in
theorem Ppoly_nonneg_I2 (y t : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Ppoly y ((-1/3) + (1/3) * t) := by
  rw [Ppoly_bern_I2]
  have h1 : 0 ≤ 1 - y := by linarith
  have h2 : 0 ≤ 1 - t := by linarith
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (term_nonneg (4) y (1-y) t (1-t) 0 4 2 4 (by norm_num) hy0 h1 ht0 h2) (term_nonneg (16) y (1-y) t (1-t) 0 4 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (24) y (1-y) t (1-t) 0 4 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (16) y (1-y) t (1-t) 0 4 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (4) y (1-y) t (1-t) 0 4 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (16/3) y (1-y) t (1-t) 1 3 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (88/3) y (1-y) t (1-t) 1 3 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (640/9) y (1-y) t (1-t) 1 3 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (866/9) y (1-y) t (1-t) 1 3 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (682/9) y (1-y) t (1-t) 1 3 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (98/3) y (1-y) t (1-t) 1 3 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (6) y (1-y) t (1-t) 1 3 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (80/9) y (1-y) t (1-t) 2 2 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (1328/27) y (1-y) t (1-t) 2 2 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (1052/9) y (1-y) t (1-t) 2 2 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (4132/27) y (1-y) t (1-t) 2 2 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (1051/9) y (1-y) t (1-t) 2 2 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (148/3) y (1-y) t (1-t) 2 2 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (9) y (1-y) t (1-t) 2 2 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (608/243) y (1-y) t (1-t) 3 1 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (2456/243) y (1-y) t (1-t) 3 1 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (416/27) y (1-y) t (1-t) 3 1 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (286/27) y (1-y) t (1-t) 3 1 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (25/9) y (1-y) t (1-t) 3 1 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (128/729) y (1-y) t (1-t) 4 0 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (32/81) y (1-y) t (1-t) 4 0 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (16/81) y (1-y) t (1-t) 4 0 2 4 (by norm_num) hy0 h1 ht0 h2))

set_option maxHeartbeats 4000000 in
theorem Ppoly_bern_I3 (y t : ℝ) :
    Ppoly y ((0) + (1) * t) =
      (4) * (y^0 * (1-y)^4 * t^0 * (1-t)^6) + (48) * (y^0 * (1-y)^4 * t^1 * (1-t)^5) + (216) * (y^0 * (1-y)^4 * t^2 * (1-t)^4) + (464) * (y^0 * (1-y)^4 * t^3 * (1-t)^3) + (516) * (y^0 * (1-y)^4 * t^4 * (1-t)^2) + (288) * (y^0 * (1-y)^4 * t^5 * (1-t)^1) + (64) * (y^0 * (1-y)^4 * t^6 * (1-t)^0) + (6) * (y^1 * (1-y)^3 * t^0 * (1-t)^6) + (46) * (y^1 * (1-y)^3 * t^1 * (1-t)^5) + (162) * (y^1 * (1-y)^3 * t^2 * (1-t)^4) + (314) * (y^1 * (1-y)^3 * t^3 * (1-t)^3) + (376) * (y^1 * (1-y)^3 * t^4 * (1-t)^2) + (264) * (y^1 * (1-y)^3 * t^5 * (1-t)^1) + (80) * (y^1 * (1-y)^3 * t^6 * (1-t)^0) + (9) * (y^2 * (1-y)^2 * t^0 * (1-t)^6) + (68) * (y^2 * (1-y)^2 * t^1 * (1-t)^5) + (251) * (y^2 * (1-y)^2 * t^2 * (1-t)^4) + (524) * (y^2 * (1-y)^2 * t^3 * (1-t)^3) + (620) * (y^2 * (1-y)^2 * t^4 * (1-t)^2) + (368) * (y^2 * (1-y)^2 * t^5 * (1-t)^1) + (80) * (y^2 * (1-y)^2 * t^6 * (1-t)^0) + (25) * (y^3 * (1-y)^1 * t^2 * (1-t)^4) + (114) * (y^3 * (1-y)^1 * t^3 * (1-t)^3) + (216) * (y^3 * (1-y)^1 * t^4 * (1-t)^2) + (200) * (y^3 * (1-y)^1 * t^5 * (1-t)^1) + (64) * (y^3 * (1-y)^1 * t^6 * (1-t)^0) + (16) * (y^4 * (1-y)^0 * t^4 * (1-t)^2) + (32) * (y^4 * (1-y)^0 * t^5 * (1-t)^1) := by
  unfold Ppoly; ring

set_option maxHeartbeats 1000000 in
theorem Ppoly_nonneg_I3 (y t : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Ppoly y ((0) + (1) * t) := by
  rw [Ppoly_bern_I3]
  have h1 : 0 ≤ 1 - y := by linarith
  have h2 : 0 ≤ 1 - t := by linarith
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (term_nonneg (4) y (1-y) t (1-t) 0 4 0 6 (by norm_num) hy0 h1 ht0 h2) (term_nonneg (48) y (1-y) t (1-t) 0 4 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (216) y (1-y) t (1-t) 0 4 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (464) y (1-y) t (1-t) 0 4 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (516) y (1-y) t (1-t) 0 4 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (288) y (1-y) t (1-t) 0 4 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (64) y (1-y) t (1-t) 0 4 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (6) y (1-y) t (1-t) 1 3 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (46) y (1-y) t (1-t) 1 3 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (162) y (1-y) t (1-t) 1 3 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (314) y (1-y) t (1-t) 1 3 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (376) y (1-y) t (1-t) 1 3 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (264) y (1-y) t (1-t) 1 3 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (80) y (1-y) t (1-t) 1 3 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (9) y (1-y) t (1-t) 2 2 0 6 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (68) y (1-y) t (1-t) 2 2 1 5 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (251) y (1-y) t (1-t) 2 2 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (524) y (1-y) t (1-t) 2 2 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (620) y (1-y) t (1-t) 2 2 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (368) y (1-y) t (1-t) 2 2 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (80) y (1-y) t (1-t) 2 2 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (25) y (1-y) t (1-t) 3 1 2 4 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (114) y (1-y) t (1-t) 3 1 3 3 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (216) y (1-y) t (1-t) 3 1 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (200) y (1-y) t (1-t) 3 1 5 1 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (64) y (1-y) t (1-t) 3 1 6 0 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (16) y (1-y) t (1-t) 4 0 4 2 (by norm_num) hy0 h1 ht0 h2)) (term_nonneg (32) y (1-y) t (1-t) 4 0 5 1 (by norm_num) hy0 h1 ht0 h2))

/-- `P(y, b) ≥ 0` on `[0,1] × [-1,1]`. -/
theorem Ppoly_nonneg (y b : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ Ppoly y b := by
  rcases le_total b (-1/3) with h | h
  · have := Ppoly_nonneg_I1 y ((b + 1) * (3/2)) hy0 hy1 (by nlinarith) (by nlinarith)
    have e : ((-1 : ℝ) + (2/3) * ((b + 1) * (3/2))) = b := by ring
    rwa [e] at this
  rcases le_total b 0 with h' | h'
  · have := Ppoly_nonneg_I2 y ((b + 1/3) * 3) hy0 hy1 (by nlinarith) (by nlinarith)
    have e : ((-1/3 : ℝ) + (1/3) * ((b + 1/3) * 3)) = b := by ring
    rwa [e] at this
  · have := Ppoly_nonneg_I3 y b hy0 hy1 h' hb1
    have e : ((0 : ℝ) + (1) * b) = b := by ring
    rwa [e] at this

end InfoTheory.PaperProofs.InformationVelocityBscTandem
