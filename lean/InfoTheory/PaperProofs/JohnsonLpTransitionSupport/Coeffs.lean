import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Defs

/-!
# The finite coefficients of Section III
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

/-- `D = w - k + 1`. -/
noncomputable def Dr (w k : ℕ) : ℝ := (w : ℝ) - k + 1
/-- `Q = n - 2k`. -/
noncomputable def Qr (n k : ℕ) : ℝ := (n : ℝ) - 2 * k
/-- `X_h = h (Q + h + 1)`. -/
noncomputable def Xh (n k h : ℕ) : ℝ := (h : ℝ) * (Qr n k + h + 1)
/-- `U = (D-1)^2/Q`. -/
noncomputable def Uc (n w k : ℕ) : ℝ := (Dr w k - 1) ^ 2 / Qr n k
/-- `H = (D-2)^2/(Q-2)`. -/
noncomputable def Hc (n w k : ℕ) : ℝ := (Dr w k - 2) ^ 2 / (Qr n k - 2)
/-- `r_1 = C(w,k+1)/C(w,k)`. -/
noncomputable def r1 (w k : ℕ) : ℝ := ch w (k + 1) / ch w k
/-- `r_2 = C(w,k+2)/C(w,k)`. -/
noncomputable def r2 (w k : ℕ) : ℝ := ch w (k + 2) / ch w k
/-- `f = U - r_1`. -/
noncomputable def fc (n w k : ℕ) : ℝ := Uc n w k - r1 w k
/-- `A_h`. -/
noncomputable def Ac (n w k h : ℕ) : ℝ :=
  (Dr w k + 1) * Xh n k h / (Dr w k ^ 2 * k) *
    (1 - (Xh n k h - Qr n k - 2) / (((k : ℝ) - 1) * (Dr w k + 1) ^ 2))
/-- `G_h`. -/
noncomputable def Gc (n w k h : ℕ) : ℝ := Uc n w k * Xh n k h / (Qr n k + Xh n k h)
/-- `V_h`. -/
noncomputable def Vc (n w k h : ℕ) : ℝ :=
  Hc n w k * (Dr w k - 1) ^ 2 / (Xh n k h + 2 * (Qr n k - 1))
/-- `P = 1/max(1, A_k)`. -/
noncomputable def Pc (n w k : ℕ) : ℝ := 1 / max 1 (Ac n w k k)
/-- `S = (r_2 - H r_1 + V_0)/(V_0 - V_k)`. -/
noncomputable def Sc (n w k : ℕ) : ℝ :=
  (r2 w k - Hc n w k * r1 w k + Vc n w k 0) / (Vc n w k 0 - Vc n w k k)
/-- `b = min(P,S)`. -/
noncomputable def bc (n w k : ℕ) : ℝ := min (Pc n w k) (Sc n w k)
/-- `z = f/G_k`. -/
noncomputable def zc (n w k : ℕ) : ℝ := fc n w k / Gc n w k k
/-- `m = A_1/G_1`. -/
noncomputable def mc (n w k : ℕ) : ℝ := Ac n w k 1 / Gc n w k 1
/-- The optimal degree-zero mass `x` of (xy). -/
noncomputable def xc (n w k : ℕ) : ℝ :=
  if zc n w k ≤ bc n w k then bc n w k
  else (1 - mc n w k * fc n w k) / (Ac n w k k - mc n w k * Gc n w k k)
/-- The auxiliary degree-`(k-1)` mass `y` of (xy). -/
noncomputable def yc (n w k : ℕ) : ℝ :=
  if zc n w k ≤ bc n w k then 0
  else (fc n w k - Gc n w k k * xc n w k) / Gc n w k 1
/-- The candidate probability vector `p*`. -/
noncomputable def pstar (n w k : ℕ) (h : ℕ) : ℝ :=
  if h = k then xc n w k else if h = 1 then yc n w k
  else if h = 0 then 1 - xc n w k - yc n w k else 0

end InfoTheory.PaperProofs.JohnsonLpTransition
