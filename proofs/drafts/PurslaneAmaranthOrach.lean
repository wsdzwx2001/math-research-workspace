import Mathlib

set_option maxHeartbeats 10000000 in

theorem Conjectures.CenterManuscripts.PurslaneAmaranthOrach : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c x y u v U V : ℚ, a ^ 5 * b * c + a ^ 4 * c ^ 2 + a ^ 3 * b ^ 3 - 30 * a ^ 2 * b ^ 2 * c - 96 * a * b * c ^ 2 - 27 * b ^ 4 - 64 * c ^ 3 ≠ 0 → x ≠ u → y ≠ 0 → v ≠ 0 → (W (a, 0, b, c, 0)).toAffine.Equation x y → (W (a, 0, b, c, 0)).toAffine.Equation u v → (W (a, 0, b, c, 0)).toAffine.Equation U V → V ≠ 0 → (((W (a, 0, b, c, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) (((y + v + a * u + b) / (x - u)) * ((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - x) + y)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) (- (((y - v) / (x - u)) * ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - x) + y) - a * (((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - b)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) (- (((y + v + a * u + b) / (x - u)) * ((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - x) + y) - a * (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) - b)) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) * (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = ((x * u) ^ 2 - a * b * x * u - 2 * c * x * u + a * b * c + c ^ 2 - b ^ 2 * (x + u)) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) - (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = - (a ^ 2 * x * u + a * b * x + 2 * a * x * v + a * b * u + b ^ 2 + 2 * b * v + 2 * a * u * y + 2 * b * y + 4 * y * v) / (x - u) ^ 2) ∧ ((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + (((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) = (a ^ 2 * x * u + a * b * (x + u) + b ^ 2 + 2 * c * (x + u) + 2 * x * u * (x + u)) / (x - u) ^ 2) ∧ (((((y - v) / (x - u)) ^ 2 + a * ((y - v) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y - v) ^ 2 + a * (y - v) * (x - u)) ∧ (((((y + v + a * u + b) / (x - u)) ^ 2 + a * ((y + v + a * u + b) / (x - u)) - x - u) + x + u) * (x - u) ^ 2 = (y + v + a * u + b) ^ 2 + a * (y + v + a * u + b) * (x - u)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation x (- y - a * x - b)) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation u (- v - a * u - b)) ∧ (V ^ 2 + a * U * V + b * V = U ^ 3 + c * U) ∧ ((W (a, 0, b, c, 0)).toAffine.Equation U (- V - a * U - b)) ∧ ((W (a, 0, b, c, 0)).b₂ = a ^ 2) ∧ ((W (a, 0, b, c, 0)).b₄ = a * b + 2 * c) ∧ ((W (a, 0, b, c, 0)).b₆ = b ^ 2) ∧ ((W (a, 0, b, c, 0)).b₈ = - a * b * c - c ^ 2) ∧ ((W (a, 0, b, c, 0)).c₄ = a ^ 4 - 24 * a * b - 48 * c) ∧ ((W (a, 0, b, c, 0)).c₆ = 36 * a ^ 3 * b + 72 * a ^ 2 * c - 216 * b ^ 2 - a ^ 6) ∧ ((W (a, 0, b, c, 0)).Δ = a ^ 5 * b * c + a ^ 4 * c ^ 2 + a ^ 3 * b ^ 3 - 30 * a ^ 2 * b ^ 2 * c - 96 * a * b * c ^ 2 - 27 * b ^ 4 - 64 * c ^ 3) ∧ ((W (a, 0, b, c, 0)).Δ ≠ 0) ∧ ((W (a, 0, b, c, 0)).c₄ ^ 3 - (W (a, 0, b, c, 0)).c₆ ^ 2 = 1728 * (W (a, 0, b, c, 0)).Δ) ∧ (y ^ 2 + a * x * y + b * y = x ^ 3 + c * x) ∧ (v ^ 2 + a * u * v + b * v = u ^ 3 + c * u) ∧ (((y - v) / (x - u)) * (y + v + a * x + b) = x ^ 2 + x * u + u ^ 2 + c - a * v))) := by
  classical
  intro W a b c x y u v U V hdisc hxu hy hv hx hu hU hV
  have hd : x - u ≠ 0 := sub_ne_zero.mpr hxu
  have hx' : y ^ 2 + a * x * y + b * y = x ^ 3 + c * x := by
    simpa only [WeierstrassCurve.Affine.equation_iff, W, zero_mul, mul_zero, add_zero, zero_add] using hx
  have hu' : v ^ 2 + a * u * v + b * v = u ^ 3 + c * u := by
    simpa only [WeierstrassCurve.Affine.equation_iff, W, zero_mul, mul_zero, add_zero, zero_add] using hu
  have hU' : V ^ 2 + a * U * V + b * V = U ^ 3 + c * U := by
    simpa only [WeierstrassCurve.Affine.equation_iff, W, zero_mul, mul_zero, add_zero, zero_add] using hU
  have hx0 : y ^ 2 + a * x * y + b * y - x ^ 3 - c * x = 0 := by linarith
  have hu0 : v ^ 2 + a * u * v + b * v - u ^ 3 - c * u = 0 := by linarith
  let A := (W (a, 0, b, c, 0)).toAffine
  let m := (y - v) / (x - u)
  let t := (y + v + a * u + b) / (x - u)
  let P := m ^ 2 + a * m - x - u
  let Q := t ^ 2 + a * t - x - u
  let R := m * (P - x) + y
  let S := t * (Q - x) + y
  have hother : A.Equation u (A.negY u v) := (A.equation_neg u v).2 hu
  have hnot : ¬ (x = u ∧ y = A.negY u v) := fun h => hxu h.1
  have hnot' : ¬ (x = u ∧ y = A.negY u (A.negY u v)) := fun h => hxu h.1
  have hp : A.Equation P R := by
    have h := A.equation_negAdd hx hu hnot
    simpa [A, W, P, R, m, WeierstrassCurve.Affine.slope_of_X_ne hxu,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negAddY] using h
  have hq : A.Equation Q S := by
    have h := A.equation_negAdd hx hother hnot'
    simpa [A, W, Q, S, t, WeierstrassCurve.Affine.slope_of_X_ne hxu,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  have hpneg : A.Equation P (-R - a * P - b) := by
    simpa [A, W, WeierstrassCurve.Affine.negY] using (A.equation_neg P R).2 hp
  have hqneg : A.Equation Q (-S - a * Q - b) := by
    simpa [A, W, WeierstrassCurve.Affine.negY] using (A.equation_neg Q S).2 hq
  have hpq0 : (x - u) ^ 4 * (P * Q - ((x * u) ^ 2 - a * b * x * u - 2 * c * x * u + a * b * c + c ^ 2 - b ^ 2 * (x + u)) / (x - u) ^ 2) = 0 := by
    have hc : (x - u) ^ 4 * (P * Q - ((x * u) ^ 2 - a * b * x * u - 2 * c * x * u + a * b * c + c ^ 2 - b ^ 2 * (x + u)) / (x - u) ^ 2) =
      (-a^2*u^2+a^2*u*x-a*b*u+a*b*x-2*a*u*v+a*x*y-2*b*v+b*y+c*x-2*u^3+2*u^2*x+2*u*x^2-2*v^2-x^3+y^2) * (y^2+a*x*y+b*y-x^3-c*x) +
      (a^2*u*x-a^2*x^2+a*b*u-a*b*x+a*u*v+b*v+c*u-2*c*x-u^3+2*u^2*x+2*u*x^2+v^2-4*x^3) * (v^2+a*u*v+b*v-u^3-c*u) := by
        dsimp [P, Q, m, t]
        field_simp
        ring
    rw [hc, hx0, hu0]
    ring
  have hpq : P * Q = ((x * u) ^ 2 - a * b * x * u - 2 * c * x * u + a * b * c + c ^ 2 - b ^ 2 * (x + u)) / (x - u) ^ 2 := by
    have h := (mul_eq_zero.mp hpq0).resolve_left (pow_ne_zero 4 hd)
    linarith
  have hnx : A.Equation x (-y - a*x - b) := by
    simpa [A, W, WeierstrassCurve.Affine.negY] using (A.equation_neg x y).2 hx
  have hnu : A.Equation u (-v - a*u - b) := by
    simpa [A, W, WeierstrassCurve.Affine.negY] using (A.equation_neg u v).2 hu
  have hnU : A.Equation U (-V - a*U - b) := by
    simpa [A, W, WeierstrassCurve.Affine.negY] using (A.equation_neg U V).2 hU
  have hDelta : (W (a,0,b,c,0)).Δ = a^5*b*c+a^4*c^2+a^3*b^3-30*a^2*b^2*c-96*a*b*c^2-27*b^4-64*c^3 := by
    dsimp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hDeltaNe : (W (a,0,b,c,0)).Δ ≠ 0 := by rw [hDelta]; exact hdisc
  repeat' constructor
  all_goals first
    | exact hp | exact hq | exact hpneg | exact hqneg | exact hpq
    | exact hnx | exact hnu | exact hnU | exact hx' | exact hu' | exact hU'
    | exact hDelta | exact hDeltaNe
    | (dsimp [W, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ]; ring)
    | (field_simp [hd]; ring)
    | (field_simp [hd]; linear_combination 2 * hx0 + 2 * hu0)
    | (field_simp [hd]; linear_combination hx0 - hu0)
    | (field_simp [hd]; nlinarith [hx', hu'])
  all_goals first | linear_combination 2 * hx0 + 2 * hu0 | linear_combination hx0 - hu0
