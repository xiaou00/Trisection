/-
Copyright (c) 2026 Trisection contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Weiyin Ma
Email: xiaou0qwq@gmail.com
-/
module

public import Trisection.Euc

/-! # A 60° angle cannot be trisected with straightedge and compass

Angles are measured in radians, with vertex at the origin and initial side on the positive x-axis.
`OnRay θ p` means that `p` is a point other than the vertex on the terminal ray.
`Trisectible θ` provides the angle as input and asks for a finite construction of a
point on the ray at angle `θ/3`. Intersecting this ray with the unit circle normalizes
its representative to `(cos(θ/3), sin(θ/3))`.
-/

@[expose] public section

open Polynomial IntermediateField

namespace Trisection

/-- The point `(cos θ, sin θ)` on the unit circle representing the angle `θ`. -/
noncomputable def unitPoint (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

/-- A point lies on the ray at angle `θ` if it is a positive multiple of `(cos θ, sin θ)`.
The positive scale factor excludes the origin and the opposite ray. -/
def OnRay (θ : ℝ) (p : Point) : Prop :=
  ∃ r : ℝ, 0 < r ∧ p = (r * Real.cos θ, r * Real.sin θ)

/-- Input data for angle `θ`: the unit segment and the unit point on the terminal ray. -/
noncomputable def angleSeed (θ : ℝ) : Set Point := insert (unitPoint θ) initialPoints

/-- An angle is trisectible if its seed allows construction of a nonzero point on the ray `θ/3`.
The output may have any positive distance from the origin. -/
def Trisectible (θ : ℝ) : Prop :=
  ∃ p : Point, ConstructibleFrom (angleSeed θ) p ∧ OnRay (θ / 3) p

/-- An angle is constructible if its representative on the unit circle is constructible. -/
def ConstructibleAngle (θ : ℝ) : Prop := Constructible (unitPoint θ)

/-- The angle representative lies on the circle centered at the origin with radius one.
This is the identity `cos² θ + sin² θ = 1` in coordinate form. -/
theorem unitPoint_on_unit_circle (θ : ℝ) :
    (Circle.mk origin (distanceSq origin unitX)).On (unitPoint θ) := by
  simp [Circle.On, distanceSq, origin, unitX, unitPoint]

/-- Given the unit segment, a constructible nonzero ray point yields its unit-circle representative.
Intersect the line through the origin and that point with the available unit circle. -/
theorem normalize_ray {seed : Set Point} (hseed : initialPoints ⊆ seed)
    {θ : ℝ} {p : Point} (hp : ConstructibleFrom seed p) (hray : OnRay θ p) :
    ConstructibleFrom seed (unitPoint θ) := by
  obtain ⟨S, hS, hpS⟩ := hp
  obtain ⟨r, hr, rfl⟩ := hray
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hO : origin ∈ S := hS.seed_subset (hseed (by simp [initialPoints]))
  have hI : unitX ∈ S := hS.seed_subset (hseed (by simp [initialPoints]))
  have hne : origin ≠ (r * Real.cos θ, r * Real.sin θ) := by
    intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    have hcos : Real.cos θ = 0 := (mul_eq_zero.mp hx.symm).resolve_left hr0
    have hsin : Real.sin θ = 0 := (mul_eq_zero.mp hy.symm).resolve_left hr0
    have hunit := Real.cos_sq_add_sin_sq θ
    rw [hcos, hsin] at hunit
    norm_num at hunit
  have hi : Intersection S (unitPoint θ) := by
    apply Intersection.line_circle
      (Line.through origin (r * Real.cos θ, r * Real.sin θ))
      ⟨origin, distanceSq origin unitX⟩
    · exact ⟨origin, hO, _, hpS, hne, rfl⟩
    · exact ⟨origin, hO, origin, hO, unitX, hI, rfl⟩
    · refine ⟨1 / r, ?_⟩
      apply Prod.ext <;> simp [unitPoint, Line.pointAt, Line.through, origin, hr0]
    · exact unitPoint_on_unit_circle θ
  exact ⟨insert (unitPoint θ) S, hS.step hi, Set.mem_insert _ _⟩

/-- The upper intersection of two unit circles gives an equilateral vertex, hence a 60° angle. -/
theorem sixty_degree_seed_constructible : Construction (angleSeed (Real.pi / 3)) := by
  apply ConstructionFrom.step ConstructionFrom.base
  apply Intersection.circle_circle
    ⟨origin, distanceSq origin unitX⟩ ⟨unitX, distanceSq origin unitX⟩
  · exact ⟨origin, by simp [initialPoints], origin, by simp [initialPoints],
      unitX, by simp [initialPoints], rfl⟩
  · exact ⟨unitX, by simp [initialPoints], origin, by simp [initialPoints],
      unitX, by simp [initialPoints], rfl⟩
  · simp [origin, unitX]
  · exact unitPoint_on_unit_circle _
  · dsimp [Circle.On, distanceSq, unitPoint, origin, unitX]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The 60° unit point belongs to the constructed seed, so the 60° angle is constructible. -/
theorem sixty_degrees_constructible : ConstructibleAngle (Real.pi / 3) :=
  ⟨angleSeed (Real.pi / 3), sixty_degree_seed_constructible, Set.mem_insert _ _⟩

/-- The minimal polynomial of `2 cos(π/9)` over ℚ is `X^3 - 3*X - 1`.
It is monic, irreducible, and vanishes at this number, which identifies the minimal polynomial. -/
theorem minpoly_two_cos_pi_div_nine :
    minpoly ℚ (2 * Real.cos (Real.pi / 9)) = trisectionPolynomial :=
  (minpoly.eq_of_irreducible_of_monic trisectionPolynomial_irreducible
    two_cos_pi_div_nine_is_root trisectionPolynomial_monic).symm

/-- Adjoining `2 cos(π/9)` to ℚ gives a field of degree exactly three.
The degree of a simple algebraic extension equals the degree of the minimal polynomial. -/
theorem finrank_adjoin_two_cos_pi_div_nine :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {2 * Real.cos (Real.pi / 9)}) = 3 := by
  have hi : IsIntegral ℚ (2 * Real.cos (Real.pi / 9)) :=
    ⟨trisectionPolynomial, trisectionPolynomial_monic, two_cos_pi_div_nine_is_root⟩
  rw [IntermediateField.adjoin.finrank hi, minpoly_two_cos_pi_div_nine,
    trisectionPolynomial_natDegree]

/-- The cubic root `2 cos(π/9)` cannot belong to any quadratic tower over ℚ.
Such a tower has degree `2^n`, while this root would force that degree to be divisible by three. -/
theorem two_cos_pi_div_nine_not_in_quadratic_tower :
    ¬ InQuadraticTower (2 * Real.cos (Real.pi / 9)) := by
  rintro ⟨K, hK, hxK⟩
  obtain ⟨n, hn⟩ := hK.finrank
  let x : K := ⟨2 * Real.cos (Real.pi / 9), hxK⟩
  have hroot : aeval x trisectionPolynomial = 0 := by
    apply Subtype.ext
    have hr := two_cos_pi_div_nine_is_root
    norm_num [trisectionPolynomial, x] at hr ⊢
    exact hr
  exact cubic_obstruction trisectionPolynomial trisectionPolynomial_irreducible
    trisectionPolynomial_monic trisectionPolynomial_natDegree x hroot n hn

/-- A constructible 20° angle would put twice its cosine in a quadratic tower, a contradiction. -/
theorem twenty_degrees_not_constructible : ¬ ConstructibleAngle (Real.pi / 9) := by
  intro h
  obtain ⟨K, hK, hcoords⟩ := Constructible.coordinates h
  exact two_cos_pi_div_nine_not_in_quadratic_tower
    ⟨K, hK, K.mul_mem (K.natCast_mem 2) hcoords.1⟩

/-- Main theorem: even with a 60° angle given, its trisecting ray cannot be constructed.
Normalize a hypothetical output ray and prepend the construction of the input seed;
this would construct the impossible 20° unit point from the unit segment. -/
theorem sixty_degrees_not_trisectible : ¬ Trisectible (Real.pi / 3) := by
  rintro ⟨p, hp, hray⟩
  have hn := normalize_ray (Set.subset_insert _ _) hp hray
  obtain ⟨S, hS, hmem⟩ := hn
  have hconstruct := sixty_degree_seed_constructible.trans hS
  apply twenty_degrees_not_constructible
  have hangle : Real.pi / 3 / 3 = Real.pi / 9 := by ring
  rw [hangle] at hmem
  exact ⟨S, hconstruct, hmem⟩

/-- No straightedge-and-compass method trisects every constructible angle in `(0, π)`.
The constructible 60° angle is a counterexample. -/
theorem not_all_angles_trisectible :
    ¬ (∀ θ : ℝ, 0 < θ → θ < Real.pi → ConstructibleAngle θ → Trisectible θ) := by
  intro h
  exact sixty_degrees_not_trisectible
    (h (Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
      sixty_degrees_constructible)

end Trisection
