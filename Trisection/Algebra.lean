/-
Copyright (c) 2026 Trisection contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trisection contributors
-/
module

public import Mathlib

/-! # Quadratic towers and the cubic obstruction

A finite tower obtained by adjoining roots of polynomials of degree at most two
has total degree a power of 2. An irreducible cubic root cannot lie in such a field.

For `t = 2 cos(π/9)`, the triple-angle formula gives `t³ - 3t - 1 = 0`.
Reduction modulo 2 and Gauss's lemma prove that this cubic is irreducible over ℚ.
-/

@[expose] public section

open Polynomial IntermediateField

namespace Trisection

/-! ## The cubic degree obstruction -/

/-- No nonnegative integer power of 2 is divisible by 3. -/
theorem three_not_dvd_two_pow (n : ℕ) :
    ¬ (3 : ℕ) ∣ 2 ^ n := by
  intro h
  have hp : Nat.Prime 3 := by norm_num
  have h32 : (3 : ℕ) ∣ 2 := hp.dvd_of_dvd_pow h
  norm_num at h32

/-- A field of degree `2^n` over ℚ cannot contain a root of an irreducible cubic over ℚ.
The minimal polynomial would force `3 ∣ 2^n`, contradicting the previous fact. -/
theorem cubic_obstruction
    {E : Type*} [Field E] [Algebra ℚ E]
    (p : ℚ[X])
    (hp : Irreducible p)
    (hmonic : p.Monic)
    (hdeg : p.natDegree = 3)
    (x : E)
    (hroot : Polynomial.aeval x p = 0)
    (n : ℕ)
    (hfin : Module.finrank ℚ E = 2 ^ n) :
    False := by
  have hint : IsIntegral ℚ x :=
    ⟨p, hmonic, hroot⟩
  have hmin : p = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic
      hp hroot hmonic
  have hdvd :
      p.natDegree ∣ Module.finrank ℚ E := by
    rw [hmin]
    exact minpoly.degree_dvd hint
  rw [hdeg, hfin] at hdvd
  exact three_not_dvd_two_pow n hdvd

/-! ## Towers of extensions of degree at most two

`IntermediateField ℚ ℝ` is a real subfield containing ℚ.
The extension degree is its vector space dimension, `Module.finrank`.
-/

/-- The smallest real subfield containing both `K` and `x`, written `K(x)`.
Restricting scalars presents this same field as an intermediate field over ℚ. -/
noncomputable def adjoinReal (K : IntermediateField ℚ ℝ) (x : ℝ) :
    IntermediateField ℚ ℝ := (IntermediateField.adjoin K {x}).restrictScalars ℚ

/-- Adjoining a new element preserves every element of the original field: `K ⊆ K(x)`. -/
theorem le_adjoinReal (K : IntermediateField ℚ ℝ) (x : ℝ) : K ≤ adjoinReal K x := by
  intro y hy
  exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K {x}) ⟨y, hy⟩

/-- The adjoined element `x` belongs to the generated field `K(x)`. -/
theorem mem_adjoinReal (K : IntermediateField ℚ ℝ) (x : ℝ) : x ∈ adjoinReal K x :=
  IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)

/-- Finitely many adjunctions of roots of linear or quadratic equations.
The base is the rational field embedded in ℝ. -/
inductive QuadraticTower : IntermediateField ℚ ℝ → Prop
  | base : QuadraticTower ⊥
  | step {K : IntermediateField ℚ ℝ} (previous : QuadraticTower K)
      (x : ℝ) (p : K[X]) (nonzero : p ≠ 0) (degree_le_two : p.natDegree ≤ 2)
      (root : aeval x p = 0) : QuadraticTower (adjoinReal K x)

/-- Each step has degree 1 or 2, so the tower law gives total degree a power of 2. -/
theorem QuadraticTower.finrank {K : IntermediateField ℚ ℝ} (hK : QuadraticTower K) :
    ∃ n : ℕ, Module.finrank ℚ K = 2 ^ n := by
  induction hK with
  | base => exact ⟨0, by simp [IntermediateField.finrank_bot]⟩
  | @step K hK x p hp hd hr ih =>
    obtain ⟨n, hn⟩ := ih
    have hi : IsIntegral K x := (show IsAlgebraic K x from ⟨p, hp, hr⟩).isIntegral
    let := IntermediateField.adjoin.finiteDimensional hi
    have hpos : 0 < Module.finrank K (IntermediateField.adjoin K {x}) :=
      Module.finrank_pos
    have hle : Module.finrank K (IntermediateField.adjoin K {x}) ≤ 2 := by
      rw [IntermediateField.adjoin.finrank hi]
      exact (natDegree_le_of_dvd (minpoly.dvd K x hr) hp).trans hd
    have hmul : Module.finrank ℚ (adjoinReal K x) =
        Module.finrank ℚ K * Module.finrank K (IntermediateField.adjoin K {x}) :=
      (Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {x})).symm
    have hcases : Module.finrank K (IntermediateField.adjoin K {x}) = 1 ∨
        Module.finrank K (IntermediateField.adjoin K {x}) = 2 := by omega
    rcases hcases with h | h
    · exact ⟨n, by rw [hmul, h, mul_one, hn]⟩
    · exact ⟨n + 1, by rw [hmul, h, hn, pow_succ]⟩

/-- Membership in a field obtained by a finite tower of extensions of degree at most two. -/
def InQuadraticTower (x : ℝ) : Prop :=
  ∃ K : IntermediateField ℚ ℝ, QuadraticTower K ∧ x ∈ K

/-- Adjoining a real root of `a*x^2 + b*x + c = 0`, with `a ≠ 0`, extends a quadratic tower.
The coefficients belong to the current field, so the new extension has degree at most two. -/
theorem QuadraticTower.adjoin_quadratic {K : IntermediateField ℚ ℝ}
    (hK : QuadraticTower K) (a b c : K) (ha : a ≠ 0) (x : ℝ)
    (hx : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) :
    QuadraticTower (adjoinReal K x) := by
  let p : K[X] := C a * X ^ 2 + C b * X + C c
  apply hK.step x p
  · intro hp
    have hc := congrArg (fun q : K[X] => q.coeff 2) hp
    exact ha (by simpa [p] using hc)
  · dsimp [p]
    compute_degree
  · simpa [p] using hx

/-- The same quadratic adjunction result with coefficients given as real numbers in `K`.
Membership proofs package these coefficients as field elements, matching coordinate calculations. -/
theorem QuadraticTower.adjoin_quadratic_of_mem {K : IntermediateField ℚ ℝ}
    (hK : QuadraticTower K) {a b c x : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K) (hcK : c ∈ K) (ha : a ≠ 0)
    (hx : a * x ^ 2 + b * x + c = 0) : QuadraticTower (adjoinReal K x) :=
  hK.adjoin_quadratic ⟨a, haK⟩ ⟨b, hbK⟩ ⟨c, hcK⟩
    (by intro h; exact ha (congrArg Subtype.val h)) x hx

/-! ## The polynomial for trisecting 60° -/

/-- The polynomial `X^3 - 3*X - 1` over ℚ, satisfied by `2 cos(π/9)`.
Scaling the cosine by two makes the leading coefficient one and all coefficients integers. -/
noncomputable def trisectionPolynomial : ℚ[X] := X ^ 3 - C 3 * X - 1

/-- The cubic has leading coefficient one, so any of its roots is integral over ℚ. -/
theorem trisectionPolynomial_monic : trisectionPolynomial.Monic := by
  unfold trisectionPolynomial
  monicity <;> norm_num

/-- The highest nonzero term is `X^3`, so the polynomial has degree exactly three. -/
theorem trisectionPolynomial_natDegree : trisectionPolynomial.natDegree = 3 := by
  unfold trisectionPolynomial
  compute_degree!

/-- The cubic is irreducible over ℚ.
Modulo two it becomes `X^3 + X + 1`, which has no root in `ZMod 2`;
irreducibility lifts to ℤ and then to ℚ by Gauss's lemma. -/
theorem trisectionPolynomial_irreducible : Irreducible trisectionPolynomial := by
  let p : ℤ[X] := X ^ 3 - C 3 * X - 1
  have hm : p.Monic := by dsimp [p]; monicity <;> norm_num
  have hi : Irreducible (p.map (Int.castRingHom (ZMod 2))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (p.map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
        simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X,
          Polynomial.map_mul, map_C, Polynomial.map_one]
        compute_degree!
      simp [hd]
    · intro x
      simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_mul, map_C, Polynomial.map_one, IsRoot,
        eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one]
      fin_cases x <;> norm_num <;> decide
  have hz : Irreducible p :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) p hm hi
  have hq := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hz
  simpa [p, trisectionPolynomial, C_ofNat] using hq

/-- The number `2 cos(π/9)` is a root of the cubic.
Apply the triple-angle formula at `π/9` and use `cos(π/3) = 1/2`. -/
theorem two_cos_pi_div_nine_is_root :
    aeval (2 * Real.cos (Real.pi / 9)) trisectionPolynomial = 0 := by
  have h := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at h
  simp only [trisectionPolynomial, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]
  norm_num
  nlinarith

end Trisection
