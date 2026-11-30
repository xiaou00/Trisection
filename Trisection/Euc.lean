module

public import Trisection.Algebra

/-! # Straightedge-and-compass constructions in coordinates

Each permitted intersection preserves a common coordinate field after at most one
quadratic extension. Induction transfers this property to every finite construction.
-/

@[expose] public section

open IntermediateField

namespace Trisection

/-! ## Coordinate geometry and intersections

Circles use squared radii, avoiding square roots in their defining equations.
-/

/-- A point in the Cartesian plane, represented by its two real coordinates `(x, y)`. -/
abbrev Point := ℝ × ℝ

/-- The squared Euclidean distance between two points.
Using squared distances expresses circle equations without square roots. -/
def distanceSq (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- A parametric line `origin + t * direction`, specified by a point and a direction vector.
The structure allows a zero direction; valid construction steps exclude it. -/
structure Line where
  origin : Point
  direction : Point

/-- A circle is specified by its center and squared radius.
Circles available to the compass use the squared length of an existing segment. -/
structure Circle where
  center : Point
  radiusSq : ℝ

/-- The parametric line starting at `p` with direction `q - p`.
It passes through `p` and `q`; requiring distinct endpoints makes its direction nonzero. -/
def Line.through (p q : Point) : Line := ⟨p, (q.1 - p.1, q.2 - p.2)⟩

/-- The point on a parametric line at parameter `t`, namely `origin + t * direction`. -/
def Line.pointAt (l : Line) (t : ℝ) : Point :=
  (l.origin.1 + t * l.direction.1, l.origin.2 + t * l.direction.2)

/-- A point lies on a line if some real parameter produces that point. -/
def Line.On (l : Line) (p : Point) : Prop := ∃ t : ℝ, p = l.pointAt t

/-- A point lies on a circle if its squared distance from the center equals the squared radius. -/
def Circle.On (c : Circle) (p : Point) : Prop := distanceSq p c.center = c.radiusSq

/-- The determinant of the two direction vectors.
For lines with nonzero directions, it is nonzero exactly when the lines are not parallel. -/
def Line.det (l m : Line) : ℝ :=
  l.direction.1 * m.direction.2 - l.direction.2 * m.direction.1

/-- A point is defined over `K` when both of its coordinates belong to `K`. -/
def Point.over (K : IntermediateField ℚ ℝ) (p : Point) : Prop := p.1 ∈ K ∧ p.2 ∈ K

/-- A line is defined over `K` when its origin and direction vector have coordinates in `K`. -/
def Line.over (K : IntermediateField ℚ ℝ) (l : Line) : Prop :=
  Point.over K l.origin ∧ Point.over K l.direction

/-- A circle is defined over `K` when its center coordinates and squared radius belong to `K`. -/
def Circle.over (K : IntermediateField ℚ ℝ) (c : Circle) : Prop :=
  Point.over K c.center ∧ c.radiusSq ∈ K

/-- If a line is defined over a field `K`, a parameter `t ∈ K` gives a point defined over `K`.
Its coordinates use only addition and multiplication of elements of `K`. -/
theorem Line.pointAt_over {K : IntermediateField ℚ ℝ} {l : Line} {t : ℝ}
    (hl : l.over K) (ht : t ∈ K) : Point.over K (l.pointAt t) :=
  ⟨K.add_mem hl.1.1 (K.mul_mem ht hl.2.1), K.add_mem hl.1.2 (K.mul_mem ht hl.2.2)⟩

/-- The intersection of two nonparallel lines defined over `K` also has coordinates in `K`.
Solving for its parameter uses only field operations, so no field extension is needed. -/
theorem line_line_over {K : IntermediateField ℚ ℝ} {l m : Line} {p : Point}
    (hl : l.over K) (hm : m.over K) (hd : l.det m ≠ 0)
    (hpl : l.On p) (hpm : m.On p) : Point.over K p := by
  obtain ⟨t, rfl⟩ := hpl
  obtain ⟨u, hu⟩ := hpm
  -- obtain the parameter t and u for the intersection point p
  have hx := congrArg Prod.fst hu
  have hy := congrArg Prod.snd hu
  dsimp [Line.pointAt] at hx hy
  -- dsimp means definitional simplification
  have ht : t = ((m.origin.1 - l.origin.1) * m.direction.2 -
      (m.origin.2 - l.origin.2) * m.direction.1) / l.det m := by
    apply (eq_div_iff hd).2
    simp [Line.det]
    nlinarith [congrArg (fun z => z * m.direction.2) hx,
      congrArg (fun z => z * m.direction.1) hy]
  apply Line.pointAt_over hl
  rw [ht]
  exact K.div_mem
    (K.sub_mem (K.mul_mem (K.sub_mem hm.1.1 hl.1.1) hm.2.2)
      (K.mul_mem (K.sub_mem hm.1.2 hl.1.2) hm.2.1))
    (K.sub_mem (K.mul_mem hl.2.1 hm.2.2) (K.mul_mem hl.2.2 hm.2.1))

/-- A line-circle intersection lies in a field obtained by at most one quadratic extension of `K`.
Substitution gives a quadratic equation in the line parameter; adjoining that parameter
preserves the quadratic tower and contains both coordinates of the intersection. -/
theorem line_circle_over {K : IntermediateField ℚ ℝ} (hK : QuadraticTower K)
    {l : Line} {c : Circle} {p : Point} (hl : l.over K) (hc : c.over K)
    (hd : l.direction ≠ (0, 0)) (hpl : l.On p) (hpc : c.On p) :
    ∃ L : IntermediateField ℚ ℝ, QuadraticTower L ∧ K ≤ L ∧ Point.over L p := by
  obtain ⟨t, rfl⟩ := hpl
  let a := l.direction.1 ^ 2 + l.direction.2 ^ 2
  let b := 2 * (l.direction.1 * (l.origin.1 - c.center.1) +
    l.direction.2 * (l.origin.2 - c.center.2))
  let d := (l.origin.1 - c.center.1) ^ 2 + (l.origin.2 - c.center.2) ^ 2 - c.radiusSq
  have ha : a ≠ 0 := by
    intro h
    apply hd
    apply Prod.ext <;> dsimp
    · nlinarith [sq_nonneg l.direction.2]
    · nlinarith [sq_nonneg l.direction.1]
  have hr : a * t ^ 2 + b * t + d = 0 := by
    dsimp [Circle.On, distanceSq, Line.pointAt] at hpc
    dsimp [a, b, d]
    nlinarith [hpc]
  have haK : a ∈ K := K.add_mem (K.pow_mem hl.2.1 2) (K.pow_mem hl.2.2 2)
  have hbK : b ∈ K := K.mul_mem (K.natCast_mem 2)
    (K.add_mem (K.mul_mem hl.2.1 (K.sub_mem hl.1.1 hc.1.1))
      (K.mul_mem hl.2.2 (K.sub_mem hl.1.2 hc.1.2)))
  have hdK : d ∈ K := K.sub_mem
    (K.add_mem (K.pow_mem (K.sub_mem hl.1.1 hc.1.1) 2)
      (K.pow_mem (K.sub_mem hl.1.2 hc.1.2) 2)) hc.2
  refine ⟨adjoinReal K t, hK.adjoin_quadratic_of_mem haK hbK hdK ha hr,
    le_adjoinReal K t, ?_⟩
  exact Line.pointAt_over
    ⟨⟨le_adjoinReal K t hl.1.1, le_adjoinReal K t hl.1.2⟩,
      ⟨le_adjoinReal K t hl.2.1, le_adjoinReal K t hl.2.2⟩⟩ (mem_adjoinReal K t)

/-- Intersecting two circles with distinct centers requires at most one quadratic extension.
Subtracting their equations gives a nondegenerate line, called the radical axis,
so the intersection reduces to the line-circle case. -/
theorem circle_circle_over {K : IntermediateField ℚ ℝ} (hK : QuadraticTower K)
    {c d : Circle} {p : Point} (hc : c.over K) (hd : d.over K)
    (hne : c.center ≠ d.center) (hpc : c.On p) (hpd : d.On p) :
    ∃ L : IntermediateField ℚ ℝ, QuadraticTower L ∧ K ≤ L ∧ Point.over L p := by
  let a := 2 * (d.center.1 - c.center.1)
  let b := 2 * (d.center.2 - c.center.2)
  let e := c.radiusSq - d.radiusSq + d.center.1 ^ 2 + d.center.2 ^ 2 -
    c.center.1 ^ 2 - c.center.2 ^ 2
  have haK : a ∈ K := K.mul_mem (K.natCast_mem 2) (K.sub_mem hd.1.1 hc.1.1)
  have hbK : b ∈ K := K.mul_mem (K.natCast_mem 2) (K.sub_mem hd.1.2 hc.1.2)
  have heK : e ∈ K := K.sub_mem (K.sub_mem
    (K.add_mem (K.add_mem (K.sub_mem hc.2 hd.2) (K.pow_mem hd.1.1 2))
      (K.pow_mem hd.1.2 2)) (K.pow_mem hc.1.1 2)) (K.pow_mem hc.1.2 2)
  have he : a * p.1 + b * p.2 = e := by
    dsimp [Circle.On, distanceSq] at hpc hpd
    dsimp [a, b, e]
    nlinarith
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha
      apply hne
      apply Prod.ext <;> dsimp [a, b] at * <;> linarith
    let l : Line := ⟨(e / a, 0), (0, 1)⟩
    apply line_circle_over hK (l := l) (c := c)
      ⟨⟨K.div_mem heK haK, K.zero_mem⟩, ⟨K.zero_mem, K.one_mem⟩⟩ hc
      (by simp [l]) ?_ hpc
    refine ⟨p.2, ?_⟩
    apply Prod.ext
    · dsimp [Line.pointAt, l]
      simp only [mul_zero, add_zero]
      apply (eq_div_iff ha).2
      rw [hb, zero_mul, add_zero] at he
      exact (mul_comm _ _).trans he
    · simp [Line.pointAt, l]
  · let l : Line := ⟨(0, e / b), (1, -a / b)⟩
    apply line_circle_over hK (l := l) (c := c)
      ⟨⟨K.zero_mem, K.div_mem heK hbK⟩,
        ⟨K.one_mem, K.div_mem (K.neg_mem haK) hbK⟩⟩ hc
      (by simp [l]) ?_ hpc
    refine ⟨p.1, ?_⟩
    apply Prod.ext
    · simp [Line.pointAt, l]
    · dsimp [Line.pointAt, l]
      field_simp
      nlinarith [he]

/- Finite constructions and the common coordinate field -/

/-- The origin `(0, 0)`, one endpoint of the initial unit segment. -/
def origin : Point := (0, 0)

/-- The point `(1, 0)`, fixing the unit length and the positive x-axis. -/
def unitX : Point := (1, 0)

/-- The two starting points for ordinary constructibility: the endpoints of the unit segment. -/
def initialPoints : Set Point := {origin, unitX}

/-- A line is available to the straightedge if it joins two distinct points already in `S`. -/
def LineAvailable (S : Set Point) (l : Line) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ l = Line.through p q

/-- A circle is available if its center and both endpoints of its radius segment belong to `S`.
The compass transfers the segment's length to that center; a zero radius is also allowed. -/
def CircleAvailable (S : Set Point) (c : Circle) : Prop :=
  ∃ o ∈ S, ∃ a ∈ S, ∃ b ∈ S, c = ⟨o, distanceSq a b⟩

/-- A new point may be chosen at a line-line, line-circle, or circle-circle intersection
of available curves. The rules require nonparallel lines or distinct circle centers
in the respective cases, excluding intersections of coincident curves. -/
inductive Intersection (S : Set Point) (p : Point) : Prop
  | line_line (l m : Line) (hl : LineAvailable S l) (hm : LineAvailable S m)
      (transverse : l.det m ≠ 0) (on_l : l.On p) (on_m : m.On p) : Intersection S p
  | line_circle (l : Line) (c : Circle) (hl : LineAvailable S l)
      (hc : CircleAvailable S c) (on_l : l.On p) (on_c : c.On p) : Intersection S p
  | circle_circle (c d : Circle) (hc : CircleAvailable S c) (hd : CircleAvailable S d)
      (different_centers : c.center ≠ d.center) (on_c : c.On p) (on_d : d.On p) :
      Intersection S p

/-- A construction starts with the supplied seed and adds one permitted intersection at a time.
The inductive definition ensures that only finitely many steps are used. -/
inductive ConstructionFrom (seed : Set Point) : Set Point → Prop
  | base : ConstructionFrom seed seed
  | step {S : Set Point} (previous : ConstructionFrom seed S) {p : Point}
      (intersection : Intersection S p) : ConstructionFrom seed (insert p S)

/-- An ordinary construction starts from the fixed unit segment. -/
abbrev Construction := ConstructionFrom initialPoints

/-- A point is constructible from a seed if it belongs to the result of some finite construction. -/
def ConstructibleFrom (seed : Set Point) (p : Point) : Prop :=
  ∃ S, ConstructionFrom seed S ∧ p ∈ S

/-- A point obtainable from the unit segment by finitely many straightedge-and-compass steps. -/
abbrev Constructible := ConstructibleFrom initialPoints

/-- A real number is constructible if `(x, 0)` can be constructed. Negative values are allowed. -/
def ConstructibleNumber (x : ℝ) : Prop := Constructible (x, 0)

/-- Construction steps only add points, so every initial seed point remains available. -/
theorem ConstructionFrom.seed_subset {seed S : Set Point} (h : ConstructionFrom seed S) :
    seed ⊆ S := by
  induction h with
  | base => exact Set.Subset.rfl
  | step _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- Starting with finitely many points produces a finite set after any finite construction. -/
theorem ConstructionFrom.finite {seed S : Set Point} (h : ConstructionFrom seed S)
    (hseed : seed.Finite) : S.Finite := by
  induction h with
  | base => exact hseed
  | step _ _ ih => exact ih.insert _

/-- A construction from `A` to `B`, followed by one from `B` to `C`, gives one from `A` to `C`.
This lets us replace supplied input points with an earlier construction of those points. -/
theorem ConstructionFrom.trans {A B C : Set Point} (hAB : ConstructionFrom A B)
    (hBC : ConstructionFrom B C) : ConstructionFrom A C := by
  induction hBC with
  | base => exact hAB
  | step _ hp ih => exact ih.step hp

/-- If all existing points have coordinates in `K`, every available line is defined over `K`.
Its direction vector is the difference of two existing points. -/
theorem LineAvailable.over {S : Set Point} {K : IntermediateField ℚ ℝ}
    (hS : ∀ p ∈ S, Point.over K p) {l : Line} (hl : LineAvailable S l) : l.over K := by
  obtain ⟨p, hp, q, hq, _, rfl⟩ := hl
  exact ⟨hS p hp, K.sub_mem (hS q hq).1 (hS p hp).1,
    K.sub_mem (hS q hq).2 (hS p hp).2⟩

/-- An available line joins distinct points, so its direction vector cannot be zero. -/
theorem LineAvailable.direction_ne_zero {S : Set Point} {l : Line}
    (hl : LineAvailable S l) : l.direction ≠ (0, 0) := by
  obtain ⟨p, _, q, _, hpq, rfl⟩ := hl
  intro h
  apply hpq
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> dsimp [Line.through] at * <;> linarith

/-- If all existing points have coordinates in `K`, every available circle is defined over `K`.
Its squared radius is a sum of squares of coordinate differences, hence belongs to `K`. -/
theorem CircleAvailable.over {S : Set Point} {K : IntermediateField ℚ ℝ}
    (hS : ∀ p ∈ S, Point.over K p) {c : Circle} (hc : CircleAvailable S c) : c.over K := by
  obtain ⟨o, ho, a, ha, b, hb, rfl⟩ := hc
  exact ⟨hS o ho, K.add_mem (K.pow_mem (K.sub_mem (hS a ha).1 (hS b hb).1) 2)
    (K.pow_mem (K.sub_mem (hS a ha).2 (hS b hb).2) 2)⟩

/-- A permitted intersection lies in an enlarged field that remains in a quadratic tower.
The inclusion `K ⊆ L` preserves all previous coordinates; the three intersection lemmas
handle the possible kinds of curves. -/
theorem Intersection.over {S : Set Point} {K : IntermediateField ℚ ℝ}
    (hK : QuadraticTower K) (hS : ∀ p ∈ S, Point.over K p)
    {p : Point} (hp : Intersection S p) :
    ∃ L : IntermediateField ℚ ℝ, QuadraticTower L ∧ K ≤ L ∧ Point.over L p := by
  cases hp with
  | line_line l m hl hm ht hpl hpm =>
    exact ⟨K, hK, le_rfl, line_line_over (hl.over hS) (hm.over hS) ht hpl hpm⟩
  | line_circle l c hl hc hpl hpc =>
    exact line_circle_over hK (hl.over hS) (hc.over hS) hl.direction_ne_zero hpl hpc
  | circle_circle c d hc hd hne hpc hpd =>
    exact circle_circle_over hK (hc.over hS) (hd.over hS) hne hpc hpd

/-- A construction from the unit segment has a common coordinate field in a quadratic tower.
Induction starts with ℚ and enlarges the field at each step, keeping all previous coordinates. -/
theorem Construction.coordinates {S : Set Point} (hS : Construction S) :
    ∃ K : IntermediateField ℚ ℝ, QuadraticTower K ∧ ∀ p ∈ S, Point.over K p := by
  induction hS with
  | base =>
    refine ⟨⊥, QuadraticTower.base, ?_⟩
    intro p hp
    rcases hp with rfl | hp
    · exact ⟨(⊥ : IntermediateField ℚ ℝ).zero_mem, (⊥ : IntermediateField ℚ ℝ).zero_mem⟩
    · have hp' : p = unitX := Set.mem_singleton_iff.mp hp
      subst p
      exact ⟨(⊥ : IntermediateField ℚ ℝ).one_mem, (⊥ : IntermediateField ℚ ℝ).zero_mem⟩
  | step _ hp ih =>
    obtain ⟨K, hK, hcoords⟩ := ih
    obtain ⟨L, hL, hKL, hpL⟩ := hp.over hK hcoords
    refine ⟨L, hL, ?_⟩
    intro q hq
    rcases hq with rfl | hq
    · exact hpL
    · exact ⟨hKL (hcoords q hq).1, hKL (hcoords q hq).2⟩

/-- Both coordinates of a constructible point lie in a common field in a quadratic tower.
Choose a construction containing the point and apply the common coordinate field theorem. -/
theorem Constructible.coordinates {p : Point} (hp : Constructible p) :
    ∃ K : IntermediateField ℚ ℝ, QuadraticTower K ∧ Point.over K p := by
  obtain ⟨S, hS, hpS⟩ := hp
  obtain ⟨K, hK, hcoords⟩ := Construction.coordinates hS
  exact ⟨K, hK, hcoords p hpS⟩

/-- A constructible real belongs to a quadratic tower, the necessary condition used below. -/
theorem ConstructibleNumber.in_quadratic_tower {x : ℝ} (hx : ConstructibleNumber x) :
    InQuadraticTower x := by
  obtain ⟨K, hK, hcoords⟩ := Constructible.coordinates hx
  exact ⟨K, hK, hcoords.1⟩

end Trisection
