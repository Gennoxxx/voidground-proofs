/-
  VacuumManifoldCore.lean — core v2 (2026-12-30)
  Marcos Genaro Mendoza Morales. Lean 4.37.1, no Mathlib.

  Mathematical backing, honestly scoped:
  * A1-A3 enter as explicit labelled hypothesis structures. Lean proves
    consequences of them; it does not prove the axioms true of the world.
  * Substantive content: sector quotient equivalence, Gamma operator
    algebra over a boundary join-semilattice, a finite 1D cavity mode
    sum with exact scaling, and integer chirality determinant laws.
  * No physical hypothesis H1-H5, Casimir value, consciousness claim or
    manifold statement is proved here. The cavity is a finite toy model
    [MODEL], not a derivation of the measured Casimir pressure.
-/

namespace VoidgroundCore

/-! ## 1. States, sector identity, quotient equivalence -/

inductive State (Sector Boundary : Type) where
  | unbound : Sector → State Sector Boundary
  | bounded : Sector → Boundary → State Sector Boundary

variable {Sector Boundary : Type}

def sectorOf : State Sector Boundary → Sector
  | .unbound s => s
  | .bounded s _ => s

/-- Sector identity: equivalence, not equality of states. -/
def SectorIdentical (x y : State Sector Boundary) : Prop :=
  sectorOf x = sectorOf y

notation:50 x " ≈ₛ " y => SectorIdentical x y

instance : Setoid (State Sector Boundary) where
  r := SectorIdentical
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }

/-- The sector quotient: states read only through their sector. -/
def SectorQuotient (Sector Boundary : Type) : Type :=
  Quotient (inferInstance : Setoid (State Sector Boundary))

def quotientToSector : SectorQuotient Sector Boundary → Sector :=
  Quotient.lift sectorOf (fun _ _ h => h)

def sectorToQuotient (s : Sector) : SectorQuotient Sector Boundary :=
  Quotient.mk _ (State.unbound s)

theorem quotientToSector_sectorToQuotient (s : Sector) :
    quotientToSector (sectorToQuotient (Boundary := Boundary) s) = s :=
  rfl

theorem sectorToQuotient_quotientToSector
    (q : SectorQuotient Sector Boundary) :
    sectorToQuotient (quotientToSector q) = q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    apply Quotient.sound
    cases x <;> rfl

/-- **Substantive theorem 1.** The sector quotient is equivalent to
    `Sector`: boundary data is exactly what the quotient forgets, and
    no sector information is lost or created. -/
structure SectorEquiv (Sector Boundary : Type) where
  toSector : SectorQuotient Sector Boundary → Sector
  fromSector : Sector → SectorQuotient Sector Boundary
  left_inv : ∀ s, toSector (fromSector s) = s
  right_inv : ∀ q, fromSector (toSector q) = q

def sectorQuotientEquiv : SectorEquiv Sector Boundary where
  toSector := quotientToSector
  fromSector := sectorToQuotient
  left_inv := quotientToSector_sectorToQuotient
  right_inv := sectorToQuotient_quotientToSector

theorem quotient_eq_iff_sector_eq (x y : State Sector Boundary) :
    (Quotient.mk _ x : SectorQuotient Sector Boundary) = Quotient.mk _ y ↔
      sectorOf x = sectorOf y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem unbound_ne_bounded (s : Sector) (B : Boundary) :
    State.unbound s ≠ State.bounded s B := by
  intro h; cases h

theorem bounded_injective_boundary {s : Sector} {B₁ B₂ : Boundary}
    (h : State.bounded s B₁ = State.bounded s B₂) : B₁ = B₂ := by
  cases h; rfl

/-! ## 2. Boundary join-semilattice and the Gamma operator algebra

Boundaries accumulate: applying boundary `C` after `B` yields the join
`B ⊔ C`, not replacement. This is the operator algebra the audit asked
for; the old file overwrote the boundary. -/

structure BoundarySemilattice (Boundary : Type) where
  join : Boundary → Boundary → Boundary
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_idem : ∀ a, join a a = a

variable (L : BoundarySemilattice Boundary)


/-- Boundary order: `a ≤ b` iff accumulating `a` into `b` changes nothing. -/
def BoundaryLe (a b : Boundary) : Prop := L.join a b = b

theorem boundaryLe_refl (a : Boundary) : BoundaryLe L a a :=
  L.join_idem a

theorem boundaryLe_trans {a b c : Boundary}
    (hab : BoundaryLe L a b) (hbc : BoundaryLe L b c) :
    BoundaryLe L a c := by
  unfold BoundaryLe at *
  calc L.join a c = L.join a (L.join b c) := by rw [hbc]
    _ = L.join (L.join a b) c := (L.join_assoc a b c).symm
    _ = L.join b c := by rw [hab]
    _ = c := hbc

theorem boundaryLe_antisymm {a b : Boundary}
    (hab : BoundaryLe L a b) (hba : BoundaryLe L b a) : a = b := by
  unfold BoundaryLe at hab hba
  rw [L.join_comm a b] at hab
  rw [← hab, hba]

theorem le_join_left (a b : Boundary) : BoundaryLe L a (L.join a b) := by
  unfold BoundaryLe
  rw [← L.join_assoc, L.join_idem]

theorem le_join_right (a b : Boundary) : BoundaryLe L b (L.join a b) := by
  unfold BoundaryLe
  calc L.join b (L.join a b) = L.join (L.join b a) b := by
        rw [L.join_assoc]
    _ = L.join (L.join a b) b := by rw [L.join_comm b a]
    _ = L.join a (L.join b b) := by rw [L.join_assoc]
    _ = L.join a b := by rw [L.join_idem]

theorem join_le {a b c : Boundary}
    (ha : BoundaryLe L a c) (hb : BoundaryLe L b c) :
    BoundaryLe L (L.join a b) c := by
  unfold BoundaryLe at *
  rw [L.join_assoc, hb, ha]

/-- **Definition 1, accumulating form.** `Γ B` forms/accumulates boundary
    `B` on a state, preserving its sector. -/
def Γ (B : Boundary) : State Sector Boundary → State Sector Boundary
  | .unbound s => .bounded s B
  | .bounded s B₀ => .bounded s (L.join B₀ B)

theorem gamma_sectorOf (B : Boundary) (x : State Sector Boundary) :
    sectorOf (Γ L B x) = sectorOf x := by
  cases x <;> rfl

theorem gamma_unbound (s : Sector) (B : Boundary) :
    Γ L B (State.unbound s) = State.bounded s B := rfl

/-- **Substantive theorem 2 (composition law).** Successive boundary
    formation is boundary formation by the join. -/
theorem gamma_comp (B C : Boundary) (x : State Sector Boundary) :
    Γ L C (Γ L B x) = Γ L (L.join B C) x := by
  cases x with
  | unbound s => rfl
  | bounded s B₀ =>
    simp only [Γ, L.join_assoc]

theorem gamma_idem (B : Boundary) (x : State Sector Boundary) :
    Γ L B (Γ L B x) = Γ L B x := by
  rw [gamma_comp, L.join_idem]

/-- Absorption: a weaker boundary applied before a stronger one is
    absorbed by it. -/
theorem gamma_absorb {B C : Boundary} (h : BoundaryLe L B C)
    (x : State Sector Boundary) :
    Γ L C (Γ L B x) = Γ L C x := by
  rw [gamma_comp]; exact congrArg (fun D => Γ L D x) h

/-- Monotonicity in the boundary argument, read on bounded states. -/
theorem gamma_mono_boundary {B C : Boundary} (h : BoundaryLe L B C)
    (s : Sector) :
    BoundaryLe L B C ∧ Γ L C (Γ L B (State.unbound s)) =
      Γ L C (State.unbound s) :=
  ⟨h, gamma_absorb L h _⟩

/-- Fixed points of `Γ B` are exactly bounded states whose boundary
    already absorbs `B`. -/
theorem gamma_fixed_iff (B : Boundary) (x : State Sector Boundary) :
    Γ L B x = x ↔
      ∃ s B₀, x = State.bounded s B₀ ∧ BoundaryLe L B B₀ := by
  constructor
  · intro h
    cases x with
    | unbound s =>
      simp only [Γ] at h; cases h
    | bounded s B₀ =>
      refine ⟨s, B₀, rfl, ?_⟩
      have := bounded_injective_boundary h
      unfold BoundaryLe
      rw [L.join_comm] at this
      exact this
  · rintro ⟨s, B₀, rfl, hB⟩
    simp only [Γ]
    unfold BoundaryLe at hB
    rw [L.join_comm B₀ B, hB]

/-- Gamma never returns an unbound state: formation is irreversible
    within the operator algebra (removal is a different operation). -/
theorem gamma_ne_unbound (B : Boundary) (x : State Sector Boundary)
    (s : Sector) : Γ L B x ≠ State.unbound s := by
  cases x <;> simp [Γ]

/-! ## 3. Explicit axioms A1-A3 as labelled hypotheses

These structures are the author's premises. Theorems below are
conditional consequences; nothing here proves A1-A3 of the world. -/

/-- **[AXIOM A1 — Priority of consciousness.]** Consciousness is assigned
    to the sector prior to projection: the state-level assignment
    factors through `sectorOf`, and the projected readout does not
    generate it (readout is a function of the sector, separately). -/
structure AxiomA1 (Sector Boundary Consciousness Spacetime : Type) where
  consciousnessOfSector : Sector → Consciousness
  consciousnessOfState : State Sector Boundary → Consciousness
  factors_through_sector :
    ∀ x, consciousnessOfState x = consciousnessOfSector (sectorOf x)
  projection : Sector → Spacetime

theorem a1_gamma_preserves_consciousness
    {Consciousness Spacetime : Type}
    (A1 : AxiomA1 Sector Boundary Consciousness Spacetime)
    (B : Boundary) (x : State Sector Boundary) :
    A1.consciousnessOfState (Γ L B x) = A1.consciousnessOfState x := by
  rw [A1.factors_through_sector, A1.factors_through_sector,
    gamma_sectorOf]

theorem a1_sectorIdentical_same_consciousness
    {Consciousness Spacetime : Type}
    (A1 : AxiomA1 Sector Boundary Consciousness Spacetime)
    {x y : State Sector Boundary} (h : x ≈ₛ y) :
    A1.consciousnessOfState x = A1.consciousnessOfState y := by
  rw [A1.factors_through_sector, A1.factors_through_sector, h]

/-- A1 consequence: consciousness descends to the sector quotient. -/
def a1ConsciousnessOnQuotient
    {Consciousness Spacetime : Type}
    (A1 : AxiomA1 Sector Boundary Consciousness Spacetime) :
    SectorQuotient Sector Boundary → Consciousness :=
  fun q => A1.consciousnessOfSector (quotientToSector q)

theorem a1_quotient_mk
    {Consciousness Spacetime : Type}
    (A1 : AxiomA1 Sector Boundary Consciousness Spacetime)
    (x : State Sector Boundary) :
    a1ConsciousnessOnQuotient A1 (Quotient.mk _ x) =
      A1.consciousnessOfState x := by
  show A1.consciousnessOfSector (sectorOf x) = A1.consciousnessOfState x
  rw [A1.factors_through_sector]

/-- **[AXIOM A2 — Being equals one.]** A being is a bounded unit
    maintained under a boundary. `maintained` is the persistence
    predicate; A2 says being is exactly bounded-and-maintained, and
    maintenance steps preserve sector and boundedness. -/
structure AxiomA2 (Sector Boundary : Type) where
  isBeing : State Sector Boundary → Prop
  maintained : State Sector Boundary → Prop
  being_iff : ∀ x, isBeing x ↔
    (∃ s B, x = State.bounded s B) ∧ maintained x
  step : State Sector Boundary → State Sector Boundary → Prop
  step_preserves_sector :
    ∀ x y, step x y → sectorOf y = sectorOf x
  step_preserves_being :
    ∀ x y, step x y → isBeing x → isBeing y

theorem a2_unbound_not_being (A2 : AxiomA2 Sector Boundary) (s : Sector) :
    ¬ A2.isBeing (State.unbound s) := by
  intro h
  obtain ⟨⟨s', B, hEq⟩, _⟩ := (A2.being_iff _).mp h
  cases hEq

theorem a2_gamma_being_iff_maintained (A2 : AxiomA2 Sector Boundary)
    (B : Boundary) (x : State Sector Boundary) :
    A2.isBeing (Γ L B x) ↔ A2.maintained (Γ L B x) := by
  constructor
  · intro h; exact ((A2.being_iff _).mp h).2
  · intro hm
    apply (A2.being_iff _).mpr
    constructor
    · cases x with
      | unbound s => exact ⟨s, B, rfl⟩
      | bounded s B₀ => exact ⟨s, L.join B₀ B, rfl⟩
    · exact hm

theorem a2_being_sectorIdentical_unbound (A2 : AxiomA2 Sector Boundary)
    {x : State Sector Boundary} (h : A2.isBeing x) :
    x ≈ₛ State.unbound (sectorOf x) := rfl

theorem a2_step_chain_preserves_being (A2 : AxiomA2 Sector Boundary)
    {x y z : State Sector Boundary}
    (hxy : A2.step x y) (hyz : A2.step y z) (hx : A2.isBeing x) :
    A2.isBeing z ∧ sectorOf z = sectorOf x :=
  ⟨A2.step_preserves_being y z hyz
      (A2.step_preserves_being x y hxy hx),
   (A2.step_preserves_sector y z hyz).trans
      (A2.step_preserves_sector x y hxy)⟩

/-- **[AXIOM A3 — Orientation and identity reference.]** The declared
    orientation `𝔬` is the reference by which a bounded unit is read as
    the same unit across readouts. Formally: unit identity is a
    declared equivalence on bounded units, readouts that respect it
    descend, and sign readouts are relative to `𝔬` (flipping the
    declared orientation flips every sign readout). -/
structure AxiomA3 (Unit : Type) where
  orientation : Bool
  sameUnit : Unit → Unit → Prop
  sameUnit_refl : ∀ u, sameUnit u u
  sameUnit_symm : ∀ {u v}, sameUnit u v → sameUnit v u
  sameUnit_trans : ∀ {u v w}, sameUnit u v → sameUnit v w → sameUnit u w
  signReadout : Bool → Unit → Int
  sign_relative : ∀ u, signReadout (!orientation) u =
    - signReadout orientation u

theorem a3_sign_flip {Unit : Type} (A3 : AxiomA3 Unit) (u : Unit) :
    A3.signReadout (!A3.orientation) u + A3.signReadout A3.orientation u = 0 := by
  rw [A3.sign_relative]; omega

theorem a3_sameUnit_equivalence {Unit : Type} (A3 : AxiomA3 Unit) :
    (∀ u, A3.sameUnit u u) ∧
    (∀ {u v}, A3.sameUnit u v → A3.sameUnit v u) ∧
    (∀ {u v w}, A3.sameUnit u v → A3.sameUnit v w → A3.sameUnit u w) :=
  ⟨A3.sameUnit_refl, A3.sameUnit_symm, A3.sameUnit_trans⟩

/-! ## 4. Finite 1D cavity toy model [MODEL]

Modes `n = 1..N` in a cavity of length `L > 0` (rational units), mode
frequency proportional to `n / L`, zero-point contribution `n / (2L)`
in units where the proportionality constant is 1. This is a finite
analogue showing boundary-length dependence and exact scaling; it is
not the Casimir calculation and proves no measured pressure. -/

/-- Sum of mode numbers `1 + 2 + ... + N` (exact integer arithmetic;
    no Mathlib, so the cavity is kept in cleared-denominator form). -/
def modeSum : Nat → Nat
  | 0 => 0
  | n + 1 => modeSum n + (n + 1)

/-- Exact triangular formula, cleared of denominators. -/
theorem modeSum_formula (N : Nat) :
    2 * modeSum N = N * (N + 1) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [modeSum]
    simp [Nat.mul_add, Nat.add_mul] at ih ⊢
    omega

theorem modeSum_pos {N : Nat} (hN : 0 < N) : 0 < modeSum N := by
  cases N with
  | zero => omega
  | succ n => simp only [modeSum]; omega

theorem modeSum_strictMono : ∀ {M N : Nat}, M < N → modeSum M < modeSum N := by
  intro M N h
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hMn : M = n
    · subst hMn; simp [modeSum]
    · have hlt : M < n := by omega
      have := ih hlt
      simp only [modeSum]
      omega

/-- Zero-point sum represented exactly as numerator over denominator
    `2L`: energy `= modeSum N / (2L)` in units with proportionality 1.
    Keeping the pair avoids pretending a field library exists here;
    equalities below are exact cross-multiplied identities. -/
structure CavityEnergy where
  numerator : Nat
  denominator : Nat
deriving DecidableEq, Repr

def cavityEnergy (L N : Nat) : CavityEnergy :=
  ⟨modeSum N, 2 * L⟩

/-- Cross-multiplied equality of the represented rationals. -/
def CavityEnergy.Eq (a b : CavityEnergy) : Prop :=
  a.numerator * b.denominator = b.numerator * a.denominator

theorem cavityEnergy_formula_cross (L N : Nat) :
    2 * (cavityEnergy L N).numerator = N * (N + 1) :=
  modeSum_formula N

/-- **Substantive theorem 3 (exact scaling).** Doubling the cavity
    length exactly halves the represented zero-point sum:
    `E(2L) = E(L)/2` as cross-multiplied rational equality, where
    halving doubles the denominator. -/
theorem cavityEnergy_double_length (L N : Nat) :
    CavityEnergy.Eq (cavityEnergy (2 * L) N)
      ⟨(cavityEnergy L N).numerator, 2 * (cavityEnergy L N).denominator⟩ := by
  rfl

theorem cavityEnergy_quadruple_length (L N : Nat) :
    CavityEnergy.Eq (cavityEnergy (4 * L) N)
      ⟨(cavityEnergy L N).numerator, 4 * (cavityEnergy L N).denominator⟩ := by
  unfold CavityEnergy.Eq cavityEnergy
  rw [show 4 * (2 * L) = 2 * (4 * L) by omega]

/-- Boundary dependence: for at least one mode, distinct lengths give
    represented energies that are not cross-equal at the same
    numerator scale; precisely, cross-equality of `E(L₁)` and `E(L₂)`
    with the same mode count forces `L₁ = L₂`. -/
theorem cavityEnergy_length_injective {L₁ L₂ N : Nat}
    (hN : 0 < N)
    (h : CavityEnergy.Eq (cavityEnergy L₁ N) (cavityEnergy L₂ N)) :
    L₁ = L₂ := by
  unfold CavityEnergy.Eq cavityEnergy at h
  have hm : 0 < modeSum N := modeSum_pos hN
  -- h : modeSum N * (2 * L₂) = modeSum N * (2 * L₁)
  have h' : modeSum N * (2 * L₂) = modeSum N * (2 * L₁) := h
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h'
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < modeSum N * 2) h').symm

/-- Adding modes strictly increases the numerator at fixed length. -/
theorem cavityEnergy_numerator_strictMono {M N : Nat} (h : M < N) (L : Nat) :
    (cavityEnergy L M).numerator < (cavityEnergy L N).numerator :=
  modeSum_strictMono h

/-! ## 5. Chirality: integer determinant, mirror law, separation iff

Concrete geometry, not postulated fields: vectors in `ℤ³`, signed
volume is the 3×3 determinant, mirror reflects the first coordinate.
Distance data (squared norms and dot products) is mirror-invariant;
signed volume flips. Separation by orientation holds iff chiral. -/

structure Vec3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def det3 (u v w : Vec3) : Int :=
  u.x * (v.y * w.z - v.z * w.y)
    - u.y * (v.x * w.z - v.z * w.x)
    + u.z * (v.x * w.y - v.y * w.x)

def mirror (u : Vec3) : Vec3 := ⟨-u.x, u.y, u.z⟩

def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

def normSq (u : Vec3) : Int := dot3 u u

theorem mirror_involutive (u : Vec3) : mirror (mirror u) = u := by
  cases u; simp [mirror]

theorem det3_mirror_all (u v w : Vec3) :
    det3 (mirror u) (mirror v) (mirror w) = - det3 u v w := by
  simp only [det3, mirror, Int.mul_sub, Int.neg_mul, Int.mul_neg]; omega

theorem dot3_mirror (u v : Vec3) :
    dot3 (mirror u) (mirror v) = dot3 u v := by
  simp only [dot3, mirror, Int.neg_mul, Int.mul_neg]; omega

theorem normSq_mirror (u : Vec3) : normSq (mirror u) = normSq u :=
  dot3_mirror u u

/-- **Substantive theorem 4 (separation iff).** Orientation separates a
    triple from its mirror exactly when the triple is chiral
    (`det ≠ 0`); distance data never separates them. -/
theorem orientation_separates_iff_chiral (u v w : Vec3) :
    det3 (mirror u) (mirror v) (mirror w) ≠ det3 u v w ↔
      det3 u v w ≠ 0 := by
  rw [det3_mirror_all]
  constructor
  · intro h hd; apply h; rw [hd]; rfl
  · intro h heq; apply h; omega

theorem distance_data_cannot_separate (u v w : Vec3)
    (readout : Int → Int → Int → α) :
    readout (normSq (mirror u)) (normSq (mirror v)) (dot3 (mirror u) (mirror v)) =
      readout (normSq u) (normSq v) (dot3 u v) := by
  rw [normSq_mirror, normSq_mirror, dot3_mirror]

/-- Concrete chiral instance: the standard basis has det 1, its mirror
    det -1. The structure is inhabited, unlike the old postulated one. -/
theorem chiral_instance :
    det3 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = 1 ∧
    det3 (mirror ⟨1, 0, 0⟩) (mirror ⟨0, 1, 0⟩) (mirror ⟨0, 0, 1⟩) = -1 := by
  decide

/-- Concrete achiral instance: coplanar triple has det 0 and mirror
    does not separate it. -/
theorem achiral_instance :
    det3 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨1, 1, 0⟩ = 0 := by
  decide

theorem det3_swap_first_two (u v w : Vec3) :
    det3 v u w = - det3 u v w := by
  simp only [det3, Int.mul_sub]
  have h1 : v.x * (u.y * w.z) = u.y * (v.x * w.z) := by
    rw [← Int.mul_assoc, Int.mul_comm v.x u.y, Int.mul_assoc]
  have h2 : v.x * (u.z * w.y) = u.z * (v.x * w.y) := by
    rw [← Int.mul_assoc, Int.mul_comm v.x u.z, Int.mul_assoc]
  have h3 : v.y * (u.x * w.z) = u.x * (v.y * w.z) := by
    rw [← Int.mul_assoc, Int.mul_comm v.y u.x, Int.mul_assoc]
  have h4 : v.y * (u.z * w.x) = u.z * (v.y * w.x) := by
    rw [← Int.mul_assoc, Int.mul_comm v.y u.z, Int.mul_assoc]
  have h5 : v.z * (u.x * w.y) = u.x * (v.z * w.y) := by
    rw [← Int.mul_assoc, Int.mul_comm v.z u.x, Int.mul_assoc]
  have h6 : v.z * (u.y * w.x) = u.y * (v.z * w.x) := by
    rw [← Int.mul_assoc, Int.mul_comm v.z u.y, Int.mul_assoc]
  omega

theorem det3_self_first (u w : Vec3) : det3 u u w = 0 := by
  have h := det3_swap_first_two u u w
  omega

end VoidgroundCore

#print axioms VoidgroundCore.sectorQuotientEquiv
#print axioms VoidgroundCore.gamma_comp
#print axioms VoidgroundCore.gamma_fixed_iff
#print axioms VoidgroundCore.cavityEnergy_double_length
#print axioms VoidgroundCore.cavityEnergy_length_injective
#print axioms VoidgroundCore.orientation_separates_iff_chiral
#print axioms VoidgroundCore.a1_gamma_preserves_consciousness
#print axioms VoidgroundCore.a2_gamma_being_iff_maintained
