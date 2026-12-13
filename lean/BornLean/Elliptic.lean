import BornLean.Centralizer

/-!
# `κ = μ² > 0`: the reciprocity algebra is `u(g)`

`Cx B` is the complexification `B + iB`.  `Ψ(M) = M.a + i μ M.c`.  The unitary algebra is
`u(g) = {X : X† g + g X = 0}` with `X† = (τ re, -τ im)`.
-/

open Lean.Grind

namespace Born

universe u
variable {B : Type u} [Ring B] [Anti B]

local notation "τ" => Anti.tau

@[ext] structure Cx (B : Type u) where
  re : B
  im : B

namespace Cx
def mul (x y : Cx B) : Cx B := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def add (x y : Cx B) : Cx B := ⟨x.re + y.re, x.im + y.im⟩
def dag (x : Cx B) : Cx B := ⟨τ x.re, -τ x.im⟩
def ofB (b : B) : Cx B := ⟨b, 0⟩
def zero : Cx B := ⟨0, 0⟩
def br (x y : Cx B) : Cx B := ⟨(mul x y).re - (mul y x).re, (mul x y).im - (mul y x).im⟩
end Cx

/-- `X ∈ u(g)` iff `X† g + g X = 0`. -/
def Ug (g : B) (X : Cx B) : Prop :=
  Cx.add (Cx.mul (Cx.dag X) (Cx.ofB g)) (Cx.mul (Cx.ofB g) X) = Cx.zero

theorem ug_iff (g : B) (X : Cx B) : Ug g X ↔ So g X.re ∧ Sym g X.im := by
  unfold Ug So Sym
  rw [Cx.ext_iff]
  simp only [Cx.add, Cx.mul, Cx.dag, Cx.ofB, Cx.zero]
  have n1 : (τ X.re * g - -τ X.im * 0) + (g * X.re - 0 * X.im) = τ X.re * g + g * X.re := by grind
  have n2 : τ X.re * 0 + -τ X.im * g + (g * X.im + 0 * X.re) = -(τ X.im * g) + g * X.im := by grind
  rw [n1, n2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : τ X.im * g = g * X.im + -(-(τ X.im * g) + g * X.im) := by grind
    rw [this, h2]; grind
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]; grind

/-- `Ψ(M) = (M.a, μ M.c)`. -/
def Psi (μ : B) (M : Blk B) : Cx B := ⟨M.a, μ * M.c⟩

theorem scalar_sq {μ : B} (hμ : Scalar μ) : Scalar (μ * μ) :=
  ⟨fun b => by
      simp only [Semiring.mul_assoc, Scalar.pull hμ, Scalar.pull' hμ],
    by rw [Anti.tau_mul, hμ.fixed]⟩

theorem Psi_mul {μ : B} (hμ : Scalar μ) (P R P' R' : B) :
    Psi μ (rec (μ * μ) P R * rec (μ * μ) P' R')
      = Cx.mul (Psi μ (rec (μ * μ) P R)) (Psi μ (rec (μ * μ) P' R')) := by
  rw [rec_mul (scalar_sq hμ)]
  have e1 : (μ * R) * (μ * R') = (μ * μ) * (R * R') := by
    rw [Semiring.mul_assoc, Scalar.pull hμ, ← Semiring.mul_assoc]
  have e2 : μ * (P * R' + R * P') = P * (μ * R') + (μ * R) * P' := by
    rw [Semiring.left_distrib, Scalar.pull hμ, Semiring.mul_assoc]
  simp only [Psi, rec, Cx.mul]
  rw [e1, e2]

theorem Psi_br {μ : B} (hμ : Scalar μ) (P R P' R' : B) :
    Psi μ (Blk.br (rec (μ * μ) P R) (rec (μ * μ) P' R'))
      = Cx.br (Psi μ (rec (μ * μ) P R)) (Psi μ (rec (μ * μ) P' R')) := by
  have h := Psi_mul hμ P R P' R'
  have h' := Psi_mul hμ P' R' P R
  have r1 := congrArg Cx.re h
  have r1' := congrArg Cx.re h'
  have i1 := congrArg Cx.im h
  have i1' := congrArg Cx.im h'
  refine Cx.ext ?_ ?_
  · simp only [Psi, Blk.br_a] at *
    simp only [Cx.br, Psi]
    rw [r1, r1']
  · have d : μ * ((rec (μ*μ) P R * rec (μ*μ) P' R').c - (rec (μ*μ) P' R' * rec (μ*μ) P R).c)
        = μ * (rec (μ*μ) P R * rec (μ*μ) P' R').c - μ * (rec (μ*μ) P' R' * rec (μ*μ) P R).c := by
      grind
    simp only [Psi, Blk.br_c] at *
    simp only [Cx.br, Psi]
    rw [d, i1, i1']

theorem sym_scal {g μ R : B} (hμ : Scalar μ) (hR : Sym g R) : Sym g (μ * R) := by
  unfold Sym at *
  rw [Anti.tau_mul, hμ.fixed]
  calc τ R * μ * g = μ * (τ R * g) := by rw [Scalar.pull' hμ, Semiring.mul_assoc]
    _ = μ * (g * R) := by rw [hR]
    _ = g * (μ * R) := (Scalar.pull hμ g R).symm

/-- `Ψ` restricted to `r_κ` lands in `u(g)`. -/
theorem Psi_mem_u {g μ P R : B} (hμ : Scalar μ) (hP : So g P) (hR : Sym g R) :
    Ug g (Psi μ (rec (μ * μ) P R)) :=
  (ug_iff g _).2 ⟨hP, sym_scal hμ hR⟩

/-- `Ψ` is injective on `r_κ` (needs `μ` invertible). -/
theorem Psi_inj {μ μi : B} (hm : μi * μ = 1) (P R P' R' : B) (k : B)
    (h : Psi μ (rec k P R) = Psi μ (rec k P' R')) : P = P' ∧ R = R' := by
  have h1 := congrArg Cx.re h
  have h2 := congrArg Cx.im h
  simp only [Psi, rec] at h1 h2
  refine ⟨h1, ?_⟩
  have e : ∀ x : B, μi * (μ * x) = x := fun x => by
    rw [← Semiring.mul_assoc, hm, Semiring.one_mul]
  rw [← e R, h2, e R']

/-- `Ψ` is onto `u(g)` (needs `μ` a central symmetric invertible scalar). -/
theorem Psi_surj {g μ μi : B} (hμ : Scalar μ) (hμi : Scalar μi) (hm : μi * μ = 1)
    (X : Cx B) (hX : Ug g X) :
    So g X.re ∧ Sym g (μi * X.im) ∧ Psi μ (rec (μ * μ) X.re (μi * X.im)) = X := by
  obtain ⟨h1, h2⟩ := (ug_iff g X).1 hX
  refine ⟨h1, sym_scal hμi h2, ?_⟩
  have e : μ * (μi * X.im) = X.im := by
    rw [← Semiring.mul_assoc, hμ.central μi, Semiring.mul_assoc, ← Semiring.mul_assoc, hm, Semiring.one_mul]
  simp only [Psi, rec]
  rw [e]

end Born
