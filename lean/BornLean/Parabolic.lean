import BornLean.Centralizer

/-!
# `κ = 0`: the contraction `so(g) ⋉ Sym_g`

At `κ = 0` the projection `rec 0 P R ↦ P` is a Lie homomorphism onto `so(g)` whose kernel
`{rec 0 0 R}` is an abelian ideal.  No invertibility hypothesis is needed (the degenerate case is
the one where Lean needs the *fewest* hypotheses).
-/

open Lean.Grind

namespace Born

universe u
variable {B : Type u} [Ring B] [Anti B]

local notation "τ" => Anti.tau

theorem scalar_zero : Scalar (0 : B) :=
  ⟨fun b => by grind, by rw [tau_zero]⟩

/-- The projection `M ↦ M.a` is multiplicative at `κ = 0`. -/
theorem par_mul (P R P' R' : B) :
    (rec 0 P R * rec 0 P' R').a = P * P' := by
  rw [rec_mul scalar_zero]
  simp only [rec]
  grind

/-- Bracket formula at `κ = 0`. -/
theorem par_br (P R P' R' : B) :
    Blk.br (rec 0 P R) (rec 0 P' R') = rec 0 (P * P' - P' * P) ((P * R' - R' * P) + (R * P' - P' * R)) := by
  rw [rec_br scalar_zero]
  have : ((P * P' - P' * P) - 0 * (R * R' - R' * R)) = P * P' - P' * P := by grind
  rw [this]

/-- The projection to `so(g)` is a Lie homomorphism. -/
theorem par_proj_br (P R P' R' : B) :
    (Blk.br (rec 0 P R) (rec 0 P' R')).a = P * P' - P' * P := by
  rw [par_br]; rfl

/-- Image of the projection lies in `so(g)`. -/
theorem par_proj_mem {g P R : B} (h : InSp g (rec 0 P R)) : So g P :=
  ((insp_rec_iff scalar_zero g P R).1 h).1

/-- Every element of `so(g)` is hit. -/
theorem par_proj_surj {g P : B} (hP : So g P) (h0 : Sym g (0 : B)) :
    InSp g (rec 0 P 0) ∧ (rec (0 : B) P 0).a = P :=
  ⟨(insp_rec_iff scalar_zero g P 0).2 ⟨hP, h0⟩, rfl⟩

/-- Kernel of the projection is the `Sym` part and is abelian. -/
theorem par_kernel_abelian (R R' : B) :
    Blk.br (rec 0 0 R) (rec 0 0 R') = rec 0 0 0 := by
  rw [par_br]
  have h1 : (0 : B) * 0 - 0 * 0 = 0 := by grind
  have h2 : ((0 : B) * R' - R' * 0) + (R * 0 - 0 * R) = 0 := by grind
  rw [h1, h2]

/-- Kernel is an ideal: `[rec 0 P R, rec 0 0 R'] = rec 0 0 [P,R']`. -/
theorem par_kernel_ideal (P R R' : B) :
    Blk.br (rec 0 P R) (rec 0 0 R') = rec 0 0 (P * R' - R' * P) := by
  rw [par_br]
  have h1 : P * 0 - 0 * P = (0 : B) := by grind
  have h2 : ((P * R' - R' * P) + (R * 0 - 0 * R)) = P * R' - R' * P := by grind
  rw [h1, h2]

/-- Ideal bracket stays in the `Sym` part. -/
theorem par_kernel_ideal_sym {g P R' : B} (hP : So g P) (hR : Sym g R') :
    Sym g (P * R' - R' * P) := so_sym_comm hP hR

end Born
