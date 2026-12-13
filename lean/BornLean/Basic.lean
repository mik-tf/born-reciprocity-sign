/-!
# Born reciprocity: block calculus over an abstract ring with anti-involution

Zero Mathlib.  The `n x n` real matrices of the paper are replaced by an arbitrary
associative ring `B` with an anti-involution `tau` (transpose).  A `2n x 2n` matrix is
a `2 x 2` block matrix over `B`.  Everything proved for such `B` holds for `M_n(R)`
with `tau` the transpose, and for every other model.
-/

open Lean.Grind

universe u

/-- An anti-involution (the "transpose") on a ring. -/
class Anti (B : Type u) [Ring B] where
  tau : B → B
  tau_add : ∀ a b, tau (a + b) = tau a + tau b
  tau_mul : ∀ a b, tau (a * b) = tau b * tau a
  tau_tau : ∀ a, tau (tau a) = a

set_option linter.unusedSectionVars false

namespace Born

variable {B : Type u} [Ring B] [Anti B]

local notation "τ" => Anti.tau

theorem tau_zero : τ (0 : B) = 0 := by
  have h := Anti.tau_add (0 : B) 0
  have e : (0 : B) + 0 = 0 := by grind
  rw [e] at h
  grind

theorem tau_neg (a : B) : τ (-a) = -τ a := by
  have h := Anti.tau_add a (-a)
  have e : a + -a = 0 := by grind
  rw [e, tau_zero] at h
  grind

theorem tau_sub (a b : B) : τ (a - b) = τ a - τ b := by
  have e : a - b = a + -b := by grind
  rw [e, Anti.tau_add, tau_neg]
  grind

/-- A `2 x 2` block matrix over `B`: the phase space `V ⊗ R^2` with `(x,p)` coordinates. -/
@[ext] structure Blk (B : Type u) where
  a : B
  b : B
  c : B
  d : B

namespace Blk

def mul (M N : Blk B) : Blk B :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def add (M N : Blk B) : Blk B := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩
def neg (M : Blk B) : Blk B := ⟨-M.a, -M.b, -M.c, -M.d⟩
def zero : Blk B := ⟨0, 0, 0, 0⟩
def one : Blk B := ⟨1, 0, 0, 1⟩

/-- Block transpose: `M^T = [[a^T, c^T],[b^T, d^T]]`. -/
def transp (M : Blk B) : Blk B := ⟨τ M.a, τ M.c, τ M.b, τ M.d⟩

/-- Lie bracket `[M, N] = M N - N M`. -/

instance : Mul (Blk B) := ⟨mul⟩
instance : Add (Blk B) := ⟨add⟩
instance : Neg (Blk B) := ⟨neg⟩
instance : Zero (Blk B) := ⟨zero⟩
instance : One (Blk B) := ⟨one⟩

@[simp] theorem mul_a (M N : Blk B) : (M * N).a = M.a * N.a + M.b * N.c := rfl
@[simp] theorem mul_b (M N : Blk B) : (M * N).b = M.a * N.b + M.b * N.d := rfl
@[simp] theorem mul_c (M N : Blk B) : (M * N).c = M.c * N.a + M.d * N.c := rfl
@[simp] theorem mul_d (M N : Blk B) : (M * N).d = M.c * N.b + M.d * N.d := rfl
@[simp] theorem add_a (M N : Blk B) : (M + N).a = M.a + N.a := rfl
@[simp] theorem add_b (M N : Blk B) : (M + N).b = M.b + N.b := rfl
@[simp] theorem add_c (M N : Blk B) : (M + N).c = M.c + N.c := rfl
@[simp] theorem add_d (M N : Blk B) : (M + N).d = M.d + N.d := rfl
@[simp] theorem neg_a (M : Blk B) : (-M).a = -M.a := rfl
@[simp] theorem neg_b (M : Blk B) : (-M).b = -M.b := rfl
@[simp] theorem neg_c (M : Blk B) : (-M).c = -M.c := rfl
@[simp] theorem neg_d (M : Blk B) : (-M).d = -M.d := rfl
@[simp] theorem zero_a : (0 : Blk B).a = 0 := rfl
@[simp] theorem zero_b : (0 : Blk B).b = 0 := rfl
@[simp] theorem zero_c : (0 : Blk B).c = 0 := rfl
@[simp] theorem zero_d : (0 : Blk B).d = 0 := rfl
@[simp] theorem transp_a (M : Blk B) : (transp M).a = τ M.a := rfl
@[simp] theorem transp_b (M : Blk B) : (transp M).b = τ M.c := rfl
@[simp] theorem transp_c (M : Blk B) : (transp M).c = τ M.b := rfl
@[simp] theorem transp_d (M : Blk B) : (transp M).d = τ M.d := rfl


def br (M N : Blk B) : Blk B :=
  ⟨(M * N).a - (N * M).a, (M * N).b - (N * M).b, (M * N).c - (N * M).c, (M * N).d - (N * M).d⟩

@[simp] theorem br_a (M N : Blk B) : (br M N).a = (M * N).a - (N * M).a := rfl
@[simp] theorem br_b (M N : Blk B) : (br M N).b = (M * N).b - (N * M).b := rfl
@[simp] theorem br_c (M N : Blk B) : (br M N).c = (M * N).c - (N * M).c := rfl
@[simp] theorem br_d (M N : Blk B) : (br M N).d = (M * N).d - (N * M).d := rfl

end Blk

/-- Hypotheses on a scalar `k`: central and fixed by the transpose.  Lean forces this to be
explicit: in the paper `kappa` is a real number, hence automatically both. -/
structure Scalar (k : B) : Prop where
  central : ∀ b : B, k * b = b * k
  fixed : τ k = k

theorem Scalar.pull' {k : B} (hk : Scalar k) (x : B) : x * k = k * x := (hk.central x).symm

theorem Scalar.pull {k : B} (hk : Scalar k) (x y : B) : x * (k * y) = k * (x * y) := by
  have h := hk.pull' x
  calc x * (k * y) = (x * k) * y := by grind
    _ = (k * x) * y := by rw [h]
    _ = k * (x * y) := by grind

/-- Born's unit `J_κ = 1 ⊗ m_κ`, `m_κ = [[0,-κ],[1,0]]`. -/
def Jk (k : B) : Blk B := ⟨0, -k, 1, 0⟩

/-- Gram matrix `Ω = [[0,g],[-g,0]]` of `ω = g ⊗ σ`. -/
def Om (g : B) : Blk B := ⟨0, g, -g, 0⟩

/-- `M ∈ sp(ω)`: `M^T Ω + Ω M = 0`. -/
def InSp (g : B) (M : Blk B) : Prop := Blk.transp M * Om g + Om g * M = 0

/-- `M` commutes with `J_κ`. -/
def Comm (k : B) (M : Blk B) : Prop := M * Jk k = Jk k * M

/-- The reciprocity element `A ⊗ 1 + B ⊗ m_κ = [[P, -κR],[R, P]]`. -/
def rec (k : B) (P R : B) : Blk B := ⟨P, -(k * R), R, P⟩

/-- `P ∈ so(g)`: `P^T g + g P = 0`. -/
def So (g P : B) : Prop := τ P * g + g * P = 0

/-- `R ∈ Sym_g`: `(gR)^T = gR`, i.e. `R^T g = g R` (for `g^T = g`). -/
def Sym (g R : B) : Prop := τ R * g = g * R

end Born
