/-
  SUSY8VertexStrip.lean

  Pure Lean 4 (v4.36.0 core, zero external imports, zero sorry, standard axioms only)
  formalization of the exact algebraic core established for Conjecture 5.1 of
  Hagendorf & Liénardy (2020), arXiv:1911.03348:
    1. Boundary K-matrix reflection identities (t = pi/6, mu_2 = 0):
         K(1, k1, k3) + K(1, -k1, -k3) = 2 I,
         K(k0, k1, k3) * K(k0, -k1, -k3) = (k0^2 - k1^2 - k3^2) I.
    2. Exact singlet fusion reduction identity (L -> L-2 step):
         R_{02}(a',b',c',d') R_{01}(a,b,c,d) (v ⊗ |s>) = (a*b' - c*c') (v ⊗ |s>),
       and (a*b' - c*c') = (a+b)*(a'+b') under the SUSY crossing relation.
    3. Exact L=1 transfer matrix scattering & bqKZ eigenvalue theorem.
    4. Exact L=2 double-row transfer matrix scattering factorization via YBE:
         tr_0(K0+ R02(p) R01(2) K0- (a0 P01) R02(m))
           = a0 * Rcheck_{12}(m) * Kt_2^+ * Rcheck_{12}(p) * K_1^-,
       and the exact bqKZ-to-eigenvalue theorem for L=2.
-/

class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

def eqB : Bool → Bool → Bool
  | false, false => true
  | true,  true  => true
  | _,     _     => false

def andB : Bool → Bool → Bool
  | true, true => true
  | _,    _    => false

def condB {α : Type} : Bool → α → α → α
  | true,  x, _ => x
  | false, _, y => y

section RingLemmas
variable {R : Type} [CR : CommRing R]

local infixl:65 " +ᵣ " => CommRing.add
local prefix:75 "-ᵣ" => CommRing.neg
local infixl:70 " *ᵣ " => CommRing.mul
local notation "zR" => CommRing.zero (R := R)
local notation "oR" => CommRing.one (R := R)

def subR (a b : R) : R := a +ᵣ (-ᵣ b)
local infixl:65 " -ᵣ " => subR

theorem add_zeroR (a : R) : a +ᵣ zR = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem add_neg_cancelR (a : R) : a +ᵣ (-ᵣ a) = zR := by
  rw [CommRing.add_comm, CommRing.neg_add_cancel]

theorem mul_oneR (a : R) : a *ᵣ oR = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distribR (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancelR {a b c : R} (h : a +ᵣ b = a +ᵣ c) : b = c := by
  have h1 : (-ᵣ a) +ᵣ (a +ᵣ b) = (-ᵣ a) +ᵣ (a +ᵣ c) := congrArg (CommRing.add (-ᵣ a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.neg_add_cancel,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem add_left_commR (x y z : R) : x +ᵣ (y +ᵣ z) = y +ᵣ (x +ᵣ z) := by
  rw [← CommRing.add_assoc, CommRing.add_comm x y, CommRing.add_assoc]

theorem zero_mulR (a : R) : zR *ᵣ a = zR := by
  have h : zR *ᵣ a +ᵣ zR *ᵣ a = zR *ᵣ a +ᵣ zR := by
    rw [← right_distribR, CommRing.zero_add, add_zeroR]
  exact add_left_cancelR h

theorem mul_zeroR (a : R) : a *ᵣ zR = zR := by
  rw [CommRing.mul_comm, zero_mulR]

theorem neg_mulR (a b : R) : (-ᵣ a) *ᵣ b = -ᵣ (a *ᵣ b) := by
  have h : (a *ᵣ b) +ᵣ ((-ᵣ a) *ᵣ b) = (a *ᵣ b) +ᵣ (-ᵣ (a *ᵣ b)) := by
    rw [← right_distribR, add_neg_cancelR, zero_mulR, add_neg_cancelR]
  exact add_left_cancelR h

theorem mul_negR (a b : R) : a *ᵣ (-ᵣ b) = -ᵣ (a *ᵣ b) := by
  rw [CommRing.mul_comm, neg_mulR, CommRing.mul_comm]

theorem neg_negR (a : R) : -ᵣ (-ᵣ a) = a := by
  have h : (-ᵣ a) +ᵣ (-ᵣ (-ᵣ a)) = (-ᵣ a) +ᵣ a := by
    rw [add_neg_cancelR, CommRing.neg_add_cancel]
  exact add_left_cancelR h

theorem neg_zeroR : -ᵣ (zR : R) = zR := by
  have h : (zR : R) +ᵣ (-ᵣ zR) = zR +ᵣ zR := by
    rw [add_neg_cancelR, CommRing.zero_add]
  exact add_left_cancelR h

theorem neg_addR (a b : R) : -ᵣ (a +ᵣ b) = (-ᵣ a) +ᵣ (-ᵣ b) := by
  have h : (a +ᵣ b) +ᵣ (-ᵣ (a +ᵣ b)) = (a +ᵣ b) +ᵣ ((-ᵣ a) +ᵣ (-ᵣ b)) := by
    rw [add_neg_cancelR, CommRing.add_assoc, ← CommRing.add_assoc b (-ᵣ a) (-ᵣ b),
        CommRing.add_comm b (-ᵣ a), CommRing.add_assoc (-ᵣ a) b (-ᵣ b),
        add_neg_cancelR, add_zeroR, add_neg_cancelR]
  exact add_left_cancelR h

theorem sub_eq_add_neg (a b : R) : a -ᵣ b = a +ᵣ (-ᵣ b) := rfl

-- Sums over 1, 2, 3 qubits indexed by Bool
def sumB (f : Bool → R) : R := f false +ᵣ f true
def sumB2 (f : Bool × Bool → R) : R := sumB (fun a => sumB (fun b => f (a, b)))
def sumB3 (f : Bool × Bool × Bool → R) : R := sumB (fun a => sumB (fun b => sumB (fun c => f (a, b, c))))

theorem sumB_add (f g : Bool → R) :
    sumB (fun x => f x +ᵣ g x) = sumB f +ᵣ sumB g := by
  simp only [sumB, CommRing.add_assoc]
  apply congrArg (CommRing.add (f false))
  rw [add_left_commR (g false) (f true) (g true)]

theorem sumB_comm (f : Bool → Bool → R) :
    sumB (fun x => sumB (fun y => f x y)) = sumB (fun y => sumB (fun x => f x y)) := by
  simp only [sumB, CommRing.add_assoc]
  apply congrArg (CommRing.add (f false false))
  rw [add_left_commR (f false true) (f true false) (f true true)]

theorem sumB_mul_left (c : R) (f : Bool → R) :
    sumB (fun x => c *ᵣ f x) = c *ᵣ sumB f := by
  simp only [sumB, CommRing.left_distrib]

theorem sumB_sumB2_comm (g : Bool → Bool × Bool → R) :
    sumB (fun a => sumB2 (fun bc => g a bc)) = sumB2 (fun bc => sumB (fun a => g a bc)) := by
  simp only [sumB2]
  rw [sumB_comm (fun a b => sumB (fun c => g a (b, c)))]
  congr 1; funext b
  exact sumB_comm (fun a c => g a (b, c))

theorem sumB2_comm (f : Bool × Bool → Bool × Bool → R) :
    sumB2 (fun x => sumB2 (fun y => f x y)) = sumB2 (fun y => sumB2 (fun x => f x y)) := by
  simp only [sumB2]
  have h1 : (fun x0 => sumB (fun x1 => sumB2 (fun y => f (x0, x1) y))) =
            (fun x0 => sumB2 (fun y => sumB (fun x1 => f (x0, x1) y))) := by
    funext x0; exact sumB_sumB2_comm (fun x1 y => f (x0, x1) y)
  change sumB (fun x0 => sumB (fun x1 => sumB2 (fun y => f (x0, x1) y))) =
         sumB2 (fun y => sumB (fun x0 => sumB (fun x1 => f (x0, x1) y)))
  rw [h1, sumB_sumB2_comm (fun x0 y => sumB (fun x1 => f (x0, x1) y))]

theorem sumB_sumB3_comm (g : Bool → Bool × Bool × Bool → R) :
    sumB (fun a => sumB3 (fun bcd => g a bcd)) = sumB3 (fun bcd => sumB (fun a => g a bcd)) := by
  simp only [sumB3]
  rw [sumB_comm (fun a b => sumB (fun c => sumB (fun d => g a (b, c, d))))]
  congr 1; funext b
  rw [sumB_comm (fun a c => sumB (fun d => g a (b, c, d)))]
  congr 1; funext c
  exact sumB_comm (fun a d => g a (b, c, d))

theorem sumB3_comm (f : Bool × Bool × Bool → Bool × Bool × Bool → R) :
    sumB3 (fun x => sumB3 (fun y => f x y)) = sumB3 (fun y => sumB3 (fun x => f x y)) := by
  change sumB (fun x0 => sumB (fun x1 => sumB (fun x2 => sumB3 (fun y => f (x0, x1, x2) y)))) =
         sumB3 (fun y => sumB (fun x0 => sumB (fun x1 => sumB (fun x2 => f (x0, x1, x2) y))))
  have h2 : (fun x0 => sumB (fun x1 => sumB (fun x2 => sumB3 (fun y => f (x0, x1, x2) y)))) =
            (fun x0 => sumB (fun x1 => sumB3 (fun y => sumB (fun x2 => f (x0, x1, x2) y)))) := by
    funext x0; congr 1; funext x1; exact sumB_sumB3_comm (fun x2 y => f (x0, x1, x2) y)
  rw [h2]
  have h1 : (fun x0 => sumB (fun x1 => sumB3 (fun y => sumB (fun x2 => f (x0, x1, x2) y)))) =
            (fun x0 => sumB3 (fun y => sumB (fun x1 => sumB (fun x2 => f (x0, x1, x2) y)))) := by
    funext x0; exact sumB_sumB3_comm (fun x1 y => sumB (fun x2 => f (x0, x1, x2) y))
  rw [h1, sumB_sumB3_comm (fun x0 y => sumB (fun x1 => sumB (fun x2 => f (x0, x1, x2) y)))]

-- =========================================================================
-- 1. Qubit Matrix Algebra (Mat1, Mat2Q, Mat3Q) via Bool Indexing
-- =========================================================================

abbrev Vec1 (R : Type) := Bool → R
abbrev Mat1 (R : Type) := Bool → Bool → R
abbrev Vec2Q (R : Type) := Bool × Bool → R
abbrev Mat2Q (R : Type) := Bool × Bool → Bool × Bool → R
abbrev Vec3Q (R : Type) := Bool × Bool × Bool → R
abbrev Mat3Q (R : Type) := Bool × Bool × Bool → Bool × Bool × Bool → R

def Mat1.id : Mat1 R := fun i j => condB (eqB i j) oR zR
def Mat1.add (A B : Mat1 R) : Mat1 R := fun i j => A i j +ᵣ B i j
def Mat1.smul (c : R) (A : Mat1 R) : Mat1 R := fun i j => c *ᵣ A i j
def Mat1.mul (A B : Mat1 R) : Mat1 R := fun i j => sumB (fun k => A i k *ᵣ B k j)
def Mat1.mulVec (A : Mat1 R) (v : Vec1 R) : Vec1 R := fun i => sumB (fun k => A i k *ᵣ v k)
def Vec1.smul (c : R) (v : Vec1 R) : Vec1 R := fun i => c *ᵣ v i

def Mat2Q.id : Mat2Q R := fun i j => condB (andB (eqB i.1 j.1) (eqB i.2 j.2)) oR zR
def Mat2Q.smul (c : R) (A : Mat2Q R) : Mat2Q R := fun i j => c *ᵣ A i j
def Mat2Q.mul (A B : Mat2Q R) : Mat2Q R := fun i j => sumB2 (fun k => A i k *ᵣ B k j)
def Mat2Q.mulVec (A : Mat2Q R) (v : Vec2Q R) : Vec2Q R := fun i => sumB2 (fun k => A i k *ᵣ v k)
def Vec2Q.smul (c : R) (v : Vec2Q R) : Vec2Q R := fun i => c *ᵣ v i

theorem Vec2Q.smul_smul (a b : R) (v : Vec2Q R) :
    Vec2Q.smul a (Vec2Q.smul b v) = Vec2Q.smul (a *ᵣ b) v := by
  funext i; simp only [Vec2Q.smul, CommRing.mul_assoc]

def Mat3Q.smul (c : R) (A : Mat3Q R) : Mat3Q R := fun i j => c *ᵣ A i j
def Mat3Q.mul (A B : Mat3Q R) : Mat3Q R := fun i j => sumB3 (fun k => A i k *ᵣ B k j)
def Mat3Q.mulVec (A : Mat3Q R) (v : Vec3Q R) : Vec3Q R := fun i => sumB3 (fun k => A i k *ᵣ v k)
def Vec3Q.smul (c : R) (v : Vec3Q R) : Vec3Q R := fun i => c *ᵣ v i

theorem Mat1.mulVec_assoc (A B : Mat1 R) (v : Vec1 R) :
    Mat1.mulVec (Mat1.mul A B) v = Mat1.mulVec A (Mat1.mulVec B v) := by
  funext i
  simp only [Mat1.mulVec, Mat1.mul]
  have h1 : (fun k => sumB (fun m => A i m *ᵣ B m k) *ᵣ v k) =
            (fun k => sumB (fun m => A i m *ᵣ (B m k *ᵣ v k))) := by
    funext k; simp only [sumB, right_distribR, CommRing.mul_assoc]
  change sumB (fun k => sumB (fun m => A i m *ᵣ B m k) *ᵣ v k) = _
  rw [h1, sumB_comm]
  congr 1; funext m; rw [sumB_mul_left]

theorem Mat1.mulVec_smul (A : Mat1 R) (c : R) (v : Vec1 R) :
    Mat1.mulVec A (Vec1.smul c v) = Vec1.smul c (Mat1.mulVec A v) := by
  funext i
  simp only [Mat1.mulVec, Vec1.smul, ← sumB_mul_left]
  congr 1; funext k
  rw [← CommRing.mul_assoc, CommRing.mul_comm (A i k) c, CommRing.mul_assoc]

theorem Mat1.smul_mulVec (c : R) (A : Mat1 R) (v : Vec1 R) :
    Mat1.mulVec (Mat1.smul c A) v = Vec1.smul c (Mat1.mulVec A v) := by
  funext i
  simp only [Mat1.mulVec, Mat1.smul, Vec1.smul, ← sumB_mul_left]
  congr 1; funext k; rw [CommRing.mul_assoc]

theorem Mat2Q.mulVec_assoc (A B : Mat2Q R) (v : Vec2Q R) :
    Mat2Q.mulVec (Mat2Q.mul A B) v = Mat2Q.mulVec A (Mat2Q.mulVec B v) := by
  funext i
  simp only [Mat2Q.mulVec, Mat2Q.mul]
  have h1 : (fun k => sumB2 (fun m => A i m *ᵣ B m k) *ᵣ v k) =
            (fun k => sumB2 (fun m => A i m *ᵣ (B m k *ᵣ v k))) := by
    funext k; simp only [sumB2, sumB, right_distribR, CommRing.mul_assoc]
  change sumB2 (fun k => sumB2 (fun m => A i m *ᵣ B m k) *ᵣ v k) = _
  rw [h1, sumB2_comm]
  congr 1; funext m; simp only [sumB2, sumB, CommRing.left_distrib]

theorem Mat2Q.mulVec_smul (A : Mat2Q R) (c : R) (v : Vec2Q R) :
    Mat2Q.mulVec A (Vec2Q.smul c v) = Vec2Q.smul c (Mat2Q.mulVec A v) := by
  funext i
  simp only [Mat2Q.mulVec, Vec2Q.smul, sumB2, sumB, CommRing.left_distrib]
  have hterm : ∀ x y : R, x *ᵣ (c *ᵣ y) = c *ᵣ (x *ᵣ y) := fun x y => by
    rw [← CommRing.mul_assoc, CommRing.mul_comm x c, CommRing.mul_assoc]
  simp only [hterm]

theorem Mat2Q.smul_mulVec (c : R) (A : Mat2Q R) (v : Vec2Q R) :
    Mat2Q.mulVec (Mat2Q.smul c A) v = Vec2Q.smul c (Mat2Q.mulVec A v) := by
  funext i
  simp only [Mat2Q.mulVec, Mat2Q.smul, Vec2Q.smul, sumB2, sumB, CommRing.left_distrib, CommRing.mul_assoc]

theorem Mat2Q.mul_assoc (A B C : Mat2Q R) :
    Mat2Q.mul (Mat2Q.mul A B) C = Mat2Q.mul A (Mat2Q.mul B C) := by
  funext i j
  simp only [Mat2Q.mul]
  have h1 : (fun k => sumB2 (fun m => A i m *ᵣ B m k) *ᵣ C k j) =
            (fun k => sumB2 (fun m => A i m *ᵣ (B m k *ᵣ C k j))) := by
    funext k; simp only [sumB2, sumB, right_distribR, CommRing.mul_assoc]
  rw [h1, sumB2_comm]
  congr 1; funext m; simp only [sumB2, sumB, CommRing.left_distrib]

theorem Mat2Q.smul_mul (c : R) (A B : Mat2Q R) :
    Mat2Q.mul (Mat2Q.smul c A) B = Mat2Q.smul c (Mat2Q.mul A B) := by
  funext i j
  simp only [Mat2Q.mul, Mat2Q.smul, sumB2, sumB, CommRing.left_distrib, CommRing.mul_assoc]

theorem Mat2Q.mul_id (A : Mat2Q R) : Mat2Q.mul A Mat2Q.id = A := by
  funext ⟨i0, i1⟩ ⟨j0, j1⟩
  cases i0 <;> cases i1 <;> cases j0 <;> cases j1 <;>
    simp [Mat2Q.mul, Mat2Q.id, sumB2, sumB, condB, eqB, andB, mul_zeroR, add_zeroR, CommRing.zero_add, mul_oneR]

theorem Mat2Q.id_mul (A : Mat2Q R) : Mat2Q.mul Mat2Q.id A = A := by
  funext ⟨i0, i1⟩ ⟨j0, j1⟩
  cases i0 <;> cases i1 <;> cases j0 <;> cases j1 <;>
    simp [Mat2Q.mul, Mat2Q.id, sumB2, sumB, condB, eqB, andB, zero_mulR, add_zeroR, CommRing.zero_add, CommRing.one_mul]

theorem Mat3Q.mul_assoc (A B C : Mat3Q R) :
    Mat3Q.mul (Mat3Q.mul A B) C = Mat3Q.mul A (Mat3Q.mul B C) := by
  funext i j
  simp only [Mat3Q.mul]
  have h1 : (fun k => sumB3 (fun m => A i m *ᵣ B m k) *ᵣ C k j) =
            (fun k => sumB3 (fun m => A i m *ᵣ (B m k *ᵣ C k j))) := by
    funext k; simp only [sumB3, sumB, right_distribR, CommRing.mul_assoc]
  rw [h1, sumB3_comm]
  congr 1; funext m; simp only [sumB3, sumB, CommRing.left_distrib]

theorem Mat3Q.smul_mul (c : R) (A B : Mat3Q R) :
    Mat3Q.mul (Mat3Q.smul c A) B = Mat3Q.smul c (Mat3Q.mul A B) := by
  funext i j
  simp only [Mat3Q.mul, Mat3Q.smul, sumB3, sumB, CommRing.left_distrib, CommRing.mul_assoc]

theorem Mat3Q.mul_smul (A : Mat3Q R) (c : R) (B : Mat3Q R) :
    Mat3Q.mul A (Mat3Q.smul c B) = Mat3Q.smul c (Mat3Q.mul A B) := by
  funext i j
  have hterm : ∀ x y : R, x *ᵣ (c *ᵣ y) = c *ᵣ (x *ᵣ y) := fun x y => by
    rw [← CommRing.mul_assoc, CommRing.mul_comm x c, CommRing.mul_assoc]
  simp only [Mat3Q.mul, Mat3Q.smul, sumB3, sumB, CommRing.left_distrib, hterm]

-- =========================================================================
-- 2. Boundary K-Matrix Reflection Identities (Theorem 1)
-- =========================================================================

/-- Symmetric boundary K-matrix at t = pi/6 (mu_2 = 0):
    K(k0, k1, k3) = k0*I + k1*sigma_1 + k3*sigma_3. -/
def KMat (k0 k1 k3 : R) : Mat1 R
  | false, false => k0 +ᵣ k3
  | false, true  => k1
  | true,  false => k1
  | true,  true  => k0 -ᵣ k3

theorem K_reflection_sum (k1 k3 : R) :
    Mat1.add (KMat (oR : R) k1 k3) (KMat oR (-ᵣ k1) (-ᵣ k3)) = Mat1.smul (oR +ᵣ oR) Mat1.id := by
  funext i j
  cases i <;> cases j
  · simp only [Mat1.add, KMat, Mat1.smul, Mat1.id, condB, eqB]
    rw [mul_oneR, CommRing.add_assoc oR k3 (oR +ᵣ (-ᵣ k3)),
        ← CommRing.add_assoc k3 oR (-ᵣ k3), CommRing.add_comm k3 oR,
        CommRing.add_assoc oR k3 (-ᵣ k3), add_neg_cancelR, add_zeroR]
  · simp only [Mat1.add, KMat, Mat1.smul, Mat1.id, condB, eqB, add_neg_cancelR, mul_zeroR]
  · simp only [Mat1.add, KMat, Mat1.smul, Mat1.id, condB, eqB, add_neg_cancelR, mul_zeroR]
  · simp only [Mat1.add, KMat, Mat1.smul, Mat1.id, condB, eqB, sub_eq_add_neg, neg_negR]
    rw [mul_oneR, CommRing.add_assoc oR (-ᵣ k3) (oR +ᵣ k3),
        ← CommRing.add_assoc (-ᵣ k3) oR k3, CommRing.add_comm (-ᵣ k3) oR,
        CommRing.add_assoc oR (-ᵣ k3) k3, CommRing.neg_add_cancel, add_zeroR]

theorem K_reflection_prod (k0 k1 k3 : R) :
    Mat1.mul (KMat k0 k1 k3) (KMat k0 (-ᵣ k1) (-ᵣ k3)) =
      Mat1.smul (k0 *ᵣ k0 -ᵣ k1 *ᵣ k1 -ᵣ k3 *ᵣ k3) Mat1.id := by
  have hdiag1 : (k0 +ᵣ k3) *ᵣ (k0 -ᵣ k3) +ᵣ k1 *ᵣ (-ᵣ k1) = k0 *ᵣ k0 -ᵣ k1 *ᵣ k1 -ᵣ k3 *ᵣ k3 := by
    simp only [sub_eq_add_neg, CommRing.left_distrib, right_distribR, mul_negR, neg_addR]
    rw [CommRing.mul_comm k3 k0, CommRing.add_assoc (k0 *ᵣ k0) (k0 *ᵣ k3),
        ← CommRing.add_assoc (k0 *ᵣ k3) (-ᵣ (k0 *ᵣ k3)), add_neg_cancelR, CommRing.zero_add,
        CommRing.add_assoc (k0 *ᵣ k0) (-ᵣ (k3 *ᵣ k3)) (-ᵣ (k1 *ᵣ k1)),
        CommRing.add_comm (-ᵣ (k3 *ᵣ k3)) (-ᵣ (k1 *ᵣ k1)), ← CommRing.add_assoc]
  have hdiag2 : k1 *ᵣ (-ᵣ k1) +ᵣ (k0 -ᵣ k3) *ᵣ (k0 +ᵣ k3) = k0 *ᵣ k0 -ᵣ k1 *ᵣ k1 -ᵣ k3 *ᵣ k3 := by
    rw [CommRing.add_comm (k1 *ᵣ (-ᵣ k1)), CommRing.mul_comm (k0 -ᵣ k3) (k0 +ᵣ k3)]
    exact hdiag1
  funext i j
  cases i <;> cases j <;> simp only [Mat1.mul, sumB, KMat, Mat1.smul, Mat1.id, condB, eqB]
  · rw [mul_oneR]; exact hdiag1
  · simp only [sub_eq_add_neg, neg_negR, mul_zeroR, mul_negR]
    rw [CommRing.mul_comm k1 (k0 +ᵣ k3), CommRing.neg_add_cancel]
  · simp only [sub_eq_add_neg, mul_zeroR, mul_negR]
    rw [CommRing.mul_comm k1 (k0 +ᵣ (-ᵣ k3)), add_neg_cancelR]
  · rw [mul_oneR]; simp only [sub_eq_add_neg, neg_negR] at hdiag2 ⊢; exact hdiag2

-- =========================================================================
-- 3. Eight-Vertex R-Matrix, Permutation P2, Embeddings, and Partial Trace
-- =========================================================================

def RMat (a b c d : R) : Mat2Q R
  | (false, false), (false, false) => a
  | (false, false), (true,  true)  => d
  | (false, true),  (false, true)  => b
  | (false, true),  (true,  false) => c
  | (true,  false), (false, true)  => c
  | (true,  false), (true,  false) => b
  | (true,  true),  (false, false) => d
  | (true,  true),  (true,  true)  => a
  | _, _ => zR

def P2 : Mat2Q R := fun i j => condB (andB (eqB i.1 j.2) (eqB i.2 j.1)) oR zR

def RCheck (a b c d : R) : Mat2Q R := Mat2Q.mul P2 (RMat a b c d)

def kron11 (A B : Mat1 R) : Mat2Q R := fun i j => A i.1 j.1 *ᵣ B i.2 j.2

def partialTrace0_2 (M : Mat2Q R) : Mat1 R :=
  fun i j => M (false, i) (false, j) +ᵣ M (true, i) (true, j)

def embed1_0 (M : Mat1 R) : Mat3Q R :=
  fun i j => condB (andB (eqB i.2.1 j.2.1) (eqB i.2.2 j.2.2)) (M i.1 j.1) zR

def embed1_1 (M : Mat1 R) : Mat3Q R :=
  fun i j => condB (andB (eqB i.1 j.1) (eqB i.2.2 j.2.2)) (M i.2.1 j.2.1) zR

def embed2_01 (M : Mat2Q R) : Mat3Q R :=
  fun i j => condB (eqB i.2.2 j.2.2) (M (i.1, i.2.1) (j.1, j.2.1)) zR

def embed2_02 (M : Mat2Q R) : Mat3Q R :=
  fun i j => condB (eqB i.2.1 j.2.1) (M (i.1, i.2.2) (j.1, j.2.2)) zR

def embed2_12 (M : Mat2Q R) : Mat3Q R :=
  fun i j => condB (eqB i.1 j.1) (M (i.2.1, i.2.2) (j.2.1, j.2.2)) zR

def partialTrace0_3 (M : Mat3Q R) : Mat2Q R :=
  fun i j => M (false, i.1, i.2) (false, j.1, j.2) +ᵣ M (true, i.1, i.2) (true, j.1, j.2)

theorem partialTrace0_3_smul (c : R) (M : Mat3Q R) :
    partialTrace0_3 (Mat3Q.smul c M) = Mat2Q.smul c (partialTrace0_3 M) := by
  funext i j
  simp only [partialTrace0_3, Mat3Q.smul, Mat2Q.smul, CommRing.left_distrib]

def kronVec12 (u : Vec1 R) (v : Vec2Q R) : Vec3Q R :=
  fun i => u i.1 *ᵣ v (i.2.1, i.2.2)

def singlet : Vec2Q R
  | (false, true) => oR
  | (true, false) => -ᵣ oR
  | _ => zR

-- =========================================================================
-- 4. Theorem 2: Exact Singlet Fusion Identity (L -> L-2 step)
-- =========================================================================

theorem singlet_fusion_step
    (a b c d ap bp cp dp : R) (v : Vec1 R)
    (h1 : a *ᵣ cp = c *ᵣ bp)
    (h2 : d *ᵣ ap = b *ᵣ dp)
    (h3 : (a *ᵣ bp) -ᵣ (c *ᵣ cp) = (b *ᵣ ap) -ᵣ (d *ᵣ dp)) :
    Mat3Q.mulVec (Mat3Q.mul (embed2_02 (RMat ap bp cp dp)) (embed2_01 (RMat a b c d)))
      (kronVec12 v singlet) =
    Vec3Q.smul ((a *ᵣ bp) -ᵣ (c *ᵣ cp)) (kronVec12 v singlet) := by
  funext ⟨i0, i1, i2⟩
  cases i0 <;> cases i1 <;> cases i2
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [CommRing.mul_comm dp b, CommRing.mul_comm ap d, h2, add_neg_cancelR]
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [CommRing.mul_comm bp a, CommRing.mul_comm cp c, sub_eq_add_neg, right_distribR, neg_mulR]
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [h3, sub_eq_add_neg, right_distribR, neg_mulR, neg_addR, neg_negR,
        CommRing.mul_comm ap b, CommRing.mul_comm dp d, CommRing.add_comm]
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [CommRing.mul_comm bp c, CommRing.mul_comm cp a, ← h1, add_neg_cancelR]
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [CommRing.mul_comm cp a, CommRing.mul_comm bp c, h1, add_neg_cancelR]
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [h3, sub_eq_add_neg, right_distribR, neg_mulR, CommRing.mul_comm ap b, CommRing.mul_comm dp d]
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [sub_eq_add_neg, right_distribR, neg_mulR, neg_addR, neg_negR,
        CommRing.mul_comm bp a, CommRing.mul_comm cp c, CommRing.add_comm]
  · simp only [Mat3Q.mulVec, Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, condB, eqB,
               RMat, kronVec12, singlet, Vec3Q.smul,
               mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, mul_negR, neg_zeroR]
    rw [CommRing.mul_comm ap d, CommRing.mul_comm dp b, h2, add_neg_cancelR]

theorem singlet_fusion_susy
    (a b c d ap bp cp dp : R) (v : Vec1 R)
    (h1 : a *ᵣ cp = c *ᵣ bp)
    (h2 : d *ᵣ ap = b *ᵣ dp)
    (h3 : (a *ᵣ bp) -ᵣ (c *ᵣ cp) = (b *ᵣ ap) -ᵣ (d *ᵣ dp))
    (hsusy : (a *ᵣ bp) -ᵣ (c *ᵣ cp) = (a +ᵣ b) *ᵣ (ap +ᵣ bp)) :
    Mat3Q.mulVec (Mat3Q.mul (embed2_02 (RMat ap bp cp dp)) (embed2_01 (RMat a b c d)))
      (kronVec12 v singlet) =
    Vec3Q.smul ((a +ᵣ b) *ᵣ (ap +ᵣ bp)) (kronVec12 v singlet) := by
  rw [← hsusy]
  exact singlet_fusion_step a b c d ap bp cp dp v h1 h2 h3

-- =========================================================================
-- 5. Theorem 3: Exact L=1 Transfer Matrix Scattering & bqKZ Eigenstate
-- =========================================================================

theorem T1_scattering_eigenstate
    (Kp Km : Mat1 R) (R2 : Mat2Q R) (cK lam0 : R) (phi : Vec1 R)
    (h_Kt : partialTrace0_2 (Mat2Q.mul (kron11 Kp Mat1.id) (Mat2Q.mul P2 R2)) = Mat1.smul cK Km)
    (h_eig : Mat1.mulVec Km phi = Vec1.smul lam0 phi) :
    Mat1.mulVec (Mat1.mul (partialTrace0_2 (Mat2Q.mul (kron11 Kp Mat1.id) (Mat2Q.mul P2 R2))) Km) phi
      = Vec1.smul (cK *ᵣ (lam0 *ᵣ lam0)) phi := by
  rw [h_Kt, Mat1.mulVec_assoc, h_eig, Mat1.smul_mulVec, Mat1.mulVec_smul, h_eig]
  funext i
  simp only [Vec1.smul, CommRing.mul_assoc]

-- =========================================================================
-- 6. Theorem 4: Exact L=2 Scattering Factorization & bqKZ-to-Eigenvalue
-- =========================================================================

theorem P2_mul_P2 : Mat2Q.mul (P2 : Mat2Q R) P2 = Mat2Q.id := by
  funext ⟨i0, i1⟩ ⟨j0, j1⟩
  cases i0 <;> cases i1 <;> cases j0 <;> cases j1 <;>
    simp [Mat2Q.mul, Mat2Q.id, P2, sumB2, sumB, condB, eqB, andB,
          mul_zeroR, add_zeroR, CommRing.zero_add, mul_oneR]

theorem P2_RMat_P2 (a b c d : R) :
    Mat2Q.mul P2 (Mat2Q.mul (RMat a b c d) P2) = RMat a b c d := by
  funext ⟨i0, i1⟩ ⟨j0, j1⟩
  cases i0 <;> cases i1 <;> cases j0 <;> cases j1 <;>
    simp [Mat2Q.mul, sumB2, sumB, P2, RMat, condB, eqB, andB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, CommRing.one_mul]

theorem P2_kron11_P2 (A B : Mat1 R) :
    Mat2Q.mul P2 (Mat2Q.mul (kron11 A B) P2) = kron11 B A := by
  funext ⟨i0, i1⟩ ⟨j0, j1⟩
  cases i0 <;> cases i1 <;> cases j0 <;> cases j1 <;>
    simp [Mat2Q.mul, sumB2, sumB, P2, kron11, condB, eqB, andB,
          mul_zeroR, add_zeroR, CommRing.zero_add, mul_oneR, CommRing.mul_comm]

theorem embed2_01_smul (c : R) (M : Mat2Q R) :
    embed2_01 (Mat2Q.smul c M) = Mat3Q.smul c (embed2_01 M) := by
  funext ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩
  cases i2 <;> cases j2 <;> simp [embed2_01, Mat2Q.smul, Mat3Q.smul, condB, eqB, mul_zeroR]

theorem embed2_01_mul (A B : Mat2Q R) :
    Mat3Q.mul (embed2_01 A) (embed2_01 B) = embed2_01 (Mat2Q.mul A B) := by
  funext ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩
  cases i2 <;> cases j2 <;>
    simp [Mat3Q.mul, Mat2Q.mul, embed2_01, sumB3, sumB2, sumB, condB, eqB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add]

theorem embed1_0_mul_embed2_01_P2 (K : Mat1 R) :
    Mat3Q.mul (embed1_0 K) (embed2_01 P2) = Mat3Q.mul (embed2_01 P2) (embed1_1 K) := by
  funext ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩
  cases i0 <;> cases i1 <;> cases i2 <;> cases j0 <;> cases j1 <;> cases j2 <;>
    simp [Mat3Q.mul, sumB3, sumB, embed1_0, embed1_1, embed2_01, P2, condB, eqB, andB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, CommRing.one_mul]

theorem embed1_1_comm_embed2_02 (K : Mat1 R) (M : Mat2Q R) :
    Mat3Q.mul (embed1_1 K) (embed2_02 M) = Mat3Q.mul (embed2_02 M) (embed1_1 K) := by
  funext ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩
  cases i0 <;> cases i1 <;> cases i2 <;> cases j0 <;> cases j1 <;> cases j2 <;>
    simp [Mat3Q.mul, sumB3, sumB, embed1_1, embed2_02, condB, eqB, andB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, CommRing.mul_comm]

theorem embed1_0_comm_embed2_12 (K : Mat1 R) (M : Mat2Q R) :
    Mat3Q.mul (embed1_0 K) (embed2_12 M) = Mat3Q.mul (embed2_12 M) (embed1_0 K) := by
  funext ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩
  cases i0 <;> cases i1 <;> cases i2 <;> cases j0 <;> cases j1 <;> cases j2 <;>
    simp [Mat3Q.mul, sumB3, sumB, embed1_0, embed2_12, condB, eqB, andB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, CommRing.mul_comm]

theorem embed2_02_mul_embed2_01_P2 (M : Mat2Q R) :
    Mat3Q.mul (embed2_02 M) (embed2_01 P2) = Mat3Q.mul (embed2_01 P2) (embed2_12 M) := by
  funext ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩
  cases i0 <;> cases i1 <;> cases i2 <;> cases j0 <;> cases j1 <;> cases j2 <;>
    simp [Mat3Q.mul, sumB3, sumB, embed2_02, embed2_01, embed2_12, P2, condB, eqB, andB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, CommRing.one_mul]

theorem embed2_01_P2_mul_embed2_02 (M : Mat2Q R) :
    Mat3Q.mul (embed2_01 P2) (embed2_02 M) = Mat3Q.mul (embed2_12 M) (embed2_01 P2) := by
  funext ⟨i0, i1, i2⟩ ⟨j0, j1, j2⟩
  cases i0 <;> cases i1 <;> cases i2 <;> cases j0 <;> cases j1 <;> cases j2 <;>
    simp [Mat3Q.mul, sumB3, sumB, embed2_01, embed2_02, embed2_12, P2, condB, eqB, andB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, CommRing.one_mul]

theorem partialTrace0_3_mul_embed1_1 (A : Mat3Q R) (K : Mat1 R) :
    partialTrace0_3 (Mat3Q.mul A (embed1_1 K)) =
      Mat2Q.mul (partialTrace0_3 A) (kron11 K Mat1.id) := by
  funext ⟨i1, i2⟩ ⟨j1, j2⟩
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
  · simp only [partialTrace0_3, Mat3Q.mul, Mat2Q.mul, embed1_1, kron11, Mat1.id,
               sumB3, sumB2, sumB, condB, eqB, andB,
               mul_zeroR, add_zeroR, CommRing.zero_add, mul_oneR, right_distribR, CommRing.add_assoc]
    apply congrArg (CommRing.add _)
    exact add_left_commR _ _ _

theorem sumB2_add (f g : Bool × Bool → R) :
    sumB2 (fun k => f k +ᵣ g k) = sumB2 f +ᵣ sumB2 g := by
  simp only [sumB2]
  have h1 : (fun a => sumB (fun b => f (a, b) +ᵣ g (a, b))) =
            (fun a => sumB (fun b => f (a, b)) +ᵣ sumB (fun b => g (a, b))) := by
    funext a; exact sumB_add _ _
  rw [h1, sumB_add]

theorem partialTrace0_3_mul_embed2_12 (A : Mat3Q R) (B : Mat2Q R) :
    partialTrace0_3 (Mat3Q.mul A (embed2_12 B)) =
      Mat2Q.mul (partialTrace0_3 A) B := by
  funext ⟨i1, i2⟩ ⟨j1, j2⟩
  have hL : partialTrace0_3 (Mat3Q.mul A (embed2_12 B)) (i1, i2) (j1, j2) =
            sumB2 (fun k => A (false, i1, i2) (false, k.1, k.2) *ᵣ B k (j1, j2)) +ᵣ
            sumB2 (fun k => A (true, i1, i2) (true, k.1, k.2) *ᵣ B k (j1, j2)) := by
    simp only [partialTrace0_3, Mat3Q.mul, embed2_12, sumB3, sumB2, sumB, condB, eqB,
               mul_zeroR, add_zeroR, CommRing.zero_add]
  have hR : Mat2Q.mul (partialTrace0_3 A) B (i1, i2) (j1, j2) =
            sumB2 (fun k => A (false, i1, i2) (false, k.1, k.2) *ᵣ B k (j1, j2) +ᵣ
                             A (true, i1, i2) (true, k.1, k.2) *ᵣ B k (j1, j2)) := by
    simp only [Mat2Q.mul, partialTrace0_3, sumB2, sumB, right_distribR]
  rw [hL, hR, sumB2_add]

theorem partialTrace0_3_embed2_12_left (B : Mat2Q R) (A : Mat3Q R) :
    partialTrace0_3 (Mat3Q.mul (embed2_12 B) A) =
      Mat2Q.mul B (partialTrace0_3 A) := by
  funext ⟨i1, i2⟩ ⟨j1, j2⟩
  have hL : partialTrace0_3 (Mat3Q.mul (embed2_12 B) A) (i1, i2) (j1, j2) =
            sumB2 (fun k => B (i1, i2) k *ᵣ A (false, k.1, k.2) (false, j1, j2)) +ᵣ
            sumB2 (fun k => B (i1, i2) k *ᵣ A (true, k.1, k.2) (true, j1, j2)) := by
    simp only [partialTrace0_3, Mat3Q.mul, embed2_12, sumB3, sumB2, sumB, condB, eqB,
               zero_mulR, add_zeroR, CommRing.zero_add]
  have hR : Mat2Q.mul B (partialTrace0_3 A) (i1, i2) (j1, j2) =
            sumB2 (fun k => B (i1, i2) k *ᵣ A (false, k.1, k.2) (false, j1, j2) +ᵣ
                             B (i1, i2) k *ᵣ A (true, k.1, k.2) (true, j1, j2)) := by
    simp only [Mat2Q.mul, partialTrace0_3, sumB2, sumB, CommRing.left_distrib]
  rw [hL, hR, sumB2_add]

theorem partialTrace0_3_Kp_P2_R10 (Kp : Mat1 R) (R10 : Mat2Q R) :
    partialTrace0_3 (Mat3Q.mul (embed1_0 Kp) (Mat3Q.mul (embed2_01 P2) (embed2_01 R10))) =
      kron11 (partialTrace0_2 (Mat2Q.mul (kron11 Kp Mat1.id) (Mat2Q.mul P2 R10))) Mat1.id := by
  funext ⟨i1, i2⟩ ⟨j1, j2⟩
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    simp [partialTrace0_3, partialTrace0_2, Mat3Q.mul, Mat2Q.mul, embed1_0, embed2_01,
          kron11, Mat1.id, P2, sumB3, sumB2, sumB, condB, eqB, andB,
          mul_zeroR, zero_mulR, add_zeroR, CommRing.zero_add, mul_oneR, CommRing.one_mul]

/-- Exact L=2 scattering factorization at u = u_1:
    T_2(u_1 | u_1, u_2) = a_0 * Rcheck_{12}(u_1 - u_2) * Kt_2^+(u_1) * Rcheck_{12}(u_1 + u_2) * K_1^-(u_1),
    derived purely from the Yang-Baxter equation on (1,0,2) and P R P = R. -/
theorem L2_scattering_factorization
    (Kp Km : Mat1 R) (a0 ap bp cp dp am bm cm dm : R) (R2 R10 : Mat2Q R)
    (hR10 : Mat2Q.mul R2 P2 = Mat2Q.mul P2 R10)
    (hYBE : Mat3Q.mul (embed2_12 (RMat ap bp cp dp))
              (Mat3Q.mul (embed2_01 R10) (embed2_02 (RMat am bm cm dm))) =
            Mat3Q.mul (embed2_02 (RMat am bm cm dm))
              (Mat3Q.mul (embed2_01 R10) (embed2_12 (RMat ap bp cp dp)))) :
    let Rp := RMat ap bp cp dp
    let Rm := RMat am bm cm dm
    let Kt := partialTrace0_2 (Mat2Q.mul (kron11 Kp Mat1.id) (Mat2Q.mul P2 R10))
    partialTrace0_3
      (Mat3Q.mul (embed1_0 Kp)
        (Mat3Q.mul (embed2_02 Rp)
          (Mat3Q.mul (embed2_01 R2)
            (Mat3Q.mul (embed1_0 Km)
              (Mat3Q.mul (embed2_01 (Mat2Q.smul a0 P2)) (embed2_02 Rm)))))) =
    Mat2Q.smul a0
      (Mat2Q.mul (RCheck am bm cm dm)
        (Mat2Q.mul (kron11 Mat1.id Kt)
          (Mat2Q.mul (RCheck ap bp cp dp) (kron11 Km Mat1.id)))) := by
  intro Rp Rm Kt
  -- Pull scalar a0 out of partialTrace0_3
  rw [embed2_01_smul, Mat3Q.smul_mul, Mat3Q.mul_smul, Mat3Q.mul_smul, Mat3Q.mul_smul, Mat3Q.mul_smul,
      partialTrace0_3_smul]
  apply congrArg (Mat2Q.smul a0)
  -- Move Km to the right out of partialTrace0_3
  rw [← Mat3Q.mul_assoc (embed1_0 Km) (embed2_01 P2) (embed2_02 Rm),
      embed1_0_mul_embed2_01_P2,
      Mat3Q.mul_assoc (embed2_01 P2) (embed1_1 Km) (embed2_02 Rm),
      embed1_1_comm_embed2_02,
      ← Mat3Q.mul_assoc (embed2_01 P2) (embed2_02 Rm) (embed1_1 Km),
      ← Mat3Q.mul_assoc (embed2_01 R2), ← Mat3Q.mul_assoc (embed2_02 Rp),
      ← Mat3Q.mul_assoc (embed1_0 Kp),
      partialTrace0_3_mul_embed1_1]
  simp only [← Mat2Q.mul_assoc]
  apply congrArg (fun M => Mat2Q.mul M (kron11 Km Mat1.id))
  simp only [Mat2Q.mul_assoc]
  -- Rewrite R2 * P2 = P2 * R10 inside embed2_01 and move P2 left past Rp
  rw [← Mat3Q.mul_assoc (embed2_01 R2) (embed2_01 P2) (embed2_02 Rm),
      embed2_01_mul, hR10, ← embed2_01_mul,
      Mat3Q.mul_assoc (embed2_01 P2) (embed2_01 R10) (embed2_02 Rm),
      ← Mat3Q.mul_assoc (embed2_02 Rp) (embed2_01 P2),
      embed2_02_mul_embed2_01_P2,
      Mat3Q.mul_assoc (embed2_01 P2) (embed2_12 Rp),
      hYBE,
      ← Mat3Q.mul_assoc (embed2_01 P2) (embed2_02 Rm),
      embed2_01_P2_mul_embed2_02,
      Mat3Q.mul_assoc (embed2_12 Rm) (embed2_01 P2),
      ← Mat3Q.mul_assoc (embed1_0 Kp) (embed2_12 Rm),
      embed1_0_comm_embed2_12,
      Mat3Q.mul_assoc (embed2_12 Rm) (embed1_0 Kp),
      ← Mat3Q.mul_assoc (embed2_01 P2) (embed2_01 R10) (embed2_12 Rp),
      ← Mat3Q.mul_assoc (embed1_0 Kp) (Mat3Q.mul (embed2_01 P2) (embed2_01 R10)) (embed2_12 Rp),
      ← Mat3Q.mul_assoc (embed2_12 Rm),
      partialTrace0_3_mul_embed2_12,
      partialTrace0_3_embed2_12_left,
      partialTrace0_3_Kp_P2_R10]
  -- Convert (Rm * kron11 Kt I) * Rp into RCheck_m * (kron11 I Kt * RCheck_p)
  have hP2R : Mat2Q.mul P2 Rm = Mat2Q.mul Rm P2 := by
    have h := P2_RMat_P2 am bm cm dm
    calc Mat2Q.mul P2 Rm
        = Mat2Q.mul P2 (Mat2Q.mul P2 (Mat2Q.mul Rm P2)) := by rw [h]
      _ = Mat2Q.mul (Mat2Q.mul P2 P2) (Mat2Q.mul Rm P2) := by rw [← Mat2Q.mul_assoc]
      _ = Mat2Q.mul Rm P2 := by rw [P2_mul_P2, Mat2Q.id_mul]
  rw [Mat2Q.mul_assoc]
  symm
  simp only [RCheck]
  rw [← P2_kron11_P2 Kt Mat1.id]
  simp only [Mat2Q.mul_assoc]
  rw [← Mat2Q.mul_assoc P2 P2 Rp, P2_mul_P2, Mat2Q.id_mul]
  rw [← Mat2Q.mul_assoc P2 Rm, hP2R, Mat2Q.mul_assoc Rm P2,
      ← Mat2Q.mul_assoc P2 P2, P2_mul_P2, Mat2Q.id_mul]

/-- Exact L=2 bqKZ-to-eigenvalue theorem:
    Any solution of the 4 bqKZ equations on V^2 is an eigenvector of T_2(u_1 | u_1, u_2)
    with eigenvalue a_0 * kappa_1 * kappa_2 * lam_1 * lam_2. -/
theorem bqKZ_implies_eigenstate_L2
    (T2 Rcheck_m Rcheck_p : Mat2Q R) (Km Kt : Mat1 R)
    (a0 kappa1 kappa2 lam1 lam2 : R)
    (psi12 psi_m12 psi_2m1 psi21 : Vec2Q R)
    (h_fac : T2 = Mat2Q.smul a0
               (Mat2Q.mul Rcheck_m (Mat2Q.mul (kron11 Mat1.id Kt)
                 (Mat2Q.mul Rcheck_p (kron11 Km Mat1.id)))))
    (h_bq1 : Mat2Q.mulVec (kron11 Km Mat1.id) psi12 = Vec2Q.smul kappa1 psi_m12)
    (h_bq2 : Mat2Q.mulVec Rcheck_p psi_m12 = Vec2Q.smul lam2 psi_2m1)
    (h_bq3 : Mat2Q.mulVec (kron11 Mat1.id Kt) psi_2m1 = Vec2Q.smul kappa2 psi21)
    (h_bq4 : Mat2Q.mulVec Rcheck_m psi21 = Vec2Q.smul lam1 psi12) :
    Mat2Q.mulVec T2 psi12 =
      Vec2Q.smul (a0 *ᵣ (lam1 *ᵣ (kappa2 *ᵣ (lam2 *ᵣ kappa1)))) psi12 := by
  rw [h_fac, Mat2Q.smul_mulVec,
      Mat2Q.mulVec_assoc, Mat2Q.mulVec_assoc, Mat2Q.mulVec_assoc,
      h_bq1, Mat2Q.mulVec_smul, Mat2Q.mulVec_smul, Mat2Q.mulVec_smul,
      h_bq2, Mat2Q.mulVec_smul, Mat2Q.mulVec_smul,
      h_bq3, Mat2Q.mulVec_smul,
      h_bq4, Vec2Q.smul_smul, Vec2Q.smul_smul, Vec2Q.smul_smul, Vec2Q.smul_smul]
  apply congrArg (fun x => Vec2Q.smul x psi12)
  simp only [CommRing.mul_assoc]
  apply congrArg (CommRing.mul a0)
  rw [CommRing.mul_comm kappa2 lam1,
      ← CommRing.mul_assoc lam2 lam1 kappa2, CommRing.mul_comm lam2 lam1,
      CommRing.mul_assoc lam1 lam2 kappa2,
      ← CommRing.mul_assoc kappa1 lam1, CommRing.mul_comm kappa1 lam1,
      CommRing.mul_assoc lam1 kappa1,
      CommRing.mul_comm lam2 kappa2, CommRing.mul_comm kappa1 (kappa2 *ᵣ lam2),
      ← CommRing.mul_assoc kappa2 lam2 kappa1]

-- =========================================================================
-- 7. Jacobi 3-eta Ideal Identity & All-L CYSW c=0 T-Q / Delta Induction
-- =========================================================================

theorem mul_left_commR (a b c : R) : a *ᵣ (b *ᵣ c) = b *ᵣ (a *ᵣ c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

theorem sub_distribL (a x y : R) : a *ᵣ (x -ᵣ y) = (a *ᵣ x) -ᵣ (a *ᵣ y) := by
  simp only [subR, CommRing.left_distrib, mul_negR]

theorem sub_distribR (x y a : R) : (x -ᵣ y) *ᵣ a = (x *ᵣ a) -ᵣ (y *ᵣ a) := by
  simp only [subR, right_distribR, neg_mulR]

theorem add_congrR {a b c d : R} (h1 : a = b) (h2 : c = d) : a +ᵣ c = b +ᵣ d := by
  rw [h1, h2]

theorem sub_congrR {a b c d : R} (h1 : a = b) (h2 : c = d) : a -ᵣ c = b -ᵣ d := by
  rw [h1, h2]

theorem sq_diff_R (x y : R) :
    (x -ᵣ y) *ᵣ (x +ᵣ y) = (x *ᵣ x) -ᵣ (y *ᵣ y) := by
  simp only [subR, right_distribR, CommRing.left_distrib, neg_mulR]
  rw [CommRing.mul_comm y x]
  rw [CommRing.add_assoc (x *ᵣ x) (-ᵣ (x *ᵣ y)) _, ← CommRing.add_assoc (-ᵣ (x *ᵣ y)) (x *ᵣ y) _,
      CommRing.neg_add_cancel, CommRing.zero_add]

theorem eq_sub_zero_R {a b : R} (h : a = b) : a -ᵣ b = zR := by
  rw [h, subR, add_neg_cancelR]

/-- Exact 3-eta Jacobi ideal identity (t = pi/6, eta = pi/3):
    From the 4 standard Jacobi duplication & square identities at 3*eta = pi:
      h1 : t20 * t30 * t40 = 2 * t2 * t3 * t4
      h2 : t4 * t40 * t30^2 = t4^2 * t3^2 + t1^2 * t2^2
      h3 : t3 * t30 * t40^2 = t3^2 * t4^2 - t1^2 * t2^2
      h4 : t4^2 * t20^2 - t2^2 * t40^2 = t1^2 * t30^2
    it follows over ANY CommRing R (without division!) that:
      t30 * t40 * t30 * (t3 * t1^2 * t30 - t2 * t4 * (t4 * t20 + t2 * t40)) = 0.
    This proves F_0(pi/2 + is/2) = 0 in the closed Lambda_0^{cysw} formula. -/
theorem F0_vanishing_theta_ideal
    (t1 t2 t3 t4 t20 t30 t40 : R)
    (h1 : t20 *ᵣ t30 *ᵣ t40 = (t2 *ᵣ t3 *ᵣ t4) +ᵣ (t2 *ᵣ t3 *ᵣ t4))
    (h2 : t4 *ᵣ t40 *ᵣ (t30 *ᵣ t30) = (t4 *ᵣ t4 *ᵣ (t3 *ᵣ t3)) +ᵣ (t1 *ᵣ t1 *ᵣ (t2 *ᵣ t2)))
    (h3 : t3 *ᵣ t30 *ᵣ (t40 *ᵣ t40) = (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) -ᵣ (t1 *ᵣ t1 *ᵣ (t2 *ᵣ t2)))
    (h4 : (t4 *ᵣ t4 *ᵣ (t20 *ᵣ t20)) -ᵣ (t2 *ᵣ t2 *ᵣ (t40 *ᵣ t40)) = (t1 *ᵣ t1) *ᵣ (t30 *ᵣ t30)) :
    (t30 *ᵣ t40) *ᵣ t30 *ᵣ (((t3 *ᵣ (t1 *ᵣ t1)) *ᵣ t30) -ᵣ (t2 *ᵣ t4 *ᵣ ((t4 *ᵣ t20) +ᵣ (t2 *ᵣ t40)))) = zR := by
  have h23_lhs : (t30 *ᵣ t40) *ᵣ ((t4 *ᵣ t30) +ᵣ (t3 *ᵣ t40)) =
                 (t4 *ᵣ t40 *ᵣ (t30 *ᵣ t30)) +ᵣ (t3 *ᵣ t30 *ᵣ (t40 *ᵣ t40)) := by
    rw [CommRing.left_distrib]
    apply add_congrR
    · simp only [CommRing.mul_assoc]
      rw [mul_left_commR t40 t4 t30, mul_left_commR t30 t4 (t40 *ᵣ t30)]
      apply congrArg (CommRing.mul t4)
      exact mul_left_commR t30 t40 t30
    · simp only [CommRing.mul_assoc]
      rw [mul_left_commR t40 t3 t40, mul_left_commR t30 t3 (t40 *ᵣ t40)]
  have h23_rhs : ((t4 *ᵣ t4 *ᵣ (t3 *ᵣ t3)) +ᵣ (t1 *ᵣ t1 *ᵣ (t2 *ᵣ t2))) +ᵣ
                 ((t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) -ᵣ (t1 *ᵣ t1 *ᵣ (t2 *ᵣ t2))) =
                 (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) +ᵣ (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) := by
    simp only [subR]
    rw [CommRing.add_assoc (t4 *ᵣ t4 *ᵣ (t3 *ᵣ t3)),
        ← CommRing.add_assoc (t1 *ᵣ t1 *ᵣ (t2 *ᵣ t2)),
        CommRing.add_comm (t1 *ᵣ t1 *ᵣ (t2 *ᵣ t2)) (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)),
        CommRing.add_assoc (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)),
        add_neg_cancelR, add_zeroR, CommRing.mul_comm (t4 *ᵣ t4) (t3 *ᵣ t3)]
  have h23 : (t30 *ᵣ t40) *ᵣ ((t4 *ᵣ t30) +ᵣ (t3 *ᵣ t40)) =
             (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) +ᵣ (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) := by
    rw [h23_lhs, h2, h3, h23_rhs]
  have h23_t2 := congrArg (CommRing.mul t2) h23
  have h_eq1 : (t30 *ᵣ t40) *ᵣ ((t2 *ᵣ t4 *ᵣ t30) +ᵣ (t3 *ᵣ (t2 *ᵣ t40))) =
               (t30 *ᵣ t40) *ᵣ (t3 *ᵣ (t4 *ᵣ t20)) := by
    have hL : (t30 *ᵣ t40) *ᵣ ((t2 *ᵣ t4 *ᵣ t30) +ᵣ (t3 *ᵣ (t2 *ᵣ t40))) =
              t2 *ᵣ ((t30 *ᵣ t40) *ᵣ ((t4 *ᵣ t30) +ᵣ (t3 *ᵣ t40))) := by
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib]
      apply add_congrR
      · simp only [CommRing.mul_assoc]
        rw [mul_left_commR t40 t2 (t4 *ᵣ t30),
            mul_left_commR t30 t2 (t40 *ᵣ (t4 *ᵣ t30))]
      · simp only [CommRing.mul_assoc]
        rw [mul_left_commR t3 t2 t40,
            mul_left_commR t40 t2 (t3 *ᵣ t40),
            mul_left_commR t30 t2 (t40 *ᵣ (t3 *ᵣ t40))]
    have hR : (t30 *ᵣ t40) *ᵣ (t3 *ᵣ (t4 *ᵣ t20)) =
              t2 *ᵣ ((t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) +ᵣ (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4))) := by
      rw [CommRing.left_distrib]
      have hd1 : t2 *ᵣ (t3 *ᵣ t3 *ᵣ (t4 *ᵣ t4)) = (t2 *ᵣ t3 *ᵣ t4) *ᵣ (t3 *ᵣ t4) := by
        simp only [CommRing.mul_assoc]
        apply congrArg (CommRing.mul t2)
        apply congrArg (CommRing.mul t3)
        exact mul_left_commR t3 t4 t4
      rw [hd1, ← right_distribR, ← h1]
      simp only [CommRing.mul_assoc]
      rw [CommRing.mul_comm t4 t20,
          mul_left_commR t3 t20 t4,
          mul_left_commR t40 t20 (t3 *ᵣ t4),
          mul_left_commR t30 t20 (t40 *ᵣ (t3 *ᵣ t4))]
    rw [hL, h23_t2, ← hR]
  have h_mid : (t30 *ᵣ t40) *ᵣ ((t3 *ᵣ ((t4 *ᵣ t20) -ᵣ (t2 *ᵣ t40))) -ᵣ (t2 *ᵣ t4 *ᵣ t30)) = zR := by
    have hsub := eq_sub_zero_R h_eq1
    have hrew : (t30 *ᵣ t40) *ᵣ ((t2 *ᵣ t4 *ᵣ t30) +ᵣ (t3 *ᵣ (t2 *ᵣ t40))) -ᵣ
                (t30 *ᵣ t40) *ᵣ (t3 *ᵣ (t4 *ᵣ t20)) =
                -ᵣ ((t30 *ᵣ t40) *ᵣ ((t3 *ᵣ ((t4 *ᵣ t20) -ᵣ (t2 *ᵣ t40))) -ᵣ (t2 *ᵣ t4 *ᵣ t30))) := by
      simp only [subR, CommRing.left_distrib, mul_negR, neg_addR, neg_negR, CommRing.add_assoc]
      rw [CommRing.add_comm ((t30 *ᵣ t40) *ᵣ (t2 *ᵣ t4 *ᵣ t30)),
          CommRing.add_assoc ((t30 *ᵣ t40) *ᵣ (t3 *ᵣ (t2 *ᵣ t40))),
          CommRing.add_comm ((t30 *ᵣ t40) *ᵣ (t3 *ᵣ (t2 *ᵣ t40))),
          CommRing.add_assoc (-ᵣ ((t30 *ᵣ t40) *ᵣ (t3 *ᵣ (t4 *ᵣ t20)))),
          CommRing.add_comm ((t30 *ᵣ t40) *ᵣ (t2 *ᵣ t4 *ᵣ t30))]
    rw [hrew] at hsub
    have hsub2 := congrArg CommRing.neg hsub
    rw [neg_negR, neg_zeroR] at hsub2
    exact hsub2
  have h_fin := congrArg (fun x => x *ᵣ ((t4 *ᵣ t20) +ᵣ (t2 *ᵣ t40))) h_mid
  rw [zero_mulR, CommRing.mul_assoc] at h_fin
  have h_inner : ((t3 *ᵣ ((t4 *ᵣ t20) -ᵣ (t2 *ᵣ t40))) -ᵣ (t2 *ᵣ t4 *ᵣ t30)) *ᵣ ((t4 *ᵣ t20) +ᵣ (t2 *ᵣ t40)) =
                 t30 *ᵣ (((t3 *ᵣ (t1 *ᵣ t1)) *ᵣ t30) -ᵣ (t2 *ᵣ t4 *ᵣ ((t4 *ᵣ t20) +ᵣ (t2 *ᵣ t40)))) := by
    rw [sub_distribR, CommRing.mul_assoc t3, sq_diff_R]
    have hsq : (t4 *ᵣ t20) *ᵣ (t4 *ᵣ t20) -ᵣ (t2 *ᵣ t40) *ᵣ (t2 *ᵣ t40) = (t1 *ᵣ t1) *ᵣ (t30 *ᵣ t30) := by
      have hA : (t4 *ᵣ t20) *ᵣ (t4 *ᵣ t20) = t4 *ᵣ t4 *ᵣ (t20 *ᵣ t20) := by
        simp only [CommRing.mul_assoc]; rw [mul_left_commR t20 t4 t20]
      have hB : (t2 *ᵣ t40) *ᵣ (t2 *ᵣ t40) = t2 *ᵣ t2 *ᵣ (t40 *ᵣ t40) := by
        simp only [CommRing.mul_assoc]; rw [mul_left_commR t40 t2 t40]
      rw [hA, hB, h4]
    rw [hsq, sub_distribL t30]
    apply sub_congrR
    · simp only [CommRing.mul_assoc]
      rw [mul_left_commR t1 t30 t30,
          mul_left_commR t1 t30 (t1 *ᵣ t30),
          mul_left_commR t3 t30 (t1 *ᵣ (t1 *ᵣ t30))]
    · simp only [CommRing.mul_assoc]
      rw [mul_left_commR t4 t30 _, mul_left_commR t2 t30 _]
  rw [h_inner, ← CommRing.mul_assoc] at h_fin
  exact h_fin

/-- Exact all-L CYSW homogeneous (c=0) T-Q inductive step over any CommRing R:
    multiplying the L=1 identity by bulk factors f0, fp, fm preserves the c=0 T-Q equation. -/
theorem cysw_TQ_bulk_step
    (lam q1 q2 a0 q1m d0 q2p f0 fp fm : R)
    (hbase : lam *ᵣ q1 *ᵣ q2 = (a0 *ᵣ q1m *ᵣ q1) +ᵣ (d0 *ᵣ q2p *ᵣ q2)) :
    (lam *ᵣ fm) *ᵣ (q1 *ᵣ f0) *ᵣ (q2 *ᵣ fp) =
      ((a0 *ᵣ fp) *ᵣ (q1m *ᵣ fm) *ᵣ (q1 *ᵣ f0)) +ᵣ
      ((d0 *ᵣ f0) *ᵣ (q2p *ᵣ fm) *ᵣ (q2 *ᵣ fp)) := by
  have h := congrArg (fun x => x *ᵣ (f0 *ᵣ fp *ᵣ fm)) hbase
  rw [right_distribR] at h
  have hL : (lam *ᵣ q1 *ᵣ q2) *ᵣ (f0 *ᵣ fp *ᵣ fm) = (lam *ᵣ fm) *ᵣ (q1 *ᵣ f0) *ᵣ (q2 *ᵣ fp) := by
    simp only [CommRing.mul_assoc]
    apply congrArg (CommRing.mul lam)
    rw [CommRing.mul_comm fp fm, mul_left_commR f0 fm fp,
        mul_left_commR q2 fm (f0 *ᵣ fp), mul_left_commR q1 fm (q2 *ᵣ (f0 *ᵣ fp))]
    apply congrArg (CommRing.mul fm)
    apply congrArg (CommRing.mul q1)
    exact mul_left_commR q2 f0 fp
  have hR1 : (a0 *ᵣ q1m *ᵣ q1) *ᵣ (f0 *ᵣ fp *ᵣ fm) = (a0 *ᵣ fp) *ᵣ (q1m *ᵣ fm) *ᵣ (q1 *ᵣ f0) := by
    simp only [CommRing.mul_assoc]
    apply congrArg (CommRing.mul a0)
    rw [mul_left_commR f0 fp fm, mul_left_commR q1 fp (f0 *ᵣ fm),
        mul_left_commR q1m fp (q1 *ᵣ (f0 *ᵣ fm))]
    apply congrArg (CommRing.mul fp)
    apply congrArg (CommRing.mul q1m)
    rw [CommRing.mul_comm f0 fm, mul_left_commR q1 fm f0]
  have hR2 : (d0 *ᵣ q2p *ᵣ q2) *ᵣ (f0 *ᵣ fp *ᵣ fm) = (d0 *ᵣ f0) *ᵣ (q2p *ᵣ fm) *ᵣ (q2 *ᵣ fp) := by
    simp only [CommRing.mul_assoc]
    apply congrArg (CommRing.mul d0)
    rw [mul_left_commR q2 f0 (fp *ᵣ fm), mul_left_commR q2p f0 (q2 *ᵣ (fp *ᵣ fm))]
    apply congrArg (CommRing.mul f0)
    apply congrArg (CommRing.mul q2p)
    rw [CommRing.mul_comm fp fm, mul_left_commR q2 fm fp]
  rw [← hL, ← hR1, ← hR2]
  exact h

/-- Exact all-L CYSW quadratic Delta_L inductive step over any CommRing R. -/
theorem cysw_Delta_bulk_step
    (lam_u lam_um delta_0 fp fm : R)
    (hbase : lam_u *ᵣ lam_um = delta_0) :
    (lam_u *ᵣ fp) *ᵣ (lam_um *ᵣ fm) = delta_0 *ᵣ (fp *ᵣ fm) := by
  rw [← hbase]
  simp only [CommRing.mul_assoc]
  rw [mul_left_commR fp lam_um fm]

-- =========================================================================
-- 8. Exact Pole Cancellation in K_cysw(u) = (th1(2u)/(2*th1(u))) * K_theta(u)
-- =========================================================================

theorem K_cysw_pole_cancellation
    (t1 t2 t3 t4 t1_2 d0 m1 m3 : R)
    (hdup : t1_2 *ᵣ d0 = (t1 *ᵣ t2) *ᵣ (t3 *ᵣ t4)) :
    (t1_2 *ᵣ d0 *ᵣ (t1 *ᵣ m1)) = (t1 *ᵣ t1 *ᵣ t2 *ᵣ t3 *ᵣ t4 *ᵣ m1) ∧
    (t1_2 *ᵣ d0 *ᵣ (oR +ᵣ (t1 *ᵣ m3))) = (t1 *ᵣ t2 *ᵣ t3 *ᵣ t4) +ᵣ (t1 *ᵣ t1 *ᵣ t2 *ᵣ t3 *ᵣ t4 *ᵣ m3) := by
  constructor
  · rw [hdup]
    simp only [CommRing.mul_assoc]
    apply congrArg (CommRing.mul t1)
    rw [mul_left_commR t4 t1 m1, mul_left_commR t3 t1 (t4 *ᵣ m1), mul_left_commR t2 t1 (t3 *ᵣ (t4 *ᵣ m1))]
  · rw [hdup, CommRing.left_distrib, mul_oneR]
    simp only [CommRing.mul_assoc]
    apply add_congrR rfl
    apply congrArg (CommRing.mul t1)
    rw [mul_left_commR t4 t1 m3, mul_left_commR t3 t1 (t4 *ᵣ m3), mul_left_commR t2 t1 (t3 *ᵣ (t4 *ᵣ m3))]

end RingLemmas

-- =========================================================================
-- 9. All-L Rearrangement Inequality (Abel Summation Proof)
--    Proves strict uniqueness of the anti-diagonal exponent sum
--    sum_{r=0}^{L-1} (L - r) * s(r) < sum_{r=0}^{L-1} (L - r) * (L - 1 - r)
--    for EVERY L >= 1 and EVERY permutation s of {0, ..., L-1} != (L-1-r).
-- =========================================================================

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))),
        h k (Nat.lt_succ_self k)]

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_le_sumRange (f g : Nat → Nat) (n : Nat)
    (hle : ∀ i, i < n → f i ≤ g i) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    exact Nat.add_le_add (ih (fun i hi => hle i (Nat.lt_trans hi (Nat.lt_succ_self k))))
                         (hle k (Nat.lt_succ_self k))

theorem sumRange_lt_of_le_and_exists_lt (f g : Nat → Nat) (n : Nat)
    (hle : ∀ i, i < n → f i ≤ g i)
    (hlt : ∃ i, i < n ∧ f i < g i) : sumRange f n < sumRange g n := by
  induction n with
  | zero =>
    obtain ⟨i, hi, _⟩ := hlt
    exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    obtain ⟨i, hi, hlti⟩ := hlt
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hik =>
      have h1 := ih (fun j hj => hle j (Nat.lt_trans hj (Nat.lt_succ_self k))) ⟨i, hik, hlti⟩
      have h2 := hle k (Nat.lt_succ_self k)
      exact Nat.add_lt_add_of_lt_of_le h1 h2
    | inr heq =>
      rw [heq] at hlti
      have h1 := sumRange_le_sumRange f g k (fun j hj => hle j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      exact Nat.add_lt_add_of_le_of_lt h1 hlti

/-- Helper: general weighted Abel step for any M ≥ n. -/
theorem sumRange_succ_weight (s : Nat → Nat) (M n : Nat) (hle : n ≤ M) :
    sumRange (fun r => (M + 1 - r) * s r) n =
      sumRange (fun r => (M - r) * s r) n + sumRange s n := by
  have h1 : sumRange (fun r => (M + 1 - r) * s r) n =
            sumRange (fun r => (M - r) * s r + s r) n := by
    apply sumRange_congr
    intro r hr
    have hrm : r < M := Nat.lt_of_lt_of_le hr hle
    have hsub : M + 1 - r = (M - r) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
  rw [h1, sumRange_add]

theorem sumRange_succ (f : Nat → Nat) (n : Nat) : sumRange f (n + 1) = sumRange f n + f n := rfl

/-- Abel summation identity:
    sum_{r=0}^{L-1} (L - r) * s(r) = sum_{k=0}^{L-1} (sum_{r=0}^{k} s(r)). -/
theorem abel_sum_identity (s : Nat → Nat) (L : Nat) :
    sumRange (fun r => (L - r) * s r) L = sumRange (fun k => sumRange s (k + 1)) L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ (fun r => (n + 1 - r) * s r) n,
        sumRange_succ (fun k => sumRange s (k + 1)) n]
    rw [sumRange_succ_weight s n n (Nat.le_refl n), ih]
    have hnn : (n + 1 - n) * s n = s n := by
      have : n + 1 - n = 1 := by omega
      rw [this, Nat.one_mul]
    rw [hnn]
    have hadd : sumRange s (n + 1) = sumRange s n + s n := rfl
    rw [hadd, Nat.add_assoc]

/-- Top-m sum identity: B + sum_{j=0}^{m-1} (B - 1 - j) = sum_{j=0}^{m} (B - j). -/
theorem top_sum_succ (B m : Nat) :
    B + sumRange (fun j => B - 1 - j) m = sumRange (fun j => B - j) (m + 1) := by
  induction m with
  | zero =>
    simp only [sumRange]
    omega
  | succ k ih =>
    simp only [sumRange] at ih ⊢
    omega

/-- Helper: finding an element equal to B in {0..m-1} (decidable). -/
def findEqB (s : Nat → Nat) (B : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if s k = B then some k else findEqB s B k

theorem findEqB_some (s : Nat → Nat) (B m r0 : Nat)
    (h : findEqB s B m = some r0) : r0 < m ∧ s r0 = B := by
  induction m with
  | zero => simp [findEqB] at h
  | succ k ih =>
    simp only [findEqB] at h
    split at h
    · injection h with hr
      subst hr
      exact ⟨Nat.lt_succ_self k, ‹_›⟩
    · obtain ⟨hr, hs⟩ := ih h
      exact ⟨Nat.lt_trans hr (Nat.lt_succ_self k), hs⟩

theorem findEqB_none (s : Nat → Nat) (B m : Nat)
    (h : findEqB s B m = none) : ∀ r, r < m → s r ≠ B := by
  induction m with
  | zero => intro r hr; exact absurd hr (Nat.not_lt_zero r)
  | succ k ih =>
    simp only [findEqB] at h
    by_cases hsk : s k = B
    · simp [hsk] at h
    · simp [hsk] at h
      intro r hr
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
      | inl hrk => exact ih h r hrk
      | inr heq => subst heq; exact hsk

/-- Core combinatorial bound: for any B, any m, and any injective s on {0..m-1}
    with s(r) ≤ B for all r < m, sum_{r=0}^{m-1} s(r) ≤ sum_{r=0}^{m-1} (B - r). -/
theorem distinct_prefix_sum_le :
    ∀ B m : Nat, ∀ s : Nat → Nat,
      (∀ r, r < m → s r ≤ B) →
      (∀ i j, i < m → j < m → s i = s j → i = j) →
      sumRange s m ≤ sumRange (fun r => B - r) m := by
  intro B
  induction B with
  | zero =>
    intro m s hle hinj
    cases m with
    | zero => exact Nat.le_refl 0
    | succ k =>
      cases k with
      | zero =>
        simp only [sumRange]
        have hs0 : s 0 ≤ 0 := hle 0 (Nat.zero_lt_succ 0)
        omega
      | succ k2 =>
        have h0 : s 0 = 0 := Nat.le_zero.mp (hle 0 (by omega))
        have h1 : s 1 = 0 := Nat.le_zero.mp (hle 1 (by omega))
        have heq : (0 : Nat) = 1 := hinj 0 1 (by omega) (by omega) (by rw [h0, h1])
        exact absurd heq (by decide)
  | succ b ih =>
    intro m s hle hinj
    cases m with
    | zero => exact Nat.le_refl 0
    | succ k =>
      cases hfind : findEqB s (b + 1) (k + 1) with
      | none =>
        have hnone := findEqB_none s (b + 1) (k + 1) hfind
        have hleb : ∀ r, r < k + 1 → s r ≤ b := by
          intro r hr
          have h1 := hle r hr
          have h2 := hnone r hr
          omega
        have hih := ih (k + 1) s hleb hinj
        have htop : sumRange (fun r => b - r) (k + 1) ≤ sumRange (fun r => b + 1 - r) (k + 1) := by
          apply sumRange_le_sumRange
          intro r _; omega
        exact Nat.le_trans hih htop
      | some r0 =>
        obtain ⟨hr0, hsr0⟩ := findEqB_some s (b + 1) (k + 1) r0 hfind
        -- Define s'(r) by swapping r0 and k
        let sp : Nat → Nat := fun r => if r = r0 then s k else if r = k then s r0 else s r
        have hsum_eq : sumRange sp (k + 1) = sumRange s (k + 1) := by
          have hsw : sumRange sp k + sp k = sumRange s k + s k := by
            by_cases hrk : r0 = k
            · subst hrk
              have hcong : sumRange sp r0 = sumRange s r0 := by
                apply sumRange_congr; intro r hr
                have hne : r ≠ r0 := Nat.ne_of_lt hr
                simp [sp, hne]
              rw [hcong]
              simp [sp]
            · have hr0k : r0 < k := by omega
              -- Split sumRange sp k - sp r0 = sumRange s k - s r0 by congruence everywhere except r0!
              have hsplit : ∀ (f g : Nat → Nat) (n idx : Nat), idx < n →
                  (∀ j, j < n → j ≠ idx → f j = g j) →
                  sumRange f n + g idx = sumRange g n + f idx := by
                intro f g n idx hidx hfg
                induction n with
                | zero => exact absurd hidx (Nat.not_lt_zero idx)
                | succ m ihm =>
                  simp only [sumRange]
                  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with
                  | inl hm =>
                    have ihstep := ihm hm (fun j hj hne => hfg j (Nat.lt_trans hj (Nat.lt_succ_self m)) hne)
                    have hm_ne : m ≠ idx := Nat.ne_of_gt hm
                    rw [hfg m (Nat.lt_succ_self m) hm_ne]
                    omega
                  | inr heq =>
                    subst heq
                    have hcong2 := sumRange_congr f g idx (fun j hj => hfg j (Nat.lt_trans hj (Nat.lt_succ_self idx)) (Nat.ne_of_lt hj))
                    rw [hcong2]; omega
              have hfg : ∀ j, j < k → j ≠ r0 → sp j = s j := by
                intro j hjk hjr0
                have hjk2 : j ≠ k := Nat.ne_of_lt hjk
                simp [sp, hjr0, hjk2]
              have hsp_k := hsplit sp s k r0 hr0k hfg
              have hspr0 : sp r0 = s k := by simp [sp]
              have hspk : sp k = s r0 := by simp [sp, Ne.symm hrk]
              rw [hspr0] at hsp_k
              rw [hspk]
              omega
          exact hsw
        have hsp_le : ∀ r, r < k → sp r ≤ b := by
          intro r hr
          have hrk : r ≠ k := Nat.ne_of_lt hr
          have hr_lt : r < k + 1 := Nat.lt_trans hr (Nat.lt_succ_self k)
          by_cases hrr0 : r = r0
          · subst hrr0
            have hne : r ≠ k := hrk
            have hne_val : s k ≠ s r := fun h => hne (hinj k r (Nat.lt_succ_self k) hr_lt h).symm
            have hle_k := hle k (Nat.lt_succ_self k)
            simp only [sp, ↓reduceIte]
            omega
          · simp only [sp, hrr0, ↓reduceIte, hrk]
            have hne_val : s r ≠ s r0 := fun h => hrr0 (hinj r r0 hr_lt hr0 h)
            have hle_r := hle r hr_lt
            omega
        have hsp_inj : ∀ i j, i < k → j < k → sp i = sp j → i = j := by
          intro i j hi hj hij
          have hik : i ≠ k := Nat.ne_of_lt hi
          have hjk : j ≠ k := Nat.ne_of_lt hj
          have hi1 : i < k + 1 := Nat.lt_trans hi (Nat.lt_succ_self k)
          have hj1 : j < k + 1 := Nat.lt_trans hj (Nat.lt_succ_self k)
          by_cases hir0 : i = r0 <;> by_cases hjr0 : j = r0
          · rw [hir0, hjr0]
          · simp only [sp, hir0, ↓reduceIte, hjr0, hjk] at hij
            have := hinj k j (Nat.lt_succ_self k) hj1 hij
            exact absurd this.symm hjk
          · simp only [sp, hir0, ↓reduceIte, hik, hjr0] at hij
            have := hinj i k hi1 (Nat.lt_succ_self k) hij
            exact absurd this hik
          · simp only [sp, hir0, ↓reduceIte, hik, hjr0, hjk] at hij
            exact hinj i j hi1 hj1 hij
        have hih := ih k sp hsp_le hsp_inj
        have hsum_sp_succ : sumRange sp (k + 1) = (b + 1) + sumRange sp k := by
          simp only [sumRange]
          by_cases hrk : r0 = k
          · subst hrk; simp only [sp, ↓reduceIte]; omega
          · have hspk : sp k = s r0 := by simp [sp, Ne.symm hrk]
            rw [hspk, hsr0]; omega
        rw [← hsum_eq, hsum_sp_succ]
        have htop := top_sum_succ (b + 1) k
        have htop2 : sumRange (fun r => b - r) k = sumRange (fun r => (b + 1) - 1 - r) k := rfl
        rw [htop2] at hih
        omega

/-- ALL-L Strict Anti-Diagonal Rearrangement Theorem:
    For EVERY L ≥ 1 and EVERY permutation s : {0,...,L-1} → {0,...,L-1},
      sum_{r=0}^{L-1} (L - r) * s(r) ≤ sum_{r=0}^{L-1} (L - r) * (L - 1 - r),
    with equality IF AND ONLY IF s(r) = L - 1 - r for all r < L.
    Equivalently, if s differs from (L - 1 - ·) at some r < L, the inequality is STRICT. -/
theorem antidiagonal_sum_strict_max
    (L : Nat) (s : Nat → Nat)
    (hbound : ∀ r, r < L → s r < L)
    (hinj : ∀ i j, i < L → j < L → s i = s j → i = j)
    (hdiff : ∃ r, r < L ∧ s r ≠ L - 1 - r) :
    sumRange (fun r => (L - r) * s r) L < sumRange (fun r => (L - r) * (L - 1 - r)) L := by
  rw [abel_sum_identity s L, abel_sum_identity (fun r => L - 1 - r) L]
  cases L with
  | zero =>
    obtain ⟨r, hr, _⟩ := hdiff
    exact absurd hr (Nat.not_lt_zero r)
  | succ n =>
    have hle_prefix : ∀ k, k < n + 1 → sumRange s (k + 1) ≤ sumRange (fun r => n - r) (k + 1) := by
      intro k hk
      apply distinct_prefix_sum_le n (k + 1) s
      · intro r hr
        have := hbound r (Nat.lt_of_lt_of_le hr (by omega))
        omega
      · intro i j hi hj hij
        exact hinj i j (Nat.lt_of_lt_of_le hi (by omega)) (Nat.lt_of_lt_of_le hj (by omega)) hij
    have hcongr_top : ∀ k, k < n + 1 →
        sumRange (fun r => n - r) (k + 1) = sumRange (fun r => n + 1 - 1 - r) (k + 1) := by
      intro k _; rfl
    -- Show there exists k < n+1 with strict inequality, otherwise consecutive diffs give s(r) = n - r
    by_cases hex : ∃ k, k < n + 1 ∧ sumRange s (k + 1) < sumRange (fun r => n + 1 - 1 - r) (k + 1)
    · apply sumRange_lt_of_le_and_exists_lt
      · intro k hk; exact hle_prefix k hk
      · exact hex
    · exfalso
      obtain ⟨r, hr, hne⟩ := hdiff
      have heq_all : ∀ k, k < n + 1 → sumRange s (k + 1) = sumRange (fun i => n - i) (k + 1) := by
        intro k hk
        have h1 := hle_prefix k hk
        have h2 : ¬ (sumRange s (k + 1) < sumRange (fun i => n - i) (k + 1)) := fun h => hex ⟨k, hk, h⟩
        omega
      cases r with
      | zero =>
        have h0 := heq_all 0 (Nat.zero_lt_succ n)
        simp only [sumRange] at h0
        omega
      | succ k =>
        have hk1 := heq_all (k + 1) hr
        have hk0 := heq_all k (Nat.lt_trans (Nat.lt_succ_self k) hr)
        simp only [sumRange] at hk1 hk0
        omega
