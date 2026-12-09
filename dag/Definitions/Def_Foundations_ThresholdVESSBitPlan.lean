import Definitions.Def_Foundations_ElGamalBitChecks
import Definitions.Def_Foundations_ThresholdFeldmanSharing

/-! Bitwise ElGamal dealer of Remark 22.11. Each recipient has a vector of
encrypted binary digits. One further Chaum–Pedersen statement per recipient
ties their binary weighted sum to the public coefficient commitments. -/
namespace Foundations.ThresholdVESSBitPlan
open ElGamalStatementSigma ElGamalBitCoins
variable {q N k d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
abbrev Z (q : ℕ) := ZMod q
def fold {A : Type} [AddCommGroup A] : (d : ℕ) → (Fin d → A) → A
  | 0,_ => 0
  | n+1,f => f 0 + (fold n (fun j => f j.succ) + fold n (fun j => f j.succ))
def bits : (d : ℕ) → ℕ → Fin d → Bool
  | 0,_ => Fin.elim0
  | n+1,a => Fin.cons (decide (a%2=1)) (bits n (a/2))
def digit (b : Bool) : Z q := if b then 1 else 0

theorem value (n a : ℕ) (h : a<2^n) : fold n (fun j => digit (q:=q) (bits n a j))=(a : Z q) := by
  induction n generalizing a with
  | zero => have : a=0 := by simpa using h
            simp [this,fold]
  | succ n ih =>
    have hl : a/2<2^n := by rw [pow_succ] at h;omega
    simp only [fold,bits,Fin.cons_zero,Fin.cons_succ,ih _ hl]
    have m : a%2≤1 := by omega
    rcases Nat.eq_zero_or_pos (a%2) with hz|hp
    · have e : a=a/2+a/2 := by omega
      simpa [digit,hz] using congrArg (Nat.cast : ℕ → Z q) e.symm
    · have one : a%2=1 := by omega
      have e : a=1+(a/2+a/2) := by omega
      simpa [digit,one] using congrArg (Nat.cast : ℕ → Z q) e.symm

theorem fold_add {A : Type} [AddCommGroup A] (n : ℕ) (a b : Fin n → A) :
    fold n (fun j => a j+b j)=fold n a+fold n b := by
  induction n with
  | zero => simp [fold]
  | succ n ih => simp only [fold,ih];abel

theorem fold_linear {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (n : ℕ) (a : Fin n → A) :
    fold n (fun j => f (a j))=f (fold n a) := by
  induction n with
  | zero => simp [fold]
  | succ n ih => simp [fold,ih]

structure Board (G : Type) (N k d : ℕ) where
  ciphertext : Fin N → Fin d → G × G
  commitment : Fin k → G

def expected (U : Fin k → G) (x : Z q) := ∑ j,(x^j.val) • U j
def plan (g : G) (pk : Fin N → G) (x : Fin N → Z q) (a : Fin k → Z q) (r : Fin N → Fin d → Z q) : Board G N k d :=
  ⟨fun i j => (r i j • g,r i j • pk i + digit (q:=q) (bits d (ThresholdFeldmanSharing.share a (x i)).val j) • g),
   fun j => a j • g⟩
def bitStatement (pk : Fin N → G) (T : Board G N k d) (i : Fin N) (j : Fin d) : ElGamalStatementSigma.Cipher G :=
  (pk i,T.ciphertext i j)
def link (pk : Fin N → G) (x : Fin N → Z q) (T : Board G N k d) (i : Fin N) : ElGamalStatementSigma.Cipher G :=
  (pk i,fold d (fun j => (T.ciphertext i j).1),fold d (fun j => (T.ciphertext i j).2)-expected T.commitment (x i))
def witness (b : Bool) (r : Z q) : Witness q := if b then .inr r else .inl r

theorem planned (g : G) [DecidableEq G] (pk : Fin N → G) (x : Fin N → Z q) (a : Fin k → Z q)
    (r : Fin N → Fin d → Z q) (hw : q≤2^d) (i : Fin N) :
    let T := plan g pk x a r
    (∀ j,(bitP g (Function.Embedding.refl (Z q))).rel
      (witness (bits d (ThresholdFeldmanSharing.share a (x i)).val j) (r i j)) (choices g (bitStatement pk T i j))) ∧
    (cp g (Function.Embedding.refl (Z q))).rel (fold d (r i)) (link pk x T i) := by
  let v := ThresholdFeldmanSharing.share a (x i)
  constructor
  · intro j
    cases e : bits d v.val j <;>
      simp [v] at e <;> simp [plan,bitStatement,witness,e,choices,bitP,cp,SigmaCompose.orP,RepeatedID.liftProtocol,digit]
  · have val := value (q:=q) d v.val (v.val_lt.trans_le hw)
    have sm (u : G) (f : Fin d → Z q) : fold d (fun j => f j • u)=(fold d f) • u :=
      fold_linear (LinearMap.toSpanSingleton (Z q) G u).toAddMonoidHom d f
    have exp : expected (fun j => a j • g) (x i)=v • g := by
      simp [v,expected,ThresholdFeldmanSharing.share,Finset.sum_smul,smul_smul,mul_comm]
    change _ • g=fold d _ ∧ _ • pk i=fold d _-expected _ _
    constructor
    · exact (sm _ _).symm
    · change fold d (r i) • pk i=fold d (fun j => r i j • pk i+digit (q:=q) (bits d v.val j) • g)-expected (fun j => a j • g) (x i)
      simp only [fold_add,sm,val,ZMod.natCast_zmod_val,exp,add_sub_cancel_right]

end Foundations.ThresholdVESSBitPlan
