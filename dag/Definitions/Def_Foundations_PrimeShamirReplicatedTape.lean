import Definitions.Def_Foundations_PrimeShamirSpecial
import Definitions.Def_Foundations_Impl_RSAHashWires

/-! Exercise 22.1(b). On the raw fixed-width field word the dealer emits
one framed copy for each recipient. A qualified coalition supplies its
framed shares in index order; reconstruction reads the first frame. -/
namespace Foundations.PrimeShamirReplicatedTape
open SigabaNeo SigabaNeo.Tape Prog RSAHashWires

def format (n : ℕ) := tuple (List.replicate n Expr.input)
noncomputable def dealer (w n : ℕ) := machine w (wires w [] (format n))
noncomputable def recover (w n : ℕ) :=
  machine ((n+1)*(2*w+1)) (wires ((n+1)*(2*w+1)) [] (.payload w .input))

theorem deal (w n : ℕ) (x : List Bool) (hx : x.length=w) :
    (dealer w n).run x = PMF.pure (encodeTuple (List.replicate n x)) := by
  rw [dealer,routing _ _ _ _ hx]
  simp [format,eval]

theorem encoded_length (w n : ℕ) (x : List Bool) (hx : x.length=w) :
    (encodeTuple (List.replicate n x)).length=n*(2*w+1) := by
  induction n with
  | zero => simp [encodeTuple_nil]
  | succ n ih => simp [List.replicate_succ,encodeTuple_cons,length_frame,ih,hx,Nat.succ_mul]; omega

theorem reconstruct (w n : ℕ) (x : List Bool) (xs : List (List Bool)) (hx : x.length=w)
    (hs : (encodeTuple xs).length=n*(2*w+1)) :
    (recover w n).run (encodeTuple (x::xs)) = PMF.pure x := by
  have hl : (encodeTuple (x::xs)).length=(n+1)*(2*w+1) := by
    simp [encodeTuple_cons,length_frame,hx,hs,Nat.succ_mul]; omega
  rw [recover,routing _ _ _ _ hl]
  simp [eval,encodeTuple_cons,← hx,payload_frame]

theorem format_width (w n : ℕ) : width w [] (format n)=n*(2*w+1) := by
  induction n with
  | zero => simp [format,tuple,width]
  | succ n ih =>
    change width w [] (tuple (List.replicate (n+1) Expr.input))=_
    simp only [List.replicate_succ,tuple,width]
    change 2*w+1 + width w [] (format n) = _
    rw [ih]; ring

theorem route_bound (K I O : ℕ) (hK : 1≤K) (hI : I≤K) (hO : O≤K) :
    bound I O ≤ 100000000000000 * K^4 := by
  unfold bound NaorCommitment.Tapes.compiledBound NumberKit.progClock NumberKit.primTime
  dsimp only
  calc
    _ ≤ (2*(K+1)+2)+((K+6)*K+1)*(2*(K+1)+2*((K+6)*K+1)+5)+
      (2*((K+1)+((K+6)*K+1))+2)+
      6*(60*((K+6)*K+1)+K+5)*3^9*(40+(60*((K+6)*K+1)+K+5)) := by gcongr
    _ ≤ _ := by
      have h2 : K ≤ K^2 := Nat.le_self_pow (by decide) _
      have h3 : K^2 ≤ K^3 := Nat.pow_le_pow_right hK (by decide)
      have h4 : K^3 ≤ K^4 := Nat.pow_le_pow_right hK (by decide)
      nlinarith only [hK,h2,h3,h4]

theorem cost (w n : ℕ) :
    (dealer w (n+1)).cost + (recover w n).cost ≤
      200000000000000*((n+1)*(2*w+1))^4 := by
  let K := (n+1)*(2*w+1)
  have hk : 1≤K := Nat.mul_pos (by omega) (by omega)
  have hw : w≤K := by dsimp [K]; nlinarith
  have a := RSAHashWires.cost w (wires w [] (format (n+1))) K (by rw [wires_len,format_width])
  have b := RSAHashWires.cost K (wires K [] (.payload w .input)) w (by rw [wires_len]; rfl)
  have a' := a.trans (route_bound K _ _ hk hw le_rfl)
  have b' := b.trans (route_bound K _ _ hk le_rfl hw)
  exact (Nat.add_le_add a' b').trans_eq (by ring)

end Foundations.PrimeShamirReplicatedTape
