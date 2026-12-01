import Definitions.Def_Foundations_FSElGamalDDH
import Definitions.Def_Foundations_GQCost
import Definitions.Def_Foundations_SigmaParallel

/-! # Native DDH input, message selection and multiplicative ElGamal challenge
The public-key stage obtains the two adaptive group messages and its saved
state. A wire program stores the entire DDH input, selects the specified
message, and invokes modular arithmetic on the supplied third group word.
The continuation receives the saved state, public key, ephemeral component,
and masked message. No exponent of the DDH challenge is an input. -/
namespace Foundations.FSDDHMachine
open SigabaNeo Cslib ROM DLog SigabaNeo.Lattices.Algo NumberKit RSAHashStages RSAHashWires ShamirRoot GQTape
abbrev W := List Bool
def split (w : ℕ) := tuple (rawFields [w,w,w] .input)
def takeM (w z : ℕ) (b : Bool) : Expr := .take w (.drop (if b then z+w else z) (.reg 0))
def args (P : ZpParams) (z : ℕ) (b : Bool) := tuple [.literal (toBits P.width P.p),takeM P.width z b,.reg 3,.literal [true]]
def endArgs (w z : ℕ) := tuple [.take z (.reg 1),.reg 2,.reg 3,.payload w (.reg 0)]
def widths (w z : ℕ) := [z+w+w,w,w,w]
noncomputable def arithmetic (w : ℕ) : Stage :=
  ⟨AccumulatorPower.machine w 1,RSATDF.FSI.costF*(w+1+1)^4,AccumulatorPower.cost ..⟩
noncomputable def driver (P : ZpParams) (z : ℕ) (b : Bool) (M D : Machine) : Stage :=
  let w := P.width
  seq (routeN (3*w) [] (split w))
    (seq (save [w,w,w] (.reg 0) (SigmaParallel.stage M))
      (seq (save (widths w z) (args P z b) (arithmetic w))
        (seq (route ((2*w+1)::widths w z) (endArgs w z)) (SigmaParallel.stage D))))

theorem parsed (P : ZpParams) (a v c : ℕ) :
    (routeN (3*P.width) [] (split P.width)).M.run (P.elt a++P.elt v++P.elt c)=
      PMF.pure (encodeTuple [P.elt a,P.elt v,P.elt c]) := by
  have eq := raw_fields (P.elt a++P.elt v++P.elt c) [] [P.elt a,P.elt v,P.elt c] .input (by simp [eval,List.append_assoc])
  simp only [List.map_cons,List.map_nil,DH.length_elt] at eq
  change (RSAHashWires.machine _ _).run _=_
  rw [routing _ _ _ _ (by simp [DH.length_elt];omega)]
  simpa [split,unpack] using congrArg (fun ws => PMF.pure (encodeTuple ws)) eq

variable (P : ZpParams) (z : ℕ) (b : Bool) (M D : Machine)
def packet (s : W) (m n : Schnorr.Stmt P) := s++Schnorr.grp P m.val++Schnorr.grp P n.val
def output (s u v : W) (c : ZMod P.p) := encodeTuple [s,u,v,Schnorr.grp P c.val]
abbrev Messages (P : ZpParams) := W → PMF (W × Schnorr.Stmt P × Schnorr.Stmt P)
variable (messages : Messages P)
def Ready := ∀ a, M.run (P.elt a)=(messages (P.elt a)).map (fun r => packet P r.1 r.2.1 r.2.2)
def Fits := ∀ a, ∀ r ∈ (messages (P.elt a)).support, r.1.length=z

noncomputable def next (D : Machine) (s u v : W) (c : ZMod P.p) := (D.run (output P s u v c)).map (fun w => decide (w=[true]))

theorem masked (hv : P.Valid) (s : W) (hs : s.length=z) (m n : Schnorr.Stmt P) (u v a : ℕ) :
    let x := packet P s m n
    let V := P.elt v
    let U := P.elt u
    let Y := P.elt a
    let mm := ((if b then n.val else m.val : ℕ)*(val Y : ZMod P.p))
    let ws := [x,U,V,Y]
    let q := eval id (encodeTuple ws) ws (args P z b)
    (arithmetic P.width).M.run q=PMF.pure (encodeTuple [Schnorr.grp P mm.val]) := by
  dsimp only
  have hp := (DHM.DHImpl.valid_facts hv).2.2.2
  have mlt : m.val<P.p := SchnorrM.SchnorrImpl.stmt_lt m hv
  have nlt : n.val<P.p := SchnorrM.SchnorrImpl.stmt_lt n hv
  have ht : val (P.elt a)<P.p := by rw [DHM.DHImpl.val_elt hv];exact Nat.mod_lt _ hv.1.pos
  have yy : P.elt a=toBits P.width (val (P.elt a)) := by
    apply eq_of_val_eq
    · simp [DH.length_elt]
    · rw [ModArith.toBits_lt_val (ht.trans hp)]
  have gl (t : ℕ) : (Schnorr.grp P t).length=P.width := by rw [SchnorrM.SchnorrImpl.grp_eq];simp
  have msg : eval id (encodeTuple [packet P s m n,P.elt u,P.elt v,P.elt a])
      [packet P s m n,P.elt u,P.elt v,P.elt a] (takeM P.width z b)=Schnorr.grp P (if b then n.val else m.val) := by
    cases b
    · simp [takeM,eval,packet,List.append_assoc,List.drop_left' hs,List.take_left' (gl _)]
    · have l : (s++Schnorr.grp P m.val).length=z+P.width := by simp [hs,gl]
      change ((s++Schnorr.grp P m.val++Schnorr.grp P n.val).drop (z+P.width)).take P.width=_
      rw [List.drop_left' l,List.take_of_length_le (gl n.val).le];rfl
  have lt : (if b then n.val else m.val)<P.p := by split <;> assumption
  have ar := AccumulatorPower.run_machine P.width 1 P.p (if b then n.val else m.val) (val (P.elt a)) 1 hp lt ht (by decide)
  simp only [args,eval_tuple,List.map_cons,List.map_nil,msg,eval,List.map_id,List.getElem?_cons_succ,
    List.getElem?_cons_zero,Option.getD_some,SchnorrM.SchnorrImpl.grp_eq,ZMod.val_mul,ZMod.val_natCast,
    Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt lt]
  unfold AccumulatorPower.input at ar
  rw [←yy,pow_one] at ar
  exact ar
end Foundations.FSDDHMachine
