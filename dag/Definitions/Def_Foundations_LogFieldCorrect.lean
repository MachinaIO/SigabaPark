import Definitions.Def_Foundations_LogFieldShift
import Definitions.Def_Foundations_RevocationTreeCipherCall

/-! # Checking and undoing the finite-field DL shift
Theorem 10.2, pp. 411–412. Schnorr's response machine evaluates b+(q−1)s
for a T-bit shift. Its verifier at zero challenge tests the encoded logarithm.
Both public parameter frames are included in the description costs.
-/
namespace Foundations.LogFieldCorrect
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot LogFieldShift SchnorrM SchnorrM.SchnorrImpl RevocationTree.Call
abbrev Wd := List Bool

def par (T : ℕ) : SigmaProtocol.Params := ⟨0,T⟩
def oneStmt (P : ZP) (h : P.Valid) : (Schnorr.rel P).Y :=
  ⟨1,lt_trans h.1.one_lt Nat.lt_log2_self,0,by simp [Nat.mod_eq_of_lt h.1.one_lt]⟩
def coeff (P : ZP) : (Schnorr.rel P).X := ⟨P.q-1,Nat.lt_succ_self _⟩
def header (P : ZP) (T : ℕ) := encodeTuple [pw P (par T),Schnorr.sc P (P.q-1),Schnorr.grp P 1]
def correctCap (P : ZP) (T : ℕ) := 2*Sw P+2*T+2
def compBound (P : ZP) (T : ℕ) := costC*(P.width+0+0+T+1)^4

theorem component (P : ZP) (h : P.Valid) (T : ℕ) (a : SigmaProtocol.Alg) :
    ((impl P (par T) 0).machine a).cost ≤ compBound P T := by
  apply le_trans _ (cost_le (par T) 0 h)
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (((impl P (par T) 0).machine i).cost)) (Finset.mem_univ a)

noncomputable def decoded (P : ZP) (h : P.Valid) (T : ℕ) (a : SigmaProtocol.Alg) : Stage :=
  ⟨single ((impl P (par T) 0).machine a),singleCost (compBound P T),by
    apply (single_cost _).trans
    unfold singleCost; gcongr <;> exact component P h T a⟩

noncomputable def correct (P : ZP) (h : P.Valid) (T : ℕ) : Stage := ShamirRoot.seq
  ⟨addM (header P T) (correctCap P T),addCost (header P T).length (correctCap P T),add_cost ..⟩
  (decoded P h T SigmaProtocol.Alg.respond)

theorem correct_run (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (b : ZMod P.q) (s : Wd) (hs : s.length=T) :
    (correct P h T).M.run (encodeTuple [Schnorr.sc P b.val,s]) =
      PMF.pure (Schnorr.sc P (b - (val s : ZMod P.q)).val) := by
  have hr := law_respond (par T) 0 h (coeff P) (oneStmt P h) b.val b.val_lt s hs
  rw [SigmaProtocol.respond,Glue.out1_eq_map _ _ rfl] at hr
  have ha : (b.val+(P.q-1)*Schnorr.cval s)%P.q = (b-(val s : ZMod P.q)).val := by
    rw [cval_eq_val,← ZMod.val_natCast]
    congr 1
    have hc : ((P.q-1 : ℕ) : ZMod P.q) = -1 := by rw [Nat.cast_sub (by have := h.2.1.pos;omega),ZMod.natCast_self,Nat.cast_one,zero_sub]
    simp [Nat.cast_add,Nat.cast_mul,hc,sub_eq_add_neg]
  rw [correct,followed _ _ _ _ (add_run _ _ _ (by
    simp [correctCap,encodeTuple_cons,encodeTuple_nil,length_sc,hs];omega)),decoded,single_run]
  have he : header P T ++ encodeTuple [Schnorr.sc P b.val,s] =
      encodeTuple [pw P (par T),Schnorr.sc P (P.q-1),Schnorr.grp P 1,Schnorr.sc P b.val,s] := by
    simp [header,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [he,← ha]
  exact hr

noncomputable def verify (P : ZP) (h : P.Valid) := decoded P h 0 SigmaProtocol.Alg.verify
def checkArg (P : ZP) (u z : Wd) := encodeTuple [pw P (par 0),Schnorr.grp P 1,u,[],z]

theorem acc (P : ZP) [NeZero P.q] (h : P.Valid) (b : ZMod P.q) (z : Wd) :
    Schnorr.Acc P 1 (encoding P b) [] z ↔ z = Schnorr.sc P b.val := by
  haveI : NeZero P.p := ⟨h.1.ne_zero⟩
  let y := P.g^b.val%P.p
  have hy : encoding P b = Schnorr.grp P y := by simp [elt_bits,grp_eq,y]
  have hcast : (y : ZMod P.p) = Schnorr.gen P ^ b.val := by
    change ((P.g^b.val%P.p : ℕ) : ZMod P.p) = _
    rw [ZMod.natCast_mod,Nat.cast_pow]
  constructor
  · rintro ⟨a,d,ha,hd,hz,ht,hh⟩
    rw [hy] at ht
    have hd' : y=d := Schnorr.bitsLE_inj ((Nat.mod_lt _ h.1.pos).trans Nat.lt_log2_self)
      (hd.trans Nat.lt_log2_self) ht
    subst d
    have hh' : Schnorr.gen P ^ a = (y : ZMod P.p) := by simpa using hh
    have eq := (Schnorr.gen_pow_eq_iff h a b.val).1 (hh'.trans hcast)
    have e := congrArg ZMod.val eq
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt b.val_lt] at e
    simpa [e] using hz
  · intro hz
    exact ⟨b.val,y,b.val_lt,Nat.mod_lt _ h.1.pos,hz,hy,by simp [hcast]⟩

open Classical in
theorem verify_run (P : ZP) [NeZero P.q] (h : P.Valid) (b : ZMod P.q) (z : Wd) :
    (verify P h).M.run (checkArg P (encoding P b) z) =
      PMF.pure [decide (z = Schnorr.sc P b.val)] := by
  rw [verify,decoded,single_run,m_verify,checkArg,run_machB (shape_V P (par 0) 0),
    BitString.uniformList_zero,PMF.pure_map,PMF.pure_map]
  have he := out_V (par 0) h (oneStmt P h) (encoding P b) [] z rfl
  change _ = MultiTapeTM.frame [decide (Schnorr.Acc P 1 (encoding P b) [] z)] at he
  simp only [oneStmt] at he
  rw [he]
  simp only [acc P h, ElGamalM.dec1_frame]

end Foundations.LogFieldCorrect
