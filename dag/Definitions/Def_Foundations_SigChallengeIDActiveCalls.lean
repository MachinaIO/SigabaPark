import Definitions.Def_Foundations_SigChallengeIDGuard

/-! # Total active-probing laws for guarded challenge response

The active prover may receive words of any length. It signs exactly the n-bit
challenges; all other responses are empty. The final verifier accepts only
within its public input cutoff and otherwise returns an empty decision.
-/
namespace Foundations.SigChallengeIDActiveCalls
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigChallengeID
open GlueP SigChallengeIDGuard

noncomputable def impl (p : ID.Params) (pw : W) (n B : ℕ) (G S V : Machine) (hv : V.Deterministic) :
    Impl ID.sig where
  machine a :=
    if a=ID.Alg.gen then G
    else if a=ID.Alg.prove1 then wordMP (encodeTuple [[],[]])
    else if a=ID.Alg.verify1 then MACChallengeID.challenge p n
    else if a=ID.Alg.prove2 then guardedCall false pw n B S
    else guardedCall true pw n B V
  deterministic a ha := by
    fin_cases a <;> first | contradiction | exact guardedCall_det _ _ _ _ _ hv

def cap (p : ID.Params) (pw : W) (n keys tags : ℕ) :=
  2*((ID.paramsWord p).length+pw.length+n+keys+tags)+4

theorem calls (p : ID.Params) (pw : W) (n keys : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (k c z : W) (hk : k.length ≤ keys) :
    let B := cap p pw n keys S.time
    let I := impl p pw n B G S V hv
    ID.prove2 p I k [] c =
      (if c.length=n then output S (encodeTuple [pw,k,c]) else PMF.pure []) ∧
    ID.verify2 p I k c z =
      (if (encodeTuple [ID.paramsWord p,k,c,z]).length≤B then
        output V (encodeTuple [pw,k,c,z]) else PMF.pure []) := by
  intro B I
  have hp : pw.length ≤ B := by dsimp [B,cap];omega
  have dec : (decodeTuple 1 []).getD 0 [] = [] := by
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (SchnorrID.length_getD_decodeTuple_le 1 0 []))
  constructor
  · change (((guardedCall false pw n B S).run (encodeTuple [ID.paramsWord p,k,[],c])).map _ |>.map _) = _
    rw [guardedCall_run _ _ _ _ _ _ _ _ _ hp,PMF.map_comp]
    by_cases hc : c.length=n
    · have ok : allowed false n B (ID.paramsWord p) k [] c := by
        simp [allowed,B,cap,encodeTuple_cons,encodeTuple_nil,hc];omega
      rw [if_pos ok,if_pos hc];rfl
    · have no : allowed false n B (ID.paramsWord p) k [] c=false := by simp [allowed,hc]
      simp only [no,Bool.false_eq_true,ite_false,if_neg hc,PMF.pure_map]
      exact congrArg PMF.pure dec
  · change (((guardedCall true pw n B V).run (encodeTuple [ID.paramsWord p,k,c,z])).map _ |>.map _) = _
    rw [guardedCall_run _ _ _ _ _ _ _ _ _ hp,PMF.map_comp]
    by_cases h : (encodeTuple [ID.paramsWord p,k,c,z]).length≤B
    · simp only [allowed,h,true_or,and_self,decide_true,ite_true];rfl
    · simp [allowed,h,dec]
      exact congrArg PMF.pure dec

theorem fresh (p : ID.Params) (pw : W) (n B : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (vk t : W) : ID.verify1 p (impl p pw n B G S V hv) vk t = (uniformWord n).map (fun c => (c,c))  := by
  change ((MACChallengeID.challenge p n).run _ |>.map _ |>.map _) = _
  rw [MACChallengeID.run_challenge,PMF.map_comp,PMF.map_comp]
  congr 1; funext c
  change ((decodeTuple 2 (encodeTuple [c,c])).getD 0 [],(decodeTuple 2 (encodeTuple [c,c])).getD 1 []) = _
  rw [show 2 = [c,c].length from rfl,decodeTuple_encodeTuple]; rfl

noncomputable def mac (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) := impl p
  (MAC.paramsWord q) n (cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time)
  (PasswordMoves.draw p q.keyLen) (J.machine MAC.Alg.sign) (J.machine MAC.Alg.verify) (J.deterministic _ rfl)

noncomputable def signature (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) :=
  impl p (Signature.paramsWord q) n (cap p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
    (J.machine Signature.Alg.sign).time) ((wordMP (encodeTuple [Signature.paramsWord q])).andThenLin
      (J.machine Signature.Alg.keyGen)) (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify)
      (J.deterministic _ rfl)

end Foundations.SigChallengeIDActiveCalls

namespace Foundations.SigChallengeIDActiveCalls
open SigabaNeo SigChallengeID SigChallengeIDGuard Cslib

theorem finish_bit (p : ID.Params) (I : Impl ID.sig) (atk : ID.Attack) (vk sk : W)
    (s : ID.GameState) (i : ℕ) (c z : W) (hw : s.won=false)
    (hi : s.verifiers.getD i none = some (c,true)) :
    (ID.oracle p I atk vk sk (5,encodeTuple [unary i,z]) s).map (fun r => r.2.won) =
      (ID.verify2 p I vk c z).map (fun b => decide (b=encBit true)) := by
  have parse : decodeArgs 2 (encodeTuple [unary i,z])=some [unary i,z] := CPACipher.decodeArgs_encodeTuple [unary i,z]
  have ix : ID.decodeIndex (unary i)=some i := by simp [ID.decodeIndex,unary]
  simp only [List.getD_eq_getElem?_getD] at hi
  simp (config:={decide:=true}) [ID.oracle,parse,ix,hi,hw,PMF.map_comp,Function.comp_def]
  congr 1; funext b; by_cases h : b=encBit true <;> simp [h]

theorem mac_finish (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen) (s : ID.GameState) (i : ℕ) (c z : W)
    (hc : c.length=n) (hw : s.won=false) (hi : s.verifiers.getD i none = some (c,true))
    (signed : List (W × W)) (newPair : (c,z) ∉ signed) :
    let B := cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    (ID.oracle p (mac p q J n) ID.Attack.weakActive k k (5,encodeTuple [unary i,z]) s).map
      (fun r => r.2.won) =
    if (encodeTuple [ID.paramsWord p,k,c,z]).length≤B then
      MAC.forgeryWins q J k signed (encodeTuple [c,z]) else PMF.pure false := by
  intro B
  rw [finish_bit _ _ _ _ _ _ _ _ _ hw hi]
  have eq := (calls p (MAC.paramsWord q) n q.keyLen (PasswordMoves.draw p q.keyLen)
    (J.machine MAC.Alg.sign) (J.machine MAC.Alg.verify) (J.deterministic _ rfl) k c z hk.le).2
  change ID.verify2 p (mac p q J n) k c z = _ at eq
  rw [eq]
  dsimp only [B]
  by_cases h : (encodeTuple [ID.paramsWord p,k,c,z]).length≤cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
  · have msg : MAC.IsMsg q c := show c.length ∈ q.msgLens by rwa [hc]
    simp only [h,ite_true,MAC.forgeryWins,show decodeArgs 2 (encodeTuple [c,z])=some [c,z]
      from CPACipher.decodeArgs_encodeTuple [c,z],msg,newPair,and_self,MAC.accepts,MAC.verify,Glue.out1_eq_map J MAC.Alg.verify rfl]
    rfl
  · simp only [h,ite_false,PMF.pure_map];rfl

theorem sig_finish (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n∈q.msgLens) (vk sk : W) (hk : vk.length ≤ (J.machine Signature.Alg.keyGen).time)
    (s : ID.GameState) (i : ℕ) (c z : W) (hc : c.length=n) (hw : s.won=false)
    (hi : s.verifiers.getD i none = some (c,true)) (signed : List (W × W))
    (newMsg : c ∉ signed.map Prod.fst) :
    let B := cap p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time (J.machine Signature.Alg.sign).time
    (ID.oracle p (signature p q J n) ID.Attack.active vk sk (5,encodeTuple [unary i,z]) s).map
      (fun r => r.2.won) =
    if (encodeTuple [ID.paramsWord p,vk,c,z]).length≤B then
      (Signature.verify q J vk c z).map (fun b => decide (Signature.IsMsg q c ∧
        b=[true] ∧ c ∉ signed.map Prod.fst)) else PMF.pure false := by
  intro B
  rw [finish_bit _ _ _ _ _ _ _ _ _ hw hi]
  have eq := (calls p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
    ((GlueP.wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen))
    (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify) (J.deterministic _ rfl) vk c z hk).2
  change ID.verify2 p (signature p q J n) vk c z = _ at eq
  rw [eq]
  dsimp only [B]
  by_cases h : (encodeTuple [ID.paramsWord p,vk,c,z]).length≤cap p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time (J.machine Signature.Alg.sign).time
  · have msg : Signature.IsMsg q c := show c.length ∈ q.msgLens by rwa [hc]
    simp only [h,ite_true,msg,newMsg,not_false_eq_true,and_true,true_and,Signature.verify,Glue.out1_eq_map J Signature.Alg.verify rfl]
    rfl
  · simp only [h,ite_false,PMF.pure_map];rfl

end Foundations.SigChallengeIDActiveCalls
