import Definitions.Def_Foundations_CramerShoup_Answer
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Machine
import Definitions.Def_Foundations_EncryptThenSignPublicStop
import Definitions.Def_Foundations_NonceHistoryTape
import Definitions.Def_Foundations_SaltedChosenSigner

/-! # Public stopping test for the tight signcryption hop on tape

The two histories contain the actual framed ciphertexts and their encryption
components. The machine checks both histories and runs the base verifier on
the identity-bound message before returning the public stop bit. -/
namespace Foundations.EncryptThenSignStopTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open EncryptThenSignIntegrity (W CT Keys)
open LinearSigma.Generic (stage stage_run)
def wire (z : CT) := encodeTuple [z.1,z.2]
theorem inj : Function.Injective wire := by
  intro x y eq
  have h := encodeTuple_injective eq
  simpa [Prod.ext_iff] using h

theorem member (B T : ℕ) (x : W) (l : List W) (hx : x.length≤B) (hl : l.length≤T)
    (hw : ∀ y∈l,y.length≤B) :
    (NonceHistoryTape.machine B T).run (encodeTuple [x,encodeTuple l])=PMF.pure [decide (x∈l)] := by
  have le := GenericThresholdDec.tuple_bound l T B hl hw
  have hcap : (encodeTuple [x,encodeTuple l]).length < NonceHistoryTape.cap B T := by
    simp [PRFMAC.length_two,NonceHistoryTape.cap];nlinarith
  rw [NonceHistoryTape.machine,GlueP.run_parseM _ (by unfold GlueP.Reserved;decide) _
    (NonceHistoryTape.flags ..).1 (NonceHistoryTape.flags ..).2 _ _ _ rfl
    (by simp;rw [PRFMAC.length_two] at hcap;omega) hcap.le,
    NonceHistoryTape.scan_run _ _ x l _ rfl rfl rfl hl (fun y hy => Nat.lt_succ_of_le (hw y hy))]

def arrange (B : ℕ) (pw pk rid : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 7 3).seq <|
  (Move.copy 8 4).seq <|
  (Move.write 9 7 (by decide)).seq <|
  (Move.write 9 8 (by decide)).seq <|
  (Move.write 10 9 (by decide)).seq <|
  (Move.write 10 5 (by decide)).seq <|
  (Move.copy 7 3).seq <|
  (Move.write 11 7 (by decide)).seq <|
  (Move.write 11 6 (by decide)).seq <|
  (Move.literal 7 rid).seq <|
  (Move.write 12 3 (by decide)).seq <|
  (Move.write 12 7 (by decide)).seq <|
  (Move.literal 7 pw).seq <|
  (Move.write 13 7 (by decide)).seq <|
  (Move.literal 7 pk).seq <|
  (Move.write 13 7 (by decide)).seq <|
  (Move.write 13 12 (by decide)).seq <|
  (Move.write 13 4 (by decide)).seq <|
  (Move.write 1 10 (by decide)).seq <|
  (Move.write 1 11 (by decide)).seq <|
  (Move.write 1 13 (by decide))
theorem arrangeLaw (B : ℕ) (pw pk rid c v fs cs : W) (hpw : pw.length≤B) (hpk : pk.length≤B) (hrid : rid.length≤B) (hc : c.length≤B) (hv : v.length≤B) (hfs : fs.length≤B) (hcs : cs.length≤B) :
    (router (arrange B pw pk rid).block).run (encodeTuple [c,v,fs,cs])=PMF.pure (encodeTuple [encodeTuple [encodeTuple [c,v],fs],encodeTuple [c,cs],encodeTuple [pw,pk,encodeTuple [c,rid],v]]) := by
  rw [run_move]
  · simp [arrange,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [arrange,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def rotate (B : ℕ)  : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 3 (by decide))
theorem rotateLaw (B : ℕ) (a b c : W) (ha : a.length≤B) (hb : b.length≤B) (hc : c.length≤B) :
    (router (rotate B ).block).run (encodeTuple [a,b,c])=PMF.pure (encodeTuple [b,c,a]) := by
  rw [run_move]
  · simp [rotate,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [rotate,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega


def decideStop (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 6 [true]).seq <| (Move.literal 7 [false]).seq <|
  (Move.equal 3 6 8).seq <| Move.choose 4 (Move.copy 1 7)
    (Move.choose 5 (Move.copy 1 8) (Move.copy 1 7))

theorem stopLaw (B : ℕ) (w : W) (whole comp : Bool) (hw : w.length≤B) (hb : 1≤B) :
    (router (decideStop B).block).run (encodeTuple [w,[whole],[comp]]) =
      PMF.pure [(!whole && comp) && decide (w=[true])] := by
  rw [run_move]
  · cases whole <;> cases comp <;> simp [decideStop,Move.seq,Move.write,Move.read,Move.copy,Move.equal,Move.literal,Move.choose,
      inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd,peel]
  · simp [GGM.length_encodeTuple',cap];omega
  · cases whole <;> cases comp <;> simp [decideStop,Move.seq,Move.write,Move.read,Move.copy,Move.equal,Move.literal,Move.choose,
      inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd,cap,peel] <;> omega

noncomputable def machine (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (pk rid : W) :=
  let Z := 32*(B+1)
  let M := NonceHistoryTape.machine B T
  let V := RevocationTree.Call.single (s.machine Signature.Alg.verify)
  stage Z (arrange Z (Signature.paramsWord b) pk rid) M
    (stage Z (rotate Z) M (stage Z (rotate Z) V (router (decideStop Z).block)))

theorem law (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (pk rid : W) (ct : CT) (l : List CT)
    (hb : 1≤B) (hpk : pk.length≤B) (hr : rid.length≤B) (hp : (Signature.paramsWord b).length≤B)
    (ht : (s.machine Signature.Alg.verify).time≤B)
    (hc : (wire ct).length≤B) (hl : l.length≤T) (hw : ∀ z∈l,(wire z).length≤B)
    (hfull : (encodeTuple (l.map wire)).length≤B) (hcomp : (encodeTuple (l.map Prod.fst)).length≤B) :
    (machine B T b s pk rid).run (encodeTuple [ct.1,ct.2,encodeTuple (l.map wire),encodeTuple (l.map Prod.fst)]) =
      (Signature.verify b s pk (encodeTuple [ct.1,rid]) ct.2).map (fun v =>
        [decide (ct∉l ∧ ct.1∈l.map Prod.fst) && decide (v=[true])]) := by
  let Z := 32*(B+1)
  let fs := encodeTuple (l.map wire)
  let cs := encodeTuple (l.map Prod.fst)
  let a := encodeTuple [wire ct,fs]
  let d := encodeTuple [ct.1,cs]
  let v := encodeTuple [Signature.paramsWord b,pk,encodeTuple [ct.1,rid],ct.2]
  let w := decide (ct∈l)
  let c := decide (ct.1∈l.map Prod.fst)
  have lengths (z : CT) (h : (wire z).length≤B) : z.1.length≤B ∧ z.2.length≤B := by simp [wire,PRFMAC.length_two] at h;omega
  obtain ⟨h₁,h₂⟩ := lengths ct hc
  have ha : a.length≤Z := by dsimp [a,Z];rw [PRFMAC.length_two];change _ + 2*(encodeTuple (l.map wire)).length+2≤_;omega
  have hd : d.length≤Z := by simp [d,cs,Z,PRFMAC.length_two];omega
  have hv : v.length≤Z := by simp [v,Z,GGM.length_encodeTuple'];omega
  have whole : (NonceHistoryTape.machine B T).run a=PMF.pure [w] := by
    have h := member B T (wire ct) (l.map wire) hc (by simpa using hl)
      (by intro z hz;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz;exact hw y hy)
    simpa [a,fs,w,inj.eq_iff] using h
  have comp : (NonceHistoryTape.machine B T).run d=PMF.pure [c] := member B T _ _ h₁ (by simpa using hl)
    (by intro z hz;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz;exact (lengths y (hw y hy)).1)
  have ver : (RevocationTree.Call.single (s.machine Signature.Alg.verify)).run v=Signature.verify b s pk (encodeTuple [ct.1,rid]) ct.2 := by
    rw [RevocationTree.Call.single_run,Signature.verify,Glue.out1_eq_map s Signature.Alg.verify rfl] <;> rfl
  let result := (Signature.verify b s pk (encodeTuple [ct.1,rid]) ct.2).map (fun ans =>
    [decide (ct∉l ∧ ct.1∈l.map Prod.fst) && decide (ans=[true])])
  change _=result
  have big : B≤Z := by dsimp [Z];omega
  have route0 := arrangeLaw Z (Signature.paramsWord b) pk rid ct.1 ct.2 fs cs
    (hp.trans big) (hpk.trans big) (hr.trans big) (h₁.trans big) (h₂.trans big) (hfull.trans big) (hcomp.trans big)
  have finish : (stage Z (rotate Z) (RevocationTree.Call.single (s.machine Signature.Alg.verify))
      (router (decideStop Z).block)).run (encodeTuple [[c],v,[w]])=result := by
    unfold result
    rw [← PMF.bind_pure_comp]
    apply stage_run _ _ _ _ _ _ [[w],[c]] _ _ (rotateLaw Z [c] v [w] (by simp;omega) hv (by simp;omega)) ver
    · simp [GGM.length_encodeTuple',cap];omega
    · intro z hz
      have small := (ElGamalR.length_out1_le s Signature.Alg.verify _ _ z hz).trans (ht.trans big)
      simpa [w,c,Bool.and_assoc,Function.comp_def] using stopLaw Z z w c small (by omega)
  have mid : (stage Z (rotate Z) (NonceHistoryTape.machine B T)
      (stage Z (rotate Z) (RevocationTree.Call.single (s.machine Signature.Alg.verify))
      (router (decideStop Z).block))).run (encodeTuple [[w],d,v])=result := by
    have e := stage_run Z (rotate Z) _ _ _ d [v,[w]] (PMF.pure [c]) (fun _ => result)
      (rotateLaw Z [w] d v (by simp;omega) hd hv) comp (by simp [cap,GGM.length_encodeTuple'];omega)
      (by intro z hz
          obtain rfl : z=[c] := by simpa using hz
          exact finish)
    simpa using e
  have e := stage_run Z _ _ _ _ a [d,v] (PMF.pure [w]) (fun _ => result)
    route0 whole (by simp [cap,GGM.length_encodeTuple'];omega)
    (by intro z hz
        obtain rfl : z=[w] := by simpa using hz
        exact mid)
  simpa only [PMF.pure_bind,machine,fs,cs,Z] using e

end Foundations.EncryptThenSignStopTape
