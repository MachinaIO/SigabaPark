import Definitions.Def_Foundations_BonehBoyenPRFSigner
import Definitions.Def_Foundations_BonehBoyenRandomSigner
import Definitions.Def_Foundations_MerkleDamgard_LoopMachines

/-!
# SG signing at the Signature algorithm interface

The tape program routes the public header, PRF key and canonical scalar
message into the supplied PRF machine. A compiled modular reducer converts
its fixed-length answer into the nonce. The strong-signature core writes
the one-field signature result. The input message has l bits with
l ≤ floor(log₂ q), giving an injective scalar embedding of the word space.
-/
namespace Foundations.BonehBoyen.SGMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashWires RSAHashStages CurveField

def keyWord (g : Group) (a b : ℕ) (k : Word) := word g.q a ++ (word g.q b ++ k)
def slots (g : Group) (p : PRF.Params) (n l : ℕ) := [n,2*W g.q+p.keyLen,l]
def gp (p : PRF.Params) : PRG.Params := ⟨0,0,p.outLen⟩
def request (g : Group) (p : PRF.Params) (l : ℕ) :=
  tuple [.literal (PRF.paramsWord p),.drop (2*W g.q) (.reg 1),
    RandomSigner.padded l (Sampler.width g.q) (.reg 2)]
noncomputable def prf (p : PRF.Params) (i : Impl PRF.sig) : Stage :=
  ⟨i.machine PRF.Alg.eval,(i.machine PRF.Alg.eval).cost,le_rfl⟩
noncomputable def reducer (g : Group) (p : PRF.Params) : Stage :=
  ⟨ModuloChallenge.converter (gp p) g.q,_,ModuloChallenge.cost_converter ..⟩
def prefixArg (p : PRF.Params) := Expr.cat (.framed (.literal (PRG.paramsWord (gp p)))) (.reg 0)
def coreArg (g : Group) (l : ℕ) :=
  tuple [.take (W g.q) (.reg 3),.take (W g.q) (.drop (W g.q) (.reg 3)),
    RandomSigner.padded l (W g.q) (.reg 4),.take (W g.q) (.reg 0)]

noncomputable def stage (g : Group) (p : PRF.Params) (i : Impl PRF.sig) (n l : ℕ) : Stage :=
  let ks := slots g p n l
  let ks' := (2*p.outLen+1)::ks
  ShamirRoot.seq (save ks (request g p l) (prf p i))
    (ShamirRoot.seq (save ks' (prefixArg p) (reducer g p))
      (ShamirRoot.seq (route (ModuloChallenge.W (gp p)::ks') (coreArg g l)) (PRFSigner.core g)))

theorem value (u : Word) : wordNat u = val u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp_all [wordNat,val]

theorem framed_prf (p : PRF.Params) (i : Impl PRF.sig) (wf : PRF.WellFormed p i)
    (k x : Word) (hk : k.length=p.keyLen) (hx : x.length=p.inLen) (hp : 0<p.outLen) :
    ∃ y, y.length=p.outLen ∧ PRF.eval p i k x=PMF.pure y ∧
      (prf p i).M.run (encodeTuple [PRF.paramsWord p,k,x])=PMF.pure (encodeTuple [y]) := by
  obtain ⟨w,h⟩ := ElGamalM.run_pure_of_det _ (i.deterministic PRF.Alg.eval rfl) (encodeTuple [PRF.paramsWord p,k,x])
  let y := (decodeTuple 1 w).getD 0 []
  have he : PRF.eval p i k x=PMF.pure y := by
    simp [PRF.eval,PRF.evalWith,out1,Impl.run,h,y,PRF.sig]
  have len := wf k x hk hx y (by simp [he])
  obtain hc := MerkleDamgard.MDL.eq_frame_of_decode w y rfl (by intro hh; simp [hh] at len;omega)
  exact ⟨y,len,he,h.trans (congrArg PMF.pure (by simpa only [encodeTuple_single] using hc))⟩

theorem run (g : Group) (hv : g.curve.Valid) (hq : 1<g.q)
    (p : PRF.Params) (i : Impl PRF.sig) (wf : PRF.WellFormed p i)
    (hin : Sampler.width g.q=p.inLen) (hout : W g.q≤p.outLen)
    (hdr k : Word) (hk : k.length=p.keyLen) (l : ℕ) (hl : l≤g.q.log2)
    (a b m : Fin g.q) (hm : m.val<2^l) :
    (stage g p i hdr.length l).M.run (encodeTuple [hdr,keyWord g a b k,toBits l m.val]) =
      (SG.sign g p i ⟨a,b,k⟩ m).map
        (fun s => encodeTuple [SignMachine.signature g s.1 s.2]) := by
  let x := g.curve.desc.encScalar m.val
  have xeq : x=toBits (Sampler.width g.q) m.val := DHM.bitsLE_eq_toBits ..
  have wl : l≤W g.q := by
    have h := Nat.lt_size.mpr (Nat.log2_self_le (by omega : g.q≠0))
    change l≤g.q.size+1;omega
  have hq' : g.q≤2^p.outLen := (Nat.lt_size_self g.q).le.trans
    (Nat.pow_le_pow_right (by decide) (show g.q.size≤p.outLen by change g.q.size+1≤_ at hout;omega))
  have ho : 0<p.outLen := by change g.q.size+1≤_ at hout;omega
  obtain ⟨y,hy,he,raw⟩ := framed_prf p i wf k x hk (by rw [xeq,length_toBits,hin]) ho
  let r := val y%g.q
  have hr : r<g.q := Nat.mod_lt _ (by omega)
  let xs := [hdr,keyWord g a b k,toBits l m.val]
  let ks := slots g p hdr.length l
  have len : xs.map List.length=ks := by simp [xs,ks,slots,keyWord,hk,W,AdditivePad.word];omega
  have back (v : ℕ) (tail : Word) : (word g.q v ++ tail).drop (W g.q)=tail := by
    simpa only [AdditivePad.word,length_toBits] using List.drop_append_length (l₁:=word g.q v) (l₂:=tail)
  have headW (v : ℕ) (tail : Word) : (word g.q v ++ tail).take (W g.q)=word g.q v := by
    simpa only [AdditivePad.word,length_toBits] using List.take_append_length (l₁:=word g.q v) (l₂:=tail)
  have bk : (keyWord g a b k).drop (2*W g.q)=k := by
    rw [two_mul,←List.drop_drop];exact (congrArg _ (back a _)).trans (back b _)
  have req : eval id (encodeTuple xs) xs (request g p l) = encodeTuple [PRF.paramsWord p,k,x] := by
    simp [request,eval_tuple,eval,xs,bk,RandomSigner.padded,xeq,
      RandomSigner.pad _ _ _ (show l≤Sampler.width g.q by unfold Sampler.width;omega) hm]
  have one := save_run _ _ (prf p i) xs _ len (req ▸ raw)
  let zs := encodeTuple [y]::xs
  let ks' := (2*p.outLen+1)::ks
  have lz : zs.map List.length=ks' := by simp [zs,ks',len,encodeTuple_cons,encodeTuple_nil,hy]
  have ch : eval id (encodeTuple zs) zs (prefixArg p) = PRG.challengeWord (gp p) y := by
    simp [prefixArg,eval,zs,PRG.challengeWord,frame_id,encodeTuple_cons,encodeTuple_nil]
  letI : NeZero g.q := ⟨by omega⟩
  have conv := ModuloChallenge.run_converter (gp p) g.q hq' y hy
  let z := toBits (ModuloChallenge.W (gp p)) r
  have two := save_run ks' (prefixArg p) (reducer g p) zs z lz (ch ▸ conv)
  have lz' : (z::zs).map List.length = ModuloChallenge.W (gp p)::ks' := by simp [z,lz]
  have tz : z.take (W g.q)=word g.q r :=
    ModArith.take_toBits _ _ _ (by change W g.q≤p.outLen+2;omega)
  have last : eval id (encodeTuple (z::zs)) (z::zs) (coreArg g l) =
      encodeTuple (fields g.q [a.val,b.val,m.val,r]) := by
    simp [coreArg,eval_tuple,eval,zs,xs,keyWord,headW,back,RandomSigner.padded,
      RandomSigner.pad _ _ _ wl hm,tz,fields,AdditivePad.word]
  have three := (route_run _ _ _ lz').trans (congrArg PMF.pure last)
  rw [stage,followed _ _ _ _ one,followed _ _ _ _ two,followed _ _ _ _ three,
    PRFSigner.run g hv hq a b m ⟨r,hr⟩]
  change PMF.pure _ = (SG.sign g p i ⟨a,b,k⟩ m).map _
  by_cases h : a.val=m.val <;> simp [SG.sign,PRFSigner.answer,h,he,x,r,value,PRFSigner.exponent]

end Foundations.BonehBoyen.SGMachine
