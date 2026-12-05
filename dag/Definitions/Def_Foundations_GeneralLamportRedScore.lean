import Definitions.Def_Foundations_GeneralLamportRedCanonical
import Definitions.Def_Foundations_GeneralLamportRedInline

/-! Clocked canonical-packet scoring. Compare the candidate message to the
saved signing log before invoking the concrete native verifier. A repeated
message receives the same rejecting oversized signature as a malformed packet. -/
namespace Foundations.GeneralLamport.Native.RedScore
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
abbrev W := List Bool
def N (a : Config) := 100*(RedHandler.L a+Candidate.width a+(Signature.paramsWord a.q).length+1)
def dummy (a : Config) := List.replicate a.ids.length (VerifyPack.fill a.p.outLen)
def pk (a : Config) (ys : List W) := encodeTuple [Signature.paramsWord a.q,encodeTuple ys]
def emptyState (a : Config) := RedHandler.state (pk a (dummy a)) [] []

noncomputable def openP (a : Config) := route (N a) [1,2]
  (cat (field (N a) 1) (blank 2 (lit (emptyState a)) (field (N a) 2)))

theorem open_run (a : Config) (o st : W) (h : (encodeTuple [o,st]).length≤N a) :
    (openP a).M.run (encodeTuple [o,st])=PMF.pure (o++if st=[] then emptyState a else st) := by
  rw [openP,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have hu := (field_len _ o (by simp : o∈[o,st])).trans h
  have hv := (field_len _ st (by simp : st∈[o,st])).trans h
  simp [cat,blank,lit,field,slice,ld,updApp,env,port,List.take_of_length_le,hu,hv]

def writer (a : Config) := cat (field (N a) 3)
  (tuple [field (N a) 1,test 7 0 (lit (Candidate.badSig a)) (field (N a) 2)])

def prepP (a : Config) : Prog 42 :=
  .prim (.copy 8 1) ⨾ putW 6 [true] ⨾ appendP 6 8 (N a) ⨾ .prim (.eq 6 5 7) ⨾ (writer a).code 0

theorem flags (a : Config) : (prepP a).LoopFree ∧ (prepP a).CoinFree :=
  ⟨⟨trivial,loopFree_putW ..,loopFree_appendP ..,trivial,(writer a).lf _⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨coinFree_appendP ..,
      Bool.and_eq_true_iff.mpr ⟨rfl,(writer a).cf _⟩⟩⟩⟩⟩

noncomputable def prep (a : Config) : Stage :=
  ⟨parseM [1,2,3,4,5] (prepP a) (N a+1) (N a),_,cost_parseM_le _ (flags a).1 _ _⟩

theorem prep_run (a : Config) (m s pub xs t : W) (h : (encodeTuple [m,s,pub,xs,t]).length≤N a) :
    (prep a).M.run (encodeTuple [m,s,pub,xs,t])=
      PMF.pure (pub++encodeTuple [m,if true::m=t then Candidate.badSig a else s]) := by
  let ws := [m,s,pub,xs,t]
  have cap (v : W) (hv : v∈ws) : v.length≤N a := (field_len _ _ hv).trans h
  have hm := cap m (by simp [ws]);have hs := cap s (by simp [ws]);have hp := cap pub (by simp [ws])
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (flags a).1 (flags a).2 _ _ _ rfl (fun v hv => Nat.lt_succ_of_le (cap v hv)) h]
  rw [prepP,run_seq,run_prim,run_seq,run_putW,run_seq,run_appendP (by decide : (6:Fin 42)≠8),run_seq,run_prim]
  rw [(writer a).run_code _ _ (by simp [Prim.apply,ld,updApp,ws])]
  by_cases eq : true::m=t <;>
    simp [ws,Prim.apply,writer,put,cat,field,slice,ld,updApp,env,port,test,lit,value_tuple,
      Yao.QueryBytes.enc_zero,eq,List.take_of_length_le,hm,hs,hp]

noncomputable def verify (a : Config) : Stage :=
  ⟨Verify.verifier (Signature.paramsWord a.q) a.m0 (a.f (VerifyPack.fill a.p.outLen))
    a.v a.p.outLen a.ids.length a.level a.E (a.g.machine IterOneWay.Alg.eval),Verify.factor a.resources,
    Verify.cost a.resources a.m0 _ (a.bounded _ a.m0_valid) (a.images _ (by simp [VerifyPack.fill])) a.g rfl⟩

noncomputable def unbit := route 8 [1] (field 8 1)

theorem unbit_run (b : Bool) : unbit.M.run (encodeTuple [[b]])=PMF.pure [b] := by
  rw [unbit,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl (by simp [encodeTuple_single])]
  simp [field,slice,ld,updApp,env,port]

noncomputable def backend (a : Config) :=
  seq (openP a) (seq (prep a) (seq (verify a) unbit))

open Classical in
theorem verified (a : Config) (ys : List W) (hy : ys.length=a.ids.length)
    (hw : ∀ y∈ys,y.length=a.p.outLen) (m s : W) (hm : Signature.IsMsg a.q m) :
    (seq (verify a) unbit).M.run (encodeTuple [Signature.paramsWord a.q,encodeTuple ys,m,s]) =
    PMF.pure [decide (Accepts a.p.outLen a.f (a.targets ys m) s)] := by
  have v := Verify.verifier_run a.q a.v a.p.outLen a.ids.length a.level a.m0 a.E a.P a.encoder a.g a.f
    a.computes a.images m s ys hm (a.bounded _ hm) a.m0_valid (a.bounded _ a.m0_valid) hy hw
  change (verify a).M.run _ = PMF.pure (encodeTuple [Verify.verdict a.p.outLen a.f (a.targets ys m) s]) at v
  rw [followed _ _ _ _ v]
  by_cases ha : Accepts a.p.outLen a.f (a.targets ys m) s
  · simpa only [Verify.verdict,if_pos ha,decide_eq_true ha] using unbit_run true
  · simpa only [Verify.verdict,if_neg ha,decide_eq_false ha] using unbit_run false

open Classical in
theorem backend_run (a : Config) (ys : List W) (hy : ys.length=a.ids.length)
    (hw : ∀ y∈ys,y.length=a.p.outLen) (m s xs t : W) (hm : Signature.IsMsg a.q m)
    (st : W) (hstate : (if st=[] then emptyState a else st)=RedHandler.state (pk a ys) xs t)
    (h0 : (encodeTuple [encodeTuple [m,s],st]).length≤N a)
    (h1 : (encodeTuple [m,s,pk a ys,xs,t]).length≤N a) :
    (backend a).M.run (encodeTuple [encodeTuple [m,s],st])=
      PMF.pure [decide (Accepts a.p.outLen a.f (a.targets ys m) s ∧ true::m≠t)] := by
  classical
  have h := open_run a _ _ h0
  have join : encodeTuple [m,s]++RedHandler.state (pk a ys) xs t=encodeTuple [m,s,pk a ys,xs,t] := by
    simp [RedHandler.state,encodeTuple_cons,encodeTuple_nil]
  rw [hstate,join] at h
  rw [backend,followed _ _ _ _ h,followed _ _ _ _ (prep_run _ _ _ _ _ _ h1)]
  let sig := if true::m=t then Candidate.badSig a else s
  have eq : pk a ys++encodeTuple [m,sig]=encodeTuple [Signature.paramsWord a.q,encodeTuple ys,m,sig] := by
    simp [pk,encodeTuple_cons,encodeTuple_nil]
  rw [eq]
  rw [verified a ys hy hw m sig hm]
  by_cases he : true::m=t <;> simp [sig,he,Candidate.bad a ys hy]
end Foundations.GeneralLamport.Native.RedScore
