import Definitions.Def_Foundations_FSChallengeSplice
import Definitions.Def_Foundations_Cascade_PacketChain

/-! # Physical second-pass controller for Fiat–Shamir signature forking in the ROM
The first pass returns an index and its payload. The controller splices the two
packed vectors at that run-time index, restores the same private state for the
second pass, and preserves both original vectors and the first result for extraction. -/
namespace Foundations.FSForkController
open Cslib SigabaNeo ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter FSChallengeSplice
open Cslib.Probability
def index {r : ℕ} (j : Option (Fin r)) := List.replicate (j.elim 0 Fin.val) false
def result {r : ℕ} (j : Option (Fin r)) (v : ROM.Word) := encodeTuple [index j,v]
def headW (B : ℕ) := tuple [tuple [field B 5,field B 3,field B 4],field B 2,field B 1,field B 3,field B 4]
def code (B : ℕ) : Prog 42 := .prim (.copy 8 1) ⨾ rdL 8 39 (B+1) [5,6] ⨾ (headW B).code 0
theorem flags (B : ℕ) : (code B).LoopFree ∧ (code B).CoinFree :=
  ⟨⟨trivial,lf_rdL ..,(headW B).lf _⟩,EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_rdL ..) ((headW B).cf _))⟩
noncomputable def head (B : ℕ) : Stage :=
  ⟨parseM [1,2,3,4] (code B) (B+1) B,KM*(B+4*(8*(B+1)+2)+pcount (code B)+2)^2,cost_parseM_le _ (flags B).1 _ _⟩
def tailW (B : ℕ) := tuple [tuple [field B 2,field B 1],field B 3,field B 4,field B 5]
noncomputable def inner (r ℓ : ℕ) : Stage :=
  ⟨FSIndexedSplice.machine r ℓ (r*ℓ),_,FSIndexedSplice.cost ..⟩
noncomputable def machine (r ℓ B : ℕ) := carry (head B) (fun _ => inner r ℓ) (fun n => route n [1,2,3,4,5] (tailW n))

theorem start (B : ℕ) (idx val state a b : ROM.Word) (fit : (encodeTuple [encodeTuple [idx,val],state,a,b]).length≤B) :
    (head B).M.run (encodeTuple [encodeTuple [idx,val],state,a,b])=
      PMF.pure (encodeTuple [encodeTuple [idx,a,b],state,encodeTuple [idx,val],a,b]) := by
  let ws := [encodeTuple [idx,val],state,a,b]
  have l (w : ROM.Word) (hw : w∈ws) : w.length≤B := (field_len ws w hw).trans fit
  have p := l _ (by show encodeTuple [idx,val]∈ws;simp [ws])
  have ix : idx.length≤B := (field_len [idx,val] _ (by simp)).trans p
  have va : val.length≤B := (field_len [idx,val] _ (by simp)).trans p
  rw [head,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (fun w hw => Nat.lt_succ_of_le (l w hw)) fit]
  simp only [code,run_seq,run_prim]
  rw [run_rdL (x:=8) (d:=39) (by decide) (B+1) [5,6] [idx,val] [] _ rfl (by decide) (by decide)
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega) (by simp [ws,Prim.apply,ld,updApp]) rfl]
  rw [(headW B).run_code _ _ (by simp [ws,Prim.apply,ld,updApp,Function.update_apply])]
  simp (config:={decide:=true}) [ws,headW,value_tuple,field,slice,put,env,port,ld,updApp,
    Prim.apply,Function.update_apply,Yao.QueryBytes.enc_zero,List.take_of_length_le ix,List.take_of_length_le p,
    List.take_of_length_le (l state (by simp [ws])),List.take_of_length_le (l a (by simp [ws])),List.take_of_length_le (l b (by simp [ws]))]

theorem run {r ℓ : ℕ} (B : ℕ) (j : Option (Fin r)) (val state : ROM.Word) (a b : Fin r → BitString ℓ)
    (fit : (encodeTuple [result j val,state,pack a,pack b]).length≤B) :
    (machine r ℓ B).M.run (encodeTuple [result j val,state,pack a,pack b])=
      PMF.pure (encodeTuple [encodeTuple [state,pack (j.elim b (fun i => Forking.splice i a b))],result j val,pack a,pack b]) := by
  apply pure_carry _ _ _ _ (encodeTuple [index j,pack a,pack b]) (pack (j.elim b (fun i => Forking.splice i a b)))
    [state,result j val,pack a,pack b] (start _ _ _ _ _ _ fit)
  · intro _
    cases j with
    | none => simpa [inner,index] using FSIndexedSplice.law r ℓ (r*ℓ) [] (pack a) (pack b) (by simp) (length a).le (length b).le
    | some i => exact FSChallengeSplice.run i a b
  · intro h
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
    have l := fun w hw => List.take_of_length_le ((field_len _ w hw).trans h)
    simp (config:={decide:=true}) [tailW,value_tuple,field,slice,env,port,ld,updApp,Function.update_apply,
      l (pack (j.elim b (fun i => Forking.splice i a b))) (by simp),l state (by simp),l (result j val) (by simp),l (pack a) (by simp),l (pack b) (by simp)] 
end Foundations.FSForkController
