import Definitions.Def_Foundations_GQIDVerifier
import Definitions.Def_Foundations_GQView
/-! # Public-key sampler for an encoded GQ identification conversation
The challenge is sampled first. The fixed-challenge simulator receives the public
key, then its two output fields are interleaved with the saved challenge. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Foundations.GQIDPassiveTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashStages RSAHashWires SigmaShares GQTape
def simArg (w n e : ℕ) := tuple [.literal (toBits w n),.literal (toBits w e),.reg 2,.reg 0]
def reply (w : ℕ) := tuple [firstField 0 w,.reg 1,secondField 0 w w]
noncomputable def sampler (P k h n e s : ℕ) :=
  let w := k+1
  seq (save [P,w] (.literal []) (SigmaORView.coins h))
    (seq (save [h,P,w] (simArg w n e) (simulate k w h s))
      (route [limbs2 w w,h,P,w] (reply w)))
theorem run (pw : List Bool) (k h n e s : ℕ) [NeZero n] (hn : 1<n)
    (hw : n<2^(k+1)) (he : e<2^(k+1)) (y : U n) :
    (sampler pw.length k h n e s).M.run (encodeTuple [pw,word (k+1) y])=
      (uniformWord h).bind fun c => (GQSample.coins (k+1) s n).map fun z =>
        encodeTuple [word (k+1) (z^e/y^(val c)),c,word (k+1) z] := by
  let w := k+1
  have start := save_law [pw.length,w] (.literal []) (SigmaORView.coins h) [pw,word w y] (by simp [word])
  change _=((SigmaORView.coins h).M.run []).map _ at start
  rw [SigmaORView.coins_run] at start
  rw [sampler,ShamirRoot.seq,Machine.run_andThenLin,start,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have len : c.length=h := BitString.length_of_mem_support_uniformList hc
  have bound : val c<2^h := by simpa [←len] using val_lt c
  have mid := save_law [h,pw.length,w] (simArg w n e) (simulate k w h s) [c,pw,word w y] (by simp [word,len])
  simp only [simArg,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at mid
  change _=((simulate k w h s).M.run (encodeTuple [toBits w n,toBits w e,word w y,c])).map _ at mid
  have law := simulate_run k w h s n e (val c) hn hw he bound y
  dsimp only at law
  rw [←RSATDF.InvModP.word_eq len (v:=val c) rfl] at law
  rw [law,PMF.map_comp] at mid
  rw [Function.comp_apply,ShamirRoot.seq,Machine.run_andThenLin,simArg,mid,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  let t := word w (z^e/y^(val c))
  let a := word w z
  let ws := [encodeTuple [t,a],c,pw,word w y]
  have f := firstField_eval ws 0 t a rfl
  have g := secondField_eval ws 0 t a rfl
  have lt : t.length=w := by simp [t,word]
  have la : a.length=w := by simp [a,word]
  rw [lt] at f;rw [lt,la] at g
  have frame : (encodeTuple [t,a]).length=limbs2 w w := (SigmaORView.len_report (t,a)).trans (by rw [lt,la])
  change (route _ (reply w)).M.run (encodeTuple ws)=PMF.pure _
  rw [route_run _ _ ws (by simp [ws,frame,len,word,w])]
  simp only [reply,eval_tuple,List.map_cons,List.map_nil,f,g,eval,List.map_id]
  rfl
end Foundations.GQIDPassiveTape
