import Definitions.Def_Foundations_GeneralLamportRedExtract
import Definitions.Def_Foundations_GeneralLamportRedDistinguish

/-! The inverter receives the complete simulated transcript. On every accepting
forgery it recovers the word in the specified freshly exposed coordinate. -/
namespace Foundations.GeneralLamport.Native.RedOutput
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape.Prog Cslib GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open RedScore (N)
noncomputable def takeOutput (a : Config) := route (4*N a+10) [1,2] (field (4*N a+10) 1)
noncomputable def finish (a : Config) (j : Position.Idx a) :=
  seq (RedDistinguish.clamp a) (seq (RedDistinguish.decode a) (seq (takeOutput a)
    (seq (first (RedHandler.L a) (RedHandler.enc a)) (RedExtract.stage a j))))

theorem extract (a : Config) (j : Position.Idx a) (ys : Position.Idx a→W) (m σ st : W)
    (hp : st.length≤RedHandler.L a) (hm : Signature.IsMsg a.q m) (hj : j∈a.P m)
    (ha : Accepts a.p.outLen a.f (a.targets (List.ofFn ys) m) σ) :
    (finish a j).M.run (pairOut (encodeTuple [m,σ]) st)=PMF.pure (extractWord (a.P m) j σ) := by
  have hml := a.bounded _ hm
  obtain ⟨ss,rfl,hw,hss⟩ := ha
  rw [Config.targets,select_ordered] at hss
  have hl : ss.length=(ordered (a.P m)).length := by simpa using congrArg List.length hss
  have hnum : ss.length≤a.ids.length := by
    rw [hl];exact (List.length_filter_le ..).trans_eq (List.length_finRange ..)
  have hsig := Glue.length_encodeTuple_eq ss _ hw
  have hs : (encodeTuple ss).length≤RedTable.width a := hsig.le.trans (Nat.mul_le_mul_right _ hnum)
  have hp1 : (encodeTuple [m,encodeTuple ss]).length≤RedHandler.L a := by
    simp [PRFMAC.length_two,RedHandler.L,RedTable.width] at *;omega
  have hp2 : (encodeTuple [mask (a.P m),encodeTuple ss]).length≤RedHandler.L a := by
    simp [PRFMAC.length_two,mask,RedHandler.L,RedTable.width] at *;omega
  let o := encodeTuple [m,encodeTuple ss]
  have bound : (pairOut o st).length≤N a := by rw [LamportR.length_pairOut];unfold N;change o.length≤_ at hp1;omega
  have outer : (encodeTuple [o,st]).length≤4*N a+10 := by rw [PRFMAC.length_two];unfold N;change o.length≤_ at hp1;omega
  have takeLaw : (takeOutput a).M.run (encodeTuple [o,st])=PMF.pure o := by
    rw [takeOutput,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl outer]
    simp [field,slice,ld,updApp,env,port,List.take_of_length_le (show o.length≤4*N a+10 by rw [PRFMAC.length_two] at outer;omega)]
  rw [finish,followed _ _ _ _ (run_truncMP _ _)]
  change _=PMF.pure (extractWord (a.P m) j (encodeTuple ss))
  have cut : Glue.cut (N a) id [] (pairOut o st)=pairOut o st := by simp [Glue.cut,bound]
  rw [cut]
  rw [followed _ _ _ _ (LamportPostU.safe_run _ _ _ bound),followed _ _ _ _ takeLaw,
    followed _ _ _ _ (carried _ _ _ _ [encodeTuple ss] hp1 (a.encoder.run m hm)),
    RedExtract.stage_run _ _ _ hj _ hw hl hp2]
end Foundations.GeneralLamport.Native.RedOutput
