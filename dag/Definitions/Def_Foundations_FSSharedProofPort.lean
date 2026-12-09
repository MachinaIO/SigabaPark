import Definitions.Def_Foundations_FSLoggedHashPort
import Definitions.Def_Foundations_FSMixedWidthProof

/-! Statement-only simulation on the same four-field cache packet returned by the public hash tape.
A proof call prepends a tagged challenge entry, even when the coordinate is already occupied. -/
namespace Foundations.FSSharedProofPort
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming
open SigabaNeo.Tape.Prog GlueP GGMHM Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open FSStatementSimulator (limit)
def tail (y : ROM.Word) (s : ROM.State) :=
  [y,FSCacheTape.wire s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]
def input (pw y : ROM.Word) (s : ROM.State) := encodeTuple (encodeTuple [pw,y]::tail y s)
def expr (N : ℕ) :=
  let f := field N
  let a := tuple [f 4,f 1]
  tuple [tuple [f 1,f 3], cat (framed (tuple [a,lit [false],f 2])) (f 5),
    cat (framed a) (f 6), f 7]
noncomputable def output (N : ℕ) := route N [1,2,3,4,5,6,7] (expr N)
noncomputable def install (N : ℕ) := ShamirRoot.seq (FSConversationInstall.unpack N) (output N)
noncomputable def host (M : Machine) (N : ℕ) :=
  (Carry.onFirst M N).andThenLin (install (limit N M.time)).M
theorem install_law (N : ℕ) (y t c z : ROM.Word) (s : ROM.State)
    (bound : (encodeTuple (encodeTuple [t,c,z]::tail y s)).length≤N) :
    (install N).M.run (encodeTuple (encodeTuple [t,c,z]::tail y s))=PMF.pure
      (FSLoggedHashPort.packet (result s y (t,z) c).1 (result s y (t,z) c).2) := by
  let tr := encodeTuple [t,c,z]
  let T := FSCacheTape.wire s.table
  let sl := encodeTuple s.schemeLog
  let pl := encodeTuple s.publicLog
  have cap (w : ROM.Word) (hw : w∈tr::tail y s) := (field_len _ _ hw).trans bound
  have ht := cap tr (by simp)
  have hy := cap y (by simp [tail])
  have hT := cap T (by simp [tail,T])
  have hs := cap sl (by simp [tail,sl])
  have hp := cap pl (by simp [tail,pl])
  have flatten : (FSConversationInstall.unpack N).M.run (encodeTuple (tr::tail y s))=
      PMF.pure (encodeTuple ([t,c,z]++tail y s)) := by
    rw [FSConversationInstall.unpack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl bound]
    dsimp [T,sl,pl] at hT hs hp
    simp [FSConversationInstall.flat,value_tuple,cat,field,slice,env,port,ld,updApp,tail,
      List.take_of_length_le ht,List.take_of_length_le hy,List.take_of_length_le hT,
      List.take_of_length_le hs,List.take_of_length_le hp,encodeTuple_cons,List.append_assoc]
    rw [List.take_of_length_le (by simpa [tr,encodeTuple_cons] using ht)]
    simp [List.append_assoc,tr,encodeTuple_cons,encodeTuple_nil]
  rw [install,followed _ _ _ _ flatten]
  have mid : (encodeTuple ([t,c,z]++tail y s)).length≤N := by
    simp [tail,GGM.length_encodeTuple'] at bound ⊢;omega
  have fit (w : ROM.Word) (hw : w∈[t,c,z]++tail y s) := (field_len _ _ hw).trans mid
  have a := fit t (by simp);have b := fit c (by simp);have k := fit z (by simp)
  rw [output,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl mid]
  change T.length≤N at hT
  dsimp [T,sl,pl] at hT hs hp
  simp [expr,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,tail,
    List.take_of_length_le,a,b,k,hy,hT,hs,hp,FSLoggedHashPort.packet,result,record,program,
    coordinate,FSCacheTape.wire,FSCacheTape.tagged,GGM.encE,encodeTuple_cons]
  rw [List.take_of_length_le (by simpa [FSCacheTape.wire,FSCacheTape.tagged] using hT)]

theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (n N : ℕ) (y : R.Y)
    (hp : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hh : p.chalLen≤n) (s : ROM.State) (hi : (input (SigmaProtocol.paramsWord R p) (R.encY y) s).length≤N) :
    (host (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen) N).run (input (SigmaProtocol.paramsWord R p) (R.encY y) s) =
      (simulated p I y s (R.encY y)).map (fun r => FSLoggedHashPort.packet r.1 r.2) := by
  let M := FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen
  let S := install (limit N M.time)
  let target (tr : ROM.Word) := S.M.run (encodeTuple (tr::tail (R.encY y) s))
  let w := encodeTuple [SigmaProtocol.paramsWord R p,R.encY y]
  have hr : (host M N).run (input (SigmaProtocol.paramsWord R p) (R.encY y) s)=(M.run w).bind target := by
    rw [host,Machine.run_andThenLin,input,encodeTuple_cons,Carry.run_onFirst M N w (encodeTuple (tail (R.encY y) s)) hi,PMF.bind_map]
    apply congrArg (PMF.bind (M.run w))
    funext tr
    simp only [target,encodeTuple_cons,Function.comp_apply,S]
  rw [hr,show M.run w=_ from FSMixedWidthProof.transcript p I n y hp hy hh,PMF.bind_bind,simulated,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [PMF.bind_map,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro tz ht
  apply install_law
  have mem : encodeTuple [tz.1,c,tz.2] ∈ (M.run w).support := by
    rw [show M.run w=_ from FSMixedWidthProof.transcript p I n y hp hy hh]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,(PMF.mem_support_map_iff ..).mpr ⟨tz,ht,rfl⟩⟩
  have htr := MLoop.length_le_time_of_mem_run M w _ mem
  simp only [input,encodeTuple_cons,Turing.MultiTapeTM.length_frame,List.length_append] at hi htr ⊢
  dsimp only [limit];omega



open ElGamalM
def installBudget (N : ℕ) := 500000*(KM*(10000*(N+1))^2)*(KM*(10000*(N+1))^2)
theorem install_price (N : ℕ) : (install N).bound ≤ installBudget N := by
  have a : (FSConversationInstall.unpack N).bound≤KM*(10000*(N+1))^2 := by
    simp [FSConversationInstall.unpack,route,FSConversationInstall.flat,field,slice,cat,tuple,lit,framed];gcongr <;> omega
  have b : (output N).bound≤KM*(10000*(N+1))^2 := by
    simp [output,route,expr,field,slice,cat,tuple,lit,framed];gcongr <;> omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b

theorem price (M : Machine) (N : ℕ) :
    (host M N).cost ≤ 500000*(Carry.onFirstFactor N*M.cost)*installBudget (limit N M.time) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le ..))
    ((install _).cost.trans (install_price _))

end Foundations.FSSharedProofPort
