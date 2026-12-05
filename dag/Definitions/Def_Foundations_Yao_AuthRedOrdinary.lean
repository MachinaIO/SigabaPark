import Definitions.Def_Foundations_Yao_AuthRedChannel
import Definitions.Def_Foundations_Yao_PrepCost

/-! Ordinary-channel adapter. It samples once, calls the guarded hybrid kernel,
and installs the private snapshot from those same coins exactly on acceptance. -/
namespace Foundations.Yao.AuthRedOrdinary
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Cslib GlueP GGMHM ElGamalM PrepWriter

set_option maxRecDepth 4000
set_option maxHeartbeats 2500000

abbrev W := List Bool
def field (i : Fin 40) (N : ℕ) := slice i 0 N
def layout (p : Params) (κ N : ℕ) := tuple [
  tuple [cat (field 1 N) (lit (Turing.MultiTapeTM.frame (AuthRedQuery.dummy p))),
    cat (lit [false]) (field 2 N),field 38 N],
  field 3 N,tuple [field 1 N,slice 38 0 (coinCount p κ)]]
def openP (p : Params) (κ N : ℕ) := rdN (3 : Fin 42) 2 4 (N+1) ⨾ (layout p κ N).code 0
noncomputable def start (p : Params) (κ N : ℕ) :=
  parseCM [1,2] (OneShotSeed.count p κ) (openP p κ N) (N+1) (4*N+2)

theorem open_cert (p : Params) (κ N : ℕ) : (openP p κ N).LoopFree ∧ (openP p κ N).CoinFree :=
  ⟨⟨lf_rdN ..,(layout p κ N).lf 0⟩,SchnorrM.SchnorrImpl.cf_seq (cf_rdN ..) ((layout p κ N).cf 0)⟩

def pending (p : Params) (κ : ℕ) (q bank old seed : W) :=
  encodeTuple [KernelGuard.orig (AuthRedQuery.extend p q) false bank seed,old,
    encodeTuple [q,seed.take (coinCount p κ)]]

theorem run_start (p : Params) (κ N : ℕ) (q old bank : W) (hq : q.length ≤ N)
    (hb : (Turing.MultiTapeTM.frame old ++ bank).length ≤ N) (hs : OneShotSeed.count p κ ≤ N) :
    (start p κ N).run (encodeTuple [q,Turing.MultiTapeTM.frame old ++ bank]) =
      (uniformWord (OneShotSeed.count p κ)).map (pending p κ q bank old) := by
  have hh := hb
  simp only [List.length_append,Turing.MultiTapeTM.length_frame] at hh
  let es := Turing.MultiTapeTM.frame old ++ bank
  rw [start,run_parseCM _ (by unfold Reserved;decide) _ _ (open_cert ..).1 (open_cert ..).2 _ _ _ rfl
    (by intro w hw;rcases List.mem_cons.mp hw with rfl|hw; exact Nat.lt_succ_of_le hq
        rcases List.mem_singleton.mp hw with rfl;omega) (by rw [PRFMAC.length_two];omega)]
  apply Probability.PMF.map_congr_on_support
  intro seed hc
  have hn : seed.length = OneShotSeed.count p κ := BitString.mem_support_uniformList_iff.mp hc
  let s := Function.update (ld ([1,2] : List (Fin 42)) [q,es]) 38 seed
  let v := Function.update (Function.update s 3 old) 2 bank
  have hr : run (rdN 3 2 4 (N+1)) s = v := by
    rw [run_rdN (by decide) (by decide) (by decide) old bank _ _
      (by simp [s,ld,updApp,es]) (by simp [s,ld,updApp]) (by omega)]
    simp [v,s,ld,updApp]
  change run (openP p κ N) s 41 = _
  rw [openP,run_seq,hr,(layout p κ N).run_code _ _ (by simp [v,s,ld,updApp])]
  simp [layout,value_tuple,PrepWriter.put,QueryBytes.enc_zero,env,field,slice,cat,lit,port,v,s,ld,updApp,
    pending,KernelGuard.orig,AuthRedQuery.extend,List.take_of_length_le hq,
    List.take_of_length_le (by omega : bank.length ≤ N),
    List.take_of_length_le (by omega : seed.length ≤ N),List.take_of_length_le (by omega : old.length ≤ N)]

def finishW (N : ℕ) (ans state : Fin 40) := tuple [field ans N,framed (field state N)]
def select (N : ℕ) : Prog 42 := .ifBlank 2
    (.ifBit 5 ((finishW N 4 3).code 0) ((finishW N 6 6).code 0)) ((finishW N 6 2).code 0)
def closeP (N : ℕ) := rdL (1 : Fin 42) 7 (N+1) [4,5] ⨾ select N
noncomputable def stop (N : ℕ) := parseM [1,2,3] (closeP N) (N+1) (6*N+3)

theorem close_cert (N : ℕ) : (closeP N).LoopFree ∧ (closeP N).CoinFree :=
  ⟨⟨lf_rdL ..,⟨⟨(finishW N 4 3).lf 0,(finishW N 6 6).lf 0⟩,(finishW N 6 2).lf 0⟩⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨(finishW N 4 3).cf 0,(finishW N 6 6).cf 0⟩,(finishW N 6 2).cf 0⟩)⟩

def packed (ans raw : W) := encodeTuple [ans,Turing.MultiTapeTM.frame raw]
def result (valid : Bool) (ans old snap : W) :=
  if old = [] then (if valid then packed ans snap else packed [] []) else packed [] old

theorem run_stop (N : ℕ) (ans old snap : W) (b : Bool)
    (ha : (HandlerSeed.pack (ans,b)).length ≤ N) (ho : old.length ≤ N) (hn : snap.length ≤ N) :
    (stop N).run (encodeTuple [HandlerSeed.pack (ans,b),old,snap]) = PMF.pure (result b ans old snap) := by
  have h := ha
  simp only [HandlerSeed.pack,PRFMAC.length_two,List.length_singleton] at h
  let s := ld ([1,2,3] : List (Fin 42)) [HandlerSeed.pack (ans,b),old,snap]
  let v := Function.update (updApp s [4,5] [ans,[b]]) 1 []
  have hr : run (rdL 1 7 (N+1) [4,5]) s = v := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw;rcases List.mem_cons.mp hw with rfl|hw;omega
      rcases List.mem_singleton.mp hw with rfl;simp;omega
    · simp [s,ld,updApp,HandlerSeed.pack]
    · simp [s,ld,updApp]
  rw [stop,run_parseM _ (by unfold Reserved;decide) _ (close_cert ..).1 (close_cert ..).2 _ _ _ rfl
    (by intro w hw;simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl <;> omega) (by rw [PRFMAC.length_three];omega)]
  change PMF.pure (run (closeP N) s 41) = _
  have write (i j : Fin 40) := (finishW N i j).run_code 0 v (by simp [v,s,ld,updApp])
  rw [closeP,run_seq,hr,select,run_ifBlank]
  have v2 : v 2 = old := by simp [v,s,ld,updApp]
  have v5 : v 5 = [b] := by simp [v,s,ld,updApp]
  rw [v2]
  cases b <;> by_cases he : old = [] <;>
    simp only [he,ite_true,ite_false,run_ifBit,v5,hd,List.headD_cons,Bool.false_eq_true,↓reduceIte,write] <;>
    simp [he,finishW,packed,result,value_tuple,QueryBytes.enc_zero,framed,field,
      slice,env,port,put,v,s,ld,updApp,List.take_of_length_le hn,
      List.take_of_length_le ho,List.take_of_length_le (by omega : ans.length ≤ N)]


def inputBound (p : Params) (κ T : ℕ) := T + AuthRedChannel.bound p κ + HandlerSeed.L κ p.gates + OneShotSeed.count p κ
def extBound (p : Params) (T : ℕ) := T + 2*p.inputs+1
noncomputable def kernel (p : Params) (k κ ι j T : ℕ) (M : Machine) :=
  let t := extBound p T
  HybridReduction.kernel (PrepMachine.machine p k κ ι j false t) M p k κ ι t

theorem kernel_law {p : Params} {k κ ι : ℕ} {g : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) g F) (j T : ℕ) :
    HandlerSeed.KernelRuns (kernel p k κ ι j T (g.machine PRF.Alg.eval)) p ι κ F j false (extBound p T) :=
  HybridReduction.realizes hc (PrepMachine.prepares p k κ ι j false (extBound p T) F)

def carryBound (p : Params) (κ T : ℕ) :=
  let N := inputBound p κ T
  2*(2*(extBound p T)+4*N+5)+2*N+2*(4*N+2)+3

noncomputable def machine (p : Params) (k κ ι j T : ℕ) (M : Machine) :=
  let K := kernel p k κ ι j T M
  let C := carryBound p κ T
  (start p κ (inputBound p κ T)).andThenLin ((Carry.onFirst K C).andThenLin (stop (K.time+C)))

theorem law {p : Params} {k κ ι : ℕ} {g : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) g F) (j T : ℕ) (h : W → W) (q : W)
    (s : AuthRedInline.S p κ) (hq : q.length ≤ T) (hs : AuthRedInline.Valid p s) :
    let bank := HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)
    (machine p k κ ι j T (g.machine PRF.Alg.eval)).run (encodeTuple [q,AuthRedChannel.encode p κ s ++ bank]) =
      (oneShotS p (AuthRedInline.sample p ι κ F j h) (0,q) s).map fun r =>
        encodeTuple [r.1,AuthRedChannel.encode p κ r.2] := by
  intro bank
  let old := AuthRedState.encode p κ s
  let N := inputBound p κ T
  let K := kernel p k κ ι j T (g.machine PRF.Alg.eval)
  let C := carryBound p κ T
  let qe := AuthRedQuery.extend p q
  have ht : qe.length ≤ extBound p T := by simp [qe,AuthRedQuery.extend,AuthRedQuery.dummy,Turing.MultiTapeTM.length_frame,extBound];omega
  have hb : bank.length+1 ≤ HandlerSeed.L κ p.gates := HandlerSeed.bound ι p.gates κ h false
  have ho := AuthRedChannel.length_encode p κ s hs
  have hstate : (Turing.MultiTapeTM.frame old ++ bank).length ≤ N := by
    change (Turing.MultiTapeTM.frame old).length ≤ _ at ho
    rw [List.length_append];dsimp [N,inputBound];omega
  have hl := hstate
  simp only [List.length_append,Turing.MultiTapeTM.length_frame] at hl
  have hn : OneShotSeed.count p κ ≤ N := by dsimp [N,inputBound];omega
  have hq' : q.length ≤ N := by dsimp [N,inputBound];omega
  rw [machine,Machine.run_andThenLin]
  change ((start p κ N).run (encodeTuple [q,Turing.MultiTapeTM.frame old ++ bank])).bind _ = _
  rw [run_start p κ N q old bank hq' hstate hn, PMF.bind_map]
  let fseed := fun seed : W =>
    let r := OneShotSeed.result p ι κ F j false false qe bank seed
    result r.2 r.1 old (encodeTuple [q,seed.take (coinCount p κ)])
  have sampleLaw : ((uniformWord (OneShotSeed.count p κ)).bind fun seed =>
      ((Carry.onFirst K C).andThenLin (stop (K.time+C))).run (pending p κ q bank old seed)) =
      (uniformWord (OneShotSeed.count p κ)).map fseed := by
    rw [← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro seed hseed
    have hd : seed.length = OneShotSeed.count p κ := BitString.mem_support_uniformList_iff.mp hseed
    let arg := KernelGuard.orig qe false bank seed
    let snap := encodeTuple [q,seed.take (coinCount p κ)]
    let r := OneShotSeed.result p ι κ F j false false qe bank seed
    have hk : K.run arg = PMF.pure (HandlerSeed.pack r) := kernel_law hc j T qe false bank seed ht hb ⟨h,rfl⟩ hd
    have hsn : snap.length ≤ 4*N+2 := by
      have := List.length_take_le (coinCount p κ) seed
      have hh : coinCount p κ ≤ N := (Nat.le_add_right ..).trans hn
      simp only [snap,PRFMAC.length_two];omega
    have harg : arg.length ≤ 2*(extBound p T)+4*N+5 := by
      simp only [arg,KernelGuard.orig,PRFMAC.length_three,List.length_cons];omega
    have hcarry : (Turing.MultiTapeTM.frame arg ++ encodeTuple [old,snap]).length ≤ C := by
      dsimp only [C,carryBound];change _ ≤ 2*(2*(extBound p T)+4*N+5)+2*N+2*(4*N+2)+3
      rw [List.length_append,Turing.MultiTapeTM.length_frame,PRFMAC.length_two];omega
    have hh := MLoop.length_le_time_of_mem_run K arg (HandlerSeed.pack r) (by simp [hk])
    rw [Machine.run_andThenLin]
    change ((Carry.onFirst K C).run (Turing.MultiTapeTM.frame arg ++ encodeTuple [old,snap])).bind _ = _
    rw [Carry.run_onFirst _ _ _ _ hcarry,hk,PMF.pure_map,PMF.pure_bind]
    have hlen := hcarry
    simp only [List.length_append,Turing.MultiTapeTM.length_frame,PRFMAC.length_two] at hlen
    exact run_stop (K.time+C) r.1 old snap r.2 (hh.trans (Nat.le_add_right ..))
      (by omega) (by omega)
  change ((uniformWord (OneShotSeed.count p κ)).bind (fun seed => ((Carry.onFirst K C).andThenLin (stop (K.time+C))).run (pending p κ q bank old seed))) = _
  refine sampleLaw.trans ?_
  cases s with
  | some z =>
    rcases z with ⟨f,x,ρ⟩
    have hne : old ≠ [] := by
      change encodeTuple [_,_] ≠ []
      simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Turing.MultiTapeTM.frame]
    simp only [oneShotS,PMF.pure_map]
    change (uniformWord _).map _ = PMF.pure (packed [] old)
    simp only [fseed,result,if_neg hne]
    exact PMF.map_const _ _
  | none =>
    have hold : old = [] := rfl
    cases he : authQuery p q with
    | none =>
      have hp : OneShotParse.parse p false qe = none := (AuthRedQuery.parse ..).trans he
      simp [fseed,OneShotSeed.result,hp,hold,result,oneShotS,he,packed,AuthRedChannel.encode,AuthRedState.encode]
      exact PMF.map_const _ _
    | some z =>
      obtain ⟨f,x⟩ := z
      have hp : OneShotParse.parse p false qe = some (f,x) := (AuthRedQuery.parse ..).trans he
      simp only [oneShotS,he,PMF.map_comp,AuthRedInline.sample,AuthRedSeed.sampled]
      apply Probability.PMF.map_congr_on_support
      intro seed hr
      have hs' := AuthRedState.snapshot p ι κ q seed x f (BitString.mem_support_uniformList_iff.mp hr) he
      simp only [fseed,hold,result,OneShotSeed.result,Bool.false_eq_true,ite_false,hp,ite_true,
        AuthRedSeed.answer,packed,Function.comp_apply,AuthRedChannel.encode,hs',bank]

end Foundations.Yao.AuthRedOrdinary
