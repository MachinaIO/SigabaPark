import Definitions.Def_Foundations_Yao_AuthRedTerminal

/-! Preserve the private state across terminal verification. The empty
snapshot rejects, independently of the output of the clocked computation. -/
namespace Foundations.Yao.AuthRedLast
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP GGMHM ElGamalM PrepWriter
abbrev W := List Bool
def openW (N : ℕ) := tuple [tuple [slice 1 0 N,slice 2 0 N],framed (slice 3 0 N)]
def pre (N : ℕ) : Prog 42 := .prim (.copy 4 2) ⨾ rdN 3 4 5 (N+1) ⨾ (openW N).code 0
noncomputable def start (N : ℕ) := parseM [1,2] (pre N) (N+1) (4*N+2)
theorem cert (N : ℕ) : (pre N).LoopFree ∧ (pre N).CoinFree :=
  ⟨⟨trivial,lf_rdN ..,(openW N).lf 0⟩,SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_rdN ..) ((openW N).cf 0))⟩

theorem run_start (N : ℕ) (Y raw rest : W) (hy : Y.length ≤ N) (hb : (Turing.MultiTapeTM.frame raw ++ rest).length ≤ N) :
    let w := Turing.MultiTapeTM.frame raw ++ rest
    (start N).run (encodeTuple [Y,w]) = PMF.pure (encodeTuple [encodeTuple [Y,w],Turing.MultiTapeTM.frame raw]) := by
  intro w
  let s := ld ([1,2] : List (Fin 42)) [Y,w]
  let u := Function.update s (4 : Fin 42) w
  let v := Function.update (Function.update u (3 : Fin 42) raw) 4 rest
  have hl := hb
  simp only [List.length_append,Turing.MultiTapeTM.length_frame] at hl
  have hh : run (rdN 3 4 5 (N+1)) u = v := by
    rw [run_rdN (by decide) (by decide) (by decide) raw rest _ _ (by simp [u,w]) (by simp [u,s,ld,updApp]) (by omega)]
    simp [v,u,s,ld,updApp]
  change w.length ≤ N at hb
  rw [start,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2 _ _ _ rfl
    (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> omega) (by rw [PRFMAC.length_two];omega)]
  change PMF.pure (run (pre N) s 41) = _
  rw [pre,run_seq,run_prim,show Prim.apply (.copy 4 2) s = u by simp [Prim.apply,u,s,ld,updApp],
    run_seq,hh,(openW N).run_code _ _ (by simp [v,u,s,ld,updApp])]
  simp [openW,value_tuple,framed,QueryBytes.enc_zero,slice,env,port,put,v,u,s,ld,updApp,
    List.take_of_length_le hb,List.take_of_length_le hy,List.take_of_length_le (by omega : raw.length ≤ N)]

def closeW (N : ℕ) := tuple [test 2 0 (slice 1 0 N) (lit [false]),slice 2 0 N]
noncomputable def finish (N : ℕ) := parseM [1,2] ((closeW N).code 0) (N+1) (4*N+2)

theorem run_finish (N : ℕ) (a raw : W) (ha : a.length ≤ N) (hs : (Turing.MultiTapeTM.frame raw).length ≤ N) :
    (finish N).run (encodeTuple [a,Turing.MultiTapeTM.frame raw]) = PMF.pure
      (encodeTuple [if raw = [] then [false] else a,Turing.MultiTapeTM.frame raw]) := by
  rw [finish,run_parseM _ (by unfold Reserved;decide) _ ((closeW N).lf 0) ((closeW N).cf 0) _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega) (by rw [PRFMAC.length_two];omega),
    (closeW N).run_code _ _ (by simp [ld,updApp])]
  cases raw <;> simp_all [closeW,value_tuple,test,slice,lit,put,QueryBytes.enc_zero,env,port,ld,updApp,hd,
    List.take_of_length_le,Turing.MultiTapeTM.frame]

def budget (p : Params) (κ T n : ℕ) := T + AuthRedChannel.bound p κ + 2*(n+1)+1
noncomputable def machine (p : Params) (k κ ι j T : ℕ) (M : Machine) :=
  let N := budget p κ T M.time
  let a := start N
  let b := AuthRedTerminal.machine p k κ ι j N M
  a.andThenLin ((Carry.onFirst b a.time).andThenLin (finish (a.time+b.time)))

set_option maxHeartbeats 650000 in
theorem law {p : Params} {k κ ι : ℕ} {G : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) G F) (j T : ℕ) (h : W → W) (Y : W)
    (s : AuthRedInline.S p κ) (hy : Y.length ≤ T) (hs : AuthRedInline.Valid p s) :
    let n := (G.machine PRF.Alg.eval).time
    (machine p k κ ι j T (G.machine PRF.Alg.eval)).run (encodeTuple [Y,AuthRedChannel.encode p κ s ++
      HostBatch.reply h (n+1) [zStar p ι]]) =
      (AuthRedInline.localO p ι κ F j h (3,Y) s).map fun r => encodeTuple [r.1,AuthRedChannel.encode p κ r.2] := by
  intro n
  let N := budget p κ T n
  let a := start N
  let b := AuthRedTerminal.machine p k κ ι j N (G.machine PRF.Alg.eval)
  let ref := (h (zStar p ι)).take (n+1)
  let raw := AuthRedState.encode p κ s
  let tag := Turing.MultiTapeTM.frame raw
  let es := tag ++ Turing.MultiTapeTM.frame ref
  let arg := encodeTuple [Y,es]
  have hy' : Y.length ≤ N := by unfold N budget;omega
  have hb : es.length ≤ N := by
    have he := AuthRedChannel.length_encode p κ s hs
    change tag.length ≤ _ at he
    have hr : ref.length ≤ n+1 := List.length_take_le ..
    simp only [es,List.length_append,Turing.MultiTapeTM.length_frame];unfold N budget;omega
  have ha := run_start N Y raw (Turing.MultiTapeTM.frame ref) hy' hb
  have hl := MLoop.length_le_time_of_mem_run a arg (encodeTuple [arg,tag]) (by rw [show a.run arg = _ from ha];simp [arg,es,tag])
  have ht : tag.length ≤ a.time := by rw [PRFMAC.length_two] at hl;omega
  have he : HostBatch.reply h (n+1) [zStar p ι] = Turing.MultiTapeTM.frame ref := by simp [HostBatch.reply,ref,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  rw [he]
  change ((start N).andThenLin ((Carry.onFirst b a.time).andThenLin (finish (a.time+b.time)))).run arg = _
  rw [Machine.run_andThenLin,show (start N).run arg = _ from ha,PMF.pure_bind,Machine.run_andThenLin]
  change ((Carry.onFirst b a.time).run (Turing.MultiTapeTM.frame arg ++ encodeTuple [tag])).bind _ = _
  rw [Carry.run_onFirst b a.time arg (encodeTuple [tag]) hl,PMF.bind_map]
  simp only [AuthRedInline.localO,AuthRedDriver.oracle,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,
    ite_false,ite_true,PMF.pure_map]
  cases s with
  | none =>
    have hn : raw = [] := rfl
    have hz : AuthRedInline.last p ι κ F j h Y none = [false] := by simp [AuthRedInline.last,bitW,AuthRedSeed.event]
    rw [hz]
    change _ = PMF.pure (encodeTuple [[false],tag])
    rw [← PMF.bind_const (p := b.run arg) (q := PMF.pure (encodeTuple [[false],tag]))]
    apply Probability.PMF.bind_congr_on_support
    intro out hout
    have ho := MLoop.length_le_time_of_mem_run b arg out hout
    have ho' : out.length ≤ a.time+b.time := ho.trans (Nat.le_add_left ..)
    have ht' : tag.length ≤ a.time+b.time := ht.trans (Nat.le_add_right ..)
    have hh := run_finish (a.time+b.time) out raw ho' ht'
    rw [if_pos hn] at hh
    simpa only [Function.comp_apply,Prog.encodeTuple_cons,Prog.encodeTuple_nil,tag] using hh
  | some secret =>
    obtain ⟨f,x,ρ⟩ := secret
    have hf := hs (f,x,ρ) rfl
    have runb := AuthRedTerminal.law hc j N h Y x f ρ hf.1 hf.2 hy' hb
    change b.run arg = _ at runb
    rw [runb,PMF.pure_bind]
    have ho := MLoop.length_le_time_of_mem_run b arg (AuthRedInline.last p ι κ F j h Y (some (f,x,ρ))) (by rw [runb];simp)
    have hne : raw ≠ [] := by change encodeTuple [_,_] ≠ [];simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Turing.MultiTapeTM.frame]
    let out := AuthRedInline.last p ι κ F j h Y (some (f,x,ρ))
    have ho' : out.length ≤ a.time+b.time := ho.trans (Nat.le_add_left ..)
    have ht' : tag.length ≤ a.time+b.time := ht.trans (Nat.le_add_right ..)
    have hh := run_finish (a.time+b.time) out raw ho' ht'
    rw [if_neg hne] at hh
    simpa only [Function.comp_apply,Prog.encodeTuple_cons,Prog.encodeTuple_nil,tag,raw,out,AuthRedChannel.encode] using hh

end Foundations.Yao.AuthRedLast
