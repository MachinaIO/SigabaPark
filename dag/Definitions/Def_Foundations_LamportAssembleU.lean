import Definitions.Def_Foundations_LamportPrepU
import Definitions.Def_Foundations_LamportSetU

/-! # Assembly of the initial state for Lamport's tape handler -/
namespace Foundations.LamportAssembleU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.LamportR Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM
open Foundations.LamportPrepU Foundations.LamportSetU

abbrev tags : List (Fin 42) := [13,35,33,34]

def cap (p : Params) := 32*((sigPw p).length + p.len + 2*p.msgLen + 2*p.msgLen*(2*p.len+1)+1)

def core (p : Params) : Prog 42 :=
  rdL 1 39 (cap p) tags ⨾ .prim (.copy 30 35) ⨾ replaceP p.len (2*p.msgLen) ⨾
  putW 6 (sigPw p) ⨾ frmL 7 (cap p) [6,11] ⨾ putW 14 [false] ⨾ frmL 41 (cap p) [7,35,34,14]

theorem lf (p : Params) : (core p).LoopFree :=
  ⟨lf_rdL ..,trivial,lf_replace ..,loopFree_putW ..,lf_frmL ..,loopFree_putW ..,lf_frmL ..⟩

theorem cf (p : Params) : (core p).CoinFree := by
  have a := cf_rdL (1 : Fin 42) 39 (cap p) tags
  have b := cf_replace p.len (2*p.msgLen)
  have c := coinFree_putW (6 : Fin 42) (sigPw p)
  have d := cf_frmL 7 (cap p) [6,11]
  have e := coinFree_putW (14 : Fin 42) [false]
  have f := cf_frmL 41 (cap p) [7,35,34,14]
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB,a,b,c,d,e,f]

noncomputable def machine (p : Params) := parseM [1,12] (core p) (cap p) (cap p)

theorem machine_run (p : Params) (xs ys : List (List Bool)) (j : ℕ) (y : List Bool)
    (hx : xs.length=2*p.msgLen) (hs : ys.length=2*p.msgLen) (hj : j<2*p.msgLen)
    (hw : ∀ z∈xs,z.length=p.len) (hv : ∀ z∈ys,z.length=p.len) (hy : y.length=p.len) :
    (machine p).run (encodeTuple [aux (2*p.msgLen) j y xs,encodeTuple ys]) =
      PMF.pure (encSt (stOf p ys xs j y)) := by
  let q := 2*p.msgLen
  let ws := [aux q j y xs,encodeTuple ys]
  let fs := [y,LamportResidueU.digits j,LamportResidueU.digits (q-1-j),encodeTuple xs]
  have ha := aux_length q j p.len y xs hj hy hx hw
  have lx := Glue.length_encodeTuple_eq xs p.len hw
  have ly := Glue.length_encodeTuple_eq ys p.len hv
  rw [hx] at lx
  rw [hs] at ly
  have lw : (encodeTuple ws).length < cap p := by
    simp only [ws,PRFMAC.length_two,ha,ly,cap,q]; omega
  have hws : ∀ x∈ws,x.length<cap p := fun x h => (LamportTapeHandler.component_le _ _ h).trans_lt lw
  have hfs : ∀ x∈fs,x.length<cap p := by
    intro x h
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [LamportResidueU.digits,cap,hy,lx,q] <;> omega
  let s : Store 42 := ld [1,12] ws
  change (machine p).run (encodeTuple ws) = _
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (lf p) (cf p) _ _ _ rfl hws lw.le]
  let s1 := Function.update (updApp s tags fs) 1 []
  have h1 : run (rdL 1 39 (cap p) tags) s = s1 := by
    apply run_rdL (by decide) _ tags fs [] _ rfl (by decide) (by decide) hfs
    · simp [s,ws,ld,updApp,aux,fs]
    · simp [s,ld,updApp,ws]
  have h2 : run (.prim (.copy 30 35)) s1 = cursor s1 j [] (encodeTuple ys) := by
    funext i
    by_cases h : i=30 <;> by_cases h' : i=11 <;> by_cases h'' : i=12 <;>
      simp_all [run_prim,Prim.apply,cursor,s1,s,fs,tags,ld,updApp,ws,LamportResidueU.digits,Function.update_apply]
  have h3 := replace_run p.len q j s1 ys y hs hj hv (by simp [s1,tags,fs,updApp,s,ld,ws]) hy
  let pk := encodeTuple (ys.set j y)
  have hp : pk.length=q*(2*p.len+1) := by
    rw [show pk=encodeTuple (ys.set j y) from rfl,Glue.length_encodeTuple_eq _ p.len, List.length_set,hs]
    intro z hz
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact hv _ hz
    · exact hy
  let s3 := Function.update (cursor (Function.update s1 13 []) 0 pk []) 6 (sigPw p)
  let s4 := Function.update (clrL s3 [6,11]) 7 (advInput p (ys.set j y))
  have h4 : run (frmL 7 (cap p) [6,11]) s3 = s4 := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl <;> simp [s3,cursor,hp,q,cap] <;> omega)]
    simp [s4,s3,cursor,s1,s,tags,ws,fs,ld,updApp,advInput,pk,sigPw]
  change PMF.pure (run (core p) s 41) = _
  rw [core,run_seq,h1,run_seq,h2,run_seq,h3,run_seq,run_putW]
  change PMF.pure (run (frmL 41 _ _) (run (putW 14 [false]) (run (frmL 7 _ _) s3)) 41) = _
  rw [h4,run_putW,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [s4,s3,s1,s,cursor,clrL,fs,tags,ld,updApp,advInput,PRFMAC.length_two,
        ws,sigPw,show encodeTuple (ys.set j y)=pk from rfl, hp,LamportResidueU.digits,lx,cap,q] <;> omega)]
  simp [s4,s3,cursor,s1,s,fs,tags,ld,updApp,ws,clrL,encSt,stOf,LamportResidueU.digits]

def assemCost (p : Params) :=
  let N := cap p
  let n := p.len
  let q := 2*p.msgLen
  KM*(N + 2*(8*N+2)+1 + (4*(8*N+2)+1+1+
    (q*(2*(2*n+1)+4)+1+(2*n+2)+(5*n+2)+(2*(q*(2*n+1))+1))+
    ((sigPw p).length+1)+(2*(5*N+2)+1)+2+(4*(5*N+2)+1))+1)^2

theorem machine_cost (p : Params) : (machine p).cost ≤ assemCost p := by
  apply (cost_parseM_le [1,12] (lf p) _ _).trans (le_of_eq ?_)
  simp only [assemCost,core,tags,pcount,pcount_rdL,pcount_putW,pcount_frmL,count_replace,
    List.length_nil,List.length_cons]
  ring

noncomputable def pre (p : Params) (k t : ℕ) (G : Machine) :=
  (withPublic G (owPw p k) p.len (2*p.msgLen) t).andThenLin (machine p)

theorem run_pre (p : Params) (k t : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (hfl : ∀ x : List Bool,x.length=p.len → (f x).length=p.len)
    (hv : 0<p.msgLen) (y : List Bool) (hy : y.length=p.len) :
    (pre p k t (g.machine IterOneWay.Alg.eval)).run y =
      (NumberKit.expSampler (2*p.msgLen) t).bind fun j => (uniformWords p.len (2*p.msgLen)).map
        (fun xs => encSt (stOf p (xs.map f) xs j y)) := by
  rw [pre,Machine.run_andThenLin,public_run p k t g f hf hfl _ (by omega) y hy,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler (by omega) hj
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hl,hw⟩ := mem_support_uniformWords hxs
  simp only [Function.comp_apply]
  exact machine_run p xs (xs.map f) j y hl (by simpa) hj' hw (by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact hfl u (hw u hu)) hy

end Foundations.LamportAssembleU
