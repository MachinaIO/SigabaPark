import Definitions.Def_Foundations_Winternitz_Chain
import Definitions.Def_Foundations_LamportEntryU

/-! # One re-entered Winternitz chain with a runtime unary iteration count -/
namespace Foundations.WinternitzChainU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def st (pw : List Bool) (c : ℕ) (x : List Bool) :=
  encodeTuple [encodeTuple [pw,x],unary c,MultiTapeTM.frame x]

def cap (pw : List Bool) (n d : ℕ) := 20*(pw.length+n+d+1)

abbrev fs : List (Fin 42) := [1,2,3]

def pick : Prog 42 := .ifBlank 2 (.prim (.copy 4 3)) (.prim (.tail 2) ⨾ .prim (.copy 4 1))

def stepP (pw : List Bool) (n B : ℕ) : Prog 42 :=
  pick ⨾ putW 5 (MultiTapeTM.frame pw) ⨾ .prim (.copy 6 4) ⨾ mvL 5 6 (2*n+1) ⨾ frmL 41 B [5,2,4]

noncomputable def stepM (pw : List Bool) (n N : ℕ) :=
  parseM fs (stepP pw n (N+1)) (N+1) N

noncomputable def finM (N : ℕ) := parseM fs (.prim (.copy 41 3)) (N+1) N

theorem lf (pw : List Bool) (n B : ℕ) : (stepP pw n B).LoopFree :=
  ⟨⟨trivial,trivial,trivial⟩,loopFree_putW ..,trivial,lf_mvL ..,lf_frmL ..⟩

theorem cf (pw : List Bool) (n B : ℕ) : (stepP pw n B).CoinFree := by
  have h1 := coinFree_putW (5 : Fin 42) (MultiTapeTM.frame pw)
  have h2 := cf_mvL (5 : Fin 42) 6 (2*n+1)
  have h3 := cf_frmL 41 B [5,2,4]
  simp only [Prog.CoinFree] at *
  simp [stepP,pick,Prog.coinFreeB,h1,h2,h3]

theorem length_st (pw x : List Bool) (c n d : ℕ) (hc : c≤d) (hx : x.length=n) :
    (st pw c x).length≤cap pw n d := by
  simp [st,encodeTuple_cons,encodeTuple_nil,length_frame,cap,unary,hx];omega

theorem fin_run (pw x : List Bool) (c n d : ℕ) (hc : c≤d) (hx : x.length=n) :
    (finM (cap pw n d)).run (st pw c x) = PMF.pure (MultiTapeTM.frame x) := by
  let ws := [encodeTuple [pw,x],unary c,MultiTapeTM.frame x]
  have hh := length_st pw x c n d hc hx
  change (encodeTuple ws).length ≤ _ at hh
  rw [finM,st,run_parseM fs (by unfold Reserved fs; decide) _ (by trivial) (by rfl) _ _ ws rfl
    (fun w h => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ h).trans hh)) hh]
  simp [run_prim,Prim.apply,ld,updApp,fs,ws]

theorem step_run (pw x y : List Bool) (c n d : ℕ) (hc : c≤d) (hx : x.length=n) (hy : y.length=n) :
    (stepM pw n (cap pw n d)).run (encodeTuple [MultiTapeTM.frame y,unary c,MultiTapeTM.frame x]) =
      PMF.pure (st pw (c-1) (if c=0 then x else y)) := by
  let z := if c=0 then x else y
  let N := cap pw n d
  let ws := [MultiTapeTM.frame y,unary c,MultiTapeTM.frame x]
  let s := ld fs ws
  let s1 := Function.update (Function.update s 2 (unary (c-1))) 4 (MultiTapeTM.frame z)
  have hz : z.length=n := by dsimp [z];split <;> assumption
  have hz' : (MultiTapeTM.frame z).length=2*n+1 := by rw [length_frame,hz]
  have hh : (encodeTuple ws).length≤N := by
    simp [ws,N,cap,encodeTuple_cons,encodeTuple_nil,length_frame,unary,hx,hy];omega
  have hp : run pick s=s1 := by
    cases c with
    | zero =>
      funext i
      by_cases hi : i=2 <;> simp [pick,run_ifBlank,s,s1,ws,z,unary,ld,updApp,Prim.apply,run_prim,fs,Function.update_apply,hi]
    | succ c =>
      simp [pick,run_ifBlank,s,s1,ws,z,unary,ld,updApp,Prim.apply,run_prim,fs,List.replicate_succ]
  change (stepM pw n N).run (encodeTuple ws)=_
  rw [stepM,run_parseM fs (by unfold Reserved fs; decide) _ (lf ..) (cf ..) _ _ ws rfl
    (fun w h => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ h).trans hh)) hh]
  change PMF.pure (run (stepP pw n (N+1)) s 41)=_
  rw [stepP,run_seq,hp,run_seq,run_putW,run_seq,run_prim,run_seq,run_mvL (by decide : (5 : Fin 42) ≠ 6)]
  let a := Function.update (Function.update s1 5 (MultiTapeTM.frame pw)) 6 (MultiTapeTM.frame z)
  have he : (MultiTapeTM.frame z).take (2*n+1)=MultiTapeTM.frame z := by rw [← hz',List.take_length]
  have hd : (MultiTapeTM.frame z).drop (2*n+1)=[] := by rw [← hz',List.drop_length]
  let b := Function.update (Function.update a 5 (MultiTapeTM.frame pw ++ MultiTapeTM.frame z)) 6 []
  change PMF.pure (run (frmL 41 (N+1) [5,2,4])
    (Function.update (Function.update a 5 (a 5 ++ (a 6).take (2*n+1))) 6 ((a 6).drop (2*n+1))) 41)=_
  have ha5 : a 5=MultiTapeTM.frame pw := by simp [a]
  have ha6 : a 6=MultiTapeTM.frame z := by simp [a]
  rw [ha5,ha6,he,hd]
  change PMF.pure (run (frmL 41 (N+1) [5,2,4]) b 41)=_
  rw [run_frmL 41 _ [5,2,4] b (by decide) (by decide) (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> simp [b,a,s1,N,cap,length_frame,unary,hz] <;> omega)]
  simp [b,a,s1,s,ws,fs,ld,updApp,st,encodeTuple_cons,encodeTuple_nil,z]


noncomputable def machine (G : Machine) (pw : List Bool) (n d : ℕ) :=
  let N := cap pw n d
  MLoop.loopMachine G (stepM pw n N) (finM N) N d

theorem machine_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0<p.len)
    (c : ℕ) (hc : c≤p.iters) (x : List Bool) (hx : x.length=p.len) :
    (machine (g.machine IterOneWay.Alg.eval) (owPw p k) p.len p.iters).run (st (owPw p k) c x) =
      PMF.pure (MultiTapeTM.frame (f^[c] x)) := by
  let pw := owPw p k
  let N := cap pw p.len p.iters
  let G := g.machine IterOneWay.Alg.eval
  let R := stepM pw p.len N
  let S := LamportMap.kernel G R
  let Inv (j : ℕ) (z : List Bool) := ∃ (r : ℕ) (u : List Bool),
    r≤j ∧ r≤p.iters ∧ u.length=p.len ∧ z=st pw r u
  have one (r : ℕ) (hr : r≤p.iters) (u : List Bool) (hu : u.length=p.len) :
      S (st pw r u) = PMF.pure (st pw (r-1) (if r=0 then u else f u)) := by
    simp only [S,LamportMap.kernel,st,Glue.decL_encodeTuple,List.headD_cons,List.tail_cons]
    rw [← PMF.bind_const (G.run (encodeTuple [pw,u])) (PMF.pure _)]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    rw [out_g p k f g hf hfl hn u hu w hw]
    exact step_run pw u (f u) r p.len p.iters hr hu (hfl u hu)
  have hr : ∀ j z, Inv (j+1) z → ∃ u rest,z = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = S z := by
    rintro j z ⟨r,u,_,_,_,rfl⟩
    refine ⟨_,_,encodeTuple_cons ..,?_⟩
    simp only [S,LamportMap.kernel,st,Glue.decL_encodeTuple,List.headD_cons,List.tail_cons]
    rfl
  have hi : ∀ j z, Inv (j+1) z → ∀ y ∈ (S z).support, Inv j y := by
    rintro j z ⟨r,u,hj,hp,hu,rfl⟩ y hy
    rw [one r hp u hu,PMF.mem_support_pure_iff] at hy
    refine ⟨r-1,_,by omega,by omega,?_,hy⟩
    split <;> first | exact hu | exact hfl u hu
  have hk (j r : ℕ) (hj : r≤j) (hp : r≤p.iters) (u : List Bool) (hu : u.length=p.len) :
      Iterate.kpow S j (st pw r u) = PMF.pure (st pw 0 (f^[r] u)) := by
    induction j generalizing r u with
    | zero =>
      obtain rfl : r=0 := by omega
      rfl
    | succ j ih =>
      change (S (st pw r u)).bind (Iterate.kpow S j) = _
      rw [one r hp u hu,PMF.pure_bind]
      cases r with
      | zero => simpa using ih 0 (by omega) (by omega) u hu
      | succ r =>
        simpa [Function.iterate_succ_apply] using ih r (by omega) (by omega) (f u) (hfl u hu)
  change (MLoop.loopMachine G R (finM N) N p.iters).run _ = _
  rw [MLoop.run_loopMachine S Inv hr hi N p.iters _ ⟨c,x,hc,hc,hx,rfl⟩
    (length_st pw x c p.len p.iters hc hx),hk p.iters c hc hc x hx,PMF.pure_bind]
  apply fin_run pw _ 0 p.len p.iters (by omega)
  induction c generalizing x with
  | zero => exact hx
  | succ c ih => rw [Function.iterate_succ_apply]; exact ih (by omega) (f x) (hfl x hx)

def stepCost (pw : List Bool) (n N : ℕ) := KM * (N+3*(8*(N+1)+2)+
  (10+(2*pw.length+2)+(2*(2*n+1)+1)+(3*(5*(N+1)+2)+1))+2)^2

def finCost (N : ℕ) := KM*(N+3*(8*(N+1)+2)+1+2)^2

theorem machine_cost (G : Machine) (pw : List Bool) (n d : ℕ) :
    let N := cap pw n d
    (machine G pw n d).cost ≤ KL*(N+d+stepCost pw n N+finCost N+1)^8*G.cost^6 := by
  let N := cap pw n d
  have hs : (stepM pw n N).cost ≤ stepCost pw n N := by
    apply (cost_parseM_le fs (lf ..) _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [stepCost,fs,stepP,pick,pcount,pcount_putW,length_frame,pcount_mvL,pcount_frmL]
    <;> omega
  have hq : (finM N).cost ≤ finCost N := by
    simpa [finM,fs,finCost,pcount] using
      cost_parseM_le fs (show (Prog.prim (.copy (41 : Fin 42) 3)).LoopFree from trivial) (N+1) N
  apply (MLoop.cost_loopMachine_le_pow G (stepM pw n N) (finM N) N d).trans
  apply Nat.mul_le_mul_right
  apply (loopC_le ..).trans
  gcongr

theorem deterministic (G : Machine) (h : G.Deterministic) (pw : List Bool) (n d : ℕ) :
    (machine G pw n d).Deterministic := by
  apply MLoop.deterministic_loopMachine _ _ _ h
  · exact LamportEntryU.det_parse _ _ _ _ (cf ..)
  · exact LamportEntryU.det_parse _ _ _ _ (by rfl)

end Foundations.WinternitzChainU
