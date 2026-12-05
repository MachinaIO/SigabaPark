import Definitions.Def_Foundations_Impl_RSAHashWires
import Definitions.Def_Foundations_ShamirRoot

namespace Foundations.RSAHashStages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open RSAHashWires ShamirRoot GlueP GGMHM

def bytes (ks : List ℕ) := 2*ks.sum+ks.length

theorem enc_len (ws : List (List Bool)) : (encodeTuple ws).length=bytes (ws.map List.length) := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [encodeTuple_cons,bytes] at *;omega

noncomputable def routeN (N : ℕ) (ks : List ℕ) (e : Expr) : Stage :=
  ⟨RSAHashWires.machine N (wires N ks e),RSAHashWires.bound N (width N ks e),
    RSAHashWires.cost N _ _ (wires_len ..).le⟩

noncomputable def route (ks : List ℕ) (e : Expr) := routeN (bytes ks) ks e

theorem route_run (ks : List ℕ) (e : Expr) (ws : List (List Bool)) (hs : ws.map List.length=ks) :
    (route ks e).M.run (encodeTuple ws) = PMF.pure (eval id (encodeTuple ws) ws e) := by
  subst ks;rw [route,routeN,routing _ _ _ _ (enc_len ws),unpack_encode]

noncomputable def save (ks : List ℕ) (arg : Expr) (act : Stage) : Stage :=
  seq (route ks (.cat (.framed arg) .input)) (first (width (bytes ks) ks (.cat (.framed arg) .input)) act)

theorem save_run (ks : List ℕ) (arg : Expr) (act : Stage) (ws : List (List Bool)) (z : List Bool)
    (hs : ws.map List.length=ks) (hz : act.M.run (eval id (encodeTuple ws) ws arg)=PMF.pure z) :
    (save ks arg act).M.run (encodeTuple ws)=PMF.pure (encodeTuple (z::ws)) := by
  let a := eval id (encodeTuple ws) ws arg
  have h := route_run ks (.cat (.framed arg) .input) ws hs
  simp only [eval,frame_id,←encodeTuple_cons] at h
  rw [save,followed _ _ _ _ h]
  apply carried _ _ _ _ _ _ hz
  simp [width,encodeTuple_cons,eval_len,enc_len,hs]

def swapP (N : ℕ) : Prog 42 := .prim (.copy 3 2) ⨾ frmL 41 N [2,1,3]
def pickP : Prog 42 := .prim (.tail 3) ⨾ .ifBit 3 (.prim (.copy 41 2)) (.prim (.copy 41 1))

noncomputable def swap (N : ℕ) : Stage :=
  ⟨parseM [1,2] (swapP N) N N,KM*(50*N+50)^2,by
    apply (cost_parseM_le [1,2] (show (swapP N).LoopFree from ⟨trivial,lf_frmL ..⟩) N N).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [swapP,pcount,pcount_frmL]; omega⟩

noncomputable def pick (N : ℕ) : Stage :=
  ⟨parseM [1,2,3] pickP N N,KM*(50*N+50)^2,by
    apply (cost_parseM_le [1,2,3] (show pickP.LoopFree from ⟨trivial,trivial,trivial⟩) N N).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [pickP,pcount]; omega⟩

theorem swap_run (N : ℕ) (a x : List Bool) (hl : 2*a.length+2*x.length+2≤N) :
    (swap N).M.run (encodeTuple [a,x]) = PMF.pure (encodeTuple [x,a,x]) := by
  rw [swap,run_parseM _ (by unfold Reserved;decide) _ (show (swapP N).LoopFree from ⟨trivial,lf_frmL ..⟩)
    (show (swapP N).CoinFree from SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmL ..)) _ _ _ rfl
    (by simp;omega) (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  apply congrArg PMF.pure
  simp only [swapP,run_seq,run_prim,Prim.apply]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    simp (config:={decide:=true}) [ld,updApp,Function.update_apply];omega)]
  simp (config:={decide:=true}) [ld,updApp,Function.update_apply]

theorem pick_run (N : ℕ) (b a x : List Bool) (hl : 2*b.length+2*a.length+2*x.length+3≤N) :
    (pick N).M.run (encodeTuple [b,a,x]) = PMF.pure (if hd x.tail then a else b) := by
  rw [pick,run_parseM _ (by unfold Reserved;decide) _ (show pickP.LoopFree from ⟨trivial,trivial,trivial⟩)
    (show pickP.CoinFree from rfl) _ _ _ rfl (by simp;omega)
    (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  cases h : hd x.tail <;> simp (config:={decide:=true}) [pickP,run_seq,run_prim,run_ifBit,Prim.apply,ld,updApp,Function.update_apply,h]

/-- The selector is the payload bit of the first singleton frame. The other
machine's output can have arbitrary length and its law is marginalized. -/
noncomputable def branch (N : ℕ) (a b : Stage) : Stage :=
  let M := 4*(N+a.bound+b.bound+2)
  seq (routeN N [] (tuple [.input,.input]))
    (seq (first M a) (seq (swap M) (seq (first M b) (pick M))))

theorem branch_run (N : ℕ) (a b : Stage) (x : List Bool) (hx : x.length=N) :
    (branch N a b).M.run x = (if hd x.tail then a else b).M.run x := by
  let M := 4*(N+a.bound+b.bound+2)
  have hdup : (routeN N [] (tuple [.input,.input])).M.run x=PMF.pure (encodeTuple [x,x]) := by
    rw [routeN,routing _ _ _ _ hx,eval_tuple];rfl
  rw [branch,followed _ _ _ _ hdup,ShamirRoot.seq,Machine.run_andThenLin]
  have har : (first M a).M.run (encodeTuple [x,x]) = (a.M.run x).map (fun z=>encodeTuple [z,x]) := by
    rw [first,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simp [Prog.length_frame,encodeTuple_cons,encodeTuple_nil,M,hx];omega)]
    rfl
  change ((first M a).M.run _).bind _ = _
  rw [har,PMF.bind_map]
  trans (a.M.run x).bind (fun u => (b.M.run x).map (fun v => if hd x.tail then u else v))
  · apply RSATDF.MachAssembly.bind_congr_support
    intro u hu
    have hU := (ElGamalM.length_le_time_of_mem _ _ _ hu).trans (a.M.time_le_cost.trans a.cost)
    rw [Function.comp_apply,followed _ _ _ _ (swap_run M u x (by dsimp [M];omega)),ShamirRoot.seq,Machine.run_andThenLin]
    have hb : (first M b).M.run (encodeTuple [x,u,x]) = (b.M.run x).map (fun v=>encodeTuple [v,u,x]) := by
      rw [first,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simp [encodeTuple_cons,encodeTuple_nil,M];omega)]
      rfl
    rw [hb,PMF.bind_map,←PMF.bind_pure_comp]
    apply RSATDF.MachAssembly.bind_congr_support
    intro v hv
    have hV := (ElGamalM.length_le_time_of_mem _ _ _ hv).trans (b.M.time_le_cost.trans b.cost)
    exact pick_run M v u x (by dsimp [M];omega)
  · cases h : hd x.tail <;> simp [h]
    · exact PMF.map_id _
    · simp only [show ∀ u : List Bool, (b.M.run x).map (fun _ => u)=PMF.pure u from fun u => PMF.map_const _ _,
        PMF.bind_pure]

end Foundations.RSAHashStages
