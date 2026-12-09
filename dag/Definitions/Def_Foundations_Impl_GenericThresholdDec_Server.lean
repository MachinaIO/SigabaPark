import Definitions.Def_Foundations_Impl_GenericThresholdDec_Authenticate
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Bounds
import Definitions.Def_Foundations_Impl_GenericThresholdSig_Select

/-! # Route a threshold decryption to the server's indexed ciphertext component -/
namespace Foundations.GenericThresholdDec.Server
set_option maxHeartbeats 2000000
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open GenericThresholdSig (Word)
open GenericThresholdSig.SelectTape (select select_run state)

def ins : List (Fin 42) := [1,2,3,4]
def route (B n : ℕ) (pw : Word) : Prog 42 :=
  rdN 21 2 39 (B+1) ⨾ rdN 6 2 39 (B+1) ⨾ .prim (.tail 21) ⨾ .prim (.copy 20 3) ⨾
  select B n ⨾ putW 7 pw ⨾ frmL 8 B [7,6,23] ⨾ frmL 41 (8*B+4) [8,4]
noncomputable def prep (B n : ℕ) (pw : Word) := parseM ins (route B n pw) (B+1) B

theorem shape (B n : ℕ) (pw : Word) : (route B n pw).LoopFree ∧ (route B n pw).CoinFree := by
  have h := GenericThresholdSig.SelectTape.skip_shape B n
  have a := cf_rdN (21:Fin 42) 2 39 (B+1)
  have b := cf_rdN (6:Fin 42) 2 39 (B+1)
  have c := cf_rdN (23:Fin 42) 20 39 (B+1)
  have f := cf_frmL 8 B [7,6,23]
  have g := cf_frmL 41 (8*B+4) [8,4]
  have u := coinFree_putW (7:Fin 42) pw
  constructor
  · exact ⟨lf_rdN ..,lf_rdN ..,trivial,trivial,⟨h.1,lf_rdN ..⟩,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩
  · have e := h.2
    simp only [Prog.CoinFree] at *
    simp [route,select,Prog.coinFreeB, *]

theorem prep_run (B n : ℕ) (tw pw sk d : Word) (cs : List Word) (i : Fin cs.length)
    (hn : cs.length ≤ n) (hi : i.val+1 ≤ B) (hp : pw.length ≤ B) (hs : sk.length ≤ B)
    (hd : d.length ≤ B) (hc : ∀ c ∈ cs, c.length ≤ B)
    (hx : (encodeTuple [tw,serverKey i sk,encodeTuple cs,d]).length ≤ B) :
    (prep B n pw).run (encodeTuple [tw,serverKey i sk,encodeTuple cs,d]) =
    PMF.pure (encodeTuple [encodeTuple [pw,sk,cs[i]],d]) := by
  let vs := [tw,serverKey i sk,encodeTuple cs,d]
  let s := ld ins vs
  let a := Function.update (Function.update s 2 []) 6 sk
  have hw (w : Word) (h : w ∈ vs) : w.length < B+1 := by
    have e := List.le_sum_of_mem (List.mem_map_of_mem (f:=fun z : Word => 2*z.length+1) h)
    change (encodeTuple vs).length ≤ B at hx
    exact Nat.lt_succ_of_le (((by omega : w.length ≤ 2*w.length+1).trans e).trans ((GGM.length_encodeTuple' vs) ▸ hx))
  rw [prep,run_parseM ins (by unfold ins Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ vs rfl hw hx]
  change PMF.pure (run (route B n pw) s 41) = _
  simp only [route,run_seq]
  rw [run_rdN (o:=21) (x:=2) (d:=39) (by decide) (by decide) (by decide) (unary (i+1)) (encodeTuple [sk]) _ _
      (by simp [s,vs,ins,ld,updApp,serverKey,encodeTuple_cons]) (by simp [s,vs,ins,ld,updApp]) (by simp [unary];omega),
    run_rdN (o:=6) (x:=2) (d:=39) (by decide) (by decide) (by decide) sk [] _ _
      (by simp [encodeTuple_single]) (by simp [s,vs,ins,ld,updApp]) (by omega)]
  simp only [run_prim,Prim.apply]
  have ee : Function.update (Function.update (Function.update (Function.update
     (Function.update (Function.update s 21 (s 21 ++ unary (i+1))) 2 (encodeTuple [sk])) 6 (s 6 ++ sk)) 2 []) 21 (unary i)) 20 (encodeTuple cs) = state a cs i := by
    funext j; by_cases j=20 <;> by_cases j=21 <;> by_cases j=2 <;> by_cases j=6 <;>
      simp_all [a,state,s,vs,ins,ld,updApp,Function.update_apply]
  simp [s,vs,ins,ld,updApp,unary,List.replicate_succ] at ee ⊢
  rw [ee,select_run B n a cs i hn (by simp [a,s,vs,ins,ld,updApp]) (by simp [a,s,vs,ins,ld,updApp])
    (by simp [a,s,vs,ins,ld,updApp]) hc, run_putW]
  have hci := hc cs[i.val] (List.getElem_mem ..)
  rw [run_frmL_full 8 B [7,6,23] _ (by decide) (by decide) (by
    intro j hj; simp at hj; rcases hj with rfl|rfl|rfl <;> simp [a,state,s,vs,ins,ld,updApp,hp,hs,hci])]
  rw [run_frmL 41 (8*B+4) [8,4] _ (by decide) (by decide) (by
    intro j hj; simp at hj; rcases hj with rfl|rfl <;> simp [a,state,s,vs,ins,ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [a,state,s,vs,ins,ld,updApp,clrL]

noncomputable def machine (B n : ℕ) (b : PKE.Params) (E : Impl PKE.sig) :=
  let D := Wires.decoded (E.machine PKE.Alg.dec)
  (prep B n (PKE.paramsWord b)).andThenLin ((Carry.onFirst D (20*(B+1))).andThenLin (Authenticate.machine (B+D.time)))

theorem machine_run (B n : ℕ) (b : PKE.Params) (E : Impl PKE.sig) (tw sk d : Word) (cs : List Word) (i : Fin cs.length)
    (hn : cs.length ≤ n) (hi : i.val+1 ≤ B) (hp : (PKE.paramsWord b).length ≤ B) (hs : sk.length ≤ B)
    (hd : d.length ≤ B) (hc : ∀ c ∈ cs, c.length ≤ B)
    (hx : (encodeTuple [tw,serverKey i sk,encodeTuple cs,d]).length ≤ B) :
    (machine B n b E).run (encodeTuple [tw,serverKey i sk,encodeTuple cs,d]) =
    (PKE.dec b E sk cs[i]).map (fun w => encodeTuple [untag d w]) := by
  let D := Wires.decoded (E.machine PKE.Alg.dec)
  let u := encodeTuple [PKE.paramsWord b,sk,cs[i]]
  have hu : D.run u = PKE.dec b E sk cs[i] := by
    rw [show D.run u = _ from Wires.decoded_run _ _]
    unfold PKE.dec out1 Impl.run; rw [PMF.map_comp]; rfl
  have hci := hc cs[i.val] (List.getElem_mem ..)
  have hlen : (frame u ++ encodeTuple [d]).length ≤ 20*(B+1) := by simp [u,GGM.length_encodeTuple']; omega
  rw [machine,Machine.run_andThenLin,prep_run _ _ _ _ _ _ _ _ hn hi hp hs hd hc hx,PMF.pure_bind,Machine.run_andThenLin]
  change ((Carry.onFirst D _).run (frame u ++ encodeTuple [d])).bind _ = _
  rw [Carry.run_onFirst _ _ _ _ hlen,PMF.bind_map,← hu,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  exact Authenticate.run_machine (B+D.time) d w (by omega) ((MLoop.length_le_time_of_mem_run D u w hw).trans (by omega))

end Foundations.GenericThresholdDec.Server
