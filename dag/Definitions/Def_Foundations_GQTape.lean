import Definitions.Def_Foundations_GQSample
import Definitions.Def_Foundations_Impl_RSAHashStages
import Definitions.Def_Foundations_HashAuthCost

/-! # Guillou–Quisquater key generation, prover and simulator on tapes
All modulus, exponent, challenge and group-element words are read from input.
The first prover message returns its commitment and the saved nonce. The
simulator independently samples its response and reconstructs the commitment.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Foundations.GQTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires RSAHashBridge
abbrev U (n : ℕ) := (ZMod n)ˣ
def word (w : ℕ) {n : ℕ} (u : U n) := toBits w (encodeUnit n u)

noncomputable def sample (w s : ℕ) : Stage :=
  ⟨GQSample.draw (w+1) s, (GQSample.draw (w+1) s).cost,le_rfl⟩

noncomputable def powStage (w E : ℕ) : Stage :=
  seq ⟨AccumulatorPower.machine w E, RSATDF.FSI.costF*(w+E+1)^4,AccumulatorPower.cost w E⟩ (unbox w)

theorem pow_run (w E n : ℕ) [NeZero n] (hn : n<2^w) (r x : U n) (c : ℕ) (hc : c<2^E) :
    (powStage w E).M.run (encodeTuple [toBits w n,word w r,word w x,toBits E c]) =
      PMF.pure (word w (r*x^c)) := by
  rw [powStage,followed _ _ _ _ (AccumulatorPower.run_machine w E n (encodeUnit n r) (encodeUnit n x) c hn
    (ZMod.val_lt _) (ZMod.val_lt _) hc)]
  rw [unbox,AccumulatorBinding.unbox_run]
  congr 2
  change _ = (((r:ZMod n)*(x:ZMod n)^c):ZMod n).val
  rw [←ZMod.val_natCast]
  simp [encodeUnit]

theorem save_law (ks : List ℕ) (arg : Expr) (act : Stage) (ws : List (List Bool))
    (hs : ws.map List.length=ks) : (save ks arg act).M.run (encodeTuple ws) =
    (act.M.run (eval id (encodeTuple ws) ws arg)).map (fun z => encodeTuple (z::ws)) := by
  have h := route_run ks (.cat (.framed arg) .input) ws hs
  simp only [eval,frame_id,←encodeTuple_cons] at h
  rw [save,followed _ _ _ _ h,first,SchnorrM.SchnorrImpl.frame_append,Carry.run_onFirst]
  · rfl
  · simp [width,eval_len,enc_len,hs,Prog.length_frame]

def powArg (w : ℕ) (n x e : ℕ) := tuple [.reg n,.literal (toBits w 1),.reg x,.reg e]
def pairArg (i j : ℕ) := tuple [.reg i,.reg j]

noncomputable def commit (w E s : ℕ) : Stage :=
  let L := w+1
  seq (save [L,E] (.reg 0) (sample w s))
    (seq (save [L,L,E] (powArg L 1 0 2) (powStage L E)) (route [L,L,L,E] (pairArg 0 1)))

theorem commit_run (w E s n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^(w+1)) (he : e<2^E) :
    let L := w+1
    (commit w E s).M.run (encodeTuple [toBits L n,toBits E e]) =
      (GQSample.coins L s n).map fun r => encodeTuple [word L (r^e),word L r] := by
  let L := w+1
  have h1 : word L (1:U n) = toBits L 1 := by simp [word,encodeUnit,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]
  simp only [commit,ShamirRoot.seq,Machine.run_andThenLin]
  rw [save_law _ _ _ _ (by simp)]
  simp only [eval,List.getElem?_cons_zero,Option.getD_some]
  rw [show (sample w s).M.run _ = _ from GQSample.encode_draw L s n hn hw,
    PMF.map_comp,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  dsimp only [Function.comp_apply]
  rw [Machine.run_andThenLin]
  rw [save_run _ _ _ _ (word L (r^e)) (by simp [word,L]) (by
    simpa [powArg,eval,word,encodeUnit,L,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using
      pow_run L E n hw 1 r e he),PMF.pure_bind,route_run _ _ _ (by simp [word,L])]
  simp [pairArg,eval,word,L]

def signedArg (n acc base exponent : ℕ) (neg : Bool) :=
  tuple [.cat (.reg base) (.reg n),.literal [neg],.reg base,.reg n,.reg acc,.reg exponent]

noncomputable def reconstruct (L E B : ℕ) : Stage :=
  seq (save [L,L,E,L,B] (powArg L 1 0 2) (powStage L E))
    (seq (save [L,L,L,E,L,B] (signedArg 2 0 4 5 true) (seq (signed L B) (unbox L)))
      (route [L,L,L,L,E,L,B] (pairArg 0 2)))

theorem reconstruct_run (L E B n e c : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^L)
    (he : e<2^E) (hc : c<2^B) (y z : U n) :
    (reconstruct L E B).M.run (encodeTuple [word L z,toBits L n,toBits E e,word L y,toBits B c]) =
      PMF.pure (encodeTuple [word L (z^e/y^c),word L z]) := by
  let ws := [word L z,toBits L n,toBits E e,word L y,toBits B c]
  have hp := pow_run L E n hw 1 z e he
  have ha : (save [L,L,E,L,B] (powArg L 1 0 2) (powStage L E)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple (word L (z^e)::ws)) := by
    apply save_run _ _ _ _ _ (by simp [ws,word])
    simpa [powArg,eval,ws,word,encodeUnit,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using hp
  have hsig := groupPower L B n hn hw y (z^e) c hc true
  have hsg : (seq (signed L B) (unbox L)).M.run (AccumulatorSignedPower.input L B n
      (encodeUnit n (z^e)) (encodeUnit n y) c true)=PMF.pure (word L (z^e/y^c)) := by
    unfold encodeUnit
    rw [followed _ _ _ _ hsig,unbox,AccumulatorBinding.unbox_run]
    simp [signedUnit,word,encodeUnit,div_eq_mul_inv]
  have hb : (save [L,L,L,E,L,B] (signedArg 2 0 4 5 true) (seq (signed L B) (unbox L))).M.run
      (encodeTuple (word L (z^e)::ws)) = PMF.pure (encodeTuple (word L (z^e/y^c)::word L (z^e)::ws)) := by
    apply save_run _ _ _ _ _ (by simp [ws,word])
    simpa [signedArg,ws,eval,word,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,encodeTuple_cons] using hsg
  rw [reconstruct,followed _ _ _ _ ha,followed _ _ _ _ hb,route_run _ _ _ (by simp [ws,word])]
  simp [ws,pairArg,eval]

noncomputable def simulate (w E B s : ℕ) : Stage :=
  seq (save [w+1,E,w+1,B] (.reg 0) (sample w s)) (reconstruct (w+1) E B)

theorem simulate_run (w E B s n e c : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^(w+1))
    (he : e<2^E) (hc : c<2^B) (y : U n) :
    let L := w+1
    (simulate w E B s).M.run (encodeTuple [toBits L n,toBits E e,word L y,toBits B c]) =
      (GQSample.coins L s n).map fun z => encodeTuple [word L (z^e/y^c),word L z] := by
  simp only [simulate,ShamirRoot.seq,Machine.run_andThenLin]
  rw [save_law _ _ _ _ (by simp [word])]
  simp only [eval,List.getElem?_cons_zero,Option.getD_some]
  rw [show (sample w s).M.run _ = _ from GQSample.encode_draw _ s n hn hw,
    PMF.map_comp,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z _
  exact reconstruct_run _ _ _ _ _ _ hn hw he hc y z

noncomputable def compareWords (L : ℕ) : Stage :=
  ⟨GlueP.boundedM (HashAuthTape.compareP L) (8*L+8),HashAuthMachine.stageCost L,by
    apply (GlueP.cost_boundedM_le _ (HashAuthTape.cmp_shape L).1 _).trans
    unfold HashAuthMachine.stageCost
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [HashAuthTape.compareP,pcount,GlueP.pcount_rdL,GGMHM.pcount_frmL];omega⟩

theorem compare_run (L : ℕ) (a b : List Bool) (ha : a.length≤L) (hb : b.length≤L) :
    (compareWords L).M.run (encodeTuple [a,b]) = PMF.pure (encodeTuple [[decide (a=b)]]) := by
  rw [compareWords,GlueP.run_boundedM _ (HashAuthTape.cmp_shape L).1 (HashAuthTape.cmp_shape L).2 _ _,
    List.take_of_length_le (by simp [encodeTuple_cons,encodeTuple_nil];omega),HashAuthTape.cmp_out _ _ _ ha hb]

/-- Input fields are modulus, public exponent, public key, commitment, challenge and response. -/
noncomputable def verify (L E B : ℕ) : Stage :=
  seq (save [L,E,L,L,B,L] (powArg L 0 5 1) (powStage L E))
    (seq (save [L,L,E,L,L,B,L] (tuple [.reg 1,.reg 4,.reg 3,.reg 5]) (powStage L B))
      (seq (route [L,L,L,E,L,L,B,L] (pairArg 0 1)) (compareWords L)))

theorem word_inj (L n : ℕ) [NeZero n] (hw : n<2^L) : Function.Injective (word L (n:=n)) := by
  intro a b he
  have h := congrArg val he
  simp only [word,encodeUnit,ModArith.toBits_lt_val ((ZMod.val_lt _).trans hw)] at h
  exact Units.ext (ZMod.val_injective n h)

theorem verify_run (L E B n e c : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^L)
    (he : e<2^E) (hc : c<2^B) (y t z : U n) :
    (verify L E B).M.run (encodeTuple [toBits L n,toBits E e,word L y,word L t,toBits B c,word L z]) =
      PMF.pure (encodeTuple [[decide (z^e=t*y^c)]]) := by
  let ws := [toBits L n,toBits E e,word L y,word L t,toBits B c,word L z]
  have a : (save [L,E,L,L,B,L] (powArg L 0 5 1) (powStage L E)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple (word L (z^e)::ws)) := by
    apply save_run _ _ _ _ _ (by simp [word,ws])
    simpa [word,encodeUnit,powArg,eval,ws,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using pow_run L E n hw 1 z e he
  have b : (save [L,L,E,L,L,B,L] (tuple [.reg 1,.reg 4,.reg 3,.reg 5]) (powStage L B)).M.run
      (encodeTuple (word L (z^e)::ws)) = PMF.pure (encodeTuple (word L (t*y^c)::word L (z^e)::ws)) := by
    apply save_run _ _ _ _ _ (by simp [word,ws])
    simpa [ws,eval] using pow_run L B n hw t y c hc
  rw [verify,followed _ _ _ _ a,followed _ _ _ _ b,followed _ _ _ _
    (route_run _ _ _ (by simp [ws,word]))]
  simp only [pairArg,eval_tuple,eval,ws,List.map_cons,List.map_nil,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  rw [compare_run _ _ _ (by simp [word]) (by simp [word])]
  simp only [(word_inj L n hw).eq_iff,@eq_comm _ (t*y^c) (z^e)]

end Foundations.GQTape
