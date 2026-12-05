import Definitions.Def_Foundations_PKE_HybridDriverCost
import Definitions.Def_Foundations_HashSign_GenGlue

/-! # Public-key initialization on the shared forwarding tapes

The prefix phase places the capped view on register 39. The parser checks both
frames before accepting the second as a public key. Its final phase discards
the old private state and writes a fresh schedule, empty log and decoded key.
-/

namespace Foundations.PKE.HybridRelay

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMR

def initPrefix (j : ℕ) : List Bool :=
  MultiTapeTM.frame (schedule j 0) ++ MultiTapeTM.frame []

def initProgram (j N : ℕ) : Prog 42 :=
  .prim (.copy 14 39) ⨾ EtMM.pairP N ⨾
    .ifBit 23 (Prog.nop 17) (.prim (.clear 17)) ⨾
    .prim (.clear 2) ⨾ NumberKit.emitW 2 (initPrefix j) ⨾ frmN 2 17 N ⨾ keepP [2]

theorem init_lf (j N : ℕ) : (initProgram j N).LoopFree :=
  ⟨trivial, EtMM.lf_pairP _, ⟨trivial, trivial⟩, trivial, DHM.lf_emitW ..,
    lf_frmN .., lf_keepP _⟩

theorem init_cf (j N : ℕ) : (initProgram j N).CoinFree :=
  cf_seq2 rfl (cf_seq2 (EtMM.cf_pairP N) (cf_seq2 (cf_ifBit' rfl rfl) (cf_seq2 rfl
    (cf_seq2 (NumberKit.coinFree_emitW ..) (cf_seq2 (cf_frmN ..) (cf_keepP _))))))

theorem init_count (j N : ℕ) : pcount (initProgram j N) ≤ 31 * N + 2 * j + 70 := by
  have h := pcount_keepP [2]
  simp [initProgram, pcount, EtMM.pcount_pairP, Prog.nop, DHM.pcount_emitW, pcount_frmN,
    initPrefix, schedule, length_frame]
  omega

theorem run_initProgram (j N : ℕ) (x st : List Bool) (hx : x.length < N) :
    Prog.run (initProgram j N) (Function.update (lv [] st) 39 x) =
      lv [] (stateWord j (readKey x, [])) := by
  let s := Function.update (Function.update (lv [] st) 39 x) 14 x
  let t := Prog.run (EtMM.pairP N) s
  obtain ⟨_, hlen, hflag, hparse⟩ := EtMM.run_pairP N s (by simp [s, lv])
    (by simp [s, lv]) (by simp [s, lv]) (by simp [s, lv])
  change t 23 = [decide (x = MultiTapeTM.frame (t 16) ++ MultiTapeTM.frame (t 17))] at hflag
  have hkey : (if hd (t 23) then t 17 else []) = readKey x := by
    by_cases he : x = MultiTapeTM.frame (t 16) ++ MultiTapeTM.frame (t 17)
    · rw [hflag, if_pos (by simp [he,hd])]
      change t 17 = (HashSignM.pairOf x).2
      conv_rhs => rw [he, HashSignM.pairOf_frame]
    · rw [hflag, if_neg (by simp [he,hd])]
      symm
      apply congrArg Prod.snd (HashSignM.pairOf_none x ?_)
      intro a b hab
      have hp := congrArg List.length hab
      simp only [List.length_append, length_frame] at hp
      have hh := hparse a b (by simpa [s] using hab) (by omega) (by omega)
      exact he (by rw [show t 16 = a from hh.1, show t 17 = b from hh.2]; exact hab)
  have hb : (readKey x).length ≤ N :=
    (SchnorrID.length_getD_decodeTuple_le 2 1 x).trans hx.le
  simp only [initProgram, run_seq, run_prim, Prim.apply, Function.update_self]
  change Prog.run (keepP [2]) (Prog.run (frmN 2 17 N) (Prog.run (NumberKit.emitW 2 (initPrefix j))
    (Function.update (Prog.run (.ifBit 23 (Prog.nop 17) (.prim (.clear 17))) t) 2 []))) = _
  rw [NumberKit.run_emitW]
  let u := Prog.run (.ifBit 23 (Prog.nop 17) (.prim (.clear 17))) t
  have hu : u 17 = readKey x := by
    unfold u
    rw [run_ifBit]
    split <;> rename_i h <;> simpa only [h, Bool.false_eq_true, if_true, if_false, run_nop, run_prim, Prim.apply, Function.update_self] using hkey
  rw [run_frmN (o := (2 : Fin 42)) (a := 17) (by decide) N _ (by simpa [← hu] using hb)]
  funext i
  rw [run_keepP]
  by_cases hi : i = 2
  · subst i
    simp [initPrefix, stateWord, lv, encodeTuple_cons, encodeTuple_nil, List.append_assoc]
    exact congrArg MultiTapeTM.frame hu
  · simp [hi, lv]


noncomputable def initRoutine (M : Machine) (j L B : ℕ) : Relay.FwdRoutine (nT M) 2 :=
  fwdF ((takePhase (Op := Fin 2) L (eT M)).seq
    (liftOps (viewPhase M (initProgram j (L + 2)))))
    (takeTime L + timeBoundT (initProgram j (L + 2)) (fun _ => B))

theorem initRoutine_law {τ : Type} (O : Fin 2 × List Bool → StateT τ PMF (List Bool))
    (M : Machine) (j L B : ℕ) (w st : List Bool) (hs : st.length ≤ B) (hL : L + 1 ≤ B) :
    Relay.FwdRuns O (initRoutine M j L B) (Inline.layout w [] st)
      (fun t => PMF.pure (Inline.layout w [] (stateWord j (readKey (w.take (L+1)), [])), t)) := by
  let a := G M w (lv [] st)
  let v := Function.update (lv [] st) 39 (w.take (L + 1))
  have ht := (srunsTake (Op := Fin 2) L (eT M)).mono le_rfl
    (P' := fun s => s = a) (by rintro _ rfl; simp [a, eT_out, eT_2, lv])
  have hp := ((srunsView M _ (wf_of_lf _ (init_lf j (L + 2))) (fun _ => B)).lift
    (ops' := 2)).mono le_rfl (P' := fun s => s = G M w v) (by
      rintro _ rfl; rw [G_comp]
      exact fits_upd (fits_lv (by simp) hs) 39 ((List.length_take_le ..).trans hL))
  have h := ht.seq hp (by
    rintro _ rfl z hz
    rw [supp_pure hz]; exact SchnorrIDR.take_upd M L w st)
  have hr := fwdRuns_of_sruns O _ _ h a rfl
  rw [layout_G]
  have he : (fun t => ProbOracleComp.runWith O
      ((pure (Function.update a (eT M tOut) ((a (eT M tIn)).take (L+1)))) >>= fun z =>
        ProbOracleComp.sample ((embedF (eW M) z) <$> Prog.denote (initProgram j (L+2))
          (fun i => z (eW M i)))) t) =
      fun t => PMF.pure (Inline.layout w [] (stateWord j (readKey (w.take (L+1)), [])), t) := by
    funext t
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
      a, SchnorrIDR.take_upd, ProbOracleComp.runWith_sample, eval_viewCF _ (init_cf ..),
      run_initProgram _ _ _ _ (Nat.lt_succ_of_le (List.length_take_le ..)), PMF.pure_map, layout_G]
  rw [he] at hr
  exact hr

theorem initRoutine_states (M : Machine) (j L B : ℕ) :
    Fintype.card (initRoutine M j L B).State ≤ 2 * L + 10 + 60 * (31 * (L + 2) + 2 * j + 70) := by
  unfold initRoutine
  rw [states_fwdF, Nat.card_sum, natCard_takePhase, natCard_prog]
  have hs := ElGamalE.size_le_pcount _ (init_lf j (L+2))
  have hc := init_count j (L+2)
  omega

theorem initRoutine_clock (M : Machine) (j L B : ℕ) :
    let n := 31 * (L + 2) + 2 * j + 70
    (initRoutine M j L B).time ≤ takeTime L + n * (2 * (B + n) + 5) := by
  dsimp only
  apply Nat.add_le_add_left
  have ht := timeBoundT_le_pcount _ (init_lf j (L+2)) (fun _ => B) (fun _ => le_rfl)
  exact ht.trans (Nat.mul_le_mul (init_count ..) (by have := init_count j (L+2); omega))

theorem initRoutine_joint (p : Params) (impl : Impl sig) (A : Machine 2) (M : Machine) (j : ℕ)
    (pk sk : List Bool) (b : Bool) (w : List Bool) (s : Private) (hs : bounded p impl A.time s) :
    let L := viewCap p impl - 1
    let B := 6 * fieldCap p impl A j + 3
    let O := ccaOracle p impl true b pk sk
    Relay.FwdRuns O (initRoutine M j L B) (Inline.layout w [] (stateWord j s))
      (fun t => (joint p impl j A.time O (3,w) (s,t)).map
        fun r => (Inline.layout w r.1 (stateWord j r.2.1), r.2.2)) := by
  dsimp only
  have hL : viewCap p impl - 1 + 1 = viewCap p impl := by unfold viewCap; omega
  obtain ⟨ha,hb,hc⟩ := fields_fit p impl A j s hs
  have hw : (stateWord j s).length ≤ 6 * fieldCap p impl A j + 3 := by
    simp only [stateWord, encodeTuple_cons, encodeTuple_nil, List.length_append, length_frame, List.length_nil]; omega
  have h := initRoutine_law (ccaOracle p impl true b pk sk) M j (viewCap p impl - 1) _
    w (stateWord j s) hw (by rw [hL]; unfold fieldCap; omega)
  simpa [hL, joint, Fin.last] using h

end Foundations.PKE.HybridRelay
