import Definitions.Def_Foundations_BLSPairFormat
import Definitions.Def_Foundations_SigmaParallel

/-! # Total reply and state decoding for local one-more driver machines
An arbitrary clocked processor is followed by a frame check. Valid pairs pass
byte for byte. A malformed internal output becomes an empty reply and state.
The wrapper supplies a total bounded transition law for physical inlining. -/
namespace Foundations.OPRFOneMorePairResult
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ElGamalM GlueP
noncomputable def read (w : Word) : Word × Word :=
  match decodeArgs 2 w with
  | some [a,s] => (a,s)
  | _ => ([],[])

theorem reads (a s : Word) : read (encodeTuple [a,s])=(a,s) := by
  rw [read,show decodeArgs 2 (encodeTuple [a,s])=_ from CPACipher.decodeArgs_encodeTuple [a,s]]

def body (B : ℕ) : Prog 42 := .prim (.copy 14 0) ⨾ EtMM.pairP (B+1) ⨾
  .ifBit 23 (.prim (.copy 41 0)) (putW 41 (encodeTuple [[],[]]))

theorem flags (B : ℕ) : (body B).LoopFree ∧ (body B).CoinFree := by
  constructor
  · exact ⟨trivial,EtMM.lf_pairP _,trivial,loopFree_putW ..⟩
  · exact EtMR.cf_seq2 rfl (EtMR.cf_seq2 (EtMM.cf_pairP _) (Bool.and_eq_true_iff.mpr ⟨rfl,coinFree_putW ..⟩))

noncomputable def clean (B : ℕ) := boundedM (body B) B

theorem clean_run (B : ℕ) (w : Word) (small : w.length≤B) :
    (clean B).run w=PMF.pure (encodeTuple [(read w).1,(read w).2]) := by
  let s := Function.update (inputStore (0:Fin 42) w) (14:Fin 42) w
  let z := run (EtMM.pairP (B+1)) s
  have init (j : Fin 42) (a : j≠14) (b : j≠0) : s j=[] := by simp [s,inputStore,a,b,Function.update_apply]
  have h := (EtMM.run_pairP (B+1) s (init _ (by decide) (by decide)) (init _ (by decide) (by decide))
    (init _ (by decide) (by decide)) (init _ (by decide) (by decide))).2.2
  have eq (a b : Word) : encodeTuple [a,b]=MultiTapeTM.frame a++MultiTapeTM.frame b := by simp [encodeTuple_cons,encodeTuple_nil]
  have fg : z 23=[decide (w=encodeTuple [z 16,z 17])] := by simpa [z,s,eq] using h.1
  have keep : z 0=w := (run_of_preserves _ (EtMM.lf_pairP _) (EtMM.pairP_preserves
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _) s).trans (by simp [s,inputStore])
  rw [clean,run_boundedM _ (flags B).1 (flags B).2,body,run_seq,run_prim,List.take_of_length_le (by omega : w.length≤B+1)]
  change PMF.pure (run (.ifBit 23 (.prim (.copy 41 0)) (putW 41 (encodeTuple [[],[]]))) z 41)=_
  rw [run_ifBit,fg]
  by_cases ok : ∃ a b,w=encodeTuple [a,b]
  · obtain ⟨a,b,e⟩ := ok
    have len := small;rw [e,PRFMAC.length_two] at len
    obtain ⟨ha,hb⟩ := h.2 a b (by simpa [s,← eq] using e) (by omega) (by omega)
    change z 16=a at ha;change z 17=b at hb
    rw [ha,hb,if_pos (by simp [e,hd]),run_prim,Prim.apply,Function.update_self,keep,e,reads]
  · have no : w≠encodeTuple [z 16,z 17] := fun h => ok ⟨_,_,h⟩
    have bad : decodeArgs 2 w=none := by
      cases d : decodeArgs 2 w with
      | none => rfl
      | some xs =>
        obtain ⟨len,eq⟩ := EtM.decodeArgs_some d
        rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> simp at len
        exact False.elim (ok ⟨a,b,eq.symm⟩)
    simp [no,hd,run_putW,read,bad]

noncomputable def machine (M : Machine) := M.andThenLin (clean M.time)
noncomputable def effect (M : Machine) (x : Word) := (M.run x).map read

theorem law (M : Machine) (x : Word) :
    (machine M).run x=(effect M x).map (fun r => encodeTuple [r.1,r.2]) := by
  rw [machine,Machine.run_andThenLin,effect,PMF.map_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw;exact clean_run _ _ (ElGamalM.length_le_time_of_mem _ _ _ hw)

theorem exact {α : Type} (M : Machine) (x : Word) (μ : PMF α) (reply state : α → Word)
    (h : M.run x=μ.map (fun a => encodeTuple [reply a,state a])) :
    effect M x=μ.map (fun a => (reply a,state a)) := by simp only [effect,h,PMF.map_comp,Function.comp_def,reads]

end Foundations.OPRFOneMorePairResult
