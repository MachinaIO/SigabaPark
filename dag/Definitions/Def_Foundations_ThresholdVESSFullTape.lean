import Definitions.Def_Foundations_ThresholdVESSRawWires

/-! The native board transcript simulator. The packet is the common challenge,
generator, packed recipient keys and the unmodified dealer-board ciphertext
and commitment encoding. Preprocessing, sampling and all group operations
are performed by one clocked tape. -/
namespace Foundations.ThresholdVESSFullTape
open SigabaNeo Cslib Cslib.Probability RSAHashWires RSAHashStages ShamirRoot ThresholdVESSSimSchedule
open ThresholdVESSNormalize ThresholdVESSRawWires
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]

def countWords (N d w : ℕ) := count (Target N d)*(2*w+1)
noncomputable def preprocess (P k d w b : ℕ) (x : Fin N → ZMod q) : Stage :=
  let M := ThresholdVESSLinearTape.machine P w b (form (d:=d) (k:=k) x)
  let ks := rawWidths N k d w b
  ShamirRoot.seq (save ks (collect N k d w) ⟨M,M.cost,le_rfl⟩) (route (countWords N d w::ks) (deliver N d w))
noncomputable def fullTape (P k d w b t : ℕ) (x : Fin N → ZMod q) :=
  (preprocess P k d w b x).M.andThenLin (machine q P N d w b t)

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : ThresholdVESSBitPlan.Board (Additive H) N k d)
theorem board_data : board (data g pk B)=B := by cases B;rfl

theorem prepare (w b : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : q≤2^b) (c : ZMod q) :
    (preprocess P k d w b x).M.run (encodeTuple (fields H g pk B w b c))=PMF.pure (ThresholdVESSSimLaw.input H g pk x B w b c) := by
  let ws := fields H g pk B w b c
  let W := ThresholdRSAUnitTape.word (n:=P) w
  let v := data g pk B
  let norm := fun i : Fin (count (Target N d)) => W (normalized x v ((idx _).symm i)).toMul.val
  let nw := encodeTuple (List.ofFn norm)
  let M := ThresholdVESSLinearTape.machine P w b (form (d:=d) (k:=k) x)
  have one : M.run (RSAHashWires.eval id (encodeTuple ws) ws (collect N k d w))=PMF.pure nw := by
    dsimp only [M]
    rw [show ws=fields H g pk B w b c from rfl,collect_run,ThresholdVESSLinearTape.run w b hw hn hb]
    simp only [modular,nw,norm,v,W]
  have ns : nw.length=countWords N d w := by
    simp [nw,countWords,norm,W,ThresholdRSAUnitTape.word,GGM.length_encodeTuple',List.map_ofFn,Function.comp_def,Nat.mul_comm]
  have lens := fields_len H g pk B w b c
  have sv := save_run _ _ ⟨M,M.cost,le_rfl⟩ ws nw lens one
  have more : (nw::ws).map List.length=countWords N d w::rawWidths N k d w b := by simp [ns,lens,ws]
  have rt := route_run _ (deliver N d w) (nw::ws) more
  have frame (f : Bool) (i : Fin (count (Coord N d))) :
      eval id (encodeTuple (nw::ws)) (nw::ws) (getFrame w (idx (Target N d) (f,(idx _).symm i)).val 0) =
        W (ThresholdVESSSimLaw.baseAt H g pk x B f i) := by
    let j := idx (Target N d) (f,(idx _).symm i)
    have h := get w (List.finRange (count (Target N d))) norm (fun _ => by simp [norm,W,ThresholdRSAUnitTape.word]) j (List.mem_finRange _)
    simp only [List.idxOf_finRange,←List.ofFn_eq_map] at h
    change payload false w (nw.drop (j.val*(2*w+1)))=_
    rw [show payload false w (nw.drop (j.val*(2*w+1)))=norm j from h]
    simp only [norm,j,Equiv.symm_apply_apply,normalized,v,board_data]
    rfl
  have sides (f : Bool) : eval id (encodeTuple (nw::ws)) (nw::ws) (side N d w f)=
      ThresholdVESSSimBatch.bases w (ThresholdVESSSimLaw.baseAt H g pk x B f) := by
    simp only [side,ThresholdVESSLinearTape.cat_eval,List.map_ofFn,Function.comp_def,frame,ThresholdVESSSimBatch.bases,ThresholdVESSBoardTape.flat,W]
  change ((save _ _ _).M.andThenLin _).run _=_
  rw [Machine.run_andThenLin,sv,PMF.pure_bind,rt]
  simp only [deliver,eval_tuple,List.map_cons,List.map_nil,sides]
  rfl

theorem close [Fintype (Additive H)] (w b t : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q) :
    CloseTo ((fullTape P k d w b t x).run (encodeTuple (fields H g pk B w b c)))
      ((ThresholdVESSSigma.simulate g pk x B c).map (ThresholdVESSSimLaw.output H g pk x B w b c))
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  rw [fullTape,Machine.run_andThenLin,prepare H g pk x B w b hw hn (by omega),PMF.pure_bind]
  exact ThresholdVESSSimPrecision.close H g pk x B w b t (by omega) hn hb c

end Foundations.ThresholdVESSFullTape
