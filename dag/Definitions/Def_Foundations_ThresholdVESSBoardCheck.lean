import Definitions.Def_Foundations_ThresholdVESSCheckTape

/-! Fixed-width verification after the public hash response. The tape consumes
the original modular board packet and the dealer's serialized transcript. -/
namespace Foundations.ThresholdVESSBoardCheck
open SigabaNeo SigabaNeo.Lattices.Algo Cslib GGMHM GlueP ElGamalM RSAHashWires RSAHashStages ShamirRoot
open ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw ThresholdVESSSimBatch
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
def baseSize (N d w : ℕ) := w*count (Coord N d)
def frameSizes (N d w b : ℕ) := [count (Coord N d)*(2*w+1),b*count (Slot N d),baseSize N d w,baseSize N d w]
def dataSizes (N d w b : ℕ) := [b,baseSize N d w,baseSize N d w]
noncomputable def check (P k d w b : ℕ) (x : Fin N → ZMod q) :=
  let out := frameSizes N d w b
  let ks := dataSizes N d w b
  let prep := ThresholdVESSFullTape.preprocess P k d w b x
  let cap := bytes [bytes (ThresholdVESSRawWires.rawWidths N k d w b),bytes out]
  (seq (first cap prep) (route [bytes ks,bytes out] (.cat (.reg 0) (.reg 1)))).M.andThenLin
    (ThresholdVESSCheckTape.machine q P N d w b (ks++out) (bytes out))

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)
theorem sizes (w b : ℕ) (c : ZMod q) (V : ThresholdVESSSigma.Transcript (Additive H) q N d) :
    (output H g pk x B w b c V).length=bytes (frameSizes N d w b) := by
  unfold output frameSizes baseSize
  simp [enc_len,bytes,ThresholdRSAUnitTape.word,List.map_ofFn,List.ofFn_const,Function.comp_def,Nat.mul_comm] <;> ring

theorem verify (w b : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q)
    (a s u v : List Bool) (shape : [a,s,u,v].map List.length=frameSizes N d w b) :
    let raw := encodeTuple [a,s,u,v]
    (check P k d w b x).run (encodeTuple [encodeTuple (ThresholdVESSRawWires.fields H g pk B w b c),raw])=
      PMF.pure [decide (output H g pk x B w b c (transcript H g pk x B c (ThresholdVESSSaltedChecker.coins b raw))=raw)] := by
  intro raw
  let f := ThresholdVESSRawWires.fields H g pk B w b c
  let input := ThresholdVESSSimLaw.input H g pk x B w b c
  let rawLen := bytes (frameSizes N d w b)
  have lr : raw.length=rawLen := (enc_len _).trans (congrArg bytes shape)
  have lens := ThresholdVESSRawWires.fields_len H g pk B w b c
  have lf : (encodeTuple f).length=bytes (ThresholdVESSRawWires.rawWidths N k d w b) := (enc_len _).trans (congrArg bytes lens)
  have dat : [toBits b c.val,bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)].map List.length=dataSizes N d w b := by simp [dataSizes,baseSize]
  have li : input.length=bytes (dataSizes N d w b) := (enc_len _).trans (congrArg bytes dat)
  have prep := ThresholdVESSFullTape.prepare H g pk x B w b hw hn (by omega) c
  let cap := bytes [bytes (ThresholdVESSRawWires.rawWidths N k d w b),rawLen]
  have fit : (encodeTuple [encodeTuple f,raw]).length≤cap := by simp [cap,enc_len,lf,lr]
  have carry : (first cap (ThresholdVESSFullTape.preprocess P k d w b x)).M.run (encodeTuple [encodeTuple f,raw])=PMF.pure (encodeTuple [input,raw]) := by
    rw [first,SchnorrM.SchnorrImpl.frame_append,Carry.run_onFirst _ _ _ _ (by simpa only [SchnorrM.SchnorrImpl.frame_append] using fit),prep,PMF.pure_map]
    rfl
  have route := route_run [bytes (dataSizes N d w b),rawLen] (.cat (.reg 0) (.reg 1)) [input,raw] (by simp [li,lr])
  have hs : s.length=b*count (Slot N d) := (List.cons.inj (List.cons.inj shape).2).1
  have h := ThresholdVESSCheckTape.run H g pk x B w b (by omega) hn hb c a s u v hs (lr.trans (sizes H g pk x B w b c _).symm)
  let data := [toBits b c.val,bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)]
  have lensAll : (data++[a,s,u,v]).map List.length=dataSizes N d w b++frameSizes N d w b := by rw [List.map_append,dat,shape]
  change (ThresholdVESSCheckTape.machine q P N d w b ((data++[a,s,u,v]).map List.length) raw.length).run (encodeTuple (data++[a,s,u,v]))=_ at h
  rw [lensAll,lr] at h
  rw [check,Machine.run_andThenLin,followed _ _ _ _ carry,route,PMF.pure_bind]
  change (ThresholdVESSCheckTape.machine q P N d w b _ rawLen).run (encodeTuple data ++ encodeTuple [a,s,u,v])=_
  rwa [←encodeTuple_append']
end Foundations.ThresholdVESSBoardCheck
