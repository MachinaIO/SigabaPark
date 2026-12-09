import Definitions.Def_Foundations_SigmaReplayRecord

/-! The replay backend returns a fixed-width success bit and witness word.
The special extractor receives the serialized common transcript prefix. -/
namespace Foundations.SigmaReplayExtractTape
open SigabaNeo Cslib SigmaReplayRecord GQTape ShamirRoot RSAHashWires RSAHashStages
noncomputable def yes (n w : ℕ) (E : Machine) := seq (route [1,n] (.reg 1))
  (seq (SigmaParallel.stage E) (routeN w [] (.cat (.literal [true]) .input)))
noncomputable def no (n w : ℕ) := route [1,n] (.literal (false::List.replicate w false))
noncomputable def machine (u h r w : ℕ) (E : Machine) :=
  (seq (SigmaParallel.stage (prepare u h r)) (branch (bytes [1,sizeReq u h r])
    (yes (sizeReq u h r) w E) (no (sizeReq u h r) w))).M
theorem run (b d : Bool) (k l c e z v : W) (u h r w : ℕ) (E : Machine)
    (hk : k.length=u) (hl : l.length=u) (hc : c.length=h) (he : e.length=h) (hz : z.length=r) (hv : v.length=r)
    (out : ∀ y∈(E.run (req k c z e v)).support,y.length=w) :
    (machine u h r w E).run (encodeTuple (fields b k c z++fields d l e v))=
    if ok b d k l c e then (E.run (req k c z e v)).map (true::·) else PMF.pure (false::List.replicate w false) := by
  let t := req k c z e v
  let g := ok b d k l c e
  have len : t.length=sizeReq u h r := by
    simp [t,req,sizeReq,RSAHashStages.bytes,GGM.length_encodeTuple',hk,hc,hz,he,hv];omega
  have lens : ([[g],t] : List W).map List.length=[1,sizeReq u h r] := by simp [len]
  rw [machine,followed _ _ _ _ (law b d k l c e z v u h r hk hl hc he hz hv),
    branch_run _ _ _ _ (enc_len _ ▸ congrArg bytes lens)]
  change (if SigabaNeo.Tape.hd (encodeTuple [[g],t]).tail then _ else _ : Stage).M.run _=if g then _ else _
  have bit : SigabaNeo.Tape.hd (encodeTuple [[g],t]).tail=g := rfl
  rw [bit]
  cases eq : g
  · simpa [no,eval] using route_run [1,sizeReq u h r] (.literal (false::List.replicate w false)) [[g],t] lens
  · change (yes _ _ _).M.run _=_
    have a := route_run [1,sizeReq u h r] (.reg 1) [[g],t] lens
    rw [yes,followed _ _ _ _ a,seq,Machine.run_andThenLin,←PMF.bind_pure_comp]
    apply RSATDF.MachAssembly.bind_congr_support
    intro y hy
    simpa [eval,routeN] using routing w [] (.cat (.literal [true]) .input) y (out y hy)
end Foundations.SigmaReplayExtractTape
