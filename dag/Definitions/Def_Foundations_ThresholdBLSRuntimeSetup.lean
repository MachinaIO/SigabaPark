import Definitions.Def_Foundations_ThresholdBLSRuntimeCommit

/-! One sampler and public-commitment machine works for every slope vector delivered by the first stage. -/
namespace Foundations.ThresholdBLSRuntimeSetup
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSTwistPorts ThresholdBLSEmbedding
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N d : ℕ} (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))

def args (N : ℕ) := [pointSize P,k P*N]
def cap (N : ℕ) := bytes (0::args P N)
noncomputable def before (N : ℕ) := route (args P N) (.cat (.framed (.literal [])) .input)
noncomputable def machine (t : ℕ) := ((before P N).M.andThenLin
  (Carry.onFirst (ThresholdBLSSetupMatrix.machine P (ThresholdBLSSetupTape.entry P mat) t) (cap P N))).andThenLin
    (ThresholdBLSRuntimeCommit.machine P N).M

theorem carried {X : Type} (pre sampler post : Machine) (L : ℕ) (ws : List W) (μ : PMF X) (enc out : X → W)
    (first : pre.run (encodeTuple ws)=PMF.pure (MultiTapeTM.frame []++encodeTuple ws))
    (lim : (MultiTapeTM.frame ([]:W)++encodeTuple ws).length≤L)
    (draw : sampler.run []=μ.map enc)
    (endpt : ∀ x,post.run (encodeTuple (enc x::ws))=PMF.pure (out x)) :
    ((pre.andThenLin (Carry.onFirst sampler L)).andThenLin post).run (encodeTuple ws)=μ.map out := by
  rw [Machine.run_andThenLin,Machine.run_andThenLin,first,PMF.pure_bind,
    Carry.run_onFirst _ _ [] (encodeTuple ws) lim,draw,PMF.map_comp,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _);funext x;exact endpt x

theorem setup (u : Fin d → F P) (a : F P) (t : ℕ) :
    let pk := P.val.g2 a.val
    let c := pack (k P) (slope P mat u)
    (machine P mat t).run (encodeTuple [pk,c])=(ThresholdBLSCoins.vector P t).map fun r : Fin d → F P =>
      encodeTuple [encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
        pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),pk,c] := by
  intro pk c
  let ws := [pk,c]
  have wh : pk.length=pointSize P := point_len ..
  have len : ws.map List.length=args P N := by simp [ws,args,wh,c]
  have pre : (before P N).M.run (encodeTuple ws)=PMF.pure (MultiTapeTM.frame []++encodeTuple ws) := by
    rw [before,route_run _ _ _ len];simp [eval,frame_id]
  have fits : (MultiTapeTM.frame []++encodeTuple ws).length≤cap P N := by
    simp [cap,enc_len,len,bytes,args]
  let sampler := ThresholdBLSSetupMatrix.machine P (ThresholdBLSSetupTape.entry P mat) t
  have eq := ThresholdBLSSetupMatrix.sample P (ThresholdBLSSetupTape.entry P mat) t ([]:W)
  have cov := ThresholdBLSSetupTape.entries P mat
  simp_rw [cov] at eq
  exact carried (before P N).M sampler (ThresholdBLSRuntimeCommit.machine P N).M (cap P N)
    ws (ThresholdBLSCoins.vector P t) (fun r => pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r))
    (fun r => encodeTuple [encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
      pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),pk,c])
    pre fits eq (fun r => ThresholdBLSRuntimeCommit.run P N mat u r a)

end Foundations.ThresholdBLSRuntimeSetup
