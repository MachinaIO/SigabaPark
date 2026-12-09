import Definitions.Def_Foundations_ThresholdRSAWordSecurity
import Definitions.Def_Foundations_ThresholdRSATwoFull

/-! The two-server RSA header for arbitrary symmetric payloads. The local
algorithm knows one signed corrupted exponent and its own encryption coins.
The first and second responses are the honest single-exponent responses on
all residues, including zero divisors. -/
set_option maxHeartbeats 1200000
namespace Foundations.ThresholdRSASplitHeader
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSAUnitTape (word)
variable {n : ℕ} [NeZero n]

noncomputable def header (w : ℕ) (u d : ℤ) (c : ZMod n) :=
  encodeTuple [toBits w c.val,word w (ThresholdRSATwoFull.response2 c u),word w (ThresholdRSATwoFull.response2 c (u-d))]
noncomputable def project (w : ℕ) :=
  let z := bytes (List.replicate 6 w)
  ShamirRoot.seq (route [w,1,z] (.cat (.reg 2) (tuple [.reg 0])))
    (route (List.replicate 7 w) (tuple [.reg 6,.reg 0,.reg 2]))

theorem projection (w : ℕ) (c : ZMod n) (b : List Bool) (hb : b.length=1) (z : ThresholdRSAThree.Shares n) :
    (project w).M.run (encodeTuple [toBits w c.val,b,ThresholdRSAAllReplies.result w z]) =
      PMF.pure (encodeTuple [toBits w c.val,word w (z 0).1,word w (z 1).1]) := by
  let fields := ThresholdRSAReplies.jobs.map (fun jb => word w (if jb.2 then (z jb.1).2 else (z jb.1).1))
  have len : fields.map List.length=List.replicate 6 w := by simp [fields,ThresholdRSAReplies.jobs,word,List.replicate_succ]
  have sz : (ThresholdRSAAllReplies.result w z).length=bytes (List.replicate 6 w) := (enc_len fields).trans (congrArg bytes len)
  have a := route_run [w,1,bytes (List.replicate 6 w)] (.cat (.reg 2) (tuple [.reg 0])) [toBits w c.val,b,ThresholdRSAAllReplies.result w z]
    (by simp [hb,sz])
  have v := route_run (List.replicate 7 w) (tuple [.reg 6,.reg 0,.reg 2]) (fields++[toBits w c.val])
    (show (fields++[toBits w c.val]).map List.length=List.replicate 7 w by simp [len,List.replicate_succ])
  rw [project,followed _ _ _ _ a]
  simpa [frame_id,fields,ThresholdRSAReplies.jobs,ThresholdRSAAllReplies.result,eval,tuple,
    encodeTuple_cons,encodeTuple_nil,List.append_assoc] using v

def widths (w e L : ℕ) := [w+1,1,e,L]
def packet (w e : ℕ) (z : ℤ) (m : List Bool) (x : ZMod n) :=
  [toBits (w+1) x.val,[decide (z<0)],toBits e z.natAbs,m]
def fabricated (e : ℕ) := tuple [.reg 0,.reg 1,.reg 2,.literal [false],.literal (toBits e 0),.literal [false]]
noncomputable def stage (rp : RSA.Params) (n e L : ℕ) (i : Fin 2) :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (route (widths w e L) (fabricated e))
    (ShamirRoot.seq (ThresholdRSAAuxPort.finish rp n e i.castSucc) (project w))

theorem honest (rp : RSA.Params) (d e L : ℕ) (i : Fin 2) (u : ℤ) (m : List Bool) (x : ZMod n)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hm : m.length=L)
    (hk : (ThresholdRSATwoFull.key d u i).natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    let w := 2*rp.primeBits
    (stage rp n e L i).M.run (encodeTuple (packet w e (ThresholdRSATwoFull.key d u i) m x))=
      PMF.pure (header w u d (x^rp.e)) := by
  intro w
  let z := ThresholdRSATwoFull.key d u i
  have eq : ThresholdRSAThree.keys d u 0 i.castSucc=(z,0) := by fin_cases i <;> rfl
  have sec := ThresholdRSAThreeResidues.simulate_all d u 0 (x^rp.e) i.castSucc
  rw [eq,key] at sec
  have ha := route_run (widths w e L) (fabricated e) (packet w e z m x) (by simp [packet,widths,hm])
  have hb := ThresholdRSAAuxPort.after_draw rp e i.castSucc (z,0) false x hw hn he ⟨hk,by simp⟩
  have hv := projection w (x^rp.e) (OTP.xorWord (toBits 1 x.val) [false]) (by simp)
    (ThresholdRSAThreeResidues.simulateAll i.castSucc (z,0) (x^rp.e) x)
  have same : eval id (encodeTuple (packet w e z m x)) (packet w e z m x) (fabricated e)=
    encodeTuple (toBits (w+1) x.val::ThresholdRSAAuxPort.setupWords e (z,0) false) := by simp [eval_tuple,eval,fabricated,packet,ThresholdRSAAuxPort.setupWords]
  rw [same] at ha
  unfold stage
  rw [followed _ _ _ _ ha,followed _ _ _ _ hb]
  change (project w).M.run _=_
  unfold ThresholdRSAAuxPort.answer
  change (project w).M.run (encodeTuple [toBits w (x^rp.e).val,OTP.xorWord (toBits 1 x.val) [false],ThresholdRSAAllReplies.result w (ThresholdRSAThreeResidues.simulateAll i.castSucc (z,0) (x^rp.e) x)])=_
  rw [hv,sec]
  simp [header,ThresholdRSATwoFull.projectResponse,ThresholdRSAThree.keys]

end Foundations.ThresholdRSASplitHeader
