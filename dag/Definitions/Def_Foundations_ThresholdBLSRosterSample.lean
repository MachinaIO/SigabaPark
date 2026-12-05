import Definitions.Def_Foundations_ThresholdBLSAccountSetup
import Definitions.Def_Foundations_ThresholdBLSSelectTape
import Definitions.Def_Foundations_ThresholdBLSGroupTape

/-! Sample one cap-sized independent roster, retain the ordinary challenge and execute the raw first stage on its original input. -/
namespace Foundations.ThresholdBLSRosterSample
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open ThresholdBLSTwistPorts (pointSize point_len)
open RSAHashWires RSAHashStages ShamirRoot
variable (P : Certified.Params) (n : ℕ)

noncomputable def mat (i : Fin n) : ThresholdSpanSharing.Form (F P) (Fin n → F P) :=
  (LinearMap.proj i).comp (LinearMap.snd ..)

def sample (pk : W) (v : Fin n → F P) := encodeTuple [encodeTuple (List.ofFn fun i => P.val.g2 (v i).val),
  PrimeShamirTapeSchemes.pack (ThresholdBLSSetupMatrix.wordWidth P) v,pk]

noncomputable def roster (t : ℕ) :=
  (routeN (pointSize P) [] (.framed .input)).M.andThenLin
    (ThresholdBLSSetupTape.machine P (ThresholdBLSSetupTape.entry P (mat P n)) (ThresholdBLSEmbedding.slope P (mat P n) 0) t)

theorem sample_len (pk : W) (h : pk.length=pointSize P) (v : Fin n → F P) :
    (sample P n pk v).length=bytes (ThresholdBLSInstallTape.layout P n) := by
  unfold sample
  rw [enc_len]
  congr 1
  have hp : (encodeTuple (List.ofFn (fun i => P.val.g2 (v i).val))).length=n*(2*pointSize P+1) := by
    rw [ThresholdBLSGroupTape.block_len (pointSize P) _ (by intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact point_len ..)]
    simp
  simp [ThresholdBLSInstallTape.layout,h,hp,PrimeShamirTapeSchemes.pack_length]

theorem roster_run (t : ℕ) (a : F P) :
    (roster P n t).run (P.val.g2 a.val)=(ThresholdBLSCoins.vector P t).map (sample P n (P.val.g2 a.val)) := by
  let pk := P.val.g2 a.val
  have h : (routeN (pointSize P) [] (.framed .input)).M.run pk=PMF.pure (encodeTuple [pk]) := by
    have hp : pk.length=pointSize P := point_len ..
    rw [routeN,routing _ _ _ _ hp]
    simp [eval,frame_id,encodeTuple_cons,encodeTuple_nil]
  rw [roster,Machine.run_andThenLin,h,PMF.pure_bind,ThresholdBLSSetupTape.setup]
  congr 1
  funext r
  have off : ThresholdBLSEmbedding.offset P (mat P n) r=r := by funext i;rfl
  simp [sample,mat,off,pk]

noncomputable def machine (t : ℕ) (select : Machine) (input : W) :=
  (roster P n t).andThenLin (ThresholdBLSSelectTape.machine select input (bytes (ThresholdBLSInstallTape.layout P n))).M

theorem law (t : ℕ) (select : Machine) (input : W) (a : F P) :
    (machine P n t select input).run (P.val.g2 a.val)=(select.run input).bind fun raw =>
      (ThresholdBLSCoins.vector P t).map (fun r => encodeTuple [raw,sample P n (P.val.g2 a.val) r]) := by
  rw [machine,Machine.run_andThenLin,roster_run,PMF.bind_map]
  have eq := fun r => ThresholdBLSSelectTape.run select input (sample P n (P.val.g2 a.val) r) _ (sample_len P n _ (point_len ..) r)
  trans (ThresholdBLSCoins.vector P t).bind (fun r => (select.run input).map (fun raw => encodeTuple [raw,sample P n (P.val.g2 a.val) r]))
  · apply congrArg (PMF.bind _);funext r; exact eq r
  simpa only [←PMF.bind_pure_comp,Function.comp_def] using PMF.bind_comm (ThresholdBLSCoins.vector P t) (select.run input) (fun r raw => PMF.pure (encodeTuple [raw,sample P n (P.val.g2 a.val) r]))

end Foundations.ThresholdBLSRosterSample
