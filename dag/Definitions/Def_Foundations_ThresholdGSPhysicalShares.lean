import Definitions.Def_Foundations_ThresholdGSStrongPhysical

/-! # Joint reconstruction and report production on an ordinary decryption answer
The return packet contains the ordered decryption shares with their proofs
and the updated programmable state. The rejection branch returns an empty
response and the exact incoming state. -/
namespace Foundations.ThresholdGSPhysicalShares
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM
open Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull
open ThresholdGSReportExecution ThresholdGSReportLoop ThresholdGSStrongPhysical
open Cascade.PacketChain Cascade.PacketRoute PrimeShamirTapeSchemes
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

noncomputable def jobs (w : ℕ) (g pk : (ZMod P)ˣ) (ys : L → ZMod q) (v z : H) : List Row :=
  (List.finRange N).map fun i => (ThresholdRSAUnitTape.word w (publicShares p L g pk ys i),
    ThresholdRSAUnitTape.word w (publicShares p L v z ys i).val)

theorem decryptionLaw (M : Machine) (w b B c : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ z : H,z^q=1) (g pk : (ZMod P)ˣ) (ys : L → ZMod q) (v : H) (u : Option H) (st : Word)
    (fit : ∀ z,u=some z → Fits M w B (ThresholdRSAUnitTape.word w v.val)
      (ThresholdGSInternalSetup.initial p L num w b g pk ys) (jobs H p L w g pk ys v z) st [])
    (hi : (encodeTuple [ThresholdGSOracleTape.reply H w v u,
      ThresholdGSProgrammableReconstruct.layout (ThresholdGSInternalSetup.initial p L num w b g pk ys) st]).length ≤ c) :
    let view := ThresholdGSInternalSetup.initial p L num w b g pk ys
    (decryption M w B N c (ThresholdGSProgrammableReconstruct.machine (P:=P) p L num w b)).M.run
      (encodeTuple [ThresholdGSOracleTape.reply H w v u,ThresholdGSProgrammableReconstruct.layout view st]) =
      match u with
      | none => PMF.pure (encodeTuple [[],encodeTuple [view,st]])
      | some z => fold M (ThresholdRSAUnitTape.word w v.val) view (jobs H p L w g pk ys v z) st [] := by
  intro view
  let keys := encodeTuple ((List.finRange N).map (fun i => ThresholdRSAUnitTape.word w (publicShares p L g pk ys i)))
  let corrupt := pack b (ys ∘ num)
  let key := ThresholdRSAUnitTape.word w pk
  let base := ThresholdRSAUnitTape.word w v.val
  let vec := ThresholdGSVectorGame.serialize H w (fun i => u.map fun z => publicShares p L v z ys i)
  let box := ThresholdGSProgrammableReconstruct.layout view st
  let raw := ThresholdGSOracleTape.reply H w v u
  apply pure_carry _ _ _ _ _ (encodeTuple [vec,box]) _ (saveBase_run c raw box hi)
  · intro room
    exact ThresholdGSProgrammableReconstruct.run H p L num w b _ hw hn hb order g pk ys v u st
      ((field_len _ _ (List.Mem.head _)).trans room)
  intro room
  cases u with
  | none =>
    exact restored M w B N _ keys corrupt key st base _ _ false (PMF.pure [])
      room (by simp)
  | some z =>
    let rs := jobs H p L w g pk ys v z
    have cap := fit z rfl
    have h : (frameRows rs).1=keys ∧ (frameRows rs).2=ThresholdGSVectorGame.serialize H w
        (fun i => (some z).map fun y => publicShares p L v y ys i) := by
      simp [frameRows,rs,jobs,keys,ThresholdGSVectorGame.serialize,List.map_map,Function.comp_def]
    apply restored M w B N _ keys corrupt key st base _ _ true _ room
    intro _ bound l
    change (rows M w B N bound).M.run (input st base keys vec [] view)=fold M base view rs st []
    change (frameRows rs).1=keys ∧ (frameRows rs).2=vec at h
    rw [←h.1,←h.2]
    apply rowsLaw _ _ _ _ _ _ _ _ _ _ (by simp [rs,jobs]) _ cap
    change (input st base (frameRows rs).1 (frameRows rs).2 [] view).length ≤ bound
    rw [h.1,h.2];exact l

end Foundations.ThresholdGSPhysicalShares
