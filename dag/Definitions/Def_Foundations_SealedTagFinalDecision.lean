import Definitions.Def_Foundations_SealedTagFinalGrammar
import Definitions.Def_Foundations_SealedTagPadOpening
import Definitions.Def_Foundations_SealedTagAppendTape
import Definitions.Def_Foundations_NoncePadTerminal

/-! Run the exact replay check and length grammar before exposing a terminal MAC verdict. -/
namespace Foundations.SealedTagFinalDecision
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM
open SealedTagOneSignature (W)
open SealedTagFinalGrammar (valid)
def gateP (D : ℕ) : Prog 42 := .ifBit 1 (.prim (.clear 3)) (nop 3) ⨾ frmL 41 D [2,3]
noncomputable def gate (D : ℕ) := parseM [1,2,3] (gateP D) (D+2) (6*D+8)
theorem gated (D : ℕ) (hit yes : Bool) (arg : W) (ha : arg.length≤D) (pos : 1≤D) :
    (gate D).run (encodeTuple [[hit],arg,EtMM.flagW yes])=PMF.pure (encodeTuple [arg,EtMM.flagW (!hit && yes)]) := by
  have f : (EtMM.flagW yes).length≤1 := by cases yes <;> decide
  have h : (gateP D).LoopFree ∧ (gateP D).CoinFree := ⟨⟨⟨trivial,trivial⟩,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩⟩
  rw [gate,run_parseM _ (by unfold Reserved;decide) _ h.1 h.2 _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  cases hit <;> cases yes <;> simp only [gateP,run_seq,run_ifBit,ld,updApp,hd,EtMM.flagW,Bool.false_eq_true,ite_false,ite_true,
    run_nop,run_prim,Prim.apply] <;> rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by simp [ld,updApp,ha] <;> omega)] <;> rfl
def decideP (D : ℕ) : Prog 42 := putW 3 (SealedTagAppendTape.state []) ⨾ .ifBit 2 (nop 1) (putW 1 [false]) ⨾ frmL 41 (D+4) [1,3]
noncomputable def finish (D : ℕ) := parseM [1,2] (decideP D) (D+2) (4*D+6)
theorem finished (D : ℕ) (raw : W) (yes : Bool) (hr : raw.length≤D) :
    (finish D).run (encodeTuple [raw,EtMM.flagW yes])=PMF.pure (encodeTuple [if yes then raw else [false],SealedTagAppendTape.state []]) := by
  have f : (EtMM.flagW yes).length≤1 := by cases yes <;> decide
  have h : (decideP D).LoopFree ∧ (decideP D).CoinFree := ⟨⟨loopFree_putW ..,⟨trivial,loopFree_putW ..⟩,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,coinFree_putW ..⟩,cf_frmL ..⟩⟩⟩
  rw [finish,run_parseM _ (by unfold Reserved;decide) _ h.1 h.2 _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  have empty : (SealedTagAppendTape.state []).length=3 := rfl
  cases yes <;> simp only [decideP,run_seq,run_ifBit,ld,updApp,hd,EtMM.flagW,Bool.false_eq_true,ite_false,ite_true,run_nop,run_putW] <;>
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by simp [ld,updApp];omega)] <;> rfl
noncomputable def initial (D H v n t : ℕ) := Carry.carry (SealedTagFinalGrammar.machine D v n t)
  (NoncePadTerminal.scan D H) (gate (8*(D+1))) (64*(D+1))
noncomputable def machine (p : MAC.Params) (I : Impl MAC.sig) (k : W) (D H v n t : ℕ) :=
  let F := SealedTagPadOpening.machine p I k D n t
  Carry.carry (initial D H v n t) F (finish F.time) (32*(D+1))
noncomputable def verdict (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (q pad : W) (xs : List W) :=
  if valid v n t q && decide (q∉xs) then SealedTagOpeningGame.openWith p I k t (GaloisRoundPacket.ad q) pad else PMF.pure false
theorem decision (p : MAC.Params) (I : Impl MAC.sig) (k : W) (D H v n t : ℕ) (q pad : W) (xs : List W)
    (hp : (MAC.paramsWord p).length≤D) (hk : k.length≤D) (hn : n≤D) (hq : q.length≤D) (hw : pad.length≤n)
    (hl : (encodeTuple xs).length≤D) (count : xs.length≤H) (each : ∀ w∈xs,w.length≤D) :
    (machine p I k D H v n t).run (encodeTuple [pad,q,encodeTuple xs])=
      (verdict p I k v n t q pad xs).map (fun b => encodeTuple [[b],SealedTagAppendTape.state []]) := by
  let u := GaloisRoundPacket.ad q
  let arg := encodeTuple [u,pad]
  let yes := !(decide (q∈xs)) && valid v n t q
  have hu := (GaloisRoundPacket.size (GaloisRoundPacket.rest q)).trans ((MultiTapeTM.length_dropFrame_le q).trans hq)
  change u.length≤D at hu
  have argLen : arg.length≤8*(D+1) := by simp [arg,GGM.length_encodeTuple'];omega
  have flag (b : Bool) : (EtMM.flagW b).length≤1 := by cases b <;> decide
  have first : (initial D H v n t).run (encodeTuple [pad,q,encodeTuple xs])=PMF.pure (encodeTuple [arg,EtMM.flagW yes]) := by
    rw [initial,Carry.run_carry_tuple _ _ _ _ _ _ _ (SealedTagFinalGrammar.prepared D v n t pad q _ (by omega) hq hl)
      (by change (encodeTuple [encodeTuple [q,encodeTuple xs],arg,EtMM.flagW _]).length≤_;generalize encodeTuple xs=log at hl ⊢;simp [GGM.length_encodeTuple'];have := flag (valid v n t q);omega),
      (NoncePadTerminal.scan_law D H q xs hq hl count each).2,PMF.pure_bind]
    exact gated _ _ _ arg argLen (by omega)
  let F := SealedTagPadOpening.machine p I k D n t
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ _ first (by simp [GGM.length_encodeTuple'];have := flag yes;omega)]
  have e : (valid v n t q && decide (q∉xs))=yes := by simp [yes,Bool.and_comm]
  rw [verdict,e]
  by_cases h : yes=true
  · simp only [h,ite_true]
    have ok : valid v n t q=true := (Bool.and_eq_true_iff.mp h).2
    obtain ⟨iv,z,dec,_,_,lim⟩ := (SealedTagFinalGrammar.grammar v n t q).mp ok
    have eq := (EtM.decodeArgs_some dec).2
    have eu : u=z := by change GaloisRoundPacket.ad q=z;rw [←eq];simp [GaloisRoundPacket.ad,GaloisRoundPacket.rest,GaloisRoundPacket.field,encodeTuple_cons,encodeTuple_nil]
    have he := SealedTagPadOpening.opening p I k u pad D n t hp hk (eu.symm ▸ lim) hn hw
    change F.run arg=_ at he
    change (F.run arg).bind _=_
    rw [he,PMF.bind_map,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro b hb
    have hit : [b]∈(F.run arg).support := by rw [he];exact (PMF.mem_support_map_iff ..).mpr ⟨b,hb,rfl⟩
    simpa [h] using finished F.time [b] yes (ElGamalM.length_le_time_of_mem _ _ _ hit)
  · have no := Bool.eq_false_iff.mpr h
    simp only [no,Bool.false_eq_true,ite_false,PMF.pure_map]
    change (F.run arg).bind _=_
    rw [←PMF.bind_const (F.run arg) (PMF.pure (encodeTuple [[false],SealedTagAppendTape.state []]))]
    apply Probability.PMF.bind_congr_on_support
    intro raw hr
    simpa [h] using finished F.time raw yes (ElGamalM.length_le_time_of_mem _ _ _ hr)
end Foundations.SealedTagFinalDecision
