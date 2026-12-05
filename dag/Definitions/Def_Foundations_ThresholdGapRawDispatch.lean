import Definitions.Def_Foundations_ThresholdGapRawPause
import Definitions.Def_Foundations_ThresholdGapRawServer

/-! Parsing and effects for a raw word adversary after setup. The dispatcher
uses only the public ledger, validates malformed packets, charges permitted
servers even on a rejected component, and invokes ordinary public encryption. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
namespace Foundations.ThresholdGapRawDispatch
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapPivot ThresholdGapRawServer
open GenericThresholdDecC (implementation)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
abbrev Action (n : ℕ) := Option (Sum (Word × Word × Word) (Fin n × Word × Word))
def install (s : State) (k : Word × Word × Word) := {s with keys:=some k}

open Classical in
noncomputable def decode (z : Query) (s : State) : Action p.n :=
  if z.1=ThresholdDec.setupOp then none else if z.1=ThresholdDec.encOp then
    match decodeArgs 3 z.2 with
    | some [m,n,d] => if ThresholdDec.IsMsg p m ∧ ThresholdDec.IsMsg p n ∧ m.length=n.length ∧ ThresholdDec.IsAD p d
      then some (.inl (m,n,d)) else none
    | _ => none
  else match decodeArgs 3 z.2 with
    | some [c,d,j] => if h : ThresholdDec.IsAD p d ∧ honest p.n s j ∧ allowed s p.t d j.length then
      some (.inr (⟨j.length-1,by have := Finset.mem_Icc.mp h.2.1.2.1;omega⟩,c,d)) else none
    | _ => none

noncomputable def advance (s : State) (z : Action p.n) : State :=
  match z with
  | some (.inl (_,_,d)) => {s with challenged:=insert d s.challenged}
  | some (.inr (i,_,d)) => next s d (index p.n i)
  | none => s

noncomputable def localEnc (pk m d : Word) := ThresholdGapPKEChallenge.first (implementation p b S E)
  ThresholdDec.Alg.enc (ThresholdDec.paramsWord p) [pk,m,d]
noncomputable def serve (pk : Word) (bit : Bool) (a : Action p.n) : ThresholdGapRoster.Program p.n Word Word Word Word :=
  match a with
  | none => pure []
  | some (.inl (m,n,d)) => ProbOracleComp.sample (localEnc p b S E pk (if bit then n else m) d)
  | some (.inr (i,c,d)) => component p b E i c d
noncomputable def op (ks : List Key) (bit : Bool) (z : Query) (s : State) :=
  let a := decode p z s
  (ProbOracleComp.runWith (fun z (_ : Unit) => (ThresholdGapPKEPort.actual b E (ThresholdGapPKEKeys.sec p ks) z).map (fun w => (w,())))
    (serve p b S E (GenericThresholdDec.pack ks).1 bit a) ()).map (fun w => (w.1,advance p s a))

attribute [local irreducible] GenericThresholdDecC.implementation GenericThresholdDec.pack component ThresholdGapPKEKeys.sec ThresholdGapPKEPort.actual
theorem registered (ks : List Key) (hn : ks.length=p.n) (hk : ∀ k∈ks,k∈(PKE.keyGen b E).support)
    (bit : Bool) (z : Query) (s : State) :
    (op p b S E ks bit z s).map (fun a => (a.1,install a.2 (GenericThresholdDec.pack ks))) =
      decOracle p (implementation p b S E) bit z (install s (GenericThresholdDec.pack ks)) := by
  classical
  have keys (st : State) (k : Word × Word × Word) : (install st k).keys=some k := rfl
  have ne : ThresholdDec.encOp≠ThresholdDec.setupOp := by decide
  rcases z with ⟨ch,w⟩
  simp only [op,PMF.map_comp,Function.comp_def]
  by_cases st : ch=ThresholdDec.setupOp
  · simp [decode,decOracle,st,serve,advance,setup,install,ProbOracleComp.runWith_pure]
  · by_cases enc : ch=ThresholdDec.encOp
    · cases h : decodeArgs 3 w with
      | none => simp [decode,decOracle,st,enc,ne,h,install,advance,serve]
      | some l =>
        rcases l with _|⟨m,_|⟨n,_|⟨d,_|⟨v,vs⟩⟩⟩⟩ <;> simp [decode,decOracle,st,enc,ne,h,install,advance,serve]
        all_goals
          split_ifs <;> simp_all [serve,advance,localEnc,ProbOracleComp.runWith_sample,ThresholdGapPKEChallenge.first_law,
            ThresholdDec.enc,PMF.map_comp,Function.comp_def,install]
    · have same (j : Word) : honest p.n (install s (GenericThresholdDec.pack ks)) j ↔ honest p.n s j := Iff.rfl
      have same' (d : Word) (i : ℕ) : allowed (install s (GenericThresholdDec.pack ks)) p.t d i ↔ allowed s p.t d i := Iff.rfl
      cases h : decodeArgs 3 w with
      | none => simp [decode,decOracle,st,enc,ne,h,install,advance,serve]
      | some l =>
        rcases l with _|⟨c,_|⟨d,_|⟨j,_|⟨v,vs⟩⟩⟩⟩ <;>
          simp only [decode,decOracle,st,enc,ite_false,h,keys]
        all_goals try simp [serve,advance,ProbOracleComp.runWith_pure]
        by_cases good : ThresholdDec.IsAD p d ∧ honest p.n s j ∧ allowed s p.t d j.length
        · let i : Fin p.n := ⟨j.length-1,by have := Finset.mem_Icc.mp good.2.1.2.1;omega⟩
          have ix : index p.n i=j.length := by have := Finset.mem_Icc.mp good.2.1.2.1;change j.length-1+1=j.length;omega
          have good' : ThresholdDec.IsAD p d ∧ honest p.n (install s (GenericThresholdDec.pack ks)) j ∧ allowed (install s (GenericThresholdDec.pack ks)) p.t d j.length := good
          have eh := raw p b S E ks hn hk i c d good.1
          rw [ix] at eh
          simp only [dif_pos good,if_pos good',serve,advance]
          rw [eh,PMF.map_comp]
          apply congrArg (fun f => PMF.map f _)
          funext z; dsimp [Function.comp_def];congr 1
          change install (next s d (index p.n i)) _=next (install s _) d j.length
          rw [ix];by_cases hit : d∈s.challenged <;> simp [next,install,hit]
        · have bad' : ¬ (ThresholdDec.IsAD p d ∧ honest p.n (install s (GenericThresholdDec.pack ks)) j ∧ allowed (install s (GenericThresholdDec.pack ks)) p.t d j.length) := good
          rw [if_neg bad'];simp [good,serve,advance]

end Foundations.ThresholdGapRawDispatch
