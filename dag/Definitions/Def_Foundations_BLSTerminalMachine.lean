import Definitions.Def_Foundations_BLSPairFormat
import Definitions.Def_Foundations_BLSTerminalPorts
import Definitions.Def_Foundations_BLSQuotaRefinement

/-! # Single-signature terminal co-CDH machine
The machine accepts the raw forgery and final wire state. It validates both
frames, recognizes the message, reuses the private dictionary and normalizes
the submitted signature before the native curve evaluation. -/
namespace Foundations.BLSTerminalMachine
open SigabaNeo SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSRecognition
open ShamirRoot Cascade.PacketChain Cascade.PacketRoute Cascade.RedLookup
open BLSQuotaPorts BLSQuotaMachine BLSTerminalPorts BLSArithmetic

noncomputable def arithmetic (P : Certified.Params) (B : ℕ) :=
  chain (BLSPrivateLookup.unpack B) fun C => chain (scalarInput C) (BLSNormalize.evaluate P)

theorem arithmetic_run (P : Certified.Params) (B : ℕ) (a : Scalar P) (e : Entry P)
    (tab sig : Word) (h : (encodeTuple [encodeTuple [[e.1],(BLSPrivateLookup.wire P e).2,tab],P.val.g1 a.val,sig]).length≤B) :
    (arithmetic P B).M.run (encodeTuple [encodeTuple [[e.1],(BLSPrivateLookup.wire P e).2,tab],P.val.g1 a.val,sig]) =
      (CurveScalar.machine P.val.curve P.val.q.log2).M.run (BLSExtraction.extractInput P (point P a.val) e.2 sig) := by
  apply pure_chain _ _ _ _ ((BLSPrivateLookup.unpack_run _ _ _ _ h).trans (congrArg PMF.pure (append_tuple ..)))
  intro hl
  apply pure_chain _ _ _ _ (scalarInput_run _ _ _ _ _ _ hl)
  exact BLSNormalize.law P a e.2 sig _

noncomputable def extract (P : Certified.Params) (Q t L N B : ℕ) :=
  chain (first B (BLSRecognizedLookup.lookup P Q t L N)) (arithmetic P)

theorem extract_run {I : Type} [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
    (Q t L N B : ℕ) (i : I) (st : List (I × Entry P)) (a : Scalar P) (sig : Word)
    (hi : (code i).length≤L) (hn : st.length≤N) (hist : ∀ x∈st,(code x.1).length≤L)
    (h : (encodeTuple [encodeTuple [[],code i,table P code st],P.val.g1 a.val,sig]).length≤B) :
    (extract P Q t L N B).M.run (encodeTuple [encodeTuple [[],code i,table P code st],P.val.g1 a.val,sig]) =
      (memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i st).bind fun z =>
      (CurveScalar.machine P.val.curve P.val.q.log2).M.run (BLSExtraction.extractInput P (point P a.val) z.1.2 sig) := by
  let F := memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i st
  let enc := fun (z : Entry P × List (I × Entry P)) =>
    encodeTuple [encodeTuple [[z.1.1],(BLSPrivateLookup.wire P z.1).2,table P code z.2],P.val.g1 a.val,sig]
  apply map_chain _ _ _ F enc
  · have hm := BLSRecognizedLookup.memoized P code Q t L N i st hi hn hist
    unfold BLSRecognizedLookup.packet at hm
    rw [first_run _ _ _ _ h]
    unfold table
    rw [hm,PMF.map_comp]
    rfl
  · intro z _ hz; exact arithmetic_run P _ a z.1 (table P code z.2) sig hz

noncomputable def parseMessage {I : Type} (P : Certified.Params) {code : I ↪ Word} (R : Message code) (Q t L N B : ℕ) :=
  chain (messageGate B) fun C => BLSAdmission.stage R C (extract P Q t L N C)

noncomputable def machine {I : Type} (P : Certified.Params) {code : I ↪ Word} (R : Message code) (Q t L N B : ℕ) :=
  chain (pairGate B) fun C => BLSAdmission.stage (BLSPairFormat.recognizer B) C (parseMessage P R Q t L N C)

variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word) (R : Message code)

noncomputable def result (Q t : ℕ) (a : Scalar P) (w : Word) (st : List (I × Entry P)) :=
  (ProbOracleComp.runWith (memoize (fun _ : I => BLSBoundedReduction.entries P Q t))
    (BLSOnlineReduction.final P code (point P a.val) w) st).map Prod.fst

theorem good (Q t : ℕ) (a : Scalar P) (i : I) (sig : Word) (st : List (I × Entry P)) :
    result P code Q t a (encodeTuple [code i,sig]) st =
      (memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i st).bind fun z =>
        (CurveScalar.machine P.val.curve P.val.q.log2).M.run (BLSExtraction.extractInput P (point P a.val) z.1.2 sig) := by
  classical
  have dec : decodeBy code (code i)=some i := by
    unfold decodeBy
    split
    · rename_i h; congr 1; exact code.injective (Classical.choose_spec h)
    · rename_i h; exact (h ⟨i,rfl⟩).elim
  simp only [result,BLSOnlineReduction.final,EtM.decodeArgs_pair,dec,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,PMF.map_bind,PMF.map_comp]
  apply congrArg _;funext z
  exact PMF.map_id _

theorem law (Q t L N B : ℕ) (a : Scalar P) (w pk v tok : Word) (st : List (I × Entry P))
    (hi : ∀ i,(code i).length≤L) (hn : st.length≤N)
    (hb : (encodeTuple [w,state pk (P.val.g1 a.val) v tok (table P code st)]).length≤B) :
    (machine P R Q t L N B).M.run (encodeTuple [w,state pk (P.val.g1 a.val) v tok (table P code st)]) =
      result P code Q t a w st := by
  classical
  let tab := table P code st
  let u := P.val.g1 a.val
  apply pure_chain _ _ _ _ (pairGate_run _ _ _ hb)
  intro h₁
  rw [BLSAdmission.law _ _ _ _ _ _ h₁]
  have hw := (field_len _ w (by exact List.mem_cons_self)).trans hb
  by_cases valid : BLSPairFormat.Form B w
  · rw [if_pos valid]
    obtain ⟨_,m,sig,rfl⟩ := valid
    change (parseMessage P R Q t L N (pairGate B).bound).M.run (encodeTuple [m,sig] ++ encodeTuple [pk,u,v,tok,tab]) = _
    rw [append_tuple]
    apply pure_chain _ _ _ _ (messageGate_run _ m sig pk u v tok tab (by
      have bound := (field_len _ _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans h₁
      simpa [state,append_tuple] using bound))
    intro h₂
    rw [BLSAdmission.law _ _ _ _ _ _ h₂]
    by_cases accepted : ∃ i,code i=m
    · rw [if_pos accepted]
      obtain ⟨i,rfl⟩ := accepted
      rw [good]
      exact extract_run P code Q t L N _ i st a sig (hi i) hn (fun x _ => hi x.1)
        ((field_len _ _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans h₂)
    · rw [if_neg accepted]
      simp [result,BLSOnlineReduction.final,EtM.decodeArgs_pair,decodeBy,accepted,ProbOracleComp.runWith_pure]
  · rw [if_neg valid]
    have bad : decodeArgs 2 w=none := by
      cases h : decodeArgs 2 w with
      | none => rfl
      | some l =>
        obtain ⟨len,eq⟩ := EtM.decodeArgs_some h
        rcases l with _|⟨m,_|⟨sig,_|⟨x,xs⟩⟩⟩ <;> simp at len
        exact False.elim (valid ⟨hw,m,sig,eq.symm⟩)
    simp [result,BLSOnlineReduction.final,bad,ProbOracleComp.runWith_pure]

end Foundations.BLSTerminalMachine
