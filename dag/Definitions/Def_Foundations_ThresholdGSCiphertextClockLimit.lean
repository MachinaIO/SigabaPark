import Definitions.Def_Foundations_ThresholdGSInteractiveWidth
import Definitions.Def_Foundations_ThresholdGSStrongWordClock

/-! # No suite-independent clock for the full GS left-or-right reply
For each proposed bound, change only the ciphertext proof field. Even encrypting
an empty message then produces an accepted response longer than that bound.
The statement concerns faithful full-transcript simulation at the word interface. -/
namespace Foundations.ThresholdGSCiphertextClockLimit
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSStrongWordClock
variable {G S : Type} [CommGroup G] {q ops : ℕ} [Fact q.Prime]

theorem proofField (I : Suite G q) (N : ℕ) (H : Word → Word) (g pk : G) (m d : Word)
    (ct : CT G) (hit : ct∈(evalH H (enc (ThresholdGSProofWidth.padded I N) g pk m d)).support) :
    ct.2.2.2 = List.replicate N true := by
  simp only [evalH,enc,ThresholdGSProofWidth.padded,OracleComp.evalWith_bind,OracleComp.evalWith_pure,
    PMF.pure_bind,PMF.mem_support_bind_iff,PMF.mem_support_pure_iff] at hit
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hit
  rfl

noncomputable def answer (I : Suite G q) (H : Word → Word) (g pk : G) (code : G → Word) :=
  (evalH H (enc I g pk [] [])).map fun c => reply (ctWord code) (some c)

theorem lr (I : Suite G q) (H : Word → Word) (g pk : G) (code : G → Word) (parse : Word → Option G)
    (bit : Bool) (dec : G → G) (ban : Finset Word) :
    (ports (host I H g pk bit none (fun v => pure (some (dec v)))) code parse
      (1,encodeTuple [[],[],[]]) ban).map Prod.fst = answer I H g pk code := by
  have packet : decodeArgs 3 (encodeTuple [([] : Word),[],[]])=some [[],[],[]] := CPACipher.decodeArgs_encodeTuple [([] : Word),[],[]]
  simp only [ports,request,show (1:Fin 3)≠0 from by decide,ite_false,ite_true,
    packet,reduceCtorEq,↓reduceIte,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,host,ite_self,PMF.map_bind,PMF.pure_map,
    answer,PMF.bind_map,PMF.map_comp,Function.comp_apply]
  rfl

theorem noFullReply (I : Suite G q) (H : Word → Word) (g pk : G) (code : G → Word)
    (B : ℕ) (x : Word) :
    ∃ J : Suite G q, ∀ (M : Machine ops) (O : ROMReachableReplay.Host ops S) (s : S),
      M.cost≤B → (M.runWith O x s).map Prod.fst ≠ answer J H g pk code := by
  let J := ThresholdGSProofWidth.padded I (B+1)
  refine ⟨J,?_⟩
  intro M O s hcost eq
  have time : M.time ≤ B := by unfold Machine.cost at hcost;omega
  obtain ⟨ct,hct⟩ := (evalH H (enc J g pk [] [])).support_nonempty
  have big := proofField I (B+1) H g pk [] [] ct hct
  let w := reply (ctWord code) (some ct)
  have hm : w∈((M.runWith O x s).map Prod.fst).support := eq ▸ (PMF.mem_support_map_iff ..).mpr ⟨ct,hct,rfl⟩
  obtain ⟨r,hr,hw⟩ := (PMF.mem_support_map_iff ..).mp hm
  have ok := (PMF.mem_support_map_iff (fun r : Word × S => decide (r.1.length≤M.time)) _ _).mpr ⟨r,hr,rfl⟩
  rw [ThresholdGSInteractiveWidth.outputTest,PMF.mem_support_pure_iff] at ok
  have small : w.length≤M.time := hw ▸ of_decide_eq_true ok
  have fld : ct.2.2.2.length≤(encodeTuple [code ct.1,ct.2.1,code ct.2.2.1,ct.2.2.2]).length := by simp [GGM.length_encodeTuple'];omega
  simp only [w,reply,ctWord,List.length_cons] at small
  have plen : ct.2.2.2.length=B+1 := by rw [big,List.length_replicate]
  omega

end Foundations.ThresholdGSCiphertextClockLimit
