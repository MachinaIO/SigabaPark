import Definitions.Def_Foundations_ThresholdSplice

/-! # Packet machines that carry the original request and private state through a local batch -/
namespace Foundations.ThresholdExchangePackets
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP
open GenericThresholdSig (Word)

inductive Form | start | request | reply deriving DecidableEq

def inputs : Form → List (Fin 42)
  | .start => [1,2]
  | _ => [1,2,3]

def fields (f : Form) (x y z : Word) := match f with
  | .start => [x,y]
  | _ => [x,y,z]

def result (f : Form) (x y z : Word) := match f with
  | .start => encodeTuple [y,y,x]
  | .request => encodeTuple [y,encodeTuple [x,z]]
  | .reply => encodeTuple [encodeTuple [x,y],z]

def core (B : ℕ) : Form → Prog 42
  | .start => .prim (.copy 4 2) ⨾ frmL 41 B [2,4,1]
  | .request => frmL 4 B [1,3] ⨾ frmL 41 (4*B+2) [2,4]
  | .reply => frmL 4 B [1,2] ⨾ frmL 41 (4*B+2) [4,3]

theorem shape (B : ℕ) (f : Form) : (core B f).LoopFree ∧ (core B f).CoinFree := by
  cases f with
  | start => exact ⟨⟨trivial,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmL ..)⟩
  | request => exact ⟨⟨lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..)⟩
  | reply => exact ⟨⟨lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..)⟩

noncomputable def machine (B : ℕ) (f : Form) := parseM (inputs f) (core B f) (B+1) (6*B+3)

theorem run_packet (B : ℕ) (f : Form) (x y z : Word) (hx : x.length≤B) (hy : y.length≤B) (hz : z.length≤B) :
    (machine B f).run (encodeTuple (fields f x y z))=PMF.pure (result f x y z) := by
  rw [machine,run_parseM _ (by cases f <;> unfold Reserved inputs <;> decide) _ (shape ..).1 (shape ..).2 _ _ _
    (by cases f <;> rfl)
    (by cases f <;> intro w h <;> simp [fields] at h <;> rcases h with rfl|h <;> first | omega | rcases h with rfl|rfl <;> omega)
    (by cases f <;> simp [fields,GGM.length_encodeTuple'] <;> omega)]
  cases f with
  | start =>
    simp only [core,run_seq,run_prim,Prim.apply]
    rw [run_frmL 41 B [2,4,1] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [inputs,fields,ld,updApp] <;> omega)]
    simp [ld,inputs,fields,result,updApp]
  | request =>
    simp only [core,run_seq]
    rw [run_frmL_full 4 B [1,3] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [inputs,fields,ld,updApp] <;> omega),
      run_frmL 41 _ _ _ (by decide) (by decide) (by
        intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [inputs,fields,ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
    simp [ld,inputs,fields,result,updApp,clrL]
  | reply =>
    simp only [core,run_seq]
    rw [run_frmL_full 4 B [1,2] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [inputs,fields,ld,updApp] <;> omega),
      run_frmL 41 _ _ _ (by decide) (by decide) (by
        intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [inputs,fields,ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
    simp [ld,inputs,fields,result,updApp,clrL]

theorem cost (B : ℕ) (f : Form) : (machine B f).cost≤KM*(200*(B+1))^2 := by
  apply (cost_parseM_le (inputs f) (shape B f).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  cases f <;> simp [inputs,core,pcount,pcount_frmL] <;> omega

end Foundations.ThresholdExchangePackets
