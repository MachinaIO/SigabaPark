import Definitions.Def_Foundations_ThresholdCCAPrepare

/-! # Reading a live session and routing the selected outer plaintext with its AD -/
namespace Foundations.ThresholdCCAIngress
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open GenericThresholdSig (Word)
open ThresholdPacketWiring (Wire)
def live (pk l h : Word) := false::(encodeTuple [pk,l]++h)

def jobs (outer : Bool) : List Wire := [⟨11,[8,if outer then 6 else 5]⟩,⟨41,[11,3,4,7,1]⟩]
def code (B : ℕ) (outer : Bool) (pw : Word) : Prog 42 :=
  .prim (.copy 20 1) ⨾ .prim (.tail 20) ⨾ rdL 20 39 (B+1) [3,4] ⨾ rdL 2 39 (B+1) [5,6,7] ⨾
    putW 8 pw ⨾ ThresholdPacketWiring.code (100*(B+1)) (jobs outer)
noncomputable def machine (B : ℕ) (outer : Bool) (pw : Word) := parseM [1,2] (code B outer pw) (B+1) (4*B+2)

theorem shape (B : ℕ) (outer : Bool) (pw : Word) :
    (code B outer pw).LoopFree ∧ (code B outer pw).CoinFree := by
  obtain ⟨lf,cf,_⟩ := ThresholdPacketWiring.shape (100*(B+1)) (jobs outer)
  have a := cf_rdL (20:Fin 42) 39 (B+1) [3,4]
  have b := cf_rdL (2:Fin 42) 39 (B+1) [5,6,7]
  have c := coinFree_putW (8:Fin 42) pw
  refine ⟨⟨trivial,trivial,lf_rdL ..,lf_rdL ..,loopFree_putW ..,lf⟩,?_⟩
  simp only [CoinFree] at *
  simp [code,coinFreeB, *]

theorem law (B : ℕ) (outer : Bool) (pw pk l hist a b d : Word)
    (hs : (live pk l hist).length≤B) (hq : (encodeTuple [a,b,d]).length≤B) (hp : pw.length≤B) :
    (machine B outer pw).run (encodeTuple [live pk l hist,encodeTuple [a,b,d]]) =
      PMF.pure (encodeTuple [encodeTuple [pw,if outer then b else a],pk,l,d,live pk l hist]) := by
  let st := live pk l hist
  let q := encodeTuple [a,b,d]
  have hsta : 2*pk.length+2*l.length+hist.length+3≤B := by
    have h := hs;simp [live,GGM.length_encodeTuple'] at h;omega
  have qlen : 2*a.length+2*b.length+2*d.length+3≤B := by
    have h := hq;simp [GGM.length_encodeTuple'] at h;omega
  change st.length≤B at hs
  change q.length≤B at hq
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w h;change w∈[st,q] at h;simp at h;rcases h with rfl|rfl <;> omega)
    (by change (encodeTuple [st,q]).length≤_;change st.length≤B at hs;change q.length≤B at hq
        simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)]
  simp only [code,run_seq,run_prim,Prim.apply]
  rw [run_rdL (x:=20) (d:=39) (by decide) (B+1) [3,4] [pk,l] hist _ rfl (by decide) (by decide)
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega) (by simp [ld,updApp,live]) (by simp [ld,updApp]),
    run_rdL (x:=2) (d:=39) (by decide) (B+1) [5,6,7] [a,b,d] [] _ rfl (by decide) (by decide)
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> omega) (by simp [ld,updApp]) (by simp [ld,updApp]),run_putW]
  rw [ThresholdPacketWiring.run_code _ _ _ (by cases outer <;> simp [jobs,ThresholdPacketWiring.Safe]) (by simp [ld,updApp])]
  · cases outer <;> rfl
  · cases outer <;> simp [jobs,ThresholdPacketWiring.Fits,ThresholdPacketWiring.assign,ld,updApp,GGM.length_encodeTuple',live] <;> omega

theorem cost (B : ℕ) (outer : Bool) (pw : Word) :
    (machine B outer pw).cost≤KM*(100000*(B+pw.length+1))^2 := by
  apply (cost_parseM_le [1,2] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  cases outer <;> simp [code,pcount,pcount_rdL,pcount_putW,(ThresholdPacketWiring.shape ..).2.2,ThresholdPacketWiring.count,jobs] <;> omega

end Foundations.ThresholdCCAIngress
