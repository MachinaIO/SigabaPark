import Definitions.Def_Foundations_ThresholdBLSVectors
import Definitions.Def_Foundations_GlueP_Bounded

/-! Normalize a paired ordinary reply to a fixed-size packet for row evaluation.
The view in the private record is skipped, and an empty signing reply sets the rejection flag. -/
namespace Foundations.ThresholdBLSReplyPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
abbrev W := List Bool
def negative (k L : ℕ) := encodeTuple [[false],List.replicate k false,List.replicate L false,
  List.replicate k false,List.replicate L false]
def program (B k L : ℕ) : Prog 42 :=
  rdL 1 39 (B+1) [3,4] ⨾ rdL 2 39 (B+1) [5,6] ⨾
    .ifBlank 3 (putW 41 (negative k L)) (putW 7 [true] ⨾ frmL 41 B [7,5,3,6,4])
noncomputable def machine (B k L : ℕ) := parseM [1,2] (program B k L) (B+1) (4*B+2)

theorem flags (B k L : ℕ) : (program B k L).LoopFree ∧ (program B k L).CoinFree := by
  have a := cf_rdL (1:Fin 42) 39 (B+1) [3,4]
  have b := cf_rdL (2:Fin 42) 39 (B+1) [5,6]
  have c := coinFree_putW (41:Fin 42) (negative k L)
  have e := coinFree_putW (7:Fin 42) [true]
  have f := cf_frmL (41:Fin 42) B [7,5,3,6,4]
  exact ⟨⟨lf_rdL ..,lf_rdL ..,loopFree_putW ..,loopFree_putW ..,lf_frmL ..⟩,
    by simpa only [program,CoinFree,coinFreeB,Bool.and_eq_true] using And.intro a (And.intro b (And.intro c (And.intro e f)))⟩

theorem run (B k L : ℕ) (s h c b v : W)
    (hr : (encodeTuple [s,h]).length≤B) (hp : (encodeTuple [c,b,v]).length≤B) :
    (machine B k L).run (encodeTuple [encodeTuple [s,h],encodeTuple [c,b,v]]) =
      PMF.pure (if s=[] then negative k L else encodeTuple [[true],c,s,b,h]) := by
  let ws := [encodeTuple [s,h],encodeTuple [c,b,v]]
  have bounds : s.length≤B ∧ h.length≤B ∧ c.length≤B ∧ b.length≤B ∧ 1≤B := by
    simp [GGM.length_encodeTuple'] at hr hp
    omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ ws rfl
    (by intro x hx; simp [ws] at hx;rcases hx with rfl|rfl <;> omega)
    (by simp [ws,GGM.length_encodeTuple'] at *;omega)]
  let t : Store 42 := ld [1,2] ws
  have a := run_rdL (by decide : (1:Fin 42)≠39) (B+1) [3,4] [s,h] [] t rfl
    (by decide) (by decide) (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega)
    (by simp [t,ld,updApp,ws]) (by rfl)
  let t' := Function.update (updApp t [3,4] [s,h]) 1 []
  have e := run_rdL (by decide : (2:Fin 42)≠39) (B+1) [5,6] [c,b] (encodeTuple [v]) t' rfl
    (by decide) (by decide) (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega)
    (by simp [t',t,ld,updApp,ws,encodeTuple_cons,encodeTuple_nil,List.append_assoc]) (by rfl)
  change PMF.pure (Prog.run (program B k L) t 41)=_
  rw [program,run_seq,a,run_seq,e,run_ifBlank]
  let u := Function.update (updApp t' [5,6] [c,b]) 2 (encodeTuple [v])
  change PMF.pure ((if u 3=[] then Prog.run (putW 41 (negative k L)) u else
    Prog.run (putW 7 [true] ⨾ frmL 41 B [7,5,3,6,4]) u) 41)=_
  have sig : u 3=s := rfl
  rw [sig]
  split
  · simp [run_putW]
  · simp only [run_seq,run_putW]
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact bounds.2.2.2.2
      · exact bounds.2.2.1
      · exact bounds.1
      · exact bounds.2.2.2.1
      · exact bounds.2.1)]
    rfl

end Foundations.ThresholdBLSReplyPacket
