import Definitions.Def_Foundations_HashSign_SParse
import Definitions.Def_Foundations_SigmaIDSimulation
/-! # Variable-width conversation packets for the special-HVZK identification relay
For Boneh–Shoup Theorem 19.15, the simulator can emit any raw bit string.
A bounded parser reads two fields and checks them by re-encoding. Malformed
outputs supply two empty fields, as in the native Sigma interface. -/
namespace Foundations.SigmaVariablePacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
abbrev W := List Bool
def fields (x : W) := (unframe x,unframe (dropFrame x))
noncomputable def report (x c : W) :=
  let d := decodeTuple 2 x
  encodeTuple [d.getD 0 [],c,d.getD 1 []]
private theorem decode (x c : W) : report x c=
    if x=encodeTuple [(fields x).1,(fields x).2] then encodeTuple [(fields x).1,c,(fields x).2]
    else encodeTuple [[],c,[]] := by
  classical
  by_cases h : ∃ v : List W,v.length=2 ∧ encodeTuple v=x
  · obtain ⟨v,hv,rfl⟩ := h
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hv
    have d := decodeTuple_encodeTuple [a,b]
    simp only [List.length_cons,List.length_nil] at d
    have df : fields (encodeTuple [a,b])=(a,b) := by simp [fields,encodeTuple_cons]
    change decodeTuple 2 (encodeTuple [a,b])=[a,b] at d
    simp only [report,d,df,if_true,List.getD_cons_zero,List.getD_cons_succ]
  · have bad : x≠encodeTuple [(fields x).1,(fields x).2] := fun eq => h ⟨_,rfl,eq.symm⟩
    simp [report,decodeTuple,h,bad]
private theorem unlen : ∀ w : W,(unframe w).length≤w.length
  | true :: _ :: v => by simp only [unframe,List.length_cons];have q := unlen v;omega
  | [] | [true] | false :: _ => by simp [unframe]
def good (H : ℕ) : Prog 42 := frmL 41 H [8,2,9]
def bad (H : ℕ) : Prog 42 := frmL 41 H [13,2,14]
def core (H : ℕ) : Prog 42 :=
  .prim (.copy 7 1) ⨾ rdN 8 1 39 (H+1) ⨾ rdN 9 1 39 (H+1) ⨾
  .prim (.copy 11 8) ⨾ .prim (.copy 12 9) ⨾ frmL 10 H [11,12] ⨾
  .prim (.eq 7 10 15) ⨾ .ifBit 15 (good H) (bad H)
noncomputable def machine (H : ℕ) := parseM [1,2,3,4] (core H) (H+1) (8*H+4)
theorem shape (H : ℕ) : (core H).LoopFree ∧ (core H).CoinFree := by
  constructor
  · exact ⟨trivial,lf_rdN ..,lf_rdN ..,trivial,trivial,lf_frmL ..,trivial,lf_frmL ..,lf_frmL ..⟩
  · have a := cf_rdN (8:Fin 42) 1 39 (H+1)
    have b := cf_rdN (9:Fin 42) 1 39 (H+1)
    have t := cf_frmL (10:Fin 42) H [11,12]
    have y := cf_frmL (41:Fin 42) H [8,2,9]
    have n := cf_frmL (41:Fin 42) H [13,2,14]
    simp only [Prog.CoinFree] at *
    simp [core,good,bad,Prog.coinFreeB, *]
theorem law (H : ℕ) (x c p y : W) (hx : x.length≤H) (hc : c.length≤H)
    (hp : p.length≤H) (hy : y.length≤H) :
    (machine H).run (encodeTuple [x,c,p,y])=PMF.pure (report x c) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape H).1 (shape H).2 _ _ [x,c,p,y] rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  have a := (unlen x).trans hx
  have b := (unlen (dropFrame x)).trans ((HashSignS.length_dropFrame_le x).trans hx)
  have dr := (HashSignS.length_dropFrame_le x).trans hx
  simp only [core,run_seq,run_prim,Prim.apply]
  rw [HashSignS.run_rdN_gen (o:=8) (x:=1) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [ld,updApp]) (by simp [ld,updApp];omega),
    HashSignS.run_rdN_gen (o:=9) (x:=1) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [ld,updApp]) (by simp [ld,updApp];omega)]
  rw [run_frmL_full 10 H [11,12] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp, *])]
  rw [run_ifBit]
  by_cases e : x=encodeTuple [(fields x).1,(fields x).2]
  · rw [(decode x c).trans (if_pos e),if_pos (by simpa [hd,ld,updApp,clrL,fields] using e)]
    rw [good,run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [clrL,ld,updApp,a,b,hc])]
    simp [clrL,ld,updApp,fields]
  · rw [(decode x c).trans (if_neg e),if_neg (by simpa [hd,ld,updApp,clrL,fields] using e)]
    rw [bad,run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [clrL,ld,updApp,a,b,hc])]
    simp [clrL,ld,updApp]
end Foundations.SigmaVariablePacket
