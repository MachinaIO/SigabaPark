import Definitions.Def_Foundations_GuardedStateRelay
import Definitions.Def_Foundations_GuardedPrefixEncoder

/-! Native packet adapters for the guarded-prefix journal, including its absorbing stop state. -/
namespace Foundations.GuardedPacketFrames
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
abbrev W := List Bool
def log (stop : Bool) (h : W) : W := if stop then [] else true::h
def setup (C : ℕ) : Prog 42 :=
  .ifBlank 2 (putW 3 [true]) (.prim (.tail 2) ⨾ putW 3 [false]) ⨾ frmL 41 (C+1) [3,1,2]
noncomputable def pre (C : ℕ) := parseM [1,2] (setup C) (C+3) (4*C+6)
theorem prep (C : ℕ) (stop : Bool) (q h : W) (hq : q.length≤C) (hh : h.length≤C) :
    (pre C).run (encodeTuple [q,log stop h])=PMF.pure (encodeTuple [[stop],q,if stop then [] else h]) := by
  have cf := SchnorrM.SchnorrImpl.cf_seq (show (.ifBlank 2 (putW 3 [true]) (.prim (.tail 2) ⨾ putW 3 [false]) : Prog 42).CoinFree by rfl)
    (cf_frmL 41 (C+1) [3,1,2])
  cases stop <;> rw [pre,run_parseM _ (by unfold Reserved;decide) _ (show (setup C).LoopFree from
      ⟨⟨loopFree_putW ..,trivial,loopFree_putW ..⟩,lf_frmL ..⟩) cf _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> (try simp [log]) <;> omega)
    (by simp [log,PRFMAC.length_two];omega)] <;>
    apply congrArg PMF.pure <;>
    simp [setup,log,run_ifBlank,run_seq,run_putW,run_prim,Prim.apply,ld,updApp] <;>
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)] <;> simp

def clean (dummy : W) : Prog 42 := .ifBlank 0 (putW 41 (encodeTuple [dummy,[]])) (.prim (.copy 41 0))
noncomputable def normal (B : ℕ) (dummy : W) := boundedM (clean dummy) B
theorem norm (B : ℕ) (dummy u : W) (hu : u.length≤B) :
    (normal B dummy).run u=PMF.pure (if u=[] then encodeTuple [dummy,[]] else u) := by
  rw [normal,run_boundedM _ (show (clean dummy).LoopFree from ⟨loopFree_putW ..,trivial⟩)
    (show (clean dummy).CoinFree by simpa [clean,CoinFree,coinFreeB] using coinFree_putW (41:Fin 42) (encodeTuple [dummy,[]])),
    List.take_of_length_le (by omega)]
  split <;> simp_all [clean,run_ifBlank,run_putW,run_prim,Prim.apply,inputStore]

def wrap (S C : ℕ) : Prog 42 :=
  .ifBlank 2 (Prog.nop 2) (.prim (.cons 2 true)) ⨾ frmL 3 C [1] ⨾
    NumberKit.emitW 3 (List.replicate S true) ⨾ frmL 41 (2*C+S+3) [3,2]
noncomputable def post (S C : ℕ) := parseM [1,2] (wrap S C) (C+2) (4*C+6)
theorem output (S C : ℕ) (x h : W) (hx : x.length≤C) (hh : h.length≤C) :
    (post S C).run (encodeTuple [x,h])=PMF.pure
      (encodeTuple [NMAC.ComparePhase.request x S,if h=[] then [] else true::h]) := by
  have a := cf_frmL (3:Fin 42) C [1]
  have b := NumberKit.coinFree_emitW (3:Fin 42) (List.replicate S true)
  have c := cf_frmL (41:Fin 42) (2*C+S+3) [3,2]
  have cf : (wrap S C).CoinFree := by simp only [CoinFree] at *;simp [wrap,CoinFree,coinFreeB,Prog.nop,a,b,c]
  rw [post,run_parseM _ (by unfold Reserved;decide) _ (show (wrap S C).LoopFree from
    ⟨⟨trivial,trivial⟩,lf_frmL ..,DHM.lf_emitW ..,lf_frmL ..⟩) cf _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega) (by simp [PRFMAC.length_two];omega)]
  apply congrArg PMF.pure
  simp only [wrap,run_seq,run_ifBlank]
  by_cases z : h=[] <;> simp [ld,updApp,z,run_nop,run_prim,Prim.apply] <;>
    rw [run_frmL_full 3 C [1] _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simpa using hx),
      NumberKit.run_emitW,run_frmL 41 _ [3,2] _ (by decide) (by decide) (by
        intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [clrL,encodeTuple_single,Prog.length_frame] <;> omega)] <;>
    simp [clrL,NMAC.ComparePhase.request,encodeTuple_single,z]
end Foundations.GuardedPacketFrames
