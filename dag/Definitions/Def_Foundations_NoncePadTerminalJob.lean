import Definitions.Def_Foundations_NoncePadCandidatePort
import Definitions.Def_Foundations_GuardedPrefixPacket

/-! Build the packaged verifier request only for an admissible fresh nonce-MAC triple. -/
namespace Foundations.NoncePadTerminalJob
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open NonceWordFilter (W Signed)
open NoncePadCandidate (fresh history)
open NoncePadTerminal (packet)

def port : Fin 6 → Fin 42 := ![5,9,6,10,11,12]
def make (pw : W) (C : ℕ) : Prog 42 := putW 7 pw ⨾ frmL 8 C [7,3] ⨾ appendP 8 5 C ⨾ frmL 41 (8*C+8) [8,9]
def job (p : NonceMAC.Params) (T N B C : ℕ) :=
  (NoncePadCandidate.program p T N B).map port ⨾
    .ifBlank 9 (frmL 41 C [8,9]) (make (NonceMAC.paramsWord p) C)
def request (p : NonceMAC.Params) (k q : W) := encodeTuple [NonceMAC.paramsWord p,k] ++ q
noncomputable def out (p : NonceMAC.Params) (k q : W) (s : Signed) :=
  if fresh p q s then encodeTuple [request p k q,encBit false] else encodeTuple [[],[]]

private theorem mapping (P : Prog 6) : (P.map port).LoopFree ↔ P.LoopFree := by
  induction P <;> simp_all [Prog.map,LoopFree]
theorem flags (p : NonceMAC.Params) (T N B C : ℕ) : (job p T N B C).LoopFree ∧ (job p T N B C).CoinFree := by
  have hm : (make (NonceMAC.paramsWord p) C).CoinFree := SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
    (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_appendP ..) (cf_frmL ..)))
  have a := (NoncePadCandidate.flags p T N B)
  have b := coinFree_mapP port a.2
  have c := cf_frmL (41:Fin 42) C [8,9]
  refine ⟨⟨(mapping _).2 a.1,lf_frmL ..,loopFree_putW ..,lf_frmL ..,loopFree_appendP ..,lf_frmL ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [job,CoinFree,coinFreeB,b,c,hm]
noncomputable def machine (p : NonceMAC.Params) (T N B C : ℕ) := parseM [3,5,6] (job p T N B C) (C+2) (6*C+6)

theorem law (p : NonceMAC.Params) (T N B C : ℕ) (k q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B)
    (kc : k.length≤C) (qc : q.length≤C) (pc : (NonceMAC.paramsWord p).length≤C) (hc : (history s).length≤C) :
    (machine p T N B C).run (encodeTuple [k,q,history s])=PMF.pure (out p k q s) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  let st : Fin 42 → W := ld [3,5,6] [k,q,history s]
  let enabled := if fresh p q s then encBit false else []
  have inj : Function.Injective port := by decide
  have patch : ((NoncePadCandidate.program p T N B).map port).run st=Function.update st 9 enabled := by
    rw [run_map inj,show st ∘ port=Inline.layout (m:=3) q [] (history s) by funext i;fin_cases i <;> rfl,
      NoncePadCandidate.law p T N B q s hq hs hb]
    funext i
    by_cases hi : ∃ j,port j=i
    · obtain ⟨j,rfl⟩ := hi
      rw [inj.extend_apply]
      fin_cases j <;> rfl
    · rw [Function.extend_apply' _ _ _ hi,Function.update_of_ne (by intro e;exact hi ⟨1,e.symm⟩)]
  change (job p T N B C).run st 41=_
  rw [job,run_seq,patch,run_ifBlank]
  by_cases f : fresh p q s
  · simp only [Function.update_self,enabled,f,ite_true,encBit,List.cons_ne_nil,ite_false,out]
    simp only [make,run_seq,run_putW]
    rw [run_frmL_full 8 C [7,3] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [st,ld,updApp] <;> omega),
      run_appendP (by decide : (8:Fin 42)≠5),run_frmL 41 (8*C+8) [8,9] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [st,ld,updApp,clrL,enabled,f,encBit,GGM.length_encodeTuple'] <;> omega)]
    simp [request,st,ld,updApp,clrL,enabled,f,encBit,List.take_of_length_le qc]
  · simp [enabled,f,out]
    rw [run_frmL 41 C [8,9] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [st,ld,updApp])]
    simp [st,ld,updApp]
end Foundations.NoncePadTerminalJob
