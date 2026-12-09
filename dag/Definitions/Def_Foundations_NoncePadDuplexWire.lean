import Definitions.Def_Foundations_NoncePadTestRelay

/-! A single wire format selects tag generation or verification while forwarding the same nonce and message to the pad backend. -/
namespace Foundations.NoncePadDuplexWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
def request (sign : Bool) (m t v : W) := encodeTuple [m,t,v,[sign]]
def size (C : ℕ) := 6*C+9
noncomputable def pre (C : ℕ) := parseM [1,2,3,4] (NoncePadTestPacket.before C) (C+2) (size C)
def code (C : ℕ) (q : W) := (parseP [1,2,3,4] (NoncePadTestPacket.before C) (C+2)).run (inputStore 0 q) 41
theorem raw (C : ℕ) (q : W) (hq : q.length≤C) : (pre C).run q=PMF.pure (code C q) := by
  apply run_pM
  · apply lf_parseP;exact ⟨trivial,loopFree_appendP ..⟩
  · exact EtMR.cf_seq2 (cf_rdL ..) (EtMR.cf_seq2 rfl (coinFree_appendP ..))
  · unfold size;omega
theorem pack (C : ℕ) (sign : Bool) (m t v : W) (hm : m.length≤C) (ht : t.length≤C) (hv : v.length≤C) :
    (pre C).run (request sign m t v)=PMF.pure (v++m) := by
  rw [pre,request,run_parseM _ (by unfold Reserved;decide) _ (show (NoncePadTestPacket.before C).LoopFree from ⟨trivial,loopFree_appendP ..⟩)
    (EtMR.cf_seq2 rfl (coinFree_appendP ..)) _ _ _ rfl (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> (try simp) <;> omega)
    (by simp [size,GGM.length_encodeTuple'];omega)]
  simp [NoncePadTestPacket.before,run_seq,run_prim,Prim.apply,run_appendP (by decide : (41:Fin 42)≠1),ld,updApp,List.take_of_length_le hm]

def select : Prog 42 := .ifBit 6 (.prim (.copy 41 1)) (.prim (.eq 1 4 41))
def body (C : ℕ) := rdL 2 39 (C+2) [3,4,5,6] ⨾ select
noncomputable def post (C : ℕ) := parseM [1,2] (body C) (size C+1) (16*C+24)
theorem answer (C : ℕ) (a : W) (sign : Bool) (m t v : W)
    (ha : a.length≤C) (hm : m.length≤C) (ht : t.length≤C) (hv : v.length≤C) :
    (post C).run (encodeTuple [a,request sign m t v])=PMF.pure (if sign then a else [decide (a=t)]) := by
  have len : (request sign m t v).length ≤ size C := by simp [request,size,GGM.length_encodeTuple'];omega
  rw [post,run_parseM _ (by unfold Reserved;decide) _ (show (body C).LoopFree from ⟨lf_rdL ..,trivial,trivial⟩)
    (EtMR.cf_seq2 (cf_rdL ..) (by rfl)) _ _ _ rfl (by intro z hz;simp at hz;rcases hz with rfl|rfl <;> unfold size at * <;> omega)
    (by rw [PRFMAC.length_two];unfold size at len;omega)]
  apply congrArg PMF.pure
  simp only [body,run_seq]
  rw [run_rdL (x:=2) (d:=39) (by decide) (C+2) [3,4,5,6] [m,t,v,[sign]] [] _ rfl (by decide) (by decide)
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> (try simp) <;> omega) (by simp [ld,updApp,request]) (by simp [ld,updApp])]
  cases sign <;> simp [select,run_ifBit,hd,ld,updApp,run_prim,Prim.apply]
end Foundations.NoncePadDuplexWire
