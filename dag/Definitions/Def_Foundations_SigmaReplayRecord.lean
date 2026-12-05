import Definitions.Def_Foundations_SigmaSessionInitCost
import Definitions.Def_Foundations_SigmaOrFork

/-! Validate two selected replay records, then call the native special
extractor on their common prefix and two distinct challenges. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaReplayRecord
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM Cslib SigmaShares
open GQTape ShamirRoot RSAHashWires RSAHashStages
abbrev W := List Bool
def fields (b : Bool) (u c z : W) := [[b],u,c,z]
def ok (b d : Bool) (k l c e : W) := b && d && decide (k=l) && !(decide (c=e))
def req (key c z e v : W) := key++encodeTuple [c,z,e,v]
def flags : Prog 42 :=
  .prim (.eq 2 6 9) ⨾ .prim (.eq 3 7 10) ⨾
  .ifBit 1 (.ifBit 5 (.ifBit 9 (.ifBit 10 (.prim (.snoc 11 false)) (.prim (.snoc 11 true)))
    (.prim (.snoc 11 false))) (.prim (.snoc 11 false))) (.prim (.snoc 11 false))
theorem flaglaw (b d : Bool) (k l c e : W) (s : Store 42)
    (h1 : s 1=[b]) (h2 : s 2=k) (h3 : s 3=c) (h5 : s 5=[d]) (h6 : s 6=l) (h7 : s 7=e) :
    run flags s=Function.update (Function.update (Function.update s 9 [decide (k=l)]) 10 [decide (c=e)])
      11 (s 11++[ok b d k l c e]) := by
  cases b <;> cases d <;> by_cases hk : k=l <;> by_cases hc : c=e <;>
    simp [flags,ok,run_seq,run_ifBit,run_prim,Prim.apply,h1,h2,h3,h5,h6,h7,hk,hc]

def lens (u h r : ℕ) := [1,u,h,r,1,u,h,r]
def sizeReq (u h r : ℕ) := u+bytes [h,r,h,r]
def code (n : ℕ) : Prog 42 := flags ⨾ .prim (.copy 12 2) ⨾ frmL 12 n [3,4,7,8] ⨾ frmL 41 (10*n+6) [11,12]
noncomputable def prepare (u h r : ℕ) := parseM [1,2,3,4,5,6,7,8] (code (u+h+r+1)) (u+h+r+2) (bytes (lens u h r))
theorem shape (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree :=
  ⟨⟨by simp [flags, LoopFree],trivial,lf_frmL ..,lf_frmL ..⟩,EtMR.cf_seq2 (show flags.CoinFree from rfl)
    (EtMR.cf_seq2 (by rfl) (EtMR.cf_seq2 (cf_frmL ..) (cf_frmL ..)))⟩

theorem law (b d : Bool) (k l c e z v : W) (u h r : ℕ)
    (hk : k.length=u) (hl : l.length=u) (hc : c.length=h) (he : e.length=h) (hz : z.length=r) (hv : v.length=r) :
    (prepare u h r).run (encodeTuple (fields b k c z++fields d l e v))=
    PMF.pure (encodeTuple [[ok b d k l c e],req k c z e v]) := by
  let ws := fields b k c z++fields d l e v
  have len : ws.map List.length=lens u h r := by simp [ws,fields,lens, hk, hl, hc, he, hz, hv]
  rw [prepare,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ ws rfl
    (by intro w hw;simp [ws,fields] at hw;rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all <;> omega)
    (by rw [enc_len,len])]
  apply congrArg PMF.pure
  let s : Store 42 := ld [1,2,3,4,5,6,7,8] ws
  let f := run flags s
  have eq := flaglaw b d k l c e s rfl rfl rfl rfl rfl rfl
  let t := Function.update f 12 k
  let t' := run (frmL 12 (u+h+r+1) [3,4,7,8]) t
  have tfield (i : Fin 42) (hi : i≠12) (i9 : i≠9) (i10 : i≠10) (i11 : i≠11) : t i=s i := by
    simp [t,f,eq,Function.update_of_ne,hi,i9,i10,i11]
  have fr : t' 12=req k c z e v := by
    rw [show t' 12=_ from run_frmL _ _ _ t (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> rw [tfield _ (by decide) (by decide) (by decide) (by decide)] <;>
        first | exact (show c.length≤u+h+r+1 by omega) | exact (show z.length≤u+h+r+1 by omega) | exact (show e.length≤u+h+r+1 by omega) | exact (show v.length≤u+h+r+1 by omega))]
    simp [t,f,eq,req,s,ws,fields,ld,updApp]
  have same (i : Fin 42) (hi : i≠12) := run_frmL_other 12 (u+h+r+1) [3,4,7,8] t i hi
  have f11 : t' 11=[ok b d k l c e] := by
    unfold t'
    rw [same 11 (by decide) (by decide)];simp [t,f,eq,s,ws,fields,ld,updApp]
  have f41 : t' 41=[] := by
    unfold t'
    rw [same 41 (by decide) (by decide)];simp [t,f,eq,s,ws,fields,ld,updApp]
  have copy : run (.prim (.copy 12 2)) f=t := by simp [run_prim,Prim.apply,t,f,eq,s,ld,updApp,ws,fields]
  change run (code (u+h+r+1)) s 41=_
  simp only [code,run_seq,show run flags s=f from rfl,copy]
  change run (frmL 41 _ [11,12]) t' 41=_
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;>
    simp [f11,fr,req,GGM.length_encodeTuple',hk,hc,hz,he,hv] <;> omega)]
  simp [f41,f11,fr]

end Foundations.SigmaReplayRecord
