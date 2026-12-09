import Definitions.Def_Foundations_OneAssociatedGatedExchange

/-! The decryption port for the signing-channel reduction. Its local
replay check uses the same tape bank as the admitted challenge exchange. -/
namespace Foundations.OneAssociatedDenialPort
open SigabaNeo Cslib Turing Tape Tape.Prog HashSignS EtMM EtMR SchnorrIDR GlueP GGMHM ElGamalM MRoutine
open OneAssociatedGame (W Params)
def reply (T : ℕ) : Prog 42 :=
  .prim (.copy 40 39) ⨾ frmL 20 T [40] ⨾ .prim (.eq 2 20 7) ⨾
    .ifBit 7 (Prog.nop 1) (putW 1 [false])
noncomputable def first (p : Params) (T : ℕ) : Prog 42 :=
  OneAssociatedHostGate.scan (OneAssociatedDenial.casesFor p T) ⨾ .ifBit 41 (reply T) (Prog.nop 1) ⨾ keepP [1,2]
theorem equal (cs : List W) (q : W) (hs : cs.length≤1) :
    encodeTuple cs=encodeTuple [q] ↔ q∈cs := by
  cases cs with
  | nil => cases q <;> simp [encodeTuple_cons,encodeTuple_nil,MultiTapeTM.frame]
  | cons c cs =>
    obtain rfl : cs=[] := List.length_eq_zero_iff.mp (by change cs.length+1≤1 at hs;omega)
    constructor
    · intro e
      have h := congrArg (decodeArgs 1) e
      have c₁ : decodeArgs 1 (encodeTuple [c])=some [c] := CPACipher.decodeArgs_encodeTuple [c]
      have q₁ : decodeArgs 1 (encodeTuple [q])=some [q] := CPACipher.decodeArgs_encodeTuple [q]
      simpa [c₁,q₁] using h.symm
    · simp; rintro rfl;rfl
theorem pre (p : Params) (T : ℕ) (q : W) (cs : List W) (hq : q.length≤T) (hs : cs.length≤1) :
    (first p T).run (v0 T q (encodeTuple cs))=lv (OneAssociatedSemantic.deny p q cs) (encodeTuple cs) := by
  let s := v0 T q (encodeTuple cs)
  let z := (OneAssociatedHostGate.scan (OneAssociatedDenial.casesFor p T)).run s
  have K := OneAssociatedHostGate.law (OneAssociatedDenial.casesFor p T) s
  have sq : s 39=q := List.take_of_length_le (by omega)
  have flag : z 41=EtMM.flagW (OneAssociatedDenial.admitted p T q) := by simpa only [z,sq,OneAssociatedDenial.admitted] using K.1
  have one : z 1=[] := K.2 1 (by decide) (by decide)
  have two : z 2=encodeTuple cs := K.2 2 (by decide) (by decide)
  have src : z 39=q := (K.2 39 (by decide) (by decide)).trans sq
  have empty : z 20=[] := K.2 20 (by decide) (by decide)
  have frame := run_frmL_full 20 T [40] ((Prim.copy (40:Fin 42) 39).apply z) (by decide) (by decide)
    (by simp [Prim.apply,src,hq])
  have computed : (reply T).run z 1=RejectionRouter.rejectWord cs q ∧ (reply T).run z 2=encodeTuple cs := by
    simp only [reply,run_seq,run_prim,frame,run_ifBit]
    by_cases e : q∈cs <;> simp [Prim.apply,src,empty,one,two,clrL,hd,RejectionRouter.rejectWord,
      run_nop,run_putW,e,show (encodeTuple cs=MultiTapeTM.frame q) ↔ q∈cs from (by simpa only [encodeTuple_single] using equal cs q hs),encodeTuple_single]
  rw [← OneAssociatedDenial.result p T q cs hq]
  simp only [first,run_seq,show (OneAssociatedHostGate.scan (OneAssociatedDenial.casesFor p T)).run (v0 T q (encodeTuple cs))=z from rfl,run_ifBit,flag]
  apply keep_eq
  · intro i hi;simp at hi;rcases hi with rfl|rfl <;> cases e : OneAssociatedDenial.admitted p T q <;>
      simp [EtMM.flagW,hd,run_nop,one,two,lv,computed,e]
  · intro i hi;simp [lv] at *;grind
theorem shape (p : Params) (T : ℕ) : (first p T).LoopFree ∧ (first p T).CoinFree := by
  obtain ⟨a,b⟩ := OneAssociatedHostGate.shape (OneAssociatedDenial.casesFor p T)
  refine ⟨⟨a,⟨⟨trivial,lf_frmL ..,trivial,trivial,loopFree_putW ..⟩,trivial⟩,lf_keepP _⟩,?_⟩
  simp only [first,reply,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨b,⟨⟨trivial,cf_frmL ..,trivial,rfl,coinFree_putW ..⟩,rfl⟩,cf_keepP _⟩
noncomputable def handler (p : Params) (M : Machine) (T S : ℕ) :=
  gR M M le_rfl T 0 (first p T) (keepP [1,2]) (keepP []) (T+S+M.time+2) 0
theorem runs {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Params) (M : Machine) (T S : ℕ) (q : W) (cs : List W)
    (hq : q.length≤T) (hs : cs.length≤1) (cap : (encodeTuple cs).length≤S) :
    Relay.FwdRuns O (handler p M T S) (Inline.layout q [] (encodeTuple cs))
      (fun u => PMF.pure (Inline.layout q (OneAssociatedSemantic.deny p q cs) (encodeTuple cs),u)) := by
  let st := encodeTuple cs
  let a := OneAssociatedSemantic.deny p q cs
  have short : a.length≤1 := by unfold a OneAssociatedSemantic.deny; split <;> first | exact Nat.zero_le _ | (split <;> decide)
  have v : v1 T (first p T) q st=lv a st := pre p T q cs hq hs
  have z (w : W) : v3 T (first p T) (keepP [1,2]) q st w=lv a st := by
    rw [v3,v];funext i;by_cases h : i=1 <;> by_cases g : i=2 <;> simp [h,g,lv,run_keepP]
  have hyp : GHyp M T 0 (T+S+M.time+2) 0 (first p T) (keepP [1,2]) (keepP []) (fun x k => x=q ∧ k=st) := by
    refine ⟨(shape ..).1,(shape ..).2,lf_keepP _,cf_keepP _,lf_keepP _,cf_keepP _,by omega,?_,?_,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩;dsimp [st];omega
    · rintro _ _ ⟨rfl,rfl⟩;rw [v];exact ⟨fits_lv (by omega) (by dsimp [st];omega),rfl⟩
    · rintro _ _ ⟨rfl,rfl⟩ w _;rw [z];exact ⟨fits_lv (by omega) (by dsimp [st];omega),rfl,rfl,fun h => False.elim (h rfl)⟩
  rw [layout_G]
  have base := fwdRuns_gR (Mc:=M) (h:=le_rfl) O hyp q st ⟨rfl,rfl⟩
  convert base using 1 <;> try rfl
  funext u;simp [gLaw,z,lv,layout_G,a,st]
end Foundations.OneAssociatedDenialPort
