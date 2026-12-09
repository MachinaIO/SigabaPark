import Definitions.Def_Foundations_RSAFDHIntervalKeys
import Definitions.Def_Foundations_FDHVerificationCall
import Definitions.Def_Foundations_RSATDF_MachFSI_I
/-! # Ordinary interval RSA-FDH signing with a generated runtime trapdoor
The signer parses the secret key from its input. A shared hash query supplies
a little-endian interval coordinate. Adding one at modulus width gives the
base passed to the native RSA inversion machine. -/
namespace Foundations.RSAFDHIntervalSign
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ROM
open IDHostCircuit FDHRuntimeWires GGMHM GlueP ElGamalM FDHImageProcessor RSATDF RSATDF.MachCommon
def prep (pw : Word) (L B : ℕ) : Prog 42 :=
  .prim (.copy 24 1) ⨾ .prim (.snoc 25 true) ⨾ CWA.addP L ⨾ putW 3 pw ⨾ frmL 41 B [3,2,26]
private theorem flags (pw : Word) (L B : ℕ) : (prep pw L B).LoopFree ∧ (prep pw L B).CoinFree :=
  ⟨⟨trivial,trivial,CWA.lf_addP _,loopFree_putW ..,lf_frmL ..⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨CWA.cf_addP _,
    Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,cf_frmL ..⟩⟩⟩⟩⟩
private theorem prepare (pw : Word) (L B : ℕ) (sk y : Word) (hp : pw.length≤B)
    (hl : L≤B) (hk : sk.length≤B) (hy : y.length≤B) :
    (parser (prep pw L B) B).run (encodeTuple [y,sk])=PMF.pure (encodeTuple [pw,sk,toBits L (val y+1)]) := by
  rw [parse _ (flags ..) _ _ _ hy hk]
  simp only [prep,run_seq,run_prim,Prim.apply]
  rw [CWA.run_addP _ _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]),run_putW]
  rw [run_frmL 41 B [3,2,26] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,CarterWegman.addTag] <;> omega)]
  simp [ld,updApp,CarterWegman.addTag,CarterWegman.wordVal_eq_val,val_cons]
noncomputable def pick :=
  let x := IDHostCircuit.root FDHRuntimeWires.input
  tupleW [x.atField 0,(x.atField 1).atField 1]
def B (tp : TDF.Params) (rp : RSA.Params) := (TDF.paramsWord tp).length+2*rp.primeBits+dWidth rp
def cap (p : Signature.Params) (rp : RSA.Params) (m : ℕ) :=
  2*((Signature.paramsWord p).length+2*rp.primeBits+dWidth rp+m)+3
noncomputable def post (tp : TDF.Params) (rp : RSA.Params) (T w : ℕ) :=
  let G := (pick.gate (2*(T+1+w)+2)).M
  let P := parser (prep (TDF.paramsWord tp) (2*rp.primeBits) (B tp rp)) (B tp rp)
  G.andThenLin (P.andThenLin (FSI.machI tp rp))
noncomputable def machine (tp : TDF.Params) (rp : RSA.Params) (p : Signature.Params) (m w : ℕ) :=
  let T := cap p rp m
  FDHVerificationCall.machine T w (post tp rp T w)
private theorem pickRun (T w : ℕ) (v y sk : Word) (key : nth 1 v=sk) (hv : v.length≤T+1) (hy : y.length≤w) :
    (pick.gate (2*(T+1+w)+2)).M.run (encodeTuple [y,v])=PMF.pure (encodeTuple [y,sk]) := by
  let d : FDHRuntimeWires.input.D (2*(T+1+w)+2) := ⟨_,show (encodeTuple [y,v]).length≤_ by simp [PRFMAC.length_two];omega⟩
  apply (pick.run _ d).trans
  simp [pick,tuple_value,value_at,IDHostCircuit.root,FDHRuntimeWires.input,d,nth_tuple,List.getD,key]
theorem signed (tp : TDF.Params) (rp : RSA.Params) (p : Signature.Params) (m w n d : ℕ)
    (hl : 3≤rp.primeBits) (hn : n<2^(2*rp.primeBits)) (hb : 2^w<n) (hd : d<2^dWidth rp)
    (msg : Word) (hm : msg.length=m) {S : Type} (O : Fin 1 × Word → StateT S PMF Word) (s : S)
    (size : ∀ r∈(O (0,msg) s).support,r.1.length=w) :
    (machine tp rp p m w).runWith O (encodeTuple [Signature.paramsWord p,skWord rp n d,msg]) s =
      (O (0,msg) s).map (fun r => (encodeTuple [RSAFDHSigningCall.root (2*rp.primeBits) n d r.1],r.2)) := by
  let sk := skWord rp n d
  let x := encodeTuple [Signature.paramsWord p,sk,msg]
  let T := cap p rp m
  have kw : sk.length=2*rp.primeBits+dWidth rp := by simp [sk,skWord,RSA.natWord]
  have fit : x.length≤T := by simp [x,T,cap,GGM.length_encodeTuple',kw,hm];omega
  have full : x.take (T+1)=x := List.take_of_length_le (by omega)
  have key : nth 1 x=sk := by simp [x,nth_tuple,List.getD]
  have msg' : nth 2 x=msg := by simp [x,nth_tuple,List.getD]
  change (FDHVerificationCall.machine T w (post tp rp T w)).runWith O x s=_
  rw [FDHVerificationCall.law,full,msg',←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨y,u⟩ hy
  have yw := size (y,u) hy
  change y.length=w at yw
  have wl : w≤2*rp.primeBits := by by_contra! lt;have := Nat.pow_le_pow_right (by decide : 0<2) lt.le;omega
  have valFit := val_lt y
  rw [yw] at valFit
  obtain ⟨z,_,run,zval⟩ := FSI.run_machI_gen tp rp hl n d (toBits (2*rp.primeBits) (val y+1))
    (by omega) hn hd
  rw [zval _ (by omega) rfl] at run
  dsimp only
  rw [List.take_of_length_le yw.le,post,Machine.run_andThenLin,pickRun _ _ _ _ _ key (by omega) yw.le,PMF.pure_bind,
    Machine.run_andThenLin,prepare _ _ _ _ _ (by unfold B;omega) (by unfold B;omega) (by unfold B;omega) (by unfold B;omega),
    PMF.pure_bind,run,PMF.pure_map]
  rfl
end Foundations.RSAFDHIntervalSign
