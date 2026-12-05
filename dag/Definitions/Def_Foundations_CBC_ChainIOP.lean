import Definitions.Def_Foundations_CBC_ChainGlueP

/-! # Input and output programs for the CBC chain
Encryption starts the output with the sampled IV. Decryption removes that prefix
before the first round. Both return the accumulated word in a single frame.
-/
namespace Foundations.CBCChain
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM CBC CBCI

def initP (e : Bool) (q : BlockCipher.Params) (B : ℕ) : Prog 42 :=
  .prim (.copy 4 3) ⨾ (if e then .prim (.copy 3 38) ⨾ .prim (.copy 5 38) else
    .prim (.clear 3) ⨾ mvL 3 4 q.blockLen) ⨾ pack e q B

def finP (B : ℕ) := frmL 41 B [5]

noncomputable def inM (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let B := cap p q L
  if e then parseCM [1,2,3] q.blockLen (initP true q B) B B else parseM [1,2,3] (initP false q B) B B

noncomputable def finM (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let B := cap p q L
  parseM fields (finP B) B B

theorem init_shape (e : Bool) (q : BlockCipher.Params) (B : ℕ) : (initP e q B).LoopFree ∧ (initP e q B).CoinFree := by
  have a := (pack_shape e q B).2; have b := cf_mvL (3 : Fin 42) 4 q.blockLen
  constructor
  · cases e <;> refine ⟨trivial,⟨trivial,?_⟩,(pack_shape ..).1⟩
    · exact lf_mvL ..
    · trivial
  · simp only [Prog.CoinFree] at *; cases e <;> simp [initP,Prog.coinFreeB, *]

theorem component_bounds (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :
    let R := room p q L
    0<R ∧ (pwB q).length≤R ∧ (Cipher.paramsWord p).length≤R ∧ q.keyLen≤R ∧
      q.blockLen≤R ∧ (L+1)*q.blockLen≤R ∧ L*q.blockLen≤R := by
  dsimp [room];refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem enc_in (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k m : List Bool)
    (hk : k.length=q.keyLen) (hm : m.length ≤ L*q.blockLen) :
    (inM true p q L).run (encodeTuple [Cipher.paramsWord p,k,m]) =
      (BitString.uniformList q.blockLen).map (fun x => state true q k x m x) := by
  obtain ⟨hr,hp,hpw,hkey,hb,_,hL⟩ := component_bounds p q L
  have hh : (encodeTuple [Cipher.paramsWord p,k,m]).length ≤ cap p q L := by rw [PRFMAC.length_three,cap];omega
  change (parseCM [1,2,3] _ (initP true q _) _ _).run _=_
  rw [run_parseCM _ (by unfold Reserved;decide) _ _ (init_shape ..).1 (init_shape ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> unfold cap <;> omega) hh]
  apply Probability.PMF.map_congr_on_support
  intro x hx;have hx' := BitString.length_of_mem_support_uniformList hx
  simp only [initP,ite_true,run_seq,run_prim,Prim.apply,cap]
  rw [pack_run _ _ _ _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) hp
    (by simp [ld,updApp,hk,hkey]) (by simp [ld,updApp,hx',hb]) (by simp [ld,updApp];omega)
    (by simp [ld,updApp,hx',hb]) hr]
  simp [ld,updApp]

theorem dec_in (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k x m : List Bool)
    (hk : k.length=q.keyLen) (hx : x.length=q.blockLen) (hm : m.length ≤ L*q.blockLen) :
    (inM false p q L).run (encodeTuple [Cipher.paramsWord p,k,x++m]) =
      PMF.pure (state false q k x m []) := by
  obtain ⟨hr,hp,hpw,hkey,hb,_,hL⟩ := component_bounds p q L
  have hh : (encodeTuple [Cipher.paramsWord p,k,x++m]).length ≤ cap p q L := by rw [PRFMAC.length_three,cap,List.length_append];omega
  change (parseM [1,2,3] (initP false q _) _ _).run _=_
  rw [run_parseM _ (by unfold Reserved;decide) _ (init_shape ..).1 (init_shape ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> unfold cap <;> first | omega | rw [List.length_append];omega) hh]
  congr 1
  simp only [initP,Bool.false_eq_true,ite_false,run_seq,run_prim,Prim.apply,cap,run_mvL (by decide : (3 : Fin 42) ≠ 4)]
  rw [pack_run _ _ _ _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) hp
    (by simp [ld,updApp,hk,hkey]) (by simp [ld,updApp,List.take_left' hx,hx,hb]) (by simp [ld,updApp,List.drop_left' hx];omega)
    (by simp [ld,updApp]) hr]
  simp [ld,updApp,List.take_left' hx,List.drop_left' hx]

theorem state_len (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ)
    (k v m a : List Bool) (hk : k.length=q.keyLen) (hv : v.length=q.blockLen)
    (hm : m.length ≤ L*q.blockLen) (ha : a.length ≤ (L+1)*q.blockLen) :
    (state e q k v m a).length ≤ cap p q L := by
  obtain ⟨hr,hp,_,hkey,hb,hA,hL⟩ := component_bounds p q L
  have hq : (query e q.blockLen v m).length ≤ q.blockLen := by
    unfold query;split <;> first | omega | split <;> simp
  simp [state,GGM.length_encodeTuple',cap];omega

theorem fin_run (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ)
    (k v a : List Bool) (hk : k.length=q.keyLen) (hv : v.length=q.blockLen)
    (ha : a.length ≤ (L+1)*q.blockLen) :
    (finM p q L).run (state e q k v [] a) = PMF.pure (encodeTuple [a]) := by
  have h := state_len e p q L k v [] a hk hv (by simp) ha
  obtain ⟨hr,hp,_,hkey,hb,hA,hL⟩ := component_bounds p q L
  let xs := [encodeTuple [pwB q,k,query e q.blockLen v []],k,v,[],a]
  have hu : ∀ w ∈ xs,w.length < cap p q L := by
    intro w hw
    have := LamportTapeHandler.component_le xs w hw
    have h' : (encodeTuple xs).length ≤ cap p q L := h
    simp only [xs,List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> simp [cap,query,PRFMAC.length_three] <;> omega
  change (parseM fields (finP (cap p q L)) (cap p q L) (cap p q L)).run (encodeTuple xs) = _
  rw [run_parseM fields (by unfold fields Reserved;decide) (finP _) (lf_frmL ..) (cf_frmL ..) _ _ xs rfl hu h]
  congr 1
  rw [finP,run_frmL 41 _ [5] _ (by decide) (by decide) (by
    intro i hi;simp at hi;subst i;simp [fields,ld,updApp,cap,xs];omega)]
  simp [fields,ld,updApp,xs]

end Foundations.CBCChain
