import Definitions.Def_Foundations_FDHNativeSecurity

/-! # Perfect correctness of the native ROM full-domain signature
The verifier uses the digest stored by the signer, and its public
evaluation inverts the trapdoor computation on that digest. -/
namespace Foundations.FDHSignatureCorrect
open SigabaNeo Cslib ROM FDHSignatureImplementation FDHNativeSecurity
private theorem image {w : ℕ} (π : Equiv.Perm (BitString w)) (y : Word) (len : y.length=w) :
    (action π.symm y).length=w ∧ action π (action π.symm y)=y := by
  have idy : PRF.funWord (PRF.wordFun w y)=y := len ▸ PRF.funWord_wordFun y
  simp [action,len,PRF.funWord_length,PRF.wordFun_funWord,idy]
private theorem ofLaws (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (K : PMF (Word × Word)) (perm : (Word × Word) → Equiv.Perm (BitString h.outLen))
    (gen : ROMSignature.keyGen h p i empty=K.map (fun k => (k,empty)))
    (sign : ∀ k∈K.support,FDHReachableGame.Signs h p i k.2 (action (perm k).symm))
    (verify : ∀ k∈K.support,FDHReachableGame.Verifies h p i k.1 (action (perm k)))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) : ROMSignature.Correct h p i := by
  intro m hm keys hk sig hs r hr
  rw [gen,PMF.mem_support_map_iff] at hk
  obtain ⟨k,hk,rfl⟩ := hk
  let π := perm k
  let inv := action π.symm
  let f := action π
  have sg := sign k hk m hm empty (ROMHashImpl.sized_empty h)
  change sig∈(ROMSignature.sign h p i k.2 m empty).support at hs
  rw [sg,hash_fresh _ _ _ _ (room m hm) rfl,PMF.map_comp,PMF.mem_support_map_iff] at hs
  obtain ⟨y,hy,rfl⟩ := hs
  let st := program (record false empty m) m y
  have len := BitString.length_of_mem_support_uniformList hy
  have good : ROMHashImpl.Sized h st := by
    intro a ha
    have eq : a=(m,y) := by simpa [st,program,record,empty] using ha
    exact eq ▸ len
  have ⟨width,eq⟩ := image π y len
  have ver := verify k hk m hm (inv y) st good
  have mem : r.1∈((ROMSignature.verify h p i k.1 m (inv y) st).map Prod.fst).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  rw [ver,if_pos width,hash_program _ _ _ _ _ (room m hm),PMF.pure_map,PMF.mem_support_pure_iff] at mem
  change r.1=encBit (decide (action π (action π.symm y)=y)) at mem
  simpa [eq,encBit] using mem
theorem correctness (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig)
    (D : FullDomain h tp t) (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) :
    ROMSignature.Correct h p (impl h p tp t) := by
  exact ofLaws h p _ (TDF.keyGen tp t) D.perm (generated ..)
    (fun k hk => signing h p tp t k hk _ room (D.invert k hk))
    (fun k hk => verifying h p tp t k hk _ room (D.eval k hk)) room
end Foundations.FDHSignatureCorrect
