import Definitions.Def_Foundations_Impl_GenericThresholdDec_MachineBounds
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Encryption

/-! # The four machines of the generic threshold decryption implementation -/
namespace Foundations.GenericThresholdDec
open SigabaNeo
open GenericThresholdSig (Word Key iid iid_support)

noncomputable def server (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :=
  Server.machine (Bounds.cap (Bounds.size p b S E)) p.n b E
noncomputable def reconBound (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :=
  Bounds.cap (Bounds.size p b S E + (server p b S E).time)
noncomputable def implementation (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :
    Impl ThresholdDec.sig where
  machine i := if i=0 then GenericThresholdSig.KeyGenTape.machine true (E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord b]) p.n
    else if i=1 then Encryption.machine p b S E else if i=2 then server p b S E else Reconstruct.machine p S (reconBound p b S E)
  deterministic := by
    intro i h
    split_ifs with hg he hd
    · subst i; contradiction
    · subst i; contradiction
    · exact MachineBounds.det_server _ _ _ _
    · exact MachineBounds.det_reconstruct _ _ _

theorem setup_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :
    ThresholdDec.keyGen p (implementation p b S E) = (iid (PKE.keyGen b E) p.n).map pack := by
  unfold ThresholdDec.keyGen Threshold.out3 Impl.run
  change ((((GenericThresholdSig.KeyGenTape.machine true (E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord b]) p.n).run _).map (decodeTuple 3)).map _) = _
  rw [GenericThresholdSig.KeyGenTape.dec_gen,PMF.map_comp,PMF.map_comp]
  congr 1; funext ks
  let K := pack ks
  have he := decodeTuple_encodeTuple [K.1,K.2.1,K.2.2]
  change decodeTuple 3 (KeyLoop.emit pack ks) = [K.1,K.2.1,K.2.2] at he
  simp [Function.comp_def,he,K]

private theorem out_map {α : Type} {μ : PMF α} (f : α → Word) :
    ((μ.map (fun x => encodeTuple [f x])).map (decodeTuple 1)).map (fun xs => xs.getD 0 []) = μ.map f := by
  rw [PMF.map_comp,PMF.map_comp]
  congr 1; funext x; change (decodeTuple 1 (encodeTuple [f x])).getD 0 [] = f x
  rw [show 1 = [f x].length by rfl,decodeTuple_encodeTuple];rfl

theorem encryption_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (ks : List Key) (m d : Word) (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k ∈ (PKE.keyGen b E).support)
    (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d) :
    ThresholdDec.enc p (implementation p b S E) (pack ks).1 m d =
      (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w => (components p b E (pack ks).1 d w).map encodeTuple) := by
  unfold ThresholdDec.enc out1 Impl.run
  change ((((Encryption.machine p b S E).run _).map (decodeTuple 1)).map _) = _
  rw [Encryption.machine_run _ _ _ _ _ _ _ hn hk hm hd,PMF.map_bind,PMF.map_bind]
  congr 1; funext w; exact out_map encodeTuple

theorem tuple_bound (ws : List Word) (n z : ℕ) (hl : ws.length ≤ n) (hw : ∀ w ∈ ws, w.length ≤ z) :
    (encodeTuple ws).length ≤ n*(2*z+1) := by
  simpa using (GenericThresholdSig.PackTape.tuple_len id ws z hw).trans (Nat.mul_le_mul_right _ hl)

private theorem four_bound (a b c d : Word) (z : ℕ) (ha : a.length ≤ z) (hb : b.length ≤ 4*z+2)
    (hc : c.length ≤ z*(2*z+1)) (hd : d.length ≤ z) : (encodeTuple [a,b,c,d]).length ≤ Bounds.cap z := by
  simp [GGM.length_encodeTuple',Bounds.cap];nlinarith [Nat.zero_le (z*z)]

theorem decryption_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (ks : List Key) (d w : Word) (cs : List Word) (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k ∈ (PKE.keyGen b E).support)
    (hd : ThresholdDec.IsAD p d) (hc : cs ∈ (components p b E (pack ks).1 d w).support) (i : Fin ks.length) :
    ThresholdDec.dec p (implementation p b S E) (serverKey i ks[i].2) (encodeTuple cs) d =
      (PKE.dec b E ks[i].2 (cs.getD i [])).map (untag d) := by
  let z := Bounds.size p b S E
  let B := Bounds.cap z
  have hnz : p.n ≤ z := by dsimp [z,Bounds.size];omega
  have hp : (ThresholdDec.paramsWord p).length ≤ z := by dsimp [z,Bounds.size];omega
  have hb : (PKE.paramsWord b).length ≤ z := by dsimp [z,Bounds.size];omega
  have he : PKE.cost E ≤ z := by dsimp [z,Bounds.size];omega
  have hz : z ≤ B := by dsimp [B,Bounds.cap]; nlinarith [Nat.zero_le (z*z)]
  have hcs := Bounds.component_bounds p b E _ _ _ hc
  let j : Fin cs.length := ⟨i,by omega⟩
  have hs := (Bounds.keys_le b E (hk ks[i.val] (List.getElem_mem ..))).2.trans he
  have hâ := (Bounds.ad_le hd).trans hp
  have hcv := tuple_bound cs z z (hcs.1 ▸ hnz) (fun x hx => (hcs.2 _ hx).trans he)
  have hi : i.val+1 ≤ z := by omega
  have hu : (serverKey i ks[i].2).length ≤ 4*z+2 := by simp [serverKey,GGM.length_encodeTuple',unary];omega
  have hh : (encodeTuple [ThresholdDec.paramsWord p,serverKey i ks[i].2,encodeTuple cs,d]).length ≤ B := four_bound _ _ _ _ z hp hu hcv hâ
  unfold ThresholdDec.dec out1 Impl.run
  change ((((Server.machine B p.n b E).run _).map (decodeTuple 1)).map _) = _
  have hr := Server.machine_run B p.n b E (ThresholdDec.paramsWord p) ks[i].2 d cs j hcs.1.le
    (hi.trans hz) (hb.trans hz) (hs.trans hz) (hâ.trans hz) (fun x hx => (hcs.2 x hx).trans (he.trans hz)) hh
  rw [hr,out_map]; simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j.isLt,j]

end Foundations.GenericThresholdDec
