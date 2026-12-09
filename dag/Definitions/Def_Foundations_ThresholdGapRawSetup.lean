import Definitions.Def_Foundations_ThresholdGapRawPolicy

/-! Recover the exact registered setup reply from the readPK-key and
corrupt-secret view supplied to the two-stage reduction. Raw indices are
one-based, and the raw challenger sorts and labels the disclosed keys. -/
namespace Foundations.ThresholdGapRawSetup
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapRawServer
open GenericThresholdSig (Key)
open ThresholdGapPKEKeys (view sec pub)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

noncomputable def readPK (w : Word) := (decodeTuple 2 w).getD 0 []
noncomputable def reply (L : Finset (Fin p.n)) (w : Word) :=
  let mask := (decodeTuple 2 w).getD 1 []
  encodeTuple [readPK w,readPK w,encodeTuple (((L.map (index p.n)).sort (·≤·)).map (fun j =>
    GenericThresholdDec.serverKey (j-1) (share p.n mask j)))]

theorem pub_view (L : Finset (Fin p.n)) (ks : List Key) :
    readPK (view p L ks)=(GenericThresholdDec.pack ks).1 := by
  unfold readPK view
  rw [show 2=[pub ks,encodeTuple (List.ofFn fun i : Fin p.n => if i∈L then sec p ks i else [])].length from rfl,decodeTuple_encodeTuple]
  rfl

theorem reply_view (L : Finset (Fin p.n)) (ks : List Key) (hl : ks.length=p.n) :
    reply p L (view p L ks)=encodeTuple [(GenericThresholdDec.pack ks).1,(GenericThresholdDec.pack ks).2.1,
      encodeTuple (sharesAt p.n (GenericThresholdDec.pack ks).2.2 (L.map (index p.n)))] := by
  unfold reply
  rw [pub_view p L ks]
  let F := fun i : Fin p.n => if i∈L then sec p ks i else []
  have m : (decodeTuple 2 (view p L ks)).getD 1 []=encodeTuple (List.ofFn F) := by
    unfold view;rw [show 2=[pub ks,encodeTuple (List.ofFn F)].length from rfl,decodeTuple_encodeTuple];rfl
  rw [m]
  unfold sharesAt
  apply congrArg (fun v => encodeTuple [(GenericThresholdDec.pack ks).1,(GenericThresholdDec.pack ks).1,encodeTuple v])
  apply List.map_congr_left
  intro j hj
  have mem : j∈L.map (index p.n) := by simpa using hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp mem
  have key (n : ℕ) (fn : Fin n → Word) (h : n=p.n) : share p.n (encodeTuple (List.ofFn fn)) (index p.n i)=fn (i.cast h.symm) := by
    have dec : decodeTuple p.n (encodeTuple (List.ofFn fn))=List.ofFn fn := by simpa only [List.length_ofFn,h] using decodeTuple_encodeTuple (List.ofFn fn)
    unfold share; rw [dec]; change (List.ofFn fn).getD (i.val+1-1) []=_
    simp [List.getD_eq_getElem,show i.val<n by simpa [h] using i.isLt]
    rfl
  rw [key _ F rfl]
  change GenericThresholdDec.serverKey _ (F _) = share p.n (encodeTuple (List.ofFn _)) _
  rw [key _ _ hl]
  simp [F,hi,sec,index,List.getD_eq_getElem,show i.val<ks.length by simpa [hl] using i.isLt]
  rfl

theorem gen : ThresholdDec.keyGen p (GenericThresholdDecC.implementation p b S E)=
    (GenericThresholdSig.iid (PKE.keyGen b E) p.n).map GenericThresholdDec.pack := by
  rw [GenericThresholdDecC.implementation,GenericThresholdDecC.gen_eq,GenericThresholdDec.setup_law,GenericThresholdDecC.base_gen]

def initial (L : Finset (Fin p.n)) : State := {corrupt := L.map (index p.n)}

end Foundations.ThresholdGapRawSetup
