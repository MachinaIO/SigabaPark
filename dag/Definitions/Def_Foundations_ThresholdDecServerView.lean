import Definitions.Def_Foundations_ThresholdDecSessions

/-! # Indexed setup shares and full-vector opening on every ciphertext -/
namespace Foundations.GenericThresholdDecC.KeyAverage
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word Key)
open GenericThresholdDec (pack serverKey)

theorem sorted_servers (n : ℕ) :
    (Finset.Icc 1 n).sort (· ≤ ·) = List.ofFn (fun i : Fin n => i.val+1) := by
  let xs := List.ofFn (fun i : Fin n => i.val+1)
  have nd : xs.Nodup := List.nodup_ofFn.mpr (fun i j e => Fin.ext (by simpa using e))
  have eq : xs.toFinset=Finset.Icc 1 n := by
    ext a
    simp only [xs,List.mem_toFinset,List.mem_ofFn,Finset.mem_Icc]
    constructor
    · rintro ⟨i,rfl⟩; have := i.isLt;omega
    · rintro ⟨ha,hb⟩; exact ⟨⟨a-1,by omega⟩,by simp;omega⟩
  rw [← eq]
  apply (List.toFinset_sort _ nd).mpr
  exact List.pairwise_ofFn.mpr (fun _ _ h => by simpa using Nat.le_of_lt h)

theorem packed_share {n : ℕ} (f : Fin n → Word) (i : Fin n) :
    share n (encodeTuple (List.ofFn f)) (i.val+1)=f i := by
  unfold share
  rw [show decodeTuple n (encodeTuple (List.ofFn f)) = List.ofFn f by
    simpa only [List.length_ofFn] using decodeTuple_encodeTuple (List.ofFn f)]
  simp [List.getD_eq_getElem, i.isLt]

def secret (p : ThresholdDec.Params) (ks : List Key) (hn : ks.length=p.n) (i : Fin p.n) : Word :=
  (ks[i.val]'(by rw [hn];exact i.isLt)).2

theorem setup_keys (p : ThresholdDec.Params) (ks : List Key) (hn : ks.length=p.n) :
    (pack ks).2.2 = encodeTuple (List.ofFn fun i : Fin p.n => serverKey i.val (secret p ks hn i)) := by
  unfold pack secret
  congr 1
  apply List.ext_getElem <;> simp [hn]

theorem all_open (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (ks : List Key) (hn : ks.length=p.n) (hk : ∀ z ∈ ks,z ∈ (PKE.keyGen b E).support)
    (c d : Word) (hd : ThresholdDec.IsAD p d) :
    (ThresholdDec.decAt p (implementation p b S E) (pack ks).2.2 c d (Finset.Icc 1 p.n)).map encodeTuple =
      Adaptive.rawOpen p b E (secret p ks hn) c d := by
  let cap := PKE.cost (base b E)
  have each (i : Fin p.n) :
      ThresholdDec.dec p (implementation p b S E) (serverKey i.val (secret p ks hn i)) c d =
      if VectorGuard.check p.n cap c then
        (PKE.dec b E (secret p ks hn i) (Adaptive.part p cap c i)).map (untag b d)
      else PMF.pure [] := by
    let t : Fin ks.length := ⟨i.val,by rw [hn];exact i.isLt⟩
    have h := arbitrary_ciphertext p b S (base b E) ks hn hk t d c hd
    have un : untag b d = (fun x => GenericThresholdDec.untag d (canonical b x)) := rfl
    simpa [implementation,cap,Adaptive.part,secret,t,base_dec,PMF.map_comp,Function.comp_def,un] using h
  unfold ThresholdDec.decAt sharesAt
  rw [sorted_servers,setup_keys p ks hn,List.map_ofFn,List.map_ofFn]
  simp only [Function.comp_def,packed_share,each]
  unfold Adaptive.rawOpen
  dsimp only
  change _ = if VectorGuard.check p.n cap c then _ else _
  by_cases h : VectorGuard.check p.n cap c=true
  · simp [h];rfl
  · simp [h,List.ofFn_const]
    have rep := GenericThresholdDec.seq_pure (List.replicate p.n ([] : Word))
    rw [List.map_replicate] at rep
    rw [rep,PMF.pure_map]

theorem indexed_run (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (j : Fin p.n) (ks : List Key) (hn : ks.length=p.n)
    (hk : ∀ z ∈ ks,z ∈ (PKE.keyGen b E).support) (outerBit bit : Bool)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (legal : Adaptive.Domain p b S) (hc : PKE.Correct b E) (A : Machine 3) :
    let K := pack ks
    let raw := secret p ks hn
    let ids := fun i : Fin p.n => serverKey i.val (raw i)
    let h := GenericThresholdSig.SecurityTrace.hidden j
    A.runWith (Adaptive.handler p b S E k j K.1 (encodeTuple (List.ofFn (h ids))) (h raw) outerBit
      (PKE.ccaOracle b E false bit (share p.n K.1 (j+1)) (raw j))) (ThresholdDec.paramsWord p) ((.fresh,[]),[]) =
      A.runWith (Adaptive.ideal p b S E k j K.1 K.2.2 raw outerBit bit)
        (ThresholdDec.paramsWord p) ((.fresh,[]),[]) := by
  intro K raw ids h
  have he : (share p.n K.1 (j+1),raw j) ∈ (PKE.keyGen b E).support := by
    let f := fun i : Fin p.n => ks[i.val]'(by rw [hn];exact i.isLt)
    have heq : ks.map Prod.fst = List.ofFn (fun i => (f i).1) := by
      apply List.ext_getElem <;> simp [hn,f]
    change (share p.n (encodeTuple (ks.map Prod.fst)) (j+1),raw j) ∈ _
    rw [heq,packed_share]
    exact hk _ (List.getElem_mem _)
  rw [Adaptive.run_law _ _ _ _ _ _ _ _ _ _ _ width legal hc he]
  unfold Adaptive.ideal
  rw [Adaptive.route_hidden,setup_keys p ks hn]

end Foundations.GenericThresholdDecC.KeyAverage
