import Definitions.Def_Foundations_ThresholdGapRosterLoss
import Definitions.Def_Foundations_Impl_GenericThresholdDecC_GuardedLaws

/-! Raw per-server calls in Game 22.11. The typed partial opening concerns
one base ciphertext, whereas the raw server receives an arbitrary vector word.
Validation happens before component selection. Its result is independent of
whether the public challenger charges that server to the AD ledger. -/
namespace Foundations.ThresholdGapRawServer
open SigabaNeo Cslib Threshold ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open ThresholdGapPKEPort (actual)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

def index (n : ℕ) : Fin n ↪ ℕ := ⟨fun i => i.val+1,by intro i j h;apply Fin.ext;simpa using h⟩

noncomputable def component (i : Fin p.n) (c d : Word) : ThresholdGapRoster.Program p.n Word Word Word Word :=
  if VectorGuard.check p.n (PKE.cost (base b E)) c then
    ProbOracleComp.query (i,part p (PKE.cost (base b E)) c i,d)
  else pure []

theorem raw (ks : List Key) (hn : ks.length=p.n) (hk : ∀ k∈ks,k∈(PKE.keyGen b E).support)
    (i : Fin p.n) (c d : Word) (hd : ThresholdDec.IsAD p d) :
    ThresholdDec.dec p (implementation p b S E) (share p.n (GenericThresholdDec.pack ks).2.2 (index p.n i)) c d =
    (ProbOracleComp.runWith (fun z (_ : Unit) => (actual b E (ThresholdGapPKEKeys.sec p ks) z).map (fun w => (w,())))
      (component p b E i c d) ()).map Prod.fst := by
  let j : Fin ks.length := i.cast hn.symm
  have entry (f : Fin ks.length → Word) : share p.n (encodeTuple (List.ofFn f)) (index p.n i)=f j := by
    unfold share
    change (decodeTuple p.n (encodeTuple (List.ofFn f))).getD (i.val+1-1) []=_
    have dec : decodeTuple p.n (encodeTuple (List.ofFn f))=List.ofFn f := by
      simpa only [List.length_ofFn,hn] using decodeTuple_encodeTuple (List.ofFn f)
    rw [dec]
    simp [index,j,List.getD_eq_getElem,show i.val<ks.length by simpa [hn] using i.isLt]
    rfl
  rw [show share p.n (GenericThresholdDec.pack ks).2.2 (index p.n i)=GenericThresholdDec.serverKey j ks[j].2 from entry _]
  rw [implementation,arbitrary_ciphertext p b S (base b E) ks hn hk j d c hd]
  have sk : ThresholdGapPKEKeys.sec p ks i=ks[j].2 := by
    simp [ThresholdGapPKEKeys.sec,List.getD_eq_getElem,show i.val<ks.length by simpa [hn] using i.isLt,j]
  by_cases ok : VectorGuard.check p.n (PKE.cost (base b E)) c=true
  · simp [component,ok,ProbOracleComp.runWith_query,actual,part,j,sk,base_dec,PMF.map_comp,Function.comp_def,untag]
  · simp [component,ok,ProbOracleComp.runWith_pure]

theorem budget (U : Finset (Fin p.n)) (s : State) (tag : Word) (i : Fin p.n)
    (covered : U.map (index p.n)⊆s.corrupt∪s.used tag)
    (hit : tag∈s.challenged) (ok : allowed s p.t tag (index p.n i)) :
    (insert i U).card<p.t ∧ (insert i U).map (index p.n)⊆(next s tag (index p.n i)).corrupt∪(next s tag (index p.n i)).used tag := by
  have h := ok.resolve_left (not_not_intro hit)
  have sub : (insert i U).map (index p.n) ⊆ s.corrupt ∪ insert (index p.n i) (s.used tag) := by
    rw [Finset.map_insert]
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|mem
    · simp
    · rcases Finset.mem_union.mp (covered mem) with h|h <;> simp [h]
  refine ⟨?_,?_⟩
  · exact (Finset.card_map (index p.n)).symm.le.trans_lt ((Finset.card_le_card sub).trans_lt h)
  · simpa [next,hit] using sub

end Foundations.ThresholdGapRawServer
