import Definitions.Def_Foundations_ThresholdVESSSaltedChecker

/-! Two accepted salted proofs at the same commitment address and different
field challenges certify the consistency of the encrypted recipient share.
The equality of the commitments is obtained from the serialized hash inputs. -/
set_option maxHeartbeats 800000
namespace Foundations.ThresholdVESSSaltedFork
open SigabaNeo Cslib Cslib.Probability.PMF ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSSaltedROM ThresholdVESSSaltedChecker ElGamalStatementSigma
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)
private theorem scalar_inj (w : ℕ) (hw : P≤2^w) (a b : Additive H)
    (eq : ThresholdRSAUnitTape.word w a.toMul.val=ThresholdRSAUnitTape.word w b.toMul.val) : a=b := by
  have num := congrArg SigabaNeo.Lattices.Algo.val eq
  change SigabaNeo.Lattices.Algo.val (SigabaNeo.Lattices.Algo.toBits w _) = SigabaNeo.Lattices.Algo.val (SigabaNeo.Lattices.Algo.toBits w _) at num
  rw [ModArith.toBits_lt_val ((a.toMul.val : ZMod P).val_lt.trans_le hw),ModArith.toBits_lt_val ((b.toMul.val : ZMod P).val_lt.trans_le hw)] at num
  exact Subtype.ext (Units.ext (ZMod.val_injective P num))

theorem same_pair (w b : ℕ) (hw : P≤2^w) (c e : ZMod q)
    (v z : ThresholdVESSSigma.Transcript (Additive H) q N d)
    (eq : head (output H g pk x B w b c v)=head (output H g pk x B w b e z)) :
    ∀ j,pairAt H v j=pairAt H z j := by
  have four (l m n s : Word) : head (encodeTuple [l,m,n,s])=l := by
    unfold head;rw [show 4=[l,m,n,s].length from rfl,decodeTuple_encodeTuple];rfl
  simp only [output,four] at eq
  have he := List.ofFn_injective (encodeTuple_injective eq)
  have value (j : Branch N d) (l : Bool) : coord (pairAt H v j) l=coord (pairAt H z j) l := by
    apply scalar_inj H w hw
    simpa [coordAt] using congrFun he (idx _ (j,l))
  exact fun j => Prod.ext (value j false) (value j true)

theorem acceptable (c : ZMod q) (R : Coin N d → ZMod q) :
    ThresholdVESSSigma.accepts g pk x B c (transcript H g pk x B c R) := by
  let U := uniformOfFintype (Fin (count (Coin N d)) → ZMod q)
  let r := R ∘ (idx _).symm
  have back : r ∘ idx _=R := by funext j;simp [r]
  have mem : transcript H g pk x B c R∈(ThresholdVESSSigma.simulate g pk x B c).support := by
    rw [←ThresholdVESSSimPrecision.ideal H g pk x B c]
    apply (PMF.mem_support_map_iff ..).mpr
    exact ⟨r,by simp [r],by rw [back]⟩
  obtain ⟨bits,hb,mem⟩ := (PMF.mem_support_bind_iff ..).mp mem
  obtain ⟨links,hl,hv⟩ := (PMF.mem_support_bind_iff ..).mp mem
  rw [(PMF.mem_support_pure_iff ..).mp hv]
  exact ⟨fun i j => (bit_laws g _).2.1 _ c _ ((mem_support_pi_iff ..).mp hb (i,j)),
    fun i => (cp_laws g _).2.1 _ c _ ((mem_support_pi_iff ..).mp hl i)⟩

theorem fork (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (s t : ROM.State)
    (salt salt' raw raw' ch ch' : Word)
    (same : addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt =
      addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw') salt')
    (hit : s.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt)=some ch)
    (hit' : t.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw') salt')=some ch')
    (ne : ThresholdVESSSaltedROM.challenge q ch≠ThresholdVESSSaltedROM.challenge q ch')
    (ok : verify H g pk x B w b n h s (reply salt raw)=true)
    (ok' : verify H g pk x B w b n h t (reply salt' raw')=true)
    (i : Fin N) (sk : ZMod q) (key : pk i=sk • g) :
    ThresholdVESSSigma.readBits g B sk i • g=ThresholdVESSBitPlan.expected B.commitment (x i) := by
  have canonical (s : ROM.State) (salt raw ch : Word)
      (hit : s.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt)=some ch)
      (ok : verify H g pk x B w b n h s (reply salt raw)=true) :
      raw=output H g pk x B w b (ThresholdVESSSaltedROM.challenge q ch)
        (transcript H g pk x B (ThresholdVESSSaltedROM.challenge q ch) (coins b raw)) := by
    have dec : decodeTuple 2 (reply salt raw)=[salt,raw] := decodeTuple_encodeTuple [salt,raw]
    simp [verify,dec,hit] at ok
    exact ok.2.2
  have hv := canonical s salt raw ch hit ok
  have hz := canonical t salt' raw' ch' hit' ok'
  have sameHead : head raw=head raw' := (List.cons.inj (List.cons.inj (encodeTuple_injective same)).2).1
  rw [hv,hz] at sameHead
  have pair := same_pair H g pk x B w b hw _ _ _ _ sameHead
  exact ThresholdVESSSigma.consistency g pk x B _ _ ne _ _ (fun j => Prod.ext (pair (.inl (j,false))) (pair (.inl (j,true))))
    (fun i => pair (.inr i)) (acceptable H g pk x B _ _) (acceptable H g pk x B _ _) hg i sk key
end Foundations.ThresholdVESSSaltedFork
