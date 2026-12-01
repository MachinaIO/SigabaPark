import Definitions.Def_Foundations_FSRecordRecovery

/-! # Agreement of the signed ElGamal batch search with actual ROM replay records
Every matching retained record yields a valid fork, including when the list
contains duplicate addresses. A successful retry for any frame naming the
ciphertext forces the batch search to succeed. The proof checks the record
actually returned by findSome?, independently of which matching frame came first. -/
namespace Foundations.FSBatchRecordAgreement
open Cslib SigabaNeo ROM SigmaProtocol FSCCASaved FSCCAReplayRecords FSMixedDecrypt FSElGamalPublicBatch
open Probability OracleComp
variable (P : DLog.ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params)
variable (I : ROMPKE.Implementation) (b : Bool)
theorem hit_shape (q c z d w : Word) (r : Record) (hit : choose q c z r=some (d,w)) :
    r=Record.attempted q c z (some (d,some w)) := by
  rcases r with ⟨v⟩
  cases v with
  | none => simp [choose] at hit
  | some data =>
    obtain ⟨x,a,b,k⟩ := data
    cases k with
    | none => simp [choose] at hit
    | some reply =>
      obtain ⟨d',k⟩ := reply
      cases k with
      | none => simp [choose] at hit
      | some w' =>
        by_cases yes : q=x ∧ c=a ∧ z=b
        · obtain ⟨rfl,rfl,rfl⟩ := yes
          obtain ⟨rfl,rfl⟩ := (by simpa [choose] using hit : d'=d ∧ w'=w)
          rfl
        · simp [choose,yes] at hit
theorem source (pk : Word) (n : ℕ) (seen : Seen) (fr : Option Fr) (q c z : Word) (r : Option FSMultiReplay.Reply)
    (mem : Record.attempted q c z r ∈ (sample h pp I b (FSElGamalResponse.select P) pk n seen fr).support) :
    ∃ f,fr=some f ∧ f.1.1.2=q ∧ f.2=c := by
  cases fr with
  | none => simp [sample] at mem
  | some f =>
    unfold sample at mem
    cases old : seen.bind (FSElGamalResponse.select P pk f.1.1.2 f.2) with
    | none => simp [old] at mem
    | some v =>
      simp only [old] at mem
      obtain ⟨x,_,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
      obtain ⟨e,l,_,_⟩ := Record.attempted.inj eq
      exact ⟨f,rfl,e,l⟩

theorem found (hv : P.Valid) (n coins : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (pk : Word) (seen : Seen) (m : ℕ) (fs : Fin m → Option Fr) (v : Fin m → Record)
    (src : ∀ i,v i ∈ (sample h pp I b (FSElGamalResponse.select P) pk n seen (fs i)).support)
    (ct : FSMixedDecrypt.Cipher P) (c d w : Word) (hc : IsChal p c)
    (hit : (List.ofFn v).findSome? (choose (point P pk ct) c ct.z)=some (d,w)) :
    FSElGamalBatch.Valid P p coins (fork P ct c d w) := by
  obtain ⟨r,mem,hr⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  have row := src i
  rw [hit_shape _ _ _ _ _ _ hr] at row
  obtain ⟨fr,eq,a,k⟩ := source P h pp I b pk n seen _ _ _ _ _ row
  rw [eq] at row
  have addr : fr.1.1.2=FSElGamalResponse.address pk ((Schnorr.rel P).encY ct.v)
      (Schnorr.grp P (ct.e.val : ZMod P.p).val) ct.t := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (SchnorrM.SchnorrImpl.stmt_lt ct.e hv)]
    exact a
  rw [←a] at row
  exact FSCCARecordDecrypt.valid P p h pp I b pk hv coins n cap len seen fr ct.v _ ct.t c ct.z d w addr
    (by simpa [k] using hc) row

private theorem good_retry (μ : PMF FSMultiReplay.Reply) (c : Word) (n : ℕ) (v : FSMultiReplay.Reply)
    (mem : some v ∈ (FSReplayFailure.again μ c n).support) : ∃ w,v.2=some w := by
  unfold FSReplayFailure.again at mem
  rw [support_evalWith] at mem
  obtain ⟨ok,_⟩ := mem_supportWith_retry mem
  rcases v with ⟨d,_|w⟩
  · simp [FSMultiReplay.good] at ok
  · exact ⟨w,rfl⟩

theorem supplied (pk : Word) (n : ℕ) (seen : Seen) (fr : Fr) (r : Record) (z : Word)
    (selected : seen.bind (FSElGamalResponse.select P pk fr.1.1.2 fr.2)=some z)
    (mem : r ∈ (sample h pp I b (FSElGamalResponse.select P) pk n seen (some fr)).support) (ok : missed r=false) :
    ∃ d w,choose fr.1.1.2 fr.2 z r=some (d,w) := by
  rw [sample,selected] at mem
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  cases v with
  | none => simp [missed,Record.attempted] at ok
  | some v =>
    obtain ⟨w,hw⟩ := good_retry _ _ _ _ hv
    obtain ⟨d,k⟩ := v
    obtain rfl : k=some w := hw
    exact ⟨d,w,by simp [choose,Record.attempted]⟩

theorem verified_at (hv : P.Valid) (n coins : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (u : Schnorr.Stmt P) (xs : List Word) (m : ℕ) (fs : Fin m → Option Fr) (v : Fin m → Record)
    (src : ∀ i,v i ∈ (sample h pp I b (FSElGamalResponse.select P) ((Schnorr.rel P).encY u) n (some xs) (fs i)).support)
    (ct : FSMixedDecrypt.Cipher P) (c : Word) (hc : IsChal p c)
    (accept : FSElGamalResponse.checks P ((Schnorr.rel P).encY ct.v) ct.t c ct.z=true)
    (item : FSElGamalResponse.packet ((Schnorr.rel P).encY ct.v) ((Schnorr.rel P).encY ct.e) ct.t ct.z∈xs)
    (idx : Fin m) (fr : Fr) (hf : fs idx=some fr) (addr : fr.1.1.2=point P ((Schnorr.rel P).encY u) ct)
    (ans : fr.2=c) (ok : missed (v idx)=false) : verified P p coins u (List.ofFn v) ct c := by
  let pk := (Schnorr.rel P).encY u
  have cut := src idx
  rw [hf] at cut
  have sel : (some xs).bind (FSElGamalResponse.select P pk fr.1.1.2 fr.2)=some ct.z := by
    rw [addr,ans]
    exact FSElGamalResponse.selects P hv p coins cap pk ct.v _ _ _ _ xs hc ((FSElGamalResponse.check P hv p coins cap _ _ _ _ hc).mp accept) item
  obtain ⟨d,w,chosen⟩ := supplied P h pp I b pk n (some xs) fr (v idx) ct.z sel cut ok
  rw [addr,ans] at chosen
  cases e : (List.ofFn v).findSome? (choose (point P pk ct) c ct.z) with
  | none =>
    have := List.findSome?_eq_none_iff.mp e (v idx) (List.mem_ofFn.mpr ⟨idx,rfl⟩)
    rw [chosen] at this;contradiction
  | some a =>
    obtain ⟨d',w'⟩ := a
    exact ⟨d',w',e,found P p h pp I b hv n coins cap len pk (some xs) m fs v src ct c d' w' hc e⟩
end Foundations.FSBatchRecordAgreement
