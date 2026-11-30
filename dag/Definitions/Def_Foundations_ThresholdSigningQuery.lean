import Definitions.Def_Foundations_ThresholdGuardedForward

/-! # Complete ordinary-signature forwarding for the threshold signing channel -/
namespace Foundations.ThresholdSigningPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib CSM Turing GGMHM
open GenericThresholdSig (Word)
open ThresholdBatchTransaction (localSign prepare finish)
theorem query {τ : Type} (C : CramerShoup.Comp) (O : Fin 1 × Word → StateT τ PMF Word)
    (b : Signature.Params) (S : Impl Signature.sig) (B T : ℕ) (lens : Finset ℕ) (l r : List ℕ) (j : ℕ) (sk : ℕ → Word)
    (m st : Word) (Mc : Machine) (hl : j∉l) (hr : j∉r) (ht : m.length≤T) (hTB : T≤B) (hB : 1≤B) (hs : st.length≤B)
    (hwidth : T+6*B+10≤nn C)
    (hkeys : ∀ f ∈ ThresholdSigningJobs.prefixes (Signature.paramsWord b) ((l++r).map sk),f.length≤B)
    (hvec : (l++r).length*(2*Signature.cost S+1)≤B)
    (hrep : ∀ u y,y ∈ (O (0,m) u).support → y.1.length≤B)
    (hm : (first b S B ((l++r).map sk)).tapes≤Mc.tapes) (hn : (finish B l.length).tapes≤Mc.tapes) :
    Relay.FwdRuns O (ThresholdGuardedForward.routine Mc lens T B
      (CSM.ExchangeRoutine.clock C (first b S B ((l++r).map sk)) (finish B l.length) T B
        (space C (first b S B ((l++r).map sk)) (finish B l.length)) false)
      (CSM.ExchangeRoutine.engine C 0 Mc (first b S B ((l++r).map sk)) (finish B l.length) hm hn T B false))
      (Inline.layout m [] st)
      (if ThresholdSigningGate.allowed lens m st then
        (fun u => (ThresholdOracleBatch.exchange (l++j::r) j (O (0,m) u) (fun i => Signature.sign b S (sk i) m)).map
        (fun z => (Inline.layout m (encodeTuple z.1) st,z.2))) else fun u => PMF.pure (Inline.layout m [] st,u)) := by
  apply ThresholdGuardedForward.forwards O Mc lens T B _ _ m st ht hTB hs hB
  intro eligible
  have hq := ht.trans hTB
  constructor
  · let ks := (l++r).map sk
    let M := first b S B ks
    let N := finish B l.length
    let μ := Threshold.seqPMF ((l++r).map (fun i => Signature.sign b S (sk i) m))
    let saved := fun xs : List Word => encodeTuple [encodeTuple xs,st]
    have stats (xs : List Word) (hx : xs ∈ μ.support) :
        xs.length=(l++r).length ∧ (∀ w ∈ xs,w.length≤Signature.cost S) := by
      have h := GenericThresholdSig.seq_valid (fun i => Signature.sign b S (sk i) m)
        (fun _ w => w.length≤Signature.cost S) (l++r) (fun i _ w hw => GenericThresholdSig.SignTape.width b S (sk i) m w hw) xs hx
      refine ⟨h.1,?_⟩
      intro w hw
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
      have hi' : i<(l++r).length := by omega
      exact h.2 ((l++r)[i],xs[i]) (List.mem_iff_getElem.mpr ⟨i,by simpa only [List.length_zip,lt_min_iff] using And.intro hi' hi,by simp⟩)
    have bound (xs : List Word) (hx : xs∈μ.support) := (GenericThresholdDec.tuple_bound xs (l++r).length _
      (stats xs hx).1.le (stats xs hx).2).trans hvec
    have localLaw : (localSign b S B ks).run m=μ.map encodeTuple := by
      have h := ThresholdBatchTransaction.local_sign b S B ks m hkeys hq (by simpa [ks] using hvec)
      simpa only [ks,μ,List.map_map,Function.comp_def] using h
    have htl : m.take (T+1)=m := List.take_of_length_le (by omega)
    have limit : CommitQuery.limit C B=B := Nat.min_eq_left (by omega)
    have prep : M.run (LocalRoutine.input false st (m.take (T+1)))=μ.map (fun xs => encodeTuple [m,saved xs]) := by
      rw [LocalRoutine.input,htl,if_neg (by decide)]
      rw [show M= prepare (localSign b S B ks) B from rfl,ThresholdBatchTransaction.prepare_run _ _ _ _ hs hq (by
        intro w hw;rw [localLaw,PMF.mem_support_map_iff] at hw;obtain ⟨xs,hx,rfl⟩ := hw;exact bound xs hx),
        localLaw,PMF.map_comp];rfl
    apply Exists.intro _
    apply CSM.ExchangeRoutine.at_engine C 0 Mc M N hm hn T B (space C M N) false m st
      (by omega) (by omega) (by unfold space;omega)
      (by simp [LocalRoutine.input,htl,GGM.length_encodeTuple',space];omega)
      (by have := Machine.time_le_cost M;unfold space;omega)
      (by have := Machine.time_le_cost N;unfold space;omega)
    rw [prep]
    intro p hp
    obtain ⟨xs,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hp
    exact ⟨_,_,rfl,by omega,by have := bound xs hx;simp only [saved,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega⟩
  · exact runs C O b S B T l r j sk m st Mc hl hr ht hq hs hwidth hkeys hvec hrep hm hn

end Foundations.ThresholdSigningPort
