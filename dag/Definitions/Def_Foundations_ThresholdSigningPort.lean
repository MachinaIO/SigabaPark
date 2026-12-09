import Definitions.Def_Foundations_ThresholdHostedBatch

/-! # An active signing round against the actual ordinary signing oracle -/
namespace Foundations.ThresholdSigningPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib CSM Turing GGMHM
open GenericThresholdSig (Word)
open ThresholdBatchTransaction (localSign prepare finish)

noncomputable def first (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ) (ks : List Word) :=
  prepare (localSign b S B ks) B

noncomputable def space (C : CramerShoup.Comp) (M N : Machine) := 4*nn C+4+M.cost+N.cost

noncomputable def routine (C : CramerShoup.Comp) (b : Signature.Params) (S : Impl Signature.sig)
    (B T j : ℕ) (ks : List Word) (Mc : Machine) (hm : (first b S B ks).tapes≤Mc.tapes)
    (hn : (finish B j).tapes≤Mc.tapes) := ExchangeRoutine.routine C (ops:=1) 0 Mc (first b S B ks)
      (finish B j) hm hn T B (space C (first b S B ks) (finish B j)) false

theorem runs {τ : Type} (C : CramerShoup.Comp) (O : Fin 1 × Word → StateT τ PMF Word)
    (b : Signature.Params) (S : Impl Signature.sig) (B T : ℕ) (l r : List ℕ) (j : ℕ) (sk : ℕ → Word)
    (m st : Word) (Mc : Machine) (hl : j∉l) (hr : j∉r) (ht : m.length≤T) (hq : m.length≤B) (hs : st.length≤B)
    (hwidth : T+6*B+10≤nn C)
    (hkeys : ∀ f ∈ ThresholdSigningJobs.prefixes (Signature.paramsWord b) ((l++r).map sk),f.length≤B)
    (hvec : (l++r).length*(2*Signature.cost S+1)≤B)
    (hrep : ∀ u y,y ∈ (O (0,m) u).support → y.1.length≤B)
    (hm : (first b S B ((l++r).map sk)).tapes≤Mc.tapes) (hn : (finish B l.length).tapes≤Mc.tapes) :
    Relay.FwdRuns O (routine C b S B T l.length ((l++r).map sk) Mc hm hn) (Inline.layout m [] st)
      (fun u => (ThresholdOracleBatch.exchange (l++j::r) j (O (0,m) u) (fun i => Signature.sign b S (sk i) m)).map
        (fun z => (Inline.layout m (encodeTuple z.1) st,z.2))) := by
  let ks := (l++r).map sk
  let M := first b S B ks
  let N := finish B l.length
  let μ := Threshold.seqPMF ((l++r).map (fun i => Signature.sign b S (sk i) m))
  let saved := fun xs : List Word => encodeTuple [encodeTuple xs,st]
  let out := fun (xs : List Word) (a : Word) => PMF.pure
    (encodeTuple (xs.take l.length++(a.take B)::xs.drop l.length),st)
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
  have tr := ThresholdHostedBatch.transaction C O 0 Mc M N hm hn T B (space C M N) m st (by omega) (by omega)
    (by unfold space;omega) (by have := Machine.time_le_cost M;unfold space;omega)
    (by have := Machine.time_le_cost N;unfold space;omega)
    (by simp [LocalRoutine.input,htl,GGM.length_encodeTuple',space];omega)
    μ (fun _ => m) saved out prep
    (by intro xs hx;have := bound xs hx;constructor <;> simp [saved,GGM.length_encodeTuple'] at * <;> omega)
    (by
      intro xs hx a
      have hlen : (xs.take l.length).length=l.length := by simp [(stats xs hx).1]
      have J := ThresholdBatchTransaction.finish_run B (xs.take l.length) (xs.drop l.length) (a.take B) st
        (List.length_take_le ..) hs (by simpa using bound xs hx) (by
          intro w hw
          by_cases he : (l++r).length=0
          · have : xs=[] := List.length_eq_zero_iff.mp ((stats xs hx).1.trans he);simp [this] at hw
          · have h := (stats xs hx).2 w ((List.take_sublist ..).subset hw)
            nlinarith [Nat.mul_le_mul_right (2*Signature.cost S+1) (show 1≤(l++r).length by omega)])
      simpa only [limit,N,hlen,List.take_append_drop,saved,out,PMF.pure_map] using J)
    (by
      intro xs hx a y hy
      change y ∈ (PMF.pure _).support at hy
      rw [PMF.mem_support_pure_iff] at hy
      subst y
      have v := bound xs hx
      have e : (encodeTuple (xs.take l.length)).length+(encodeTuple (xs.drop l.length)).length≤B := by
        rwa [←List.length_append,←encodeTuple_append',List.take_append_drop]
      have small := List.length_take_le B a
      constructor
      · simp [encodeTuple_append',encodeTuple_cons,List.length_append,MultiTapeTM.length_frame];omega
      · change st.length<nn C;omega)
  apply Eq.mp (congrArg (Relay.FwdRuns O _ (Inline.layout m [] st)) ?_) tr
  funext u
  rw [ThresholdSplice.exchange l r j hl hr,PMF.map_bind,PMF.bind_comm]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  simp [out,μ,List.take_of_length_le (hrep u y hy),PMF.map_comp,Function.comp_def]
  exact PMF.bind_pure_comp ..

theorem resources (C : CramerShoup.Comp) (b : Signature.Params) (S : Impl Signature.sig) (B T j : ℕ)
    (ks : List Word) (Mc : Machine) (hm : (first b S B ks).tapes≤Mc.tapes) (hn : (finish B j).tapes≤Mc.tapes) :
    let y := T+nn C+space C (first b S B ks) (finish B j)+1
    (routine C b S B T j ks Mc hm hn).time ≤ 1000000*y^2 ∧
      Fintype.card (routine C b S B T j ks Mc hm hn).State ≤ 1000000*y^2 := by
  intro y
  apply RedJointCost.exchange
  all_goals unfold y space;omega

open MerkleBounds in
theorem first_cost {ι : Type} {z : ι → ℕ} (b : ι → Signature.Params) (S : ι → Impl Signature.sig)
    (B : ι → ℕ) (keys : ι → List Word) (hb : Poly z B) (hn : Poly z (fun i => (keys i).length))
    (hs : Poly z (fun i => ((S i).machine Signature.Alg.sign).cost))
    (hf : ∀ i f, f ∈ ThresholdSigningJobs.prefixes (Signature.paramsWord (b i)) (keys i) → f.length≤B i) :
    Poly z (fun i => (first (b i) (S i) (B i) (keys i)).cost) := by
  have keep := ((const GGMHM.KM).mul ((hb.add (const 2)).pow 2)).of_le (fun i => GGMHM.cost_idM_le (B i))
  exact ThresholdBatchTransaction.prepare_cost (ThresholdSigningJobs.batch_cost b S _ B keys keep hb hn hs hf) hb

end Foundations.ThresholdSigningPort
