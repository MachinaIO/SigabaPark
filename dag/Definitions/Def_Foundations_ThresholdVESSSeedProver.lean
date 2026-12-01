import Definitions.Def_Foundations_ThresholdVESSDealerRoutes

/-! Bounded-coin dealer prover with prepared private slope vector. It samples
the first transcript and salt, queries the shared private hash cache and
replays the response from the retained transcript. -/
set_option maxHeartbeats 1500000
namespace Foundations.ThresholdVESSSeedProver
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability ROM Cascade.PacketChain Cascade.PacketRoute ShamirRoot
open ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw ThresholdVESSProgrammedProof
open ThresholdVESSDealerRoutes
open ThresholdGSProofStore (stateWord packed tableWord)
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
noncomputable def last (q : ℕ) [Fact q.Prime] (P N d w b ell C : ℕ) :=
  carry (respond C (List.replicate (b-ell) false)) (fun _ => SigmaParallel.stage (ThresholdVESSAdvanceTape.machine q P N d w b)) finish
noncomputable def hashing (q : ℕ) [Fact q.Prime] (P N d w b ell m L C : ℕ) :=
  carry (query C) (fun E => ThresholdVESSPrivateHash.stage E m L ell) (fun E => chain (splitHash E) (last q P N d w b ell))
noncomputable def salting (q : ℕ) [Fact q.Prime] (P N d w b ell m L n C : ℕ) :=
  carry (draw C) (fun _ => SigmaParallel.stage (FSIndexTape.machine n)) (fun E => chain (splitRaw E) (hashing q P N d w b ell m L))
noncomputable def machine (P k d w b t n D m L ell : ℕ) (x : Fin N → ZMod q) :=
  (carry (launch D (PrimeShamirTapeSchemes.pack b x)) (fun _ => SigmaParallel.stage (ThresholdVESSFullTape.fullTape P k d w b t x)) (salting q P N d w b ell m L n)).M

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] (g : Additive H)
variable (pk : Fin N → Additive H) (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)
noncomputable def packet (w b : ℕ) (st : ROM.State) :=
  encodeTuple [ThresholdVESSDealerBatch.packet H g pk w b (plan g pk x a r,(0 : ZMod q)),ThresholdVESSAdvanceTape.slopes x a r b,stateWord st]

theorem run (w b t n D m L : ℕ) (h : ROM.Params) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (bits : 2^h.outLen≤q) (wide : h.outLen≤b) (st : ROM.State) (sized : ROMHashImpl.Sized h st)
    (hm : st.table.length≤m) (ht : (tableWord st.table).length≤L) (he : h.outLen≤L)
    (room : ThresholdVESSSaltedCompleteness.cap N k d w b n≤L)
    (valid : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput)
    (hi : (packet H g pk x a r w b st).length≤D) :
    (machine P k d w b t n D m L h.outLen x).run (packet H g pk x a r w b st)=
      (ThresholdVESSHonestSeed.prover H g pk x a r w b t n h st).map packed := by
  let B := plan g pk x a r
  let board := ThresholdVESSDealerBatch.packet H g pk w b (B,(0 : ZMod q))
  let sl := ThresholdVESSAdvanceTape.slopes x a r b
  let label := ThresholdVESSSaltedROM.statement H g pk x w b B
  let seed := ThresholdVESSHonestSeed.seed H g pk x a r w b t
  let advance := ThresholdVESSHonestSeed.advance H g pk x a r w b
  have drawLaw : seed=(LinearSigma.draws q t (count (Coin N d))).map (fun R => output H g pk x B w b 0 (transcript H g pk x B 0 (R ∘ idx _))) := by
    change ((ThresholdVESSFullTape.preprocess P k d w b x).M.andThenLin _).run (encodeTuple (ThresholdVESSRawWires.fields H g pk B w b 0))=_
    rw [Machine.run_andThenLin,ThresholdVESSFullTape.prepare H g pk x B w b hw hn (by omega) 0,PMF.pure_bind]
    exact ThresholdVESSSimLaw.execution H g pk x B w b t (by omega) hn hb 0
  unfold ThresholdVESSHonestSeed.prover real
  conv_rhs => rw [PMF.map_bind]
  have launchLaw := launch_run D (PrimeShamirTapeSchemes.pack b x) board sl (stateWord st) hi
  change _=PMF.pure (encodeTuple [board,sl,label,stateWord st]) at launchLaw
  apply carry_run (launch D (PrimeShamirTapeSchemes.pack b x)) (fun _ => SigmaParallel.stage (ThresholdVESSFullTape.fullTape P k d w b t x))
    (salting q P N d w b h.outLen m L n) _ board [sl,label,stateWord st] launchLaw seed id (fun _ => (PMF.map_id seed).symm)
  intro raw hr fit
  change raw∈seed.support at hr
  rw [drawLaw] at hr
  obtain ⟨R,_,hr⟩ := (PMF.mem_support_map_iff ..).mp hr
  have repr : ∃ a₀ s u v : Word, raw=encodeTuple [a₀,s,u,v] ∧ a₀.length=count (Coord N d)*(2*w+1) := by
    rw [←hr]
    refine ⟨_,_,_,_,rfl,?_⟩
    simp [RSAHashStages.enc_len,RSAHashStages.bytes,ThresholdRSAUnitTape.word,List.map_ofFn,List.ofFn_const,Function.comp_def,Nat.mul_comm] <;> ring
  obtain ⟨ax,s,u,v,repr,len⟩ := repr
  have dec : decodeTuple 4 raw=[ax,s,u,v] := repr ▸ decodeTuple_encodeTuple [ax,s,u,v]
  conv_rhs => rw [PMF.map_bind]
  apply carry_run (draw _) (fun _ => SigmaParallel.stage (FSIndexTape.machine n)) (fun E => chain (splitRaw E) (hashing q P N d w b h.outLen m L)) _ [] [raw,sl,label,stateWord st] (draw_run _ raw sl label _ fit) (uniformWord n) id (fun _ => (FSIndexTape.law n).trans (PMF.map_id _).symm)
  intro salt hs fit'
  have length := BitString.length_of_mem_support_uniformList hs
  let addr := ThresholdVESSProgrammedProof.addr label ax salt
  have whereAt : ThresholdVESSProgrammedProof.addr label (head raw) salt=addr := by simp [head,dec,addr]
  have sz : addr.length=ThresholdVESSSaltedCompleteness.cap N k d w b n := by
    simp only [addr,ThresholdVESSProgrammedProof.addr,label,ThresholdVESSSaltedROM.statement,ThresholdVESSSaltedCompleteness.cap,RSAHashStages.enc_len,List.map_cons,List.map_nil,
      ThresholdVESSRawWires.fields_len,PrimeShamirTapeSchemes.pack_length,len,length]
  change _=(if (ThresholdVESSProgrammedProof.addr label (head raw) salt).length≤h.maxInput then
    (hash h false _ st).map (fun z => (reply salt (advance raw z.1),z.2)) else PMF.pure ([],st)).map packed
  conv_rhs => rw [whereAt,if_pos (sz.le.trans valid),PMF.map_comp,←PMF.bind_pure_comp]
  have sp := splitRaw_run _ salt raw sl label _ fit'
  conv_rhs at sp => rw [repr,←GGMHM.encodeTuple_append']
  apply pure_chain _ _ _ _ sp
  intro f
  have req := query_run _ ax s u v salt sl label _ f
  conv_rhs at req => rw [←repr]
  apply carry_run (query _) (fun E => ThresholdVESSPrivateHash.stage E m L h.outLen) (fun E => chain (splitHash E) (last q P N d w b h.outLen)) _ _ [raw,salt,sl] req (hash h false addr st) packed (fun cap =>
    ThresholdVESSPrivateHash.run h _ m L [] addr st (sz.le.trans valid) hm he (sz.le.trans room) ht ((field_len _ _ (List.Mem.head _)).trans cap))
  intro z hz fitZ
  have spZ := splitHash_run _ (packed z) raw salt sl fitZ
  change _=PMF.pure (encodeTuple [z.1,stateWord z.2]++encodeTuple [raw,salt,sl]) at spZ
  rw [←GGMHM.encodeTuple_append'] at spZ
  apply pure_chain _ _ _ _ spZ
  intro fz
  have clen := (ROMHashImpl.reply_size h false addr st (sz.le.trans valid) sized z hz).1
  let c := ThresholdVESSSaltedROM.challenge q z.1
  have below : Schnorr.cval z.1<2^h.outLen := (Schnorr.cval_lt _).trans_le (by rw [clen])
  have cv : c.val=Schnorr.cval z.1 := by simp [c,ThresholdVESSSaltedROM.challenge,ZMod.val_natCast,Nat.mod_eq_of_lt (below.trans_le bits)]
  have pad : z.1++List.replicate (b-h.outLen) false=toBits b c.val := by
    rw [cv]
    conv_lhs => rw [RSATDF.InvModP.word_eq clen (SchnorrM.cval_eq_val z.1).symm]
    exact RSATDF.Gen.toBits_pad wide below
  have front := respond_run _ (List.replicate (b-h.outLen) false) z.1 (stateWord z.2) raw salt sl fz
  rw [pad] at front
  apply pure_carry (respond _ (List.replicate (b-h.outLen) false)) (fun _ => SigmaParallel.stage (ThresholdVESSAdvanceTape.machine q P N d w b)) finish _ _ (advance raw z.1) [salt,stateWord z.2] front
  · intro _
    rw [←hr]
    exact ThresholdVESSAdvanceTape.run H g pk x a r w b (by omega) hn hb z.1 (R ∘ idx _)
  · intro endFit
    exact finish_run _ _ _ _ endFit
end Foundations.ThresholdVESSSeedProver
