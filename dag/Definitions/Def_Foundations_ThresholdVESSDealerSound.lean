import Definitions.Def_Foundations_ThresholdVESSAddressBinding

/-! Adaptive malicious dealers may choose their board and proof after any
bounded sequence of public random-oracle calls. An inconsistent encrypted
share passes the public verifier with probability at most (Q+1)/2^outLen. -/
namespace Foundations.ThresholdVESSDealerSound
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSSaltedChecker
open FiatShamirROMSound (Port marked)
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
abbrev Bd := Board (Additive H) N k d
def bad (B : Bd (N:=N) (k:=k) (d:=d) H) := ∃ (i : Fin N) (sk : ZMod q),pk i=sk • g ∧
  ThresholdVESSSigma.readBits g B sk i • g≠expected B.commitment (x i)
def target (w b n : ℕ) (h : ROM.Params) (u ch : Word) := ∃ (B : Bd (N:=N) (k:=k) (d:=d) H) (salt raw : Word) (s : ROM.State),
  bad H g pk x B ∧ u=addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt ∧
  s.table.lookup u=some ch ∧ verify H g pk x B w b n h s (reply salt raw)=true

theorem rare (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (bits : 2^h.outLen≤q) (u : Word) :
    (uniformWord h.outLen).toOuterMeasure {c | target (k:=k) (d:=d) H g pk x w b n h u c}≤1/2^h.outLen := by
  let μ := uniformWord h.outLen
  let E := {c | target (k:=k) (d:=d) H g pk x w b n h u c}
  change μ.toOuterMeasure E≤_
  rw [←μ.toOuterMeasure_apply_inter_support E]
  by_cases ex : (E∩μ.support).Nonempty
  · obtain ⟨c,hc,sc⟩ := ex
    apply (μ.toOuterMeasure.mono (s₂:={c}) ?_).trans
    · change μ.toOuterMeasure {c}≤_
      rw [PMF.toOuterMeasure_apply_singleton];exact BitString.uniformList_apply_le _ _
    intro e ⟨he,se⟩
    obtain ⟨B,salt,raw,s,⟨i,sk,key,wrong⟩,addr1,hit,ok⟩ := hc
    obtain ⟨C,salt',raw',s',_,addr2,hit',ok'⟩ := he
    have same := addr1.symm.trans addr2
    obtain rfl := ThresholdVESSAddressBinding.board H g pk x w b hw _ _ _ _ _ _ same
    have eq : ThresholdVESSSaltedROM.challenge q c=ThresholdVESSSaltedROM.challenge q e := by
      by_contra ne
      exact wrong (ThresholdVESSSaltedFork.fork H g pk x B w b n h hw hg s s' salt salt' raw raw' c e same
        (addr1 ▸ hit) (addr2 ▸ hit') ne ok ok' i sk key)
    have lc := BitString.length_of_mem_support_uniformList sc
    have le' := BitString.length_of_mem_support_uniformList se
    have vt (t : Word) (l : t.length=h.outLen) : Schnorr.cval t<q := (Schnorr.cval_lt t).trans_le (l ▸ bits)
    have num := congrArg ZMod.val eq
    simp [ThresholdVESSSaltedROM.challenge,ZMod.val_natCast,Nat.mod_eq_of_lt (vt c lc),Nat.mod_eq_of_lt (vt e le')] at num
    exact (Schnorr.cval_inj c e (lc.trans le'.symm) num).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp ex];simp

abbrev Dealer := ProbOracleComp (fun _ : Port => Word) (Bd (N:=N) (k:=k) (d:=d) H × Word)
noncomputable def client (w b : ℕ) (A : Dealer (N:=N) (k:=k) (d:=d) H) :=
  A >>= fun v => (fun ch => (v,ch)) <$> ProbOracleComp.query (0,ThresholdVESSPublicVerify.address H g pk x v.1 w b v.2)
noncomputable def experiment (w b : ℕ) (h : ROM.Params) (A : Dealer (N:=N) (k:=k) (d:=d) H) :=
  ProbOracleComp.runWith (fun p : Port => hash h true p.2) (client H g pk x w b A) empty
def win (w b n : ℕ) (h : ROM.Params) (v : (Bd (N:=N) (k:=k) (d:=d) H × Word) × Word) :=
  let B := v.1.1
  let fs := decodeTuple 2 v.1.2
  let salt := fs.getD 0 []
  let raw := fs.getD 1 []
  let c := ThresholdVESSSaltedROM.challenge q v.2
  bad H g pk x B ∧ salt.length=n ∧ (ThresholdVESSPublicVerify.address H g pk x B w b v.1.2).length≤h.maxInput ∧
    v.1.2=reply salt raw ∧ raw=output H g pk x B w b c (transcript H g pk x B c (coins b raw))

theorem sound (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (bits : 2^h.outLen≤q)
    (A : Dealer (N:=N) (k:=k) (d:=d) H) (Q : ℕ) (hq : A.IsQueryBounded Q) :
    (experiment H g pk x w b h A).toOuterMeasure {z | win H g pk x w b n h z.1} ≤ (Q+1:ℕ)*(1/2^h.outLen) := by
  let E := target (k:=k) (d:=d) H g pk x w b n h
  apply le_trans _ (FiatShamirROMSound.table_bound h E _ (rare H g pk x w b n h hw hg bits) (client H g pk x w b A) (Q+1) ?_)
  · let μ := experiment H g pk x w b h A
    rw [←μ.toOuterMeasure_apply_inter_support]
    apply μ.toOuterMeasure.mono
    intro y ⟨yes,sup⟩
    change y∈(experiment H g pk x w b h A).support at sup
    simp only [experiment,client,ProbOracleComp.runWith_bind,PMF.mem_support_bind_iff] at sup
    obtain ⟨⟨v,s⟩,_,sup⟩ := sup
    rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query] at sup
    obtain ⟨cs,hcs,rfl⟩ := (PMF.mem_support_map_iff ..).mp sup
    obtain ⟨badB,len,fit,canonical,eq⟩ := yes
    let salt := (decodeTuple 2 v.2).getD 0 []
    let raw := (decodeTuple 2 v.2).getD 1 []
    let a := ThresholdVESSPublicVerify.address H g pk x v.1 w b v.2
    have hm := FiatShamirROMSound.hash_member h true a s fit cs hcs
    let fake := program empty a cs.1
    have dec : decodeTuple 2 (reply salt raw)=[salt,raw] := decodeTuple_encodeTuple [salt,raw]
    refine ⟨(a,cs.1),hm,v.1,salt,raw,fake,badB,rfl,by simp [fake,program],?_⟩
    have hit : fake.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b v.1) (head raw) salt)=some cs.1 := by simp [fake,program,a,ThresholdVESSPublicVerify.address,salt,raw]
    simp only [verify,dec,List.getD_cons_zero,List.getD_cons_succ,hit,Id.run_pure]
    exact decide_eq_true ⟨len,fit,trivial,eq⟩
  · apply OracleComp.IsCostBounded.bind hq
    intro v
    exact OracleComp.IsCostBounded.bind (m:=0) (ProbOracleComp.IsQueryBounded.query _) (fun _ => OracleComp.IsCostBounded.pure ..)
end Foundations.ThresholdVESSDealerSound
