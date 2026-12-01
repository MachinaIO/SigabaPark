import Definitions.Def_Foundations_ThresholdGapRawChallenge

/-! Turn every pivot, including a malformed word or a non-encryption, into
a legal ordinary two-stage policy. A bit-independent path finishes locally
and ignores the answer to a dummy equal-message challenge. -/
namespace Foundations.ThresholdGapRawPolicy
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawDrive
open ThresholdGapRawChallenge ThresholdGapRawServer ThresholdGapGames ThresholdGapPivot
open GenericThresholdSig (Key)
open ThresholdGapChosen (Choice)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
structure DefaultPair (p : ThresholdDec.Params) where
  m : Word
  d : Word
  hm : ThresholdDec.IsMsg p m
  hd : ThresholdDec.IsAD p d

def dummy (D : DefaultPair p) (v : Bool) : Choice p := ⟨fun _ => D.m,D.d,fun _ => D.hm,D.hd,fun _ => pure v⟩
noncomputable def known (D : DefaultPair p) (pk : Word) (s : State) (a : Action p.n) (f : Word → Run Bool) := do
  let w ← serve p b S E pk false a
  let v ← drive p b S E pk false (f w) (advance p s a)
  return dummy p D v
noncomputable def select (D : DefaultPair p) (pk : Word) (s : State) (a : Action p.n) (f : Word → Run Bool) :=
  match a with
  | some (.inl (m,n,d)) => if h : ThresholdDec.IsMsg p m ∧ ThresholdDec.IsMsg p n ∧ ThresholdDec.IsAD p d then
      pure (choice p b S E pk s m n d h.1 h.2.1 h.2.2 f) else known p b S E D pk s a f
  | _ => known p b S E D pk s a f

noncomputable def policy (D : DefaultPair p) (pk : Word) : Run Bool → ℕ → State → ThresholdGapRoster.Program p.n Word Word Word (Choice p)
  | .pure v,_,_ => pure (dummy p D v)
  | .liftBind (.inl n) f,j,s => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r => policy D pk (f r) j s
  | .liftBind (.inr z) f,0,s => select p b S E D pk s (decode p z s) f
  | .liftBind (.inr z) f,j+1,s => do
    let a := decode p z s
    let w ← serve p b S E pk true a
    policy D pk (f w) j (advance p s a)

noncomputable def play (ks : List Key) (L : Finset (Fin p.n)) (bit : Bool)
    (A : ThresholdGapRoster.Program p.n Word Word Word (Choice p)) :=
  (ProbOracleComp.runWith (plain p b E ks) A ()).bind (fun z => answer p b S E ks L z.1 bit)
theorem pure_play (ks : List Key) (L : Finset (Fin p.n)) (bit : Bool) (a : Choice p) :
    play p b S E ks L bit (pure a)=answer p b S E ks L a bit := by simp [play]
theorem play_bind {α : Type} (ks : List Key) (L : Finset (Fin p.n)) (bit : Bool)
    (u : ThresholdGapRoster.Program p.n Word Word Word α) (f : α → ThresholdGapRoster.Program p.n Word Word Word (Choice p)) :
    play p b S E ks L bit (u >>= f)=(ProbOracleComp.runWith (plain p b E ks) u ()).bind fun w => play p b S E ks L bit (f w.1) := by
  simp only [play,ProbOracleComp.runWith_bind,PMF.bind_bind]
theorem dummy_answer (ks : List Key) (L : Finset (Fin p.n)) (bit : Bool) (D : DefaultPair p) (v : Bool) :
    answer p b S E ks L (dummy p D v) bit=PMF.pure v := by simp [answer,dummy,ProbOracleComp.runWith_pure]

def lawful : Action p.n → Prop
  | some (.inl (m,n,d)) => ThresholdDec.IsMsg p m ∧ ThresholdDec.IsMsg p n ∧ ThresholdDec.IsAD p d
  | _ => True
theorem law_decode (z : Query) (s : State) : lawful p (decode p z s) := by
  classical
  unfold decode;split <;> try trivial
  split
  · split <;> try trivial
    split <;> try trivial
    rename_i h;exact ⟨h.1,h.2.1,h.2.2.2⟩
  · split <;> try trivial
    split <;> trivial

theorem select_law (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (L : Finset (Fin p.n)) (s : State) (hL : L.map (index p.n)=s.corrupt)
    (D : DefaultPair p) (a : Action p.n) (h : lawful p a) (k : Word → Run Bool) (bit : Bool) :
    play p b S E ks L bit (select p b S E D (GenericThresholdDec.pack ks).1 s a k)=
      (ProbOracleComp.runWith (plain p b E ks) (serve p b S E (GenericThresholdDec.pack ks).1 bit a) ()).bind fun v =>
      (ProbOracleComp.runWith (decOracle p (GenericThresholdDecC.implementation p b S E) false) (k v.1)
        (install (advance p s a) (GenericThresholdDec.pack ks))).map Prod.fst := by
  have simple (a : Action p.n) (e : serve p b S E (GenericThresholdDec.pack ks).1 false a=serve p b S E (GenericThresholdDec.pack ks).1 bit a) :
      play p b S E ks L bit (known p b S E D (GenericThresholdDec.pack ks).1 s a k)=
      (ProbOracleComp.runWith (plain p b E ks) (serve p b S E (GenericThresholdDec.pack ks).1 bit a) ()).bind fun v =>
      (ProbOracleComp.runWith (decOracle p (GenericThresholdDecC.implementation p b S E) false) (k v.1)
        (install (advance p s a) (GenericThresholdDec.pack ks))).map Prod.fst := by
    unfold known
    rw [e,play_bind]
    apply congrArg (PMF.bind _);funext w
    rw [play_bind]
    simp only [pure_play,dummy_answer,PMF.bind_pure_comp]
    exact (unlimited p b S E ks false (k w.1) (advance p s a)).trans (rawRun p b S E ks hl hk false _ _)
  rcases a with _|⟨m,n,d⟩|⟨i,c,d⟩
  · exact simple none rfl
  · have hh : ThresholdDec.IsMsg p m ∧ ThresholdDec.IsMsg p n ∧ ThresholdDec.IsAD p d := h
    rw [select,dif_pos hh,pure_play,pivot p b S E ks hl hk L s hL m n d hh.1 hh.2.1 hh.2.2 k bit]
    simp [serve,ProbOracleComp.runWith_sample,localEnc,ThresholdGapPKEChallenge.first_law,PMF.bind_map,Function.comp_def,
      ThresholdDec.enc,advance,mark]
  · exact simple _ rfl

end Foundations.ThresholdGapRawPolicy
