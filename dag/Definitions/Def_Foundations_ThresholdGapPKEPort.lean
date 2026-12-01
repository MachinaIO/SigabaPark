import Definitions.Def_Foundations_ThresholdGapRoster
import Definitions.Def_Foundations_ThresholdDecAdaptiveOpen

/-! Embed the unexposed recipient in the ordinary PKE CCA oracle for the
ciphertext challenge. Other recipients decrypt locally. The reduction sees
no secret for the embedded recipient; its only target-specific data is the
public challenge ciphertext and its associated data. -/
namespace Foundations.ThresholdGapPKEPort
open SigabaNeo Cslib ThresholdGapRoster GenericThresholdDecC GenericThresholdDecC.Adaptive
abbrev Word := List Bool
abbrev Base := fun _ : Fin 2 × Word => Word
variable {N : ℕ}
noncomputable def algorithm (M : Machine) (w : Word) :=
  M.machine.run (ProbComp.uniform Bool) (fun i => i.elim0) M.time w
noncomputable def localDec (b : PKE.Params) (E : Impl PKE.sig) (sk c d : Word) : ProbComp Word :=
  (fun raw => untag b d ((decodeTuple (PKE.sig PKE.Alg.dec).outputs.length raw).getD 0 [])) <$>
    algorithm (E.machine PKE.Alg.dec) (encodeTuple [PKE.paramsWord b,sk,c])
theorem eval_dec (b : PKE.Params) (E : Impl PKE.sig) (sk c d : Word) :
    ProbComp.eval (localDec b E sk c d)=(PKE.dec b E sk c).map (untag b d) := by
  simp only [localDec,ProbComp.eval_map,PKE.dec,out1,Impl.run,PMF.map_comp];rfl

noncomputable def raw (b : PKE.Params) (E : Impl PKE.sig) (J : Finset (Fin N)) (j : Fin N)
    (others : Fin N → Word) (star tag : Word) (z : Q N Word Word) : ProbOracleComp Base Word :=
  if z.2.2=tag ∧ z.1∉J then pure [] else
  if z.1=j then
    if z.2.1=star then pure [] else
      (GenericThresholdDec.untag z.2.2) <$> ProbOracleComp.query (spec:=Base) (PKE.decOp,z.2.1)
  else ProbOracleComp.sample (localDec b E (others z.1) z.2.1 z.2.2)

noncomputable def actual (b : PKE.Params) (E : Impl PKE.sig) (sk : Fin N → Word) (z : Q N Word Word) :=
  (PKE.dec b E (sk z.1) z.2.1).map (untag b z.2.2)

theorem answer (b : PKE.Params) (E : Impl PKE.sig) (hc : PKE.Correct b E) (J : Finset (Fin N)) (j : Fin N)
    (hj : j∉J) (pk : Word) (sk others : Fin N → Word) (keys : ∀ i,i≠j → others i=sk i)
    (hk : (pk,sk j)∈(PKE.keyGen b E).support) (star tag : Word) (bit : Bool)
    (wit : Hybrid.Witnessed b E pk [(star,tag)]) (z : Q N Word Word) :
    ProbOracleComp.runWith (PKE.ccaOracle b E false bit pk (sk j)) (raw b E J j others star tag z) [star] =
      (restricted J tag [] (actual b E sk) z).map fun w => (w,[star]) := by
  by_cases cut : z.2.2=tag ∧ z.1∉J
  · simp [raw,restricted,cut,ProbOracleComp.runWith_pure]
  · simp only [raw,restricted,cut,if_false]
    by_cases eq : z.1=j
    · have fresh : z.2.2∉[(star,tag)].map Prod.snd := by simpa using (fun h => cut ⟨h,eq ▸ hj⟩)
      have h := target_law b E hc pk (sk j) z.2.1 z.2.2 hk bit [(star,tag)] wit fresh
      rw [if_pos eq]
      simp only [targetDec,List.map_cons,List.map_nil,List.mem_singleton] at h
      simp only [actual,eq]
      rw [←h]
      split <;> simp [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,Function.comp_def] <;> rfl
    · simp [eq,ProbOracleComp.runWith_sample,eval_dec,actual,keys _ eq]

noncomputable def serve (t : ℕ) (L : Finset (Fin N)) (tag : Word)
    (op : Q N Word Word → ProbOracleComp Base Word) (z : Q N Word Word) (s : Finset (Fin N)) :
    ProbOracleComp Base (Word × Finset (Fin N)) := by
  classical
  exact if legal t L tag z s then (fun w => (w,ledger t L tag z s)) <$> op z
    else pure ([],ledger t L tag z s)

noncomputable def adapt {α : Type} (t : ℕ) (L : Finset (Fin N)) (tag : Word)
    (op : Q N Word Word → ProbOracleComp Base Word) (A : Program N Word Word Word α) :
    StateT (Finset (Fin N)) (ProbOracleComp Base) α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (serve t L tag op)) A

theorem execution {α : Type} (t : ℕ) (L : Finset (Fin N)) (tag : Word)
    (host : Fin 2 × Word → StateT (List Word) PMF Word) (mem : List Word) (f : Q N Word Word → PMF Word)
    (op : Q N Word Word → ProbOracleComp Base Word)
    (law : ∀ z,ProbOracleComp.runWith host (op z) mem=(f z).map (fun w => (w,mem)))
    (A : Program N Word Word Word α) (s : Finset (Fin N)) :
    ProbOracleComp.runWith host (adapt t L tag op A s) mem=
      (ProbOracleComp.runWith (oracle t L tag [] f) A s).map (fun z => (z,mem)) := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure a =>
    change ProbOracleComp.runWith host (pure (a,s)) mem=_
    simp [ProbOracleComp.runWith_pure]
  | sample_bind k cont ih =>
    simp only [adapt,OracleComp.interpret_bind,ProbOracleComp.sample_unifFin,OracleComp.interpret_query,OracleComp.sumHandler]
    change ProbOracleComp.runWith host (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
      adapt t L tag op (cont a) s) mem=(ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s).map _
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind z cont ih =>
    simp only [adapt,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,OracleComp.sumHandler]
    change ProbOracleComp.runWith host (serve t L tag op z s >>= fun a =>
      adapt t L tag op (cont a.1) a.2) mem=(ProbOracleComp.runWith _ (ProbOracleComp.query (spec:=fun _ : Q N Word Word => Word) z >>= cont) s).map _
    by_cases ok : legal t L tag z s
    · simp only [serve,ok,if_true,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,law,oracle,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,Prod.map,id_eq,ih]
    · simp [serve,ok,oracle,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind,ih]

end Foundations.ThresholdGapPKEPort
