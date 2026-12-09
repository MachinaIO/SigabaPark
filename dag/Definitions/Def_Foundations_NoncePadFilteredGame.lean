import Definitions.Def_Foundations_NoncePadFiltered

/-! Exact real-pad experiment for the single compiled Carter–Wegman forger. -/
namespace Foundations.NoncePadFilteredGame
open SigabaNeo SigabaNeo.Tape.Prog Cslib NoncePadJournalJob
open NoncePadFiltered (Oracle logical)
open NoncePadPairJournal (Log)
noncomputable def result (p : NonceMAC.Params) (g : W → W → W) (s : Log) (q : W) : W :=
  match decodeArgs 3 q with
  | some [m,t,v] => if NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ (m,v)∉s then [decide (g m v=t)] else []
  | _ => []
noncomputable def host (p : NonceMAC.Params) (g : W → W → W) :=
  ThresholdOracleDriver.oracle (fun _ (s : Log) => PMF.pure s) (NoncePadPairJournal.route p g)
    (fun w s => PMF.pure (result p g s w,s))
theorem result_law (p : NonceMAC.Params) (g : W → W → W) (s : Log) (q : W) :
    (result p g s q).length≤1 ∧ MAC.Accepts (result p g s q)=NoncePadPairJournal.finish p g s q := by
  unfold result NoncePadPairJournal.finish
  cases eq : decodeArgs 3 q with
  | none => exact ⟨Nat.zero_le 1,rfl⟩
  | some xs =>
    rcases xs with _|⟨m,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> try exact ⟨Nat.zero_le 1,rfl⟩
    by_cases hm : NonceMAC.IsMsg p m <;> by_cases hv : NonceMAC.IsNonce p v <;>
      by_cases mem : (m,v)∈s <;> by_cases e : g m v=t <;> simp [MAC.Accepts,hm,hv,mem,e]

theorem serve {σ} (p : NonceMAC.Params) (tag : Oracle σ) (u : σ) (g : W → W → W)
    (law : ∀ a v,NonceMAC.IsMsg p a → NonceMAC.IsNonce p v → tag (0,v++a) u=PMF.pure (g a v,u))
    (q : Fin 3 × W) (s : Log) :
    NoncePadJournalDriver.joint p (logical tag) q (journal s,u) =
      (host p g q s).map fun z => (z.1,journal z.2,u) := by
  rcases q with ⟨o,q⟩
  have present : []∈journal s := by simp [journal]
  fin_cases o
  · change (if (0:Fin 3)=2 ∨ (NoncePadJournalRouter.route p true q).needle∈journal s then _ else _)=
      (NoncePadPairJournal.route p g (0,q) s).map _
    cases eq : decodeArgs 2 q with
    | none => simp [NoncePadJournalRouter.route,NoncePadPairJournal.route,eq,denied,present]
    | some xs =>
      rcases xs with _|⟨a,_|⟨v,_|⟨z,zs⟩⟩⟩ <;> simp only [NoncePadJournalRouter.route,ite_true,NoncePadPairJournal.route,eq] <;>
        try simp [denied,present]
      by_cases ok : NonceMAC.IsMsg p a ∧ NonceMAC.IsNonce p v
      · by_cases used : v∈s.map Prod.snd <;> simp (config:={decide:=true}) [ok,ok.1,ok.2,used,job,(hits s a v).1,NoncePadFiltered.command,law a v ok.1 ok.2,NoncePadJournalJob.push]
      · have bad : ¬(NonceMAC.IsMsg p a ∧ NonceMAC.IsNonce p v ∧ v∉List.map Prod.snd s) := by tauto
        rw [if_neg bad];simp [ok,denied,present]
  · change (if (1:Fin 3)=2 ∨ (NoncePadJournalRouter.route p false q).needle∈journal s then _ else _)=
      (PMF.pure (result p g s q,s)).map _
    cases eq : decodeArgs 3 q with
    | none => simp [NoncePadJournalRouter.route,result,eq,denied,present]
    | some xs =>
      rcases xs with _|⟨a,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> simp only [NoncePadJournalRouter.route,Bool.false_eq_true,ite_false,result,eq] <;>
        try simp [denied,present]
      by_cases ok : NonceMAC.IsMsg p a ∧ NonceMAC.IsNonce p v
      · by_cases used : (a,v)∈s <;> simp (config:={decide:=true}) [ok,ok.1,ok.2,used,job,(hits s a v).2,NoncePadFiltered.command,law a v ok.1 ok.2]
      · simp [ok,denied,present,show ¬(NonceMAC.IsMsg p a ∧ NonceMAC.IsNonce p v ∧ (a,v)∉s) by tauto]
  · change PMF.pure (_,_)=((PMF.pure s).map _).map _
    simp

theorem fixed {σ} (p : NonceMAC.Params) (tag : Oracle σ) (u : σ) (g : W → W → W)
    (law : ∀ a v,NonceMAC.IsMsg p a → NonceMAC.IsNonce p v → tag (0,v++a) u=PMF.pure (g a v,u))
    (A : Machine 1) :
    ((NoncePadPairJournal.machine p A).runWith (NoncePadJournalDriver.joint p (logical tag)) [] ([[]],u)).map (fun z => MAC.Accepts z.1)=
      ((NoncePadPairJournal.machine p A).runWith (NoncePadPairJournal.host p g) [] []).map (fun z => MAC.Accepts z.1) := by
  let D := NoncePadPairJournal.machine p A
  let f := fun s : Log => (journal s,u)
  have transfer := Relay.runWith_stateMap (host p g) _ f (serve p tag u g law) (D.machine.runOracle D.time []) []
  change D.runWith _ [] ([[]],u)=(D.runWith _ [] []).map _ at transfer
  change (D.runWith _ [] _).map _=_
  rw [transfer,PMF.map_comp]
  unfold D NoncePadPairJournal.machine host NoncePadPairJournal.host
  rw [ThresholdOracleDriver.law _ _ _ _ _ _ _ (by intro q s z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact (result_law p g s q).1) _ (by simp),
      ThresholdOracleDriver.law _ _ _ _ _ _ _ (by intro q s z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;simp [encBit]) _ (by simp)]
  simp only [PMF.pure_bind,PMF.map_bind]
  apply congrArg (PMF.bind _);funext z
  simp only [Function.comp_apply,PMF.pure_map]
  rw [(result_law p g z.2 z.1).2]
  cases NoncePadPairJournal.finish p g z.2 z.1 <;> rfl

theorem real (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)
    (wf : PRF.WellFormed f F) (A : Machine 1) (x : W) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let D := NoncePadFiltered.machine p f h eps H A
    (uniformWord f.keyLen).bind (fun j => (D.runWith (PRF.evalOracle f.inLen (PRF.eval f F j)) x ()).map
      (fun z => MAC.Accepts z.1))=NonceMAC.forgeExp m (NonceTagMachine.system p f h eps H F) A := by
  intro p m D
  rw [NoncePadPairDriver.game]
  change _=(uniformWord (h+f.keyLen)).bind _
  rw [show uniformWord (h+f.keyLen)=_ from BitString.uniformList_add h f.keyLen,PMF.bind_bind]
  conv_lhs => simp only [D,NoncePadFiltered.sampled,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rw [PMF.bind_comm]
  apply Probability.PMF.bind_congr_on_support;intro k hk
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support;intro j hj
  have kh := BitString.length_of_mem_support_uniformList hk
  have jh := BitString.length_of_mem_support_uniformList hj
  apply fixed
  intro a v ha hv
  rw [NoncePadSigning.signs bits h f lens eps H F wf k j a v kh jh ha hv]
  have width : (k++j).length=p.keyLen := by simp [p,NonceTagSecurity.base,kh,jh]
  have hs := NonceTagSecurity.tag p f h eps H F (k++j) width (⟨a,ha⟩,⟨v,hv⟩)
  change NonceMAC.sign m _ (k++j) a v=_ at hs
  rw [hs,PMF.pure_map]
  simp [NoncePadPairDriver.tag,show MAC.IsMsg p a from ha] <;> rfl
end Foundations.NoncePadFilteredGame
