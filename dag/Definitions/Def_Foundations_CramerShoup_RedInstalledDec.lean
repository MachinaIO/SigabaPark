import Definitions.Def_Foundations_CramerShoup_RedExchangeStep

/-! # Decryption on the installed AE forwarding channel -/
namespace Foundations.CSM.InstalledDec
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace QueryState CramerShoup DecDispatch
variable (C : Comp)

private theorem post {V : Type} (M N : Machine) (x : Word) (μ : PMF V) (f g : V → Word)
    (h : M.run x = μ.map f) (hN : ∀ v ∈ μ.support, N.run (f v) = PMF.pure (g v)) :
    (M.andThenLin N).run x = μ.map g := by
  rw [Machine.run_andThenLin,h,PMF.bind_map,← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ hN

theorem run {U : Type} (host : Fin 2 × Word → StateT U PMF Word) (t : ℕ) (p : Seed) (l : Log)
    (v : Valid C true t p) (hl : SeedTrace.Fits C l) (q : Word) (u : U) :
    let x := LogOracle.clip C q
    let s := data C true p l
    let g := LocalDecrypt.gate C s x
    let rep := seen s x
    Installed.oracle RedTables.ae C t host (1,q) (packet true s,u) =
      (dqL C p.α p.r p.β p.γ x).bind fun d =>
        (host (1,request C g rep x) u).map fun z =>
          (if action g rep = [] then fallback rep d else z.1.take (Sz C),packet true s,z.2) := by
  intro x s g rep
  let st := packet true s
  let M := DecPlan.plan C true
  let N := machine C DecFinish.external
  let F := machine C (DecFinish.finish false)
  let μ := dqL C p.α p.r p.β p.γ x
  let req := request C g rep x
  let tag := action g rep
  let f := fallback rep
  let cont := fun d => encodeTuple [tag,f d,st]
  let I := encodeTuple [st,x]
  have H := setup C true t p l v hl
  have run : M.run I = μ.map (packetOut C true g s x) :=
    DecPlan.run C true s t p.α p.β p.γ p.r H.valid H.alpha H.sampled x H.context H.fits
      (LogOracle.length_clip C q) H.v H.w H.line H.tag H.domains
  have stlen := QueryState.size C true s H.fits
  change st.length ≤ 600*Sz C at stlen
  have pos : 1 ≤ Sz C := by unfold Sz; omega
  have lens (d : Word) (hd : d ∈ μ.support) : req.length ≤ Sz C ∧ tag.length ≤ 1 ∧ (f d).length ≤ Sz C :=
    LocalDecrypt.lengths C s x d g (AnswerRange.line C v.dom p.r p.α p.β p.γ x d hd).1
  have prep : (M.andThenLin N).run I = μ.map (fun d => encodeTuple [req,cont d]) := by
    apply post M N I μ _ _ run; intro d hd
    obtain ⟨hr,ht,hf⟩ := lens d hd
    change N.run (encodeTuple [req,tag,f d,st]) = PMF.pure (encodeTuple [req,cont d])
    exact DecFinish.external_run C req tag (f d) st (by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega)
  have E := ExchangeStep.external C host 1 false (M.andThenLin N) F (inspectCap C) (Sz C) q st u μ
    (fun _ => req) cont prep (by
      intro d hd; obtain ⟨hr,ht,hf⟩ := lens d hd
      exact ⟨by unfold nn Nb; omega,by simp [cont,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega⟩)
  change Physical.exchangeO C host 1 false (M.andThenLin N) F (inspectCap C) (Sz C) q st u = _
  rw [E]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro d hd
  rw [← PMF.bind_pure_comp]
  apply congrArg; funext z; rcases z with ⟨ans,hist⟩
  have lim : CommitQuery.limit C (Sz C) = Sz C := by unfold CommitQuery.limit; apply Nat.min_eq_left; unfold nn Nb; omega
  let a := ans.take (Sz C)
  have ha : a.length ≤ Sz C := List.length_take_le ..
  obtain ⟨hr,ht,hf⟩ := lens d hd
  have he := DecFinish.finish_run C false a tag (f d) st (by
    simp [DecFinish.box,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega)
  let ret := if tag = [] then f d else a
  have hret : ret.length < nn C := by unfold ret; split <;> unfold nn Nb <;> omega
  rw [lim]
  change ((F.run (encodeTuple [a,tag,f d,st])).map (Physical.unpack C false)).map _ = _
  change F.run (encodeTuple [a,tag,f d,st]) = PMF.pure (encodeTuple [ret,st]) at he
  rw [he,PMF.pure_map,PMF.pure_map]
  change PMF.pure ((TotalReturn.pair C (encodeTuple [ret,st])).1,(TotalReturn.pair C (encodeTuple [ret,st])).2,hist) = _
  rw [TotalReturn.pair_id C ret st hret (by unfold nn Nb; omega)]
  rfl

end Foundations.CSM.InstalledDec
