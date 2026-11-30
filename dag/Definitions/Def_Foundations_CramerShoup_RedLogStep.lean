import Definitions.Def_Foundations_CramerShoup_RedLogOracle

/-! # Physical query laws on the reachable seed and log representation -/
namespace Foundations.CSM.LogStep
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState SeedTrace CramerShoup
open Physical Installed ChannelBudget
variable (C : Comp)

private theorem map_on {X Y : Type} (μ : PMF X) (f g : X → Y) (h : ∀ x ∈ μ.support, f x = g x) :
    μ.map f = μ.map g := by
  rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro x hx; rw [Function.comp_apply,Function.comp_apply,h x hx]

theorem accept_output {V : Type} (M : Machine) (I : Word) (μ : PMF V) (a st : V → Word)
    (run : M.run I = μ.map (fun r => encodeTuple [a r,st r]))
    (hf : ∀ r ∈ μ.support, (a r).length < nn C ∧ (st r).length < nn C) :
    output C false M I = μ.map fun r => (a r,st r) := by
  rw [output,run,PMF.map_comp]
  apply map_on
  intro r hr; exact TotalReturn.pair_id C _ _ (hf r hr).1 (hf r hr).2

theorem enc {U : Type} (n b : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) (hl : SeedTrace.Fits C l)
    (q : Word) (u : U) :
    localO C false (LocalEncrypt.body C n b) (inspectCap C) q (pack C n p l) u =
      (LogOracle.enc C n b p (LogOracle.clip C q) l).map (fun r => (r.1,pack C n p r.2,u)) := by
  let s := data C n p l
  let x := LogOracle.clip C q
  let μ := LocalEncrypt.law C s b x
  have hs := fits C n t p l v hl
  have h := accept_output C (LocalEncrypt.body C n b) _ μ Prod.fst (fun r => packet n r.2)
    (LocalEncrypt.run C n b s x hs (LogOracle.length_clip C q) v.dom) (EncRoutine.support C n b s x hs)
  unfold localO; rw [show LocalRoutine.input false (pack C n p l) (List.take (inspectCap C+1) q) = encodeTuple [packet n s,x] by rfl,h]
  simp only [LogOracle.enc,PMF.map_comp,Function.comp_def]
  apply map_on; intro r hr
  change (_,packet n r.2,u) = (_,packet n (data C n p (l.1,r.2.replay)),u)
  rw [LogOracle.enc_state C n b p x l r hr]

theorem dec_bound (n : Bool) (p : Seed) (l : Log) (q a : Word) (hdom : C.pC.msgLens = C.p.msgLens)
    (ha : a ∈ (LogOracle.decLaw C n p l q).support) : a.length ≤ Sz C := by
  unfold LogOracle.decLaw at ha; rw [PMF.mem_support_bind_iff] at ha
  obtain ⟨d,hd,ha⟩ := ha
  have h := (LocalDecrypt.range C n p.α p.β p.γ p.r q d hd hdom).1
  unfold LocalDecrypt.law at ha; rw [PMF.mem_support_map_iff] at ha
  obtain ⟨z,_,eq⟩ := ha
  subst a; split
  · unfold DecDispatch.fallback; split <;> simp_all
  · exact (AnswerRange.symmetric C hdom z).1

theorem dec {U : Type} (n : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) (hl : SeedTrace.Fits C l)
    (q : Word) (u : U) :
    localO C false (LocalDecrypt.body C n) (inspectCap C) q (pack C n p l) u =
      (LogOracle.decLaw C n p l (LogOracle.clip C q)).map (fun a => (a,pack C n p l,u)) := by
  let s := data C n p l
  let x := LogOracle.clip C q
  have H := setup C n t p l v hl
  have hk : s.key.length ≤ Sz C := by rw [show s.key = p.k from (fields C n p l).2.2.1]; exact v.key
  have h := accept_output C (LocalDecrypt.body C n) _ (LogOracle.decLaw C n p l x) id (fun _ => pack C n p l)
    (LocalDecrypt.run C n s t p.α p.β p.γ p.r H x (LogOracle.length_clip C q) hk) (by
      intro r hr
      have := dec_bound C n p l x r v.dom hr
      have hp : 0 < Sz C := by unfold Sz; omega
      exact ⟨by change r.length < nn C; unfold nn Nb; omega,pack_bound C n t p l v hl⟩)
  unfold localO; rw [show LocalRoutine.input false (pack C n p l) (List.take (inspectCap C+1) q) = encodeTuple [packet n s,x] by rfl,h,PMF.map_comp]; rfl

theorem service {U : Type} (n : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) (hl : SeedTrace.Fits C l)
    (k : Service.Kind) (q : Word) (u : U) :
    localO C false (Service.body C k) 0 q (pack C n p l) u =
      PMF.pure (Service.answer C k (pack C n p l),pack C n p l,u) := by
  let st := pack C n p l
  have hs := pack_bound C n t p l v hl
  have hpos : 1 ≤ nn C := by unfold nn Nb Sz; omega
  have x : (q.take (0+1)).length ≤ nn C := (List.length_take_le ..).trans hpos
  have ha : (Service.answer C k st).length < nn C := by
    apply (List.length_take_le ..).trans_lt
    cases k <;> simp [Service.limit,redViewLen,pairLen,nn,Nb,Sz] <;> omega
  simp only [localO,output,LocalRoutine.input,Bool.false_eq_true,ite_false,
    Service.run C k (pack C n p l) _ hs x,PMF.pure_map,unpack,TotalReturn.pair_id C (Service.answer C k (pack C n p l)) (pack C n p l) ha hs]

end Foundations.CSM.LogStep
