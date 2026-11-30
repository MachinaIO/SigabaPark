import Definitions.Def_Foundations_CramerShoup_RedAEChannels

/-! # Projection of the installed AE query machine onto the hybrid game -/
namespace Foundations.CSM.AEGame
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace QueryState CramerShoup AETrace AEChannels
variable (C : Comp)

theorem wrap_eq (t : ℕ) (p : Seed) (v : Valid C true t p) (cs : Hist) :
    ForwardHistory.wrapped (state C p cs) = wrap C p := by
  funext a; unfold ForwardHistory.wrapped wrap
  rw [show (state C p cs).tag = tag C p from tag_eq C true t p _ v]; rfl

theorem hist_eq (t : ℕ) (p : Seed) (v : Valid C true t p) (cs : Hist) (hc : good C cs) :
    EncHistory.history (state C p cs) = cs.map (wrap C p) :=
  (AETrace.history C t p v cs hc).trans (congrArg (fun f => List.map f cs) (wrap_eq C t p v cs))

theorem step (b : Bool) (k : Word) (t : ℕ) (p : Seed) (v : Valid C true t p) (hk : k.length ≤ Sz C)
    (q : Fin 2 × Word) (cs : Hist) (hc : good C cs) :
    (oracle C p b k q cs).map (fun z => (z.1,forget C p z.2)) =
    hybO C b (C.P.elt p.β) (C.P.elt p.γ) (tag C p) k (dqL C p.α p.r p.β p.γ) (fun _ => False)
      q (forget C p cs) := by
  rcases q with ⟨op,q⟩
  let x := LogOracle.clip C q
  let l := log C p cs
  let s := state C p cs
  let dq := dqL C p.α p.r p.β p.γ
  have hh : EncHistory.history s = cs.map (wrap C p) := hist_eq C t p v cs hc
  have he : hist l = cs.map (wrap C p) := (SeedTrace.history C true p l).symm.trans hh
  have ht : s.tag = tag C p := tag_eq C true t p l v
  have clipper := clipped_game_query C b (C.P.elt p.β) (C.P.elt p.γ) (tag C p) k dq
    (length_elt ..) (length_elt ..) (length_elt ..) (DecHistory.drop C true p.α p.β p.γ p.r v.group)
    op q (cs.map (wrap C p)) false (he ▸ hrange C l (AETrace.fits C p cs hc))
  change _ = hybO C b _ _ _ k dq (fun _ => False) (op,q) (cs.map (wrap C p),false)
  rw [← clipper]
  fin_cases op
  · have e := ForwardHistory.law C v.dom s b false k x dq (fun _ => False) cs (AETrace.history C t p v cs hc)
    rw [hh,ht] at e
    apply Eq.trans _ e
    change ((enc C p b k x cs).map _) = _
    simp only [enc,PMF.map_comp,Function.comp_def]
    apply Cslib.Probability.PMF.map_congr_on_support; intro z hz
    have hc' := host_good C b k 0 x cs hc z hz
    have eq := update C p b k x cs t v z hz
    change ((updated C s x z.1).1,z.2.map (wrap C p),false) =
      ((updated C s x z.1).1,EncHistory.history (updated C s x z.1).2,false)
    rw [eq,hist_eq C t p v z.2 hc']
  · let pk := {p with k := k}
    have vk : Valid C true t pk := ⟨v.group,v.alpha,v.sampled,hk,v.dom⟩
    let sk := state C pk cs
    have e := DecHistory.law_eq C true sk t p.α p.β p.γ p.r (setup C true t pk l vk (AETrace.fits C p cs hc)) x
    change ((dq x).bind (LocalDecrypt.law C (LocalDecrypt.gate C s x) {s with key := k} x)).map
      (fun a => (a,EncHistory.history s,false)) = hybO C false s.v s.w s.tag k dq (fun _ => False)
        (PKE.decOp,x) (EncHistory.history s,false) at e
    rw [ht,hh] at e
    apply Eq.trans _ (e.trans ?_)
    · change (dec C p b k x cs).map _ = _
      simp only [dec,PMF.map_bind,PMF.map_comp,Function.comp_def]
      apply congrArg; funext d
      have r := AEDecLaw.reply C b k s x d cs v.dom (AETrace.history C t p v cs hc)
      have a := congrArg (PMF.map (fun z : Word × Hist => (z.1,forget C p z.2))) r
      simpa only [PMF.map_comp,Function.comp_def,forget,ht,host,s] using a
    · simp [hybO,PKE.decOp,PKE.encOp,x,LogOracle.clip]; rfl

theorem projected (b : Bool) (k : Word) (t : ℕ) (p : Seed) (v : Valid C true t p) (hk : k.length ≤ Sz C)
    (A : Machine 2) :
    (A.runWith (actual C b k t) (view C p) (repr C p [])).map Prod.fst =
      (CramerShoup.run C b A p.α p.r p.β p.γ k (dqL C p.α p.r p.β p.γ) (badNone p.α p.r p.β p.γ)).map Prod.fst := by
  let P := A.machine.runOracle A.time (view C p)
  have hg : good C [] := by simp [good]
  have hp := ProbOracleComp.runWith_map_state_of_invariant _ _ (repr C p) (good C) (preserve C p b k)
    (physical C p b k t v) P [] hg
  have hs := ProbOracleComp.runWith_map_state_of_invariant _ _ (forget C p) (good C) (preserve C p b k)
    (step C b k t p v hk) P [] hg
  change (A.runWith (oracle C p b k) (view C p) []).map _ = A.runWith (actual C b k t) _ _ at hp
  change (A.runWith (oracle C p b k) (view C p) []).map _ = CramerShoup.run C b A _ _ _ _ _ _ _ at hs
  rw [show badNone p.α p.r p.β p.γ = (fun _ => False) from rfl,← hp,← hs,PMF.map_comp,PMF.map_comp]; rfl

end Foundations.CSM.AEGame
