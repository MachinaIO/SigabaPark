import Definitions.Def_Foundations_CramerShoup_RedSeedTrace

/-! # The adaptive bounded-memory oracle for a sampled seed -/
namespace Foundations.CSM.LogOracle
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState SeedTrace CramerShoup
variable (C : Comp)

def clip (q : Word) := q.take (inspectCap C+1)
theorem length_clip (q : Word) : (clip C q).length < Nb C :=
  (List.length_take_le ..).trans_lt (by have := inspectCap_le C; omega)

noncomputable def hit (track : Bool) (p : Seed) (q : Word) (l : Log) :=
  if track then recordWitness C p.r.s (encodeTuple [C.P.elt p.β,C.P.elt p.γ]) q l.1 else l.1

theorem hit_length (track : Bool) (p : Seed) (q : Word) (l : Log) (h : SeedTrace.Fits C l) :
    (hit C track p q l).length ≤ pairLen C := by
  dsimp only [hit,recordWitness]; split
  · split
    · split
      · exact (padPair_length C q).le
      · simp
    · exact h.1
  · exact h.1

noncomputable def enc (n b : Bool) (p : Seed) (q : Word) (l : Log) :=
  (LocalEncrypt.law C (data C n p l) b q).map (fun r => (r.1,l.1,r.2.replay))

noncomputable def decLaw (n : Bool) (p : Seed) (l : Log) (q : Word) :=
  let s := data C n p l
  (LocalDecrypt.localLaw C n p.α p.β p.γ p.r q).bind (LocalDecrypt.law C (LocalDecrypt.gate C s q) s q)

noncomputable def oracle (n track b : Bool) (p : Seed) : Fin 2 × Word → StateT Log PMF Word := fun (op,q) l =>
  let x := clip C q
  if op = PKE.encOp then enc C n b p x l
  else (decLaw C n p l x).map fun a => (a,hit C track p x l,l.2)

theorem enc_state (n b : Bool) (p : Seed) (q : Word) (l : Log) (r : Word × Data)
    (hr : r ∈ (LocalEncrypt.law C (data C n p l) b q).support) :
    data C n p (l.1,r.2.replay) = r.2 := by
  unfold LocalEncrypt.law at hr; rw [PMF.mem_support_map_iff] at hr
  obtain ⟨c,_,rfl⟩ := hr
  unfold ReturnEnc.update; split
  · cases n <;> rfl
  · exact (updates C n p l [] _).2.symm

theorem enc_replay (n b : Bool) (t : ℕ) (p : Seed) (q : Word) (l : Log)
    (v : Valid C n t p) (h : SeedTrace.Fits C l) (r : Word × Data)
    (hr : r ∈ (LocalEncrypt.law C (data C n p l) b q).support) : r.2.replay.length ≤ inspectCap C := by
  unfold LocalEncrypt.law at hr; rw [PMF.mem_support_map_iff] at hr
  obtain ⟨c,hc,rfl⟩ := hr; rw [← cipher_raw] at hc
  have hc' := decoded_length _ _ _ hc
  change c.length ≤ Te C at hc'
  have H := setup C n t p l v h
  unfold ReturnEnc.update; split
  · exact (fields C n p l).2.2.2.2.2 ▸ h.2
  · unfold EncArgs.mark; split
    · simp [QueryState.pre,encodeTuple_cons,encodeTuple_nil,H.v,H.w,H.tag,length_elt,inspectCap]; omega
    · simp [inspectCap]; omega

theorem preserve (n track b : Bool) (t : ℕ) (p : Seed) (v : Valid C n t p) (q : Fin 2 × Word)
    (l : Log) (hl : SeedTrace.Fits C l) (a : Word) (l' : Log) (h : (a,l') ∈ (oracle C n track b p q l).support) :
    SeedTrace.Fits C l' := by
  rcases q with ⟨op,x⟩
  dsimp only [oracle] at h; split at h
  · unfold enc at h; rw [PMF.mem_support_map_iff] at h
    obtain ⟨r,hr,eq⟩ := h; cases eq
    exact ⟨hl.1,enc_replay C n b t p _ l v hl r hr⟩
  · rw [PMF.mem_support_map_iff] at h
    obtain ⟨x',_,eq⟩ := h; cases eq
    exact ⟨hit_length C track p _ l hl,hl.2⟩

def forget (l : Log) := (hist l,false)

theorem game_step (n track b : Bool) (t : ℕ) (p : Seed) (v : Valid C n t p)
    (q : Fin 2 × Word) (l : Log) (hl : SeedTrace.Fits C l) :
    let dq := LocalDecrypt.localLaw C n p.α p.β p.γ p.r
    (oracle C n track b p q l).map (fun r => (r.1,forget r.2)) =
      hybO C b (C.P.elt p.β) (C.P.elt p.γ) (SeedTrace.tag C p) p.k dq (fun _ => False) q (forget l) := by
  intro dq
  rcases q with ⟨op,q⟩
  let s := data C n p l
  have H := setup C n t p l v hl
  obtain ⟨hv,hw,hk,_,_,_⟩ := fields C n p l
  have ht := tag_eq C n t p l v
  have hh := SeedTrace.history C n p l
  have htag : (SeedTrace.tag C p).length = C.P.width := length_elt ..
  have clipGame := clipped_game_query C b (C.P.elt p.β) (C.P.elt p.γ) (SeedTrace.tag C p) p.k dq
    (length_elt ..) (length_elt ..) htag (DecHistory.drop C n p.α p.β p.γ p.r v.group)
    op q (hist l) false (hrange C l hl)
  unfold forget; rw [← clipGame]
  by_cases hop : op = PKE.encOp
  · subst op
    have e := EncHistory.law C v.dom s b false (clip C q) dq (fun _ => False)
    change s.v = _ at hv; change s.w = _ at hw; change s.key = _ at hk; change s.tag = _ at ht
    rw [hv,hw,hk,ht,show EncHistory.history s = hist l from hh] at e
    apply Eq.trans _ e
    simp only [oracle,ite_true,enc,PMF.map_comp,Function.comp_def,forget,hist,EncHistory.history,s]
  · have hdec : op = PKE.decOp := by fin_cases op <;> simp [PKE.decOp,PKE.encOp] at *
    subst op
    have e := DecHistory.law_eq C n s t p.α p.β p.γ p.r H (clip C q)
    change s.v = _ at hv; change s.w = _ at hw; change s.key = _ at hk; change s.tag = _ at ht
    rw [hv,hw,hk,ht,show EncHistory.history s = hist l from hh] at e
    apply Eq.trans _ (e.trans ?_)
    · simp only [oracle,hop,ite_false,decLaw,PMF.map_comp,Function.comp_def,forget,hist,s]
    · simp [hybO,PKE.decOp,PKE.encOp,clip,dq]

theorem game_run (n track b : Bool) (t : ℕ) (p : Seed) (v : Valid C n t p) (A : Machine 2) :
    ((A.runWith (oracle C n track b p) (view C p) ([],[])).map (fun r => (r.1,forget r.2))) =
      CramerShoup.run C b A p.α p.r p.β p.γ p.k (LocalDecrypt.localLaw C n p.α p.β p.γ p.r) (fun _ => False) := by
  exact ProbOracleComp.runWith_map_state_of_invariant _ _ forget (SeedTrace.Fits C) (preserve C n track b t p v)
    (game_step C n track b t p v) (A.machine.runOracle A.time (view C p)) ([],[]) (SeedTrace.empty C)

end Foundations.CSM.LogOracle
