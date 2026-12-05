import Definitions.Def_Foundations_CramerShoup_RedWitnessRoute

/-! # Using the sampled line exponent in the local decryption call -/
namespace Foundations.CSM.LineCall
open SigabaNeo.Lattices.Algo SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState PacketWeight
variable (C : CramerShoup.Comp)

def clipRoute : Move (Nb C) := Move.takeWord 1 0 (by decide) (ciphertextBound C+1) (by unfold ciphertextBound Nb Sz; omega)
noncomputable def clip := (clipRoute C).machine C

theorem bounded_clip : Bounded (fun C _ => clip C) := by
  apply bounded_route; intro C; change 2 ≤ 1000; decide

theorem clip_run (q : Word) (hq : q.length < Nb C) :
    (clip C).run q = PMF.pure (q.take (ciphertextBound C+1)) := by
  rw [clip,Move.run_machine _ _ _ (by unfold nn; omega)]
  · simp [clipRoute,Move.takeWord,inputStore]
  · trivial

def code : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 0 3,fieldAt 6 0 4,fieldAt 7 0 5,
   .get 8 7 (dropFields 3),fieldAt 9 8 1,fieldAt 10 8 0,fieldAt 11 10 2,
   fieldAt 12 11 0,fieldAt 13 11 1,fieldAt 14 11 2,fieldAt 15 11 3,fieldAt 16 11 4,fieldAt 17 11 5,fieldAt 18 11 6,
   .tuple 19 [12,13,14,15,16,17,18],.tuple 20 [9,19,5,4,3],.tuple 21 [7,6],.tuple 1 [20,21]]

def evalWord (n : ℕ) (x : Word) :=
  let atF := fun i => Access.get n i x
  let seed := follow n (dropFields 3) (atF 5)
  let ctx := Access.get n 2 (Access.get n 0 seed)
  Access.pack n [Access.pack n [Access.get n 1 seed,SecretCall.recover n ctx,atF 3,atF 1,atF 0],Access.pack n [atF 5,atF 4]]

theorem execute (n : ℕ) (x : Word) : eval n code (inputStore 0 x) 1 = evalWord n x := rfl

theorem prep (s : Data) (r : CramerShoup.Rest) (a d k t q : Word)
    (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s)
    (hI : (encodeTuple [a,d,k,t,q,packet true s]).length ≤ nn C)
    (hA : (encodeTuple [s.line,st C r,t,d,a]).length ≤ nn C) (hx : (encodeTuple [packet true s,q]).length ≤ nn C) :
    let p := packet true s
    (machine C code).run (encodeTuple [a,d,k,t,q,p]) =
      PMF.pure (encodeTuple [encodeTuple [s.line,st C r,t,d,a],encodeTuple [p,q]]) := by
  intro p
  let xs := [a,d,k,t,q,p]
  have h : (encodeTuple xs).length ≤ nn C := hI
  have hmem := fun y hy => (Access.member_length xs y hy).le.trans h
  have hp : p.length ≤ nn C := hmem p (by simp [xs])
  rw [PacketCode.run _ _ _ (by change (encodeTuple xs).length ≤ 4*nn C+4; omega),execute]; dsimp only [evalWord]
  rw [Access.at_tuple xs 0 (by change 0 < 6; decide) h,Access.at_tuple xs 1 (by change 1 < 6; decide) h,
    Access.at_tuple xs 3 (by change 3 < 6; decide) h,Access.at_tuple xs 4 (by change 4 < 6; decide) h,
    Access.at_tuple xs 5 (by change 5 < 6; decide) h]
  dsimp only [xs,List.getElem_cons_zero,List.getElem_cons_succ]
  rw [Access.rest _ true s hp]
  have ht := Access.seed_size C true s hs
  have hseed : (seed true s).length ≤ nn C := by unfold nn Nb; omega
  have hbody : (QueryState.body true s).length ≤ nn C := by unfold nn Nb; omega
  simp only [seed,ite_true]
  rw [Access.at_tuple [QueryState.body true s,s.line,s.key] 0 (by change 0 < 3; decide) hseed,
    Access.at_tuple [QueryState.body true s,s.line,s.key] 1 (by change 1 < 3; decide) hseed]
  change PMF.pure (Access.pack _ [Access.pack _ [s.line,SecretCall.recover _ (Access.get _ 2 (QueryState.body true s)),t,d,a],Access.pack _ [p,q]]) = _
  simp only [QueryState.body,ite_true]
  rw [Access.at_tuple [s.arg,s.pk,s.ctx,s.v,s.w,s.tag] 2 (by change 2 < 6; decide) hbody]
  change PMF.pure (Access.pack _ [Access.pack _ [s.line,SecretCall.recover _ s.ctx,t,d,a],Access.pack _ [p,q]]) = _
  have hctx : (redContext C r s.v s.w).length ≤ nn C := by rw [← hc]; unfold QueryState.Fits mass at hs; unfold nn Nb; omega
  rw [hc,SecretCall.key C r s.v s.w hctx]
  rw [Access.pack_eq (xs := [s.line,CSM.st C r,t,d,a]) (fun y hy => (Access.member_length _ y hy).le.trans hA),
    Access.pack_eq (xs := [p,q]) (fun y hy => (Access.member_length _ y hy).le.trans hx)]
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl <;> assumption

noncomputable def call := (HashState.call C true).andThenLin ((machine C WitnessRoute.pad).andThenLin
    ((Carry.onFirst (clip C) (nn C)).andThenLin ((machine C code).andThenLin (Carry.onFirst (localDecM C) (nn C)))))

theorem bounded : Bounded (fun C _ => call C) := by
  have hb : Bounded (fun C _ => machine C code) := by
    apply boundedCode _ 6000; intro C; unfold code; packet_budget
  have h := (HashState.bounded true).seq (WitnessRoute.bounded_pad.seq ((bounded_carry bounded_clip).seq
    (hb.seq (bounded_carry bounded_localDecM))))
  unfold call; exact h

theorem run (s : Data) (t α β γ : ℕ) (r : CramerShoup.Rest) (valid : C.P.Valid) (ha : α < C.P.q)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) (q : Word)
    (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (h₁ : s.v = C.P.elt β) (h₂ : s.w = C.P.elt γ) (h₃ : s.line = ex C α) :
    let x := encodeTuple [packet true s,q]
    (call C).run x = (CramerShoup.dqL C α r β γ q).map fun z => encodeTuple [encodeTuple [z],x] := by
  intro x
  let p := packet true s
  let k := r.s
  let tar := HashState.target s
  let dig := CramerShoup.dig C k tar
  let a := q.take (ciphertextBound C+1)
  let arg := encodeTuple [s.line,CSM.st C r,tar,dig,a]
  have hk := (rest_bounds C valid t hr).1
  have he : tar = encodeTuple [C.P.elt β,C.P.elt γ] := by simp [tar,HashState.target,h₁,h₂]
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have ht : tar.length ≤ 6*Sz C := by simp [he,encodeTuple_cons,encodeTuple_nil,length_elt,Sz]; omega
  have hd := digest_length C k s.v s.w
  change dig.length ≤ Th C at hd
  have ha' : a.length ≤ ciphertextBound C+1 := List.length_take_le .. 
  have hsk : (CSM.st C r).length ≤ 128*Sz C := by
    have hctx : s.ctx.length ≤ 128*Sz C := by unfold QueryState.Fits mass at hs; omega
    rw [hc,redContext,List.length_append] at hctx; omega
  have hl := QueryState.size C true s hs
  change p.length ≤ 600*Sz C at hl
  have hbudget : (ciphertextBound C+1) + Th C + k.length + s.line.length ≤ 12*Sz C := by
    simp [k,hk,h₃,ex,length_toBits,W,DHM.DHImpl.W,ciphertextBound,Sz]; omega
  have hI : (encodeTuple [dig,k,tar,q,p]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hJ : (encodeTuple [q,dig,k,tar,q,p]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hK : (encodeTuple [a,dig,k,tar,q,p]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have harg : arg.length ≤ 400*Sz C := by simp [arg,encodeTuple_cons,encodeTuple_nil]; omega
  have hx : x.length ≤ nn C := by change (encodeTuple [p,q]).length ≤ nn C; simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hi : (encodeTuple [arg,x]).length ≤ nn C := by
    change (encodeTuple [arg,encodeTuple [p,q]]).length ≤ nn C
    simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hclip : (Carry.onFirst (clip C) (nn C)).run (encodeTuple [q,dig,k,tar,q,p]) =
      PMF.pure (encodeTuple [a,dig,k,tar,q,p]) := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using hJ),clip_run C q hq,PMF.pure_map]; rfl
  have dec : (localDecM C).run arg = (CramerShoup.dqL C α r β γ q).map (fun z => encodeTuple [z]) := by
    simpa only [arg,h₃,he,dig,k,a] using run_localDecM_clipped C valid t α β γ ha r hr q
  have carry : (Carry.onFirst (localDecM C) (nn C)).run (encodeTuple [arg,x]) =
      (CramerShoup.dqL C α r β γ q).map (fun z => encodeTuple [encodeTuple [z],x]) := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using hi),dec,PMF.map_comp]; rfl
  rw [call,pureStage (HashState.run C true s r q hc hs hq hk (by rw [h₁,length_elt]) (by rw [h₂,length_elt])),
    pureStage (WitnessRoute.pad_run C dig k tar q p hI),pureStage hclip,
    pureStage (prep C s r a dig k tar q hc hs hK (by change arg.length ≤ nn C; unfold nn Nb; omega) hx)]
  exact carry

end Foundations.CSM.LineCall
