import Definitions.Def_Foundations_CramerShoup_RedWitnessRoute

/-! # Recording a collision while retaining the query for decryption -/
namespace Foundations.CSM.WitnessChannel
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState
open WitnessRoute
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

noncomputable def body (b : Bool) := (HashState.call C b).andThenLin ((machine C pad).andThenLin
  ((Carry.onFirst (paddedCandidateM C) (nn C)).andThenLin ((machine C group).andThenLin
    ((Carry.onFirst (witnessM C) (nn C)).andThenLin ((machine C install).andThenLin
      ((Packed.wide C (StateUpdate.changeField C true)).andThenLin (machine C swap)))))))

attribute [local irreducible] Machine.andThenLin Machine.cost

theorem bounded (b : Bool) : Bounded (fun C _ => body C b) := by
  have h := (HashState.bounded b).seq (bounded_pad.seq ((bounded_carry bounded_paddedCandidateM).seq
    (WitnessRoute.bounded_group.seq ((bounded_carry bounded_witnessM).seq (bounded_install.seq
      ((StateUpdate.bounded true).seq bounded_swap))))))
  unfold body; exact h

theorem run (b : Bool) (s : Data) (r : CramerShoup.Rest) (q : Word) (hs : QueryState.Fits C s)
    (hc : s.ctx = redContext C r s.v s.w) (hq : q.length < Nb C) (hk : r.s.length = C.pH.keyLen)
    (hv : s.v.length = C.P.width) (hw : s.w.length = C.P.width) (ho : s.witness.length ≤ pairLen C) :
    let z := recordWitness C r.s (HashState.target s) q s.witness
    (body C b).run (encodeTuple [packet b s,q]) =
      PMF.pure (encodeTuple [packet b {s with witness := z},q]) := by
  intro z
  let st := packet b s
  let k := r.s
  let t := HashState.target s
  let d := CramerShoup.dig C k t
  let a := padPair C q
  let st' := packet b {s with witness := z}
  have hl := QueryState.size C b s hs
  change st.length ≤ 600*Sz C at hl
  have hd := digest_length C k s.v s.w
  change d.length ≤ Th C at hd
  have ht : t.length = pairLen C := by simp [t,HashState.target,pairLen,encodeTuple_cons,encodeTuple_nil,hv,hw]; omega
  have ha : a.length = pairLen C := padPair_length C q
  have hz : z.length ≤ pairLen C := by
    dsimp only [z,recordWitness]; split
    · split
      · exact ha.le
      · simp
    · exact ho
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hh : pairLen C ≤ 6*Sz C := by unfold pairLen Sz; omega
  have hh' : Th C ≤ Sz C := by unfold Sz; omega
  have hk' : k.length ≤ Sz C := by change r.s.length ≤ Sz C; rw [hk]; unfold Sz; omega
  have hstate := (Access.seed_size C b s hs).1
  have hs' : st'.length < 1000*Sz C := by
    change (encodeTuple [z,s.view,s.replay] ++ seed b s).length < 1000*Sz C
    unfold QueryState.Fits mass at hs; simp [encodeTuple_cons,encodeTuple_nil]; omega
  have h₁ : (encodeTuple [d,k,t,q,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h₂ : (encodeTuple [q,d,k,t,q,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h₃ : (encodeTuple [a,d,k,t,q,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  let wa := encodeTuple [encodeTuple [k,t,d,a],s.witness]
  have hw₁ : wa.length ≤ 100*Sz C := by simp [wa,encodeTuple_cons,encodeTuple_nil]; omega
  have h₄ : (encodeTuple [wa,q,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h₅ : (encodeTuple [z,q,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h₆ : (encodeTuple [q,z,st]).length ≤ 4*nn C+4 := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h₇ : (encodeTuple [q,st']).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have padCall : (Carry.onFirst (paddedCandidateM C) (nn C)).run (encodeTuple [q,d,k,t,q,st]) =
      PMF.pure (encodeTuple [a,d,k,t,q,st]) := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using h₂),run_paddedCandidateM,PMF.pure_map]; rfl
  have witnessCall : (Carry.onFirst (witnessM C) (nn C)).run (encodeTuple [wa,q,st]) =
      PMF.pure (encodeTuple [z,q,st]) := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using h₄)]
    change PMF.map _ ((witnessM C).run (encodeTuple [encodeTuple [k,t,d,padPair C q],s.witness])) = _
    rw [run_witnessM C k t q s.witness hk ht ho,PMF.pure_map]; rfl
  have hi : (Packed.wide C (StateUpdate.changeField C true)).run (encodeTuple [q,z,st]) = PMF.pure (encodeTuple [q,st']) :=
    StateUpdate.run C true q z s.witness s.view s.replay (seed b s) (by unfold nn; omega)
      (by unfold nn Nb; omega) (by change st.length < nn C; unfold nn Nb; omega)
      (by change st'.length ≤ nn C; unfold nn Nb; omega) h₆
  rw [body,pureStage (HashState.run C b s r q hc hs hq hk hv hw),pureStage (pad_run C d k t q st h₁),
    pureStage padCall,pureStage (group_run C b s a d k t q hs h₃ (by change wa.length ≤ nn C; unfold nn Nb; omega)),
    pureStage witnessCall,pureStage (install_run C z q st h₅),pureStage hi,swap_run C q st' h₇]

end Foundations.CSM.WitnessChannel
