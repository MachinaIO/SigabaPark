import Definitions.Def_Foundations_DH_Machines

/-! # The group-response machine shared by OPRF1 and OPRF2 (§11.6.3)
On validated subgroup elements, the sender evaluates modular exponentiation on
the actual DH bit representation. The theorem quantifies over all keys below
the subgroup order, including keys outside a particular dyadic sampler's support. -/
namespace Foundations.OPRFDHSenderTape
open SigabaNeo Cslib DLog DHM DHM.DHImpl SigabaNeo.Tape

noncomputable def sender (P : ZpParams) := alice2M P ⟨0,0⟩ 0

theorem respond (P : ZpParams) (valid : P.Valid) (k v : ℕ) (hk : k<P.q) :
    (sender P).run (encodeTuple [KeyExchange.paramsWord ⟨0,0⟩,st P k,P.elt v]) =
      PMF.pure (encodeTuple [P.elt (k*v%P.q)]) := by
  let p : KeyExchange.Params := ⟨0,0⟩
  change (alice2M P p 0).run _ = _
  have hf := valid_facts valid
  rw [alice2M,run_mach (shape_A2 P p 0) _ (by
    rw [length_input]
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame,DH.length_elt,length_st,nIn]
    dsimp [p] at *; omega),BitString.uniformList_zero,PMF.pure_map,out_A2 p valid hk v]

theorem cost (P : ZpParams) : (sender P).cost ≤ costC*(P.width+1)^4 := by
  let p : KeyExchange.Params := ⟨0,0⟩
  have h := cost_le (P:=P) p 0
  unfold KeyExchange.cost at h
  change (alice2M P p 0).time + (alice2M P p 0).descLen ≤ _
  have e : (impl P p 0).machine KeyExchange.Alg.alice2 = alice2M P p 0 := rfl
  rw [e] at h
  dsimp only [p] at h ⊢
  simp only [Nat.add_zero] at h
  omega

end Foundations.OPRFDHSenderTape
