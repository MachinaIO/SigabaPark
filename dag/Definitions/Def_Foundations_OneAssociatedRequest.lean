import Definitions.Def_Foundations_OneAssociatedSealTape
import Definitions.Def_Foundations_SaltedForwardMachine

/-! Ciphertext generation for the admitted signing exchange of the stopped
one-use MAC reduction. Its native result supplies both the actual MAC query
and the retained ciphertext/associated-data pair. -/
namespace Foundations.OneAssociatedRequest
open SigabaNeo Cslib Tape Tape.Prog CSM TDFExchange
open OneAssociatedGame (W)
open OneAssociatedSealTape (encArgs encArgsLaw)
open LinearSigma.Generic (stage stage_run charge cost_stage)
open RevocationTree.Call (single single_cost)
def duplicate (B : ℕ) : Move (cap B) :=
  (Move.copy 3 0).seq <| (Move.write 1 0 (by decide)).seq (Move.write 1 3 (by decide))
theorem dup (B : ℕ) (c d : W) (hc : c.length≤B) (hd : d.length≤B) :
    (router (duplicate B).block).run (encodeTuple [c,d])=PMF.pure (encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]) := by
  rw [run_move]
  · simp [duplicate,Move.seq,Move.copy,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [duplicate,Move.seq,Move.copy,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,cap] <;> omega

noncomputable def machine (B : ℕ) (p : Cipher.Params) (E : Impl Cipher.sig) (ke : W) :=
  stage B (encArgs B (Cipher.paramsWord p) ke) (single (E.machine Cipher.Alg.enc)) (router (duplicate B).block)
theorem law (B : ℕ) (p : Cipher.Params) (E : Impl Cipher.sig) (ke m d : W)
    (hp : (Cipher.paramsWord p).length≤B) (hk : ke.length≤B) (hm : m.length≤B) (hd : d.length≤B)
    (ht : (E.machine Cipher.Alg.enc).time≤B) :
    (machine B p E ke).run (encodeTuple [m,d])=(Cipher.enc p E ke m).map
      (fun c => encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]) := by
  let arg := encodeTuple [Cipher.paramsWord p,ke,m]
  have enc : (single (E.machine Cipher.Alg.enc)).run arg = Cipher.enc p E ke m := by
    rw [RevocationTree.Call.single_run,Cipher.enc,Glue.out1_eq_map _ _ rfl]
  rw [← PMF.bind_pure_comp]
  apply stage_run _ _ _ _ _ arg [d] _ _ (encArgsLaw B _ _ _ _ hp hk hm hd) enc
  · simp [arg,GGM.length_encodeTuple',cap];omega
  · intro c h
    rw [← enc,RevocationTree.Call.single_run] at h
    obtain ⟨raw,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    exact dup B _ _ ((ElGamalM.length_dec1_le _).trans ((ElGamalM.length_le_time_of_mem _ _ _ hr).trans ht)) hd

noncomputable def budget (B e : ℕ) := charge B (RevocationTree.Call.singleCost e)*(routeK*(B+1)^4)
theorem cost (B : ℕ) (p : Cipher.Params) (E : Impl Cipher.sig) (ke : W) :
    (machine B p E ke).cost≤budget B (E.machine Cipher.Alg.enc).cost := by
  apply (cost_stage B _ _ _ _ (by exact of_decide_eq_true rfl) (single_cost _)).trans
  exact Nat.mul_le_mul_left _ (cost_router (duplicate B).block (by exact of_decide_eq_true rfl))
end Foundations.OneAssociatedRequest
