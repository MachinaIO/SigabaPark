import Definitions.Def_Foundations_OneAssociatedCCA
import Definitions.Def_Foundations_LinearSigma_Plumbing
import Definitions.Def_Foundations_RevocationTreeCipherCall

/-! Theorem 9.5. Compile the admitted challenge branch with native encryption
and one-time MAC machines. Return both the ciphertext and the exact replay
record consumed by subsequent decryption queries. -/
namespace Foundations.OneAssociatedSealTape
open SigabaNeo Tape Tape.Prog Cslib Turing CSM TDFExchange
open OneAssociatedGame (W Params)
open LinearSigma.Generic (stage stage_run charge cost_stage)
open RevocationTree.Call (single singleCost single_cost)

def encArgs (B : ℕ) (pw k : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 5 pw).seq <|
  (Move.literal 6 k).seq <|
  (Move.write 7 5 (by decide)).seq <|
  (Move.write 7 6 (by decide)).seq <|
  (Move.write 7 3 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 4 (by decide))
theorem encArgsLaw (B : ℕ) (pw k m d : W) (hpw : pw.length≤B) (hk : k.length≤B) (hm : m.length≤B) (hd : d.length≤B) :
    (router (encArgs B pw k).block).run (encodeTuple [m,d])=PMF.pure (encodeTuple [encodeTuple [pw,k,m],d]) := by
  rw [run_move]
  · simp [encArgs,Move.seq,Move.write,Move.read,Move.copy,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [encArgs,Move.seq,Move.write,Move.read,Move.copy,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def signArgs (B : ℕ) (pw k : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 5 3).seq <|
  (Move.copy 6 4).seq <|
  (Move.write 7 5 (by decide)).seq <|
  (Move.write 7 6 (by decide)).seq <|
  (Move.literal 5 pw).seq <|
  (Move.literal 6 k).seq <|
  (Move.write 8 5 (by decide)).seq <|
  (Move.write 8 6 (by decide)).seq <|
  (Move.write 8 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 4 (by decide))
theorem signArgsLaw (B : ℕ) (pw k c d : W) (hpw : pw.length≤B) (hk : k.length≤B) (hc : c.length≤B) (hd : d.length≤B) :
    (router (signArgs B pw k).block).run (encodeTuple [c,d])=PMF.pure (encodeTuple [encodeTuple [pw,k,encodeTuple [c,d]],c,d]) := by
  rw [run_move]
  · simp [signArgs,Move.seq,Move.write,Move.read,Move.copy,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [signArgs,Move.seq,Move.write,Move.read,Move.copy,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def finish (B : ℕ)  : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 6 4 (by decide)).seq <|
  (Move.write 6 3 (by decide)).seq <|
  (Move.copy 7 6).seq <|
  (Move.write 8 7 (by decide)).seq <|
  (Move.write 8 5 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 8 (by decide))
theorem finishLaw (B : ℕ) (t c d : W) (ht : t.length≤B) (hc : c.length≤B) (hd : d.length≤B) :
    (router (finish B ).block).run (encodeTuple [t,c,d])=PMF.pure (encodeTuple [encodeTuple [c,t],encodeTuple [encodeTuple [c,t],d]]) := by
  rw [run_move]
  · simp [finish,Move.seq,Move.write,Move.read,Move.copy,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [finish,Move.seq,Move.write,Move.read,Move.copy,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def reply (c t d : W) := encodeTuple [encodeTuple [c,t],encodeTuple [encodeTuple [c,t],d]]

noncomputable def signer (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :=
  stage B (signArgs B (MAC.paramsWord p) k) (single (I.machine MAC.Alg.sign)) (router (finish B).block)

theorem sign_law (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k c d : W)
    (hp : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hc : c.length≤B) (hd : d.length≤B)
    (ht : (I.machine MAC.Alg.sign).time≤B) :
    (signer B p I k).run (encodeTuple [c,d])=(MAC.sign p I k (encodeTuple [c,d])).map (fun t => reply c t d) := by
  let arg := encodeTuple [MAC.paramsWord p,k,encodeTuple [c,d]]
  have hsign : (single (I.machine MAC.Alg.sign)).run arg=MAC.sign p I k (encodeTuple [c,d]) := by
    rw [RevocationTree.Call.single_run,MAC.sign,Glue.out1_eq_map _ _ rfl]
  rw [← PMF.bind_pure_comp]
  apply stage_run _ _ _ _ _ arg [c,d] _ _ (signArgsLaw B _ _ _ _ hp hk hc hd) hsign
  · simp [arg,GGM.length_encodeTuple',cap];omega
  · intro t H
    rw [← hsign,RevocationTree.Call.single_run] at H
    obtain ⟨raw,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp H
    exact finishLaw B _ c d ((ElGamalM.length_dec1_le _).trans ((ElGamalM.length_le_time_of_mem _ _ _ hr).trans ht)) hc hd

noncomputable def machine (B : ℕ) (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (ke km : W) :=
  stage B (encArgs B (Cipher.paramsWord p.cipher) ke) (single (E.machine Cipher.Alg.enc)) (signer B p.mac M km)

theorem law (B : ℕ) (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (ke km m d : W)
    (hp : (Cipher.paramsWord p.cipher).length≤B) (hm : (MAC.paramsWord p.mac).length≤B)
    (he : ke.length≤B) (hk : km.length≤B) (hmsg : m.length≤B) (hd : d.length≤B)
    (hc : (E.machine Cipher.Alg.enc).time≤B) (ht : (M.machine MAC.Alg.sign).time≤B) :
    (machine B p E M ke km).run (encodeTuple [m,d]) =
      (OneAssociatedGame.encrypt p E M (ke,km) m d).map (fun w => encodeTuple [w,encodeTuple [w,d]]) := by
  let arg := encodeTuple [Cipher.paramsWord p.cipher,ke,m]
  have henc := RevocationTree.Call.encrypt_run p.cipher E ke m
  simp only [OneAssociatedGame.encrypt,PMF.map_bind,PMF.map_comp]
  apply stage_run _ _ _ _ _ arg [d] _ _ (encArgsLaw B _ _ _ _ hp he hmsg hd) henc
  · simp [arg,GGM.length_encodeTuple',cap];omega
  · intro c H
    rw [← henc,RevocationTree.Call.single_run] at H
    obtain ⟨raw,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp H
    exact sign_law B p.mac M km _ d hm hk ((ElGamalM.length_dec1_le _).trans ((ElGamalM.length_le_time_of_mem _ _ _ hr).trans hc)) hd ht

def signBudget (B signCost : ℕ) := charge B (singleCost signCost)*(routeK*(B+1)^4)
def budget (B encCost signCost : ℕ) := charge B (singleCost encCost)*signBudget B signCost

theorem sign_cost (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :
    (signer B p I k).cost ≤ signBudget B (I.machine MAC.Alg.sign).cost := by
  apply (cost_stage B _ _ _ _ (by exact of_decide_eq_true rfl) (single_cost _)).trans
  exact Nat.mul_le_mul_left _ (cost_router _ (by exact of_decide_eq_true rfl))

theorem cost (B : ℕ) (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (ke km : W) :
    (machine B p E M ke km).cost ≤ budget B (E.machine Cipher.Alg.enc).cost (M.machine MAC.Alg.sign).cost := by
  apply (cost_stage B _ _ _ _ (by exact of_decide_eq_true rfl) (single_cost _)).trans
  exact Nat.mul_le_mul_left _ (sign_cost ..)

end Foundations.OneAssociatedSealTape
