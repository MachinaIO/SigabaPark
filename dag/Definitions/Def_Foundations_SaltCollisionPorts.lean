import Definitions.Def_Foundations_SaltedChosenSigner
import Definitions.Def_Foundations_SaltedWireStep
import Definitions.Def_Foundations_NonceRouteExchange
import Definitions.Def_Foundations_NonceRouteWorkspace

/-! # Tape ports for a fixed-slot salted collision adversary

The request wraps a private continuation around the unmodified target message.
The answer consumes both a local random word and the external reply, selects
the prescribed salt, calls the native signer, and preserves the remaining schedule. -/
namespace Foundations.SaltCollisionPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM TDFExchange SaltedTargetRelay
open LinearSigma.Generic (stage stage_run charge cost_stage)

def bundle (B : ℕ)  : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 8 4 (by decide)).seq <|
  (Move.write 8 5 (by decide)).seq <|
  (Move.write 8 6 (by decide)).seq <|
  (Move.write 8 7 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 8 (by decide))

theorem bundleLaw (B : ℕ) (q t o u m : W) (hq : q.length≤B) (ht : t.length≤B) (ho : o.length≤B) (hu : u.length≤B) (hm : m.length≤B) :
    (router (bundle B ).block).run (encodeTuple [q,t,o,u,m])=PMF.pure (encodeTuple [q,encodeTuple [t,o,u,m]]) := by
  rw [run_move]
  · simp [bundle,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [bundle,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

def prepare (B : ℕ) (sk : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 4 (by decide) (by decide) (by decide)).seq <|
  (Move.choose 6 (Move.copy 10 5) (Move.copy 10 3)).seq <|
  (Move.literal 11 sk).seq <|
  (Move.write 12 9 (by decide)).seq <|
  (Move.write 12 10 (by decide)).seq <|
  (Move.write 12 11 (by decide)).seq <|
  (Move.write 1 12 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 8 (by decide))

theorem prepareLaw (B : ℕ) (sk r a t o u m : W) (hsk : sk.length≤B) (hr : r.length≤B) (ha : a.length≤B) (ht : t.length≤B) (ho : o.length≤B) (hu : u.length≤B) (hm : m.length≤B) :
    (router (prepare B sk).block).run (encodeTuple [r,encodeTuple [a,t,o,u,m]])=PMF.pure (encodeTuple [encodeTuple [m,if hd t then a else r,sk],o,u]) := by
  rw [run_move]
  · cases hflag : hd t <;> simp [prepare,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap,hflag]
  · simp [GGM.length_encodeTuple',cap];omega
  · cases hflag : hd t <;> simp [prepare,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap,hflag] <;> omega

def emit (B : ℕ)  : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.choose 4 (Move.copy 6 3) (Move.clear 6)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 5 (by decide))

theorem emitLaw (B : ℕ) (v o u : W) (hv : v.length≤B) (ho : o.length≤B) (hu : u.length≤B) :
    (router (emit B ).block).run (encodeTuple [v,o,u])=PMF.pure (encodeTuple [if hd o then v else [],u]) := by
  rw [run_move]
  · cases hflag : hd o <;> simp [emit,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap,hflag]
  · simp [GGM.length_encodeTuple',cap];omega
  · cases hflag : hd o <;> simp [emit,Move.seq,Move.write,Move.read,Move.copy,Move.clear,Move.literal,Move.choose,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap,hflag] <;> omega


noncomputable def pre (p : TCRHash.Params) (B : ℕ) :=
  (SaltedCommitTape.machine p B).andThenLin (router (bundle B).block)

def plan (p : TCRHash.Params) (st m : W) :=
  let ok := decide (TCRHash.IsMsg p m)
  let take := ok && st.headD false
  (if take then m else SaltedCommitTape.dummy p,
    encodeTuple [EtMM.flagW take,EtMM.flagW ok,if ok then st.tail else st,m])

theorem preLaw (p : TCRHash.Params) (B : ℕ) (st m : W) (hs : st.length≤B) (hm : m.length≤B)
    (hd : (SaltedCommitTape.dummy p).length≤B) (hb : 1≤B) :
    (pre p B).run (encodeTuple [st,m])=PMF.pure (encodeTuple [(plan p st m).1,(plan p st m).2]) := by
  rw [pre,Machine.run_andThenLin,SaltedCommitTape.law _ _ _ _ hs hm hd,PMF.pure_bind]
  unfold SaltedCommitTape.packet plan
  dsimp only
  split_ifs <;> apply bundleLaw <;> simp_all [EtMM.flagW,List.length_tail] <;> omega

noncomputable def after (b : Signature.Params) (s : Impl Signature.sig) (mode : Bool)
    (B : ℕ) (D : Machine) (sk : W) :=
  stage B (prepare B sk) (SaltedChosenSigner.machine b s mode B D) (router (emit (B+(SaltedChosenSigner.machine b s mode B D).time)).block)

noncomputable def post (b : Signature.Params) (s : Impl Signature.sig) (mode : Bool)
    (B k : ℕ) (D : Machine) (sk : W) :=
  stage (16*(B+1)) (HashBidSalt.beginRoute _) (RevocationTree.Setup.bits k) (after b s mode B D sk)

noncomputable def batch (M : Machine) (k : ℕ) (sk a t o u m : W) : PMF (W × W) :=
  (uniformWord k).bind fun r =>
    (M.run (encodeTuple [m,if hd t then a else r,sk])).map (fun v => (if hd o then v else [],u))

theorem batchBound (M : Machine) (k : ℕ) (sk a t o u m : W) (y : W × W)
    (hy : y∈(batch M k sk a t o u m).support) : y.2=u ∧ y.1.length≤M.time := by
  unfold batch at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨r,_,hv⟩ := hy
  rw [PMF.mem_support_map_iff] at hv
  obtain ⟨v,hv,rfl⟩ := hv
  refine ⟨rfl,?_⟩
  cases h : hd o
  · exact Nat.zero_le _
  · exact MLoop.length_le_time_of_mem_run M _ v hv

noncomputable def answer (b : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (B k : ℕ)
    (D : Machine) (sk a t o u m : W) :=
  batch (SaltedChosenSigner.machine b s mode B D) k sk a t o u m

theorem postLaw (b : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (B k : ℕ)
    (D : Machine) (sk a t o u m : W) (hk : k≤B) (hs : sk.length≤B) (ha : a.length≤B)
    (ht : t.length≤B) (ho : o.length≤B) (hu : u.length≤B) (hm : m.length≤B)
 :
    (post b s mode B k D sk).run (encodeTuple [a,t,o,u,m]) =
      (answer b s mode B k D sk a t o u m).map (fun z => encodeTuple [z.1,z.2]) := by
  unfold post answer batch
  rw [PMF.map_bind]
  apply stage_run _ _ _ _ _ _ [encodeTuple [a,t,o,u,m]] _ _
    (HashBidSalt.begin_run _ _ (by simp [GGM.length_encodeTuple'];omega)) (RevocationTree.Setup.bits_run k)
  · simp [GGM.length_encodeTuple',cap];omega
  · intro r hr
    have hlen := (BitString.length_of_mem_support_uniformList hr).le.trans hk
    rw [PMF.map_comp,← PMF.bind_pure_comp]
    apply stage_run _ _ _ _ _ _ [o,u] _ _ (prepareLaw B sk r a t o u m hs hlen ha ht ho hu hm) rfl
    · cases hf : hd t <;> simp [GGM.length_encodeTuple',cap] <;> omega
    · intro v hv
      apply emitLaw
      · have h := MLoop.length_le_time_of_mem_run _ _ _ hv
        omega
      · omega
      · omega

end Foundations.SaltCollisionPorts
