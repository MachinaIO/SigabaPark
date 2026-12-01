import Definitions.Def_Foundations_IDPrivateProjection
import Definitions.Def_Foundations_IDPrivatePort
import Definitions.Def_Foundations_IDGeneratedSessions
/-! # Tape capacities for private verifier states and honest replies
Each live row is charged at the first verifier's clock. The whole request and
the continuation packet fit even when all sessions are pending simultaneously. -/
namespace Foundations.IDPrivateCapacity
open SigabaNeo Cslib IDHostCircuit IDPrivateProjection IDPrivateRouter IDPrivatePort
def bounded (N : ℕ) (s : ID.GameState) :=
  ∀ v b, some (v,b)∈s.verifiers → v.length≤N
theorem row (N : ℕ) (s : ID.GameState) (h : bounded N s) :
    register s=[] ∨ register s=IDPrivateBank.retired ∨ ∃ v : W,v.length≤N ∧ register s=IDPrivateBank.live v := by
  cases e : s.verifiers with
  | nil => simp [register,e]
  | cons a as =>
    cases a with
    | none => simp [register,e]
    | some a => exact Or.inr (Or.inr ⟨a.1,h a.1 a.2 (by simp [e]),by simp [register,e]⟩)
def budget (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) (r : ℕ) :=
  32*((ID.paramsWord p).length+(I.machine ID.Alg.gen).time+A.time+
    r*(2*(2*(I.machine ID.Alg.verify1).time+4)+1)+IDHonestReply.limit I+1)
def job (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) {r : ℕ} (j : Fin r) : Job :=
  ⟨budget p I A r,r,j,ID.paramsWord p⟩
theorem bank {r : ℕ} (N : ℕ) (s : IDRepeatedHost.Store r) (bs : ∀ j,bounded N (s j)) :
    (encodeTuple (encode s)).length≤r*(2*(2*N+4)+1) := by
  have all : ∀ w∈encode s,w=[] ∨ w=IDPrivateBank.retired ∨ ∃ v : W,v.length≤N ∧ w=IDPrivateBank.live v := by
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact row N (s j) (bs j)
  simpa [encode] using IDPrivateBank.width (encode s) N all
theorem fits (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) {r : ℕ} (j : Fin r) (vk q w : W)
    (phase : Bool) (s : IDRepeatedHost.Store r) (key : vk.length≤(I.machine ID.Alg.gen).time)
    (hs : ∀ j,bounded (I.machine ID.Alg.verify1).time (s j)) (hq : q.length≤A.time) (hw : w.length≤IDHonestReply.limit I) :
    (IDRelayGame.input p vk).length ≤ (job p I A j).N ∧
    (encodeTuple [q,state vk phase (encode s)]).length ≤ (job p I A j).N ∧
    (packed vk q w phase (encode s)).length ≤ (job p I A j).N := by
  have h := bank _ s hs
  simp only [job,budget,packed,state,IDRelayGame.input,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil] at *
  omega
end Foundations.IDPrivateCapacity
