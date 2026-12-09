import Definitions.Def_Foundations_AKEOneFlows

/-! # AKE1 partnering from the two public flows
Boneh–Shoup, Theorem 21.1, pp. 890–891. The partner function compares
nonces, certificate identities, and ciphertexts. Certificate signatures and
the responder's signature are omitted from the comparison as prescribed.
-/
namespace Foundations.AKEOnePartner
open SigabaNeo Cslib AKEPartner AKEOneFlows

structure First where
  nonce : W
  cert : Cert
  deriving DecidableEq

structure MatchKey where
  nonce : W
  leftID : W
  cipher : W
  rightID : W
  deriving DecidableEq

def flows (f : First) (r : Reply) : MatchKey :=
  ⟨f.nonce,f.cert.owner.id,r.cipher,r.cert.owner.id⟩

structure Seen where
  sid : ℕ
  key : MatchKey
  deriving DecidableEq

def responder (corrupt : List W) (f : First) : Class :=
  if f.cert.owner.id ∈ corrupt then vulnerable else fresh

def initiator (seen : List Seen) (f : First) (r : Reply) : Class :=
  match seen.find? (fun row => row.key==flows f r) with
  | some row => connected row.sid
  | none => vulnerable

theorem unique_match (seen : List Seen) (f : First) (r : Reply) (sid : ℕ)
    (existsRow : ∃ row∈seen, row.key=flows f r)
    (unique : ∀ row∈seen, row.key=flows f r → row.sid=sid) :
    initiator seen f r=connected sid := by
  cases eq : seen.find? (fun row => row.key==flows f r) with
  | none =>
    obtain ⟨row,mem,h⟩ := existsRow
    have bad := List.find?_eq_none.mp eq row mem
    simp [h] at bad
  | some row =>
    have mem := List.mem_of_find?_eq_some eq
    have h : row.key=flows f r := by simpa using List.find?_some eq
    simp [initiator,eq,unique row mem h]

theorem honest_pair (K : PMF W) (e : Exposure) (rs : List Record) (i j : Finish)
    (f : First) (r : Reply) (seen : List Seen) (now : ℕ) (k : W)
    (leftID : f.cert.owner.id=j.peer) (honest : j.peer∈e.honest) (uncorrupt : j.peer∉e.corrupt)
    (comp : compatible i j=true) (available : linked rs j.sid=false)
    :
    let cls := responder e.corrupt f
    let other := initiator (⟨j.sid,flows f r⟩::seen) f r
    effective K static e rs j now cls=K.map some ∧
    effective K static e (⟨j,cls,some k⟩::rs) i now other=PMF.pure (some k) := by
  dsimp only
  have hcls : responder e.corrupt f=fresh := by simp [responder,leftID,uncorrupt]
  have hother : initiator (⟨j.sid,flows f r⟩::seen) f r=connected j.sid := by simp [initiator]
  rw [hcls,hother]
  refine ⟨fresh_registered K static e rs j now (Or.inl honest),?_⟩
  apply copy_fresh (r:=⟨j,fresh,some k⟩)
  · simp
  · exact comp
  · rfl
  · simpa [linked,fresh,connected] using available

end Foundations.AKEOnePartner
