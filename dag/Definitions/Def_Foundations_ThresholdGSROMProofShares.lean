import Definitions.Def_Foundations_ROMProofQueryGame
import Definitions.Def_Foundations_ThresholdElGamalFull

/-! # Simulated decryption-share proofs for threshold GS (Theorem 22.9)
A noninteractive share proves equality of discrete logarithms for the server's public
commitment and decryption share. In the simulated world, the ordinary strong decryption
response and the corrupted shares suffice to reconstruct the statements and simulate all
proofs. The equality retains the full private state across repeated server queries. -/
namespace Foundations.ThresholdGSROMProofShares
open SigabaNeo ROM ROMProofQueryGame ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

def encodeTriple (code : G ↪ Word) : G × G × G ↪ Word where
  toFun z := encodeTuple [code z.1,code z.2.1,code z.2.2]
  inj' := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ eq
    have h := encodeTuple_injective eq
    simpa [code.injective.eq_iff] using h

def relation (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G) :
    SigmaProtocol.Relation where
  X := ZMod q
  Y := G × G × G
  encX := exp
  encY := encodeTriple code
  rel k z := z.1 = power g k ∧ z.2.2 = power z.2.1 k
  desc := desc

def statement (g v : G) (k : ZMod q) := (power g k,v,power v k)

theorem share_request {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g v : G) (k : ZMod q) (gen : Word → Word → StateT σ PMF Word) :
    proofPort (relation desc exp code g) gen
      (encodeTuple [exp k,encodeTriple code (statement g v k)]) =
      gen (exp k) (encodeTriple code (statement g v k)) :=
  valid_call (relation desc exp code g) gen k (statement g v k) ⟨rfl,rfl⟩

noncomputable def reports (sim : Simulator) (pw : Word) (code : G ↪ Word) (v : G)
    (commit share : Fin N → G) (request : List (Fin N)) : StateT Word PMF (List (G × Word)) :=
  request.mapM fun i => do
    let proof ← Simulator.step sim.proof pw (encodeTriple code (commit i,v,share i))
    pure (share i,proof)

noncomputable def reduction (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (sim : Simulator) (pw : Word) (code : G ↪ Word) (g pk v strong : G) (corrupt : L → ZMod q)
    (is : List (Fin N)) :=
  reports sim pw code v (publicShares p L g pk corrupt) (publicShares p L v strong corrupt) is

theorem simulated_reports (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (sim : Simulator) (pw : Word) (code : G ↪ Word)
    (g v : G) (hg : g^q=1) (hv : v^q=1) (a : ZMod q) (r : Shamir.Randomness p) (is : List (Fin N)) :
    reduction p L sim pw code g (power g a) v (power v a) (fun j => Shamir.share p r a j) is =
    reports sim pw code v (fun i => power g (Shamir.share p r a i))
      (fun i => power v (Shamir.share p r a i)) is := by
  unfold reduction
  rw [funext (publicShares_real p L hL g hg a r),funext (publicShares_real p L hL v hv a r)]

/-- A submitted decryption request has already passed the ciphertext and associated-data
checks in the calling game. The other port serves public hash requests through the
same simulator state. The client can choose its next request after seeing both replies. -/
noncomputable def shareHost (sim : Simulator) (pw : Word) (code : G ↪ Word)
    (parse : Word → Option (G × List (Fin N))) (commit : Fin N → G)
    (share : G → Fin N → G) (query : Fin 2 × Word) : StateT Word PMF Word := do
  if query.1=0 then
    match parse query.2 with
    | none => pure []
    | some (v,is) =>
      let rs ← reports sim pw code v commit (share v) is
      pure (encodeTuple (rs.map fun z => encodeTuple [code z.1,z.2]))
  else Simulator.step sim.oracle pw query.2

theorem adaptive_reports (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (sim : Simulator) (pw : Word) (code : G ↪ Word)
    (parse : Word → Option (G × List (Fin N))) (g : G) (order : ∀ v : G, v^q=1)
    (a : ZMod q) (r : Shamir.Randomness p) (A : Machine 2) (input st : Word) :
    A.runWith (shareHost sim pw code parse
      (publicShares p L g (power g a) (fun j => Shamir.share p r a j))
      (fun v => publicShares p L v (power v a) (fun j => Shamir.share p r a j))) input st =
    A.runWith (shareHost sim pw code parse (fun i => power g (Shamir.share p r a i))
      (fun v i => power v (Shamir.share p r a i))) input st := by
  have shares (v : G) := funext (publicShares_real p L hL v (order v) a r)
  rw [shares g,funext shares]

end Foundations.ThresholdGSROMProofShares
