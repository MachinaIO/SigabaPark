import Definitions.Def_Foundations_MerkleLeafCoins
import Definitions.Def_Foundations_HashBidSalt
import Definitions.Def_Foundations_NonceTerminalWire
import Definitions.Def_Foundations_SignatureExchangeDriver

/-! # Raw signing ports for stateless Merkle paths
For each adaptive message, draw the leaf bits, forward the framed message and
leaf to the indexed signer, and return that same leaf together with its reply. -/
namespace Foundations.MerkleLeafPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib CSM TDFExchange SignatureExchangeDriver
open LinearSigma.Generic (stage stage_run charge cost_stage)

noncomputable def first (B n : ℕ) :=
  (NonceTerminalWire.unpackM B).andThenLin (stage B (HashBidSalt.beginRoute B)
    (RevocationTree.Setup.bits n) (router (HashBidSalt.hashRoute B).block))
def fields (q r : W) := (encodeTuple [q,r],r)

theorem firstLaw (B n : ℕ) (q : W) (hn : n≤B) (hq : q.length≤B) :
    (first B n).run (encodeTuple [[],q])=
      ((uniformWord n).map (fields q)).map fun x => encodeTuple [x.1,x.2] := by
  rw [first,Machine.run_andThenLin,NonceTerminalWire.unpack_law B [] q (by simp) hq,PMF.pure_bind,PMF.map_comp,← PMF.bind_pure_comp]
  apply stage_run _ _ _ _ _ _ [q] _ _ (HashBidSalt.begin_run B q hq) (RevocationTree.Setup.bits_run n)
  · simp [encodeTuple_cons,encodeTuple_nil,cap];omega
  · intro r hr
    exact HashBidSalt.hash_run B r q ((BitString.length_of_mem_support_uniformList hr).le.trans hn) hq

def pack (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 4 0 (by decide)).seq <|
  (Move.write 4 3 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq (Move.write 1 5 (by decide))

theorem packLaw (B : ℕ) (a r : W) (ha : a.length≤B) (hr : r.length≤B) :
    (router (pack B).block).run (MultiTapeTM.frame a++r)=PMF.pure (encodeTuple [encodeTuple [r,a],[]]) := by
  rw [run_move]
  · simp [pack,Move.seq,Move.read,Move.write,inputStore,peel_frame,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  · simp [cap];omega
  · simp [pack,Move.seq,Move.read,Move.write,inputStore,peel_frame,cap];omega

def scale (T n R : ℕ) := T+n+R+1
noncomputable def ports (T n R : ℕ) : Ports :=
  let B := scale T n R
  ⟨first B n,router (pack B).block,2*(T+n)+2,R,2*(n+R)+2⟩

noncomputable def laws (T n R : ℕ) : Law (ports T n R) T where
  request q := (uniformWord n).map (fields q)
  reply r a := PMF.pure (encodeTuple [r,a])
  first q hq := firstLaw _ n q (by unfold scale;omega) (by unfold scale;omega)
  saved q hq x hx := by
    obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have len := BitString.length_of_mem_support_uniformList hr
    change (encodeTuple [q,r]).length≤2*(T+n)+2 ∧ r.length≤2*(T+n)+2
    rw [PRFMAC.length_two];omega
  last q hq x hx a ha := by
    obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have len := BitString.length_of_mem_support_uniformList hr
    change a.length≤R at ha
    rw [PMF.pure_map];exact packLaw _ a r (by unfold scale;omega) (by unfold scale;omega)
  output q hq x hx a ha z hz := by
    obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have len := BitString.length_of_mem_support_uniformList hr
    obtain rfl : z=encodeTuple [r,a] := by simpa [fields] using hz
    change a.length≤R at ha
    change _≤2*(n+R)+2;rw [PRFMAC.length_two];omega

def firstCost (B n : ℕ) := 500000*NonceSealTape.glueBudget B*
  (charge B (GGMHM.KM*(3*n+2)^2)*(routeK*(B+1)^4))

theorem firstBound (B n : ℕ) : (first B n).cost≤firstCost B n := by
  have h := cost_stage B _ (HashBidSalt.beginRoute B) (RevocationTree.Setup.bits n)
    (router (HashBidSalt.hashRoute B).block) (by change 10≤100;decide) (RevocationTree.Setup.bits_cost n)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (NonceTerminalWire.unpack_cost _))
    (h.trans (Nat.mul_le_mul_left _ (cost_router _ (by change 37≤100;decide))))

noncomputable def budget (T n R : ℕ) := let B := scale T n R
  SignatureExchangeDriver.budget T (2*(T+n)+2) R (2*(n+R)+2) (firstCost B n) (routeK*(B+1)^4)

theorem cost (A : Machine 1) (n R : ℕ) :
    (machine (ports A.time n R) A).cost≤budget A.time n R*A.cost := by
  apply (SignatureExchangeDriver.cost ..).trans
  apply Nat.mul_le_mul_right
  unfold budget SignatureExchangeDriver.budget
  dsimp only [ports]
  have p := firstBound (scale A.time n R) n
  have s := cost_router (pack (scale A.time n R)).block (by change 28≤100;decide)
  gcongr
end Foundations.MerkleLeafPorts
