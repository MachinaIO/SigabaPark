import Definitions.Def_Foundations_MerklePrefixDistinguisher
import Definitions.Def_Foundations_MerkleCertificateBatch
import Definitions.Def_Foundations_MerkleLeafPorts

/-! # Adaptive stateless Merkle signing with a host PRF
For every signing request, the driver draws a fresh path, requests the proper-prefix
PRF outputs and retains both the message and the path for local certification. -/
namespace Foundations.MerkleRandomPathDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib CSM TDFExchange SignatureExchangeDriver
open LinearSigma.Generic (stage stage_run)
def prepare (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 6 3).seq <| (Move.write 5 4 (by decide)).seq <| (Move.write 5 3 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq (Move.write 1 5 (by decide))
def fields (m p : W) := (p,encodeTuple [m,p])
theorem prepareLaw (B : ℕ) (r m : W) (hr : r.length≤B) (hm : m.length≤B) :
    (router (prepare B).block).run (encodeTuple [r,m])=PMF.pure (encodeTuple [(fields m r).1,(fields m r).2]) := by
  rw [run_move] <;> simp [fields,prepare,Move.seq,Move.read,Move.write,Move.copy,inputStore,cap,encodeTuple_cons,
    encodeTuple_nil,peel_frame,peel_single,List.append_assoc] <;> omega

noncomputable def first (B n : ℕ) := (NonceTerminalWire.unpackM B).andThenLin
  (stage B (HashBidSalt.beginRoute B) (RevocationTree.Setup.bits n) (router (prepare B).block))
theorem firstLaw (B n : ℕ) (q : W) (hn : n≤B) (hq : q.length≤B) :
    (first B n).run (encodeTuple [[],q])=
      ((uniformWord n).map (fields q)).map fun x => encodeTuple [x.1,x.2] := by
  rw [first,Machine.run_andThenLin,NonceTerminalWire.unpack_law B [] q (by simp) hq,PMF.pure_bind,
    PMF.map_comp,←PMF.bind_pure_comp]
  apply stage_run _ _ _ _ _ _ [q] _ _ (HashBidSalt.begin_run B q hq) (RevocationTree.Setup.bits_run n)
  · simp [encodeTuple_cons,encodeTuple_nil,cap];omega
  · intro r hr;exact prepareLaw B r q ((BitString.length_of_mem_support_uniformList hr).le.trans hn) hq

def wrap (B : ℕ) : Move (cap B) :=
  (Move.write 1 0 (by decide)).seq (Move.write 1 3 (by decide))
theorem wrapped (B : ℕ) (z : W) (hz : z.length≤B) :
    (router (wrap B).block).run z=PMF.pure (encodeTuple [z,[]]) := by
  rw [run_move] <;> simp [wrap,Move.seq,Move.write,inputStore,cap,encodeTuple_cons,encodeTuple_nil] <;> omega

noncomputable def ports (T n R : ℕ) (M : Machine) : Ports :=
  ⟨first (T+n) n,M.andThenLin (router (wrap M.time).block),2*(T+n)+2,R,M.time⟩
noncomputable def laws (T n R : ℕ) (M : Machine) : Law (ports T n R M) T where
  request q := (uniformWord n).map (fields q)
  reply s a := M.run (MultiTapeTM.frame a++s)
  first q hq := firstLaw _ n q (by omega) (by omega)
  saved q hq x hx := by
    obtain ⟨p,hp,rfl⟩:=(PMF.mem_support_map_iff ..).mp hx
    have len:=BitString.length_of_mem_support_uniformList hp
    change p.length≤2*(T+n)+2 ∧ (encodeTuple [q,p]).length≤2*(T+n)+2
    rw [PRFMAC.length_two];omega
  last q hq x hx a ha := by
    change (M.andThenLin _).run _=_
    rw [Machine.run_andThenLin,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support;intro z hz
    exact wrapped _ _ (ElGamalM.length_le_time_of_mem _ _ _ hz)
  output _ _ _ _ _ _ _ hz := ElGamalM.length_le_time_of_mem _ _ _ hz

noncomputable def attacker (w d l : ℕ) (M : Machine) (A : Machine 1) :=
  MerklePrefixDistinguisher.machine w d l
    (SignatureExchangeDriver.machine (ports A.time (d*w) (MerklePrefixDistinguisher.cap d l) M) A)
noncomputable def signing (w d l : ℕ) (h : W → W) (M : Machine) (q : Fin 1 × W) (_ : Unit) :=
  (uniformWord (d*w)).bind fun p =>
    let keys:=MerklePrefixOracle.answers (d*w) l (MerklePrefixDistinguisher.checked (d*w) h)
      (MerklePrefixOracle.widths w d) p
    (M.run (encodeTuple [keys,q.2,p])).map fun t => (t,())
theorem execution (w d l : ℕ) (h : W → W) (M : Machine) (A : Machine 1) (x : W) :
    (attacker w d l M A).runWith (PRF.evalOracle (d*w+1) (fun q => PMF.pure (h q))) x ()=
      A.runWith (signing w d l h M) x () := by
  rw [attacker,MerklePrefixDistinguisher.execution,SignatureExchangeDriver.run _ A (laws ..)]
  congr 1;funext q u;cases u
  change (((uniformWord _).map _).bind _)=_
  rw [PMF.bind_map];apply congrArg;funext p
  simp [signing,oracle,laws,fields,MerklePrefixDistinguisher.client,PMF.pure_bind,
    List.take_of_length_le (MerklePrefixDistinguisher.length_reply w d l _ p),ports,encodeTuple_cons]
end Foundations.MerkleRandomPathDriver
