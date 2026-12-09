import Definitions.Def_Foundations_MerkleLeafPorts

/-! # Whole stateless-to-indexed Merkle signing adapter
Each raw forger query uses one indexed signing query and freshly drawn leaf
bits. The adapter preserves the joint law of the forger output and arbitrary
indexed-host state, including its signing log. -/
namespace Foundations.MerkleLeafDriver
open SigabaNeo Cslib Cslib.Probability.PMF SignatureExchangeDriver
open MerkleLeafPorts (ports laws)
def write (w d : ℕ) (i : Fin d → Fin (2^w)) := PRF.funWord ((MerkleLeafCoins.blocks w d).symm i)

theorem roundTrip (w d : ℕ) (r : W) (h : r.length=d*w) :
    write w d (MerkleLeafCoins.decode w d r)=r := by
  simp only [write,MerkleLeafCoins.decode,Equiv.symm_apply_apply]
  rw [←h]
  exact PRF.funWord_wordFun r

noncomputable def adapter (A : Machine 1) (w d R : ℕ) := machine (ports A.time (d*w) R) A

noncomputable def indexed {σ C : Type} (w d : ℕ) (pack : C → W)
    (host : W × List (Fin (2^w)) → StateT σ PMF C) (q : Fin 1 × W) (s : σ) :=
  (uniformOfFintype (Fin d → Fin (2^w))).bind fun i => (host (q.2,List.ofFn i) s).map
    (fun z => (encodeTuple [write w d i,pack z.1],z.2))

theorem execution {σ C : Type} (A : Machine 1) (w d R : ℕ) (pack : C → W)
    (host : W × List (Fin (2^w)) → StateT σ PMF C) (O : Fin 1 × W → StateT σ PMF W)
    (wire : ∀ m r s,r.length=d*w → O (0,encodeTuple [m,r]) s =
      (host (m,List.ofFn (MerkleLeafCoins.decode w d r)) s).map (fun z => (pack z.1,z.2)))
    (len : ∀ q s z,z∈(host q s).support → (pack z.1).length≤R) (x : W) (u : σ) :
    (adapter A w d R).runWith O x u=A.runWith (indexed w d pack host) x u := by
  rw [adapter,SignatureExchangeDriver.run _ _ (laws A.time (d*w) R)]
  congr 1
  funext q s
  have hh := MerkleLeafCoins.law w d
  rw [MerkleLeafCoins.machine,RevocationTree.Setup.bits_run] at hh
  unfold indexed
  rw [←hh,PMF.bind_map]
  change (((uniformWord (d*w)).map (MerkleLeafPorts.fields q.2)).bind _) = _
  rw [PMF.bind_map]
  apply bind_congr_on_support; intro r hr
  have hlen := BitString.length_of_mem_support_uniformList hr
  simp only [Function.comp_apply,MerkleLeafPorts.fields,wire _ _ _ hlen,PMF.bind_map,roundTrip w d r hlen]
  rw [← PMF.bind_pure_comp]
  apply bind_congr_on_support;intro z hz
  simp only [Function.comp_apply]
  change PMF.map _ (PMF.pure (encodeTuple [r,(pack z.1).take R]))=_
  rw [List.take_of_length_le (len _ _ _ hz),PMF.pure_map]

theorem cost (A : Machine 1) (w d R : ℕ) : (adapter A w d R).cost≤MerkleLeafPorts.budget A.time (d*w) R*A.cost :=
  MerkleLeafPorts.cost A (d*w) R
end Foundations.MerkleLeafDriver
