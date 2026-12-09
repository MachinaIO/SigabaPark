import Definitions.Def_Foundations_Impl_GenericThresholdSig_VerifyCost
import Definitions.Def_Foundations_Impl_GenericThresholdSig_SignTape

/-! # Implementation of generic threshold signatures with uniform polynomial cost -/
namespace Foundations.GenericThresholdSig
open SigabaNeo MerkleBounds

noncomputable def implementation (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) : Impl ThresholdSig.sig where
  machine i := if i=0 then KeyGenTape.machine false (S.machine Signature.Alg.keyGen) (encodeTuple [Signature.paramsWord b]) p.n
    else if i=1 then SignTape.signer p b S else if i=2 then VerifyTape.verifier p b S else CombineTape.machine p b S
  deterministic := by
    intro i h
    split_ifs with hg hs hv
    · subst i; contradiction
    · subst i; contradiction
    · exact VerifyTape.det_verifier p b S
    · exact CombineTape.det_machine p b S

theorem setup_law (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :
    ThresholdSig.keyGen p (implementation p b S) = (iid (Signature.keyGen b S) p.n).map pack := by
  unfold ThresholdSig.keyGen Threshold.out3 Impl.run
  change ((((KeyGenTape.machine false (S.machine Signature.Alg.keyGen) (encodeTuple [Signature.paramsWord b]) p.n).run _).map (decodeTuple 3)).map _) = _
  rw [KeyGenTape.sig_gen,PMF.map_comp,PMF.map_comp]
  congr 1
  funext ks
  let K := pack ks
  have he := decodeTuple_encodeTuple [K.1,K.2.1,K.2.2]
  change decodeTuple 3 (GenericThresholdDec.KeyLoop.emit pack ks) = [K.1,K.2.1,K.2.2] at he
  simp [Function.comp_def,he,K]

theorem implementation_laws (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (hmsg : b.msgLens = p.msgLens) : Laws p b S (implementation p b S) (Signature.cost S) := by
  refine ⟨?_,setup_law ..,?_,?_,?_⟩
  · intro k _ m _ w hw; exact SignTape.width b S _ _ _ hw
  · intro k hk m hm
    unfold ThresholdSig.sign Signature.sign out1 Impl.run
    change ((((SignTape.signer p b S).run _).map (decodeTuple 1)).map _) = _
    rw [SignTape.run_signer _ _ _ hmsg _ hk _ hm]
    rfl
  · intro K hK m w hm
    rw [setup_law,PMF.mem_support_map_iff] at hK
    obtain ⟨ks,hks,rfl⟩ := hK
    obtain ⟨hl,ha⟩ := iid_support _ _ _ hks
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ (by decide)
    exact VerifyTape.run_verifier p b S ks m w hl ha hm
  · intro K hK m J ws hm hj hl hw
    rw [setup_law,PMF.mem_support_map_iff] at hK
    obtain ⟨ks,hks,rfl⟩ := hK
    obtain ⟨hn,ha⟩ := iid_support _ _ _ hks
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ (by decide)
    exact CombineTape.machine_run p b S ks m J ws hn ha hm hj hl hw

theorem implementation_cost : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig),
    ThresholdSig.cost p (implementation p b S) ≤ K*(CombineTape.scale p b S)^d := by
  let I := ThresholdSig.Params × Signature.Params × Impl Signature.sig
  let z := fun i : I => i.1.n+(ThresholdSig.paramsWord i.1).length+(Signature.paramsWord i.2.1).length+Signature.cost i.2.2
  have Z : Poly z (fun i : I => CombineTape.scale i.1 i.2.1 i.2.2) := linear (fun _ => le_rfl)
  have n : Poly z (fun i : I => i.1.n) := linear (by intro; dsimp [z]; omega)
  have pw : Poly z (fun i : I => (Signature.paramsWord i.2.1).length) := linear (by intro; dsimp [z]; omega)
  have kt : Poly z (fun i : I => (i.2.2.machine Signature.Alg.keyGen).cost) := linear (by
    intro; dsimp [z,Signature.cost,Machine.cost]; omega)
  have x : Poly z (fun i : I => (encodeTuple [Signature.paramsWord i.2.1]).length) :=
    (((const 2).mul pw).add (const 1)).of_le (by intro; simp [GGM.length_encodeTuple'])
  obtain ⟨K,d,h⟩ := KeyGenTape.machine_cost_uniform
  have g := ((const K).mul ((((n.add x).add kt).add (const 1)).pow d)).of_le
    (fun i => h false (i.2.2.machine Signature.Alg.keyGen) (encodeTuple [Signature.paramsWord i.2.1]) i.1.n)
  have sigScale : Poly z (fun i : I => SignTape.scale i.1 i.2.1 i.2.2) := linear (by intro; dsimp [SignTape.scale,z]; omega)
  have s := ((const (500000*GGMHM.KM*400^2)).mul (sigScale.pow 3)).of_le (fun i => SignTape.cost_signer i.1 i.2.1 i.2.2)
  obtain ⟨V,E,hv⟩ := VerifyTape.cost_uniform
  obtain ⟨C,F,hc⟩ := CombineTape.cost_uniform
  have v := ((const V).mul (Z.pow E)).of_le (fun i => hv i.1 i.2.1 i.2.2)
  have c := ((const C).mul (Z.pow F)).of_le (fun i => hc i.1 i.2.1 i.2.2)
  obtain ⟨A,D,hA⟩ := ((g.add (((n.of_le (fun i => i.1.t_le)).add (const 1)).mul s)).add v).add c
  refine ⟨A,D,fun p b S => le_trans ?_ (hA (p,b,S))⟩
  let G := KeyGenTape.machine false (S.machine Signature.Alg.keyGen) (encodeTuple [Signature.paramsWord b]) p.n
  let A := SignTape.signer p b S
  let V := VerifyTape.verifier p b S
  let C := CombineTape.machine p b S
  change G.time+p.t*A.time+V.time+C.time+(G.descLen+A.descLen+V.descLen+C.descLen) ≤
    G.cost+(p.t+1)*A.cost+V.cost+C.cost
  unfold Machine.cost
  nlinarith

end Foundations.GenericThresholdSig
