import Definitions.Def_Foundations_MachineLoop
import Definitions.Def_Foundations_CipherFixedQuery
import Definitions.Def_Foundations_CipherPredictions
import Definitions.Def_Foundations_NextBitForward

/-! Runtime ciphertext processing for the visible outer layers of an onion.
The compiler completes the actual encryption input and validates and decodes
each encryption output using the primitive's one-result convention. -/
namespace Foundations.NestedCipherOuter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM CipherPredictions

def header (u : List Bool) (L : ℕ) : Prog 2 := putW 1 u ⨾ frmN 1 0 L
noncomputable def pack (u : List Bool) (L : ℕ) := (header u L).toMachine 0 1 L

theorem pack_run (u x : List Bool) (L : ℕ) (hx : x.length≤L) :
    (pack u L).run x=PMF.pure (u++MultiTapeTM.frame x) := by
  have l : (header u L).LoopFree := ⟨loopFree_putW ..,lf_frmN ..⟩
  have c : (header u L).CoinFree := by
    simpa [header,CoinFree,coinFreeB] using And.intro (coinFree_putW (1:Fin 2) u) (cf_frmN (1:Fin 2) 0 L)
  rw [pack,run_toMachine _ (wf_of_lf _ l) _ _ _ _ hx,law_eq_run_of_coinFree _ c,PMF.pure_map]
  simp only [header,run_seq,run_putW]
  rw [run_frmN (by decide : (1:Fin 2)≠0) _ _ (by simpa [inputStore] using hx)]
  simp [inputStore]

def packCost (U L : ℕ) := NextBitForward.adapterBudget 2 L (U+5*L+3)
theorem pack_cost (u : List Bool) (U L : ℕ) (h : u.length≤U) : (pack u L).cost≤packCost U L :=
  NextBitForward.adapter_cost (header u L) ⟨loopFree_putW ..,lf_frmN ..⟩ _ _ _ _ (by simp [header,pcount,pcount_frmN]; omega)

def unpackP (L : ℕ) : Prog 7 := dec1P 0 1 2 3 4 5 6 L
noncomputable def unpack (L : ℕ) := (unpackP L).toMachine 0 1 L

theorem unpack_run (x : List Bool) (L : ℕ) (hx : x.length≤L) :
    (unpack L).run x = PMF.pure (StreamCipher.dec1 x) := by
  rw [unpack,unpackP,run_toMachine _ (wf_of_lf _ (lf_dec1P (0:Fin 7) 1 2 3 4 5 6 L)) _ _ _ _ hx,law_eq_run_of_coinFree _ (cf_dec1P ..),PMF.pure_map]
  apply congrArg PMF.pure
  exact run_dec1P (by constructor <;> decide) L (inputStore (0:Fin 7) x)
    (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore]) (by simpa [inputStore] using hx)

def encHeader (p : Cipher.Params) (k : List Bool) := encodeTuple [Cipher.paramsWord p,k]
noncomputable def layer (p : Cipher.Params) (I : Impl Cipher.sig) (k : List Bool) :=
  let T := ElGamalR.TE I
  (pack (encHeader p k) T).andThenLin ((I.machine Cipher.Alg.enc).andThenLin (unpack T))

theorem layer_run (p : Cipher.Params) (I : Impl Cipher.sig) (k x : List Bool) (hx : x.length≤ElGamalR.TE I) :
    (layer p I k).run x=Cipher.enc p I k x := by
  rw [layer,Machine.run_andThenLin,pack_run _ _ _ hx,PMF.pure_bind,Machine.run_andThenLin,
    Cipher.enc,StreamCipher.out1_cipher]
  have e : encHeader p k ++ MultiTapeTM.frame x = encodeTuple [Cipher.paramsWord p,k,x] := by
    simp [encHeader,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [e,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro y hy
  exact unpack_run y _ (MLoop.length_le_time_of_mem_run _ _ _ hy)

def layerCost (p : Cipher.Params) (I : Impl Cipher.sig) :=
  let T := ElGamalR.TE I
  let U := 2*(Cipher.paramsWord p).length+2*p.keyLen+2
  500000*packCost U T*(500000*(I.machine Cipher.Alg.enc).cost*NextBitForward.adapterBudget 7 T (13*T+9))
theorem layer_cost (p : Cipher.Params) (I : Impl Cipher.sig) (k : List Bool) (hk : k.length=p.keyLen) :
    (layer p I k).cost≤layerCost p I := by
  have he : (encHeader p k).length ≤ 2*(Cipher.paramsWord p).length+2*p.keyLen+2 := by
    simp [encHeader,encodeTuple_cons,encodeTuple_nil,length_frame,hk]; omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (pack_cost _ _ _ he))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul_left
  exact NextBitForward.adapter_cost _ (lf_dec1P ..) _ _ _ _ (pcount_dec1P ..).le

noncomputable def tester (p : Cipher.Params) (I : Impl Cipher.sig) (u : List Bool) (A : Machine) :
    List (List Bool) → Machine
  | [] => (pack u (ElGamalR.TE I)).andThenLin A
  | k::ks => (layer p I k).andThenLin (tester p I u A ks)

theorem tester_run (p : Cipher.Params) (I : Impl Cipher.sig) (u : List Bool) (A : Machine)
    (ks : List (List Bool)) (x : List Bool) (hx : x.length ≤ ElGamalR.TE I) :
    (tester p I u A ks).run x =
      (layers p I ks x).bind (fun y => A.run (u++MultiTapeTM.frame y)) := by
  induction ks generalizing x with
  | nil => simp [tester,layers,Machine.run_andThenLin,pack_run _ _ _ hx,PMF.pure_bind]
  | cons k ks ih =>
    rw [tester,Machine.run_andThenLin,layer_run _ _ _ _ hx,layers,PMF.bind_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro y hy
    exact ih _ (ElGamalR.length_enc_le _ _ _ _ _ hy)

def testerCost (p : Cipher.Params) (I : Impl Cipher.sig) (U n : ℕ) (A : Machine) :=
  (500000*layerCost p I)^n*(500000*packCost U (ElGamalR.TE I)*A.cost)

theorem tester_cost (p : Cipher.Params) (I : Impl Cipher.sig) (u : List Bool) (A : Machine)
    (ks : List (List Bool)) (h : ∀ k∈ks, k.length=p.keyLen) (U : ℕ) (hu : u.length≤U) :
    (tester p I u A ks).cost ≤ testerCost p I U ks.length A := by
  induction ks with
  | nil =>
    simpa [testerCost,tester] using (Machine.cost_andThenLin_le_mul (pack u (ElGamalR.TE I)) A).trans
      (Nat.mul_le_mul_right A.cost (Nat.mul_le_mul_left _ (pack_cost _ _ _ hu)))
  | cons k ks ih =>
    apply (Machine.cost_andThenLin_le_mul ..).trans
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (layer_cost p I k (h k (by simp))))
      (ih (fun v hv => h v (by simp [hv])))
    simpa [testerCost,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

end Foundations.NestedCipherOuter
