import Definitions.Def_Foundations_ThresholdBLSProductQueue
import Definitions.Def_Foundations_ThresholdBLSVectorCost

/-! Evaluate every coalition-dependent scalar slope using one common modular product worker and a runtime bitmap. -/
namespace Foundations.ThresholdBLSProductMatrix
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear GenericThresholdSig
open Cslib.Crypto.Protocols.SecretSharing
open ThresholdBLSProductTape (entry)
variable {q n : ℕ} [NeZero q]
def table (w : ℕ) (fs : List (Fin n → ZMod q)) := fs.map (fun f => (List.ofFn f).map (entry w))
def room (w n rows : ℕ) := rows*(2*(n*w)+1)
noncomputable def machine (w : ℕ) (fs : List (Fin n → ZMod q)) :=
  (ThresholdBLSProductQueue.machine n (table w fs)).andThenLin
    (MapTape.applyAll (ThresholdPowerProductTape.machine w q (List.replicate n [true]))
      (GGMHM.idM (fs.length*(2*w+1))) (room w n fs.length) fs.length)
def factors (f : Fin n → ZMod q) (b : Fin n → Bool) := List.ofFn fun j => if b j then f j else 1

theorem run (w : ℕ) (hq : 1<q) (hw : 2*q≤2^w) (fs : List (Fin n → ZMod q)) (b : Fin n → Bool) :
    (machine w fs).run (List.ofFn b)=PMF.pure (encodeTuple (fs.map fun f => toBits w (factors f b).prod.val)) := by
  let arg := fun f : Fin n → ZMod q => ThresholdPowerProductTape.words w (factors f b)
  let out := fun f : Fin n → ZMod q => toBits w (factors f b).prod.val
  let jobs := fs.map arg
  let worker := ThresholdPowerProductTape.machine w q (List.replicate n [true])
  have sel (f : Fin n → ZMod q) : ThresholdBLSMaskChoice.select ((List.ofFn f).map (entry w)) (List.ofFn b)=arg f := by
    simpa only [←List.ofFn_eq_map,arg,factors] using ThresholdBLSProductTape.prepare w (List.finRange n) f b
  have init := ThresholdBLSProductQueue.law (table w fs) (List.ofFn b) n (by simp)
    (by intro r hr;obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr;simp)
  simp only [table,List.map_map,Function.comp_def,sel] at init
  have runW (f : Fin n → ZMod q) : worker.run (arg f)=PMF.pure (out f) := by
    have h := ThresholdPowerProductTape.law hq hw (List.replicate n [true]) (factors f b) (by simp [factors])
    have len : (factors f b).length=n := by simp [factors]
    have hprod := ThresholdBLSProductTape.prod (factors f b)
    rw [len] at hprod
    rw [hprod] at h
    exact h
  have all : jobs.map worker.run=(fs.map out).map PMF.pure := by simp [jobs,List.map_map,Function.comp_def,runW]
  have lim : (encodeTuple jobs).length≤room w n fs.length := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp [jobs])
    intro j hj; obtain ⟨f,_,rfl⟩ := List.mem_map.mp hj
    simp [arg,ThresholdPowerProductTape.words,List.length_flatten,factors,Function.comp_def,Nat.mul_comm]
  have law := MapTape.applyAll_run worker (GGMHM.idM (fs.length*(2*w+1))) jobs _ lim
  rw [all,GenericThresholdDec.seq_pure,PMF.pure_bind] at law
  simp only [jobs,List.length_map] at law
  have init' : (ThresholdBLSProductQueue.machine n (table w fs)).run (List.ofFn b)=PMF.pure (encodeTuple jobs) := init
  rw [machine,Machine.run_andThenLin,init',PMF.pure_bind]
  exact law.trans (by
    apply GGMHM.run_idM
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
    intro z hz;obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz;simp [out])

variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
noncomputable def shamir (w : ℕ) := machine w (List.ofFn (ThresholdBLSShamirProduct.factor P p))
theorem slopes (w : ℕ) (hw : 2*P.val.q≤2^w) (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) :
    (shamir P p w).run (List.ofFn fun j => decide (j∈J))=
      PMF.pure (encodeTuple (List.ofFn (fun i => toBits w (ThresholdBLSEmbedding.slope P
        (ThresholdBLSShamir.matrix P p) (ThresholdBLSShamirProduct.direction P p J denied) i).val))) := by
  rw [shamir,run _ (Fact.out : P.val.q.Prime).one_lt hw,List.map_ofFn]
  simp [factors,ThresholdBLSShamirProduct.slope_product,Fin.prod_ofFn,Finset.prod_ite_mem,Function.comp_def]

end Foundations.ThresholdBLSProductMatrix
