import Definitions.Def_Foundations_DistinctECBHandler
import Definitions.Def_Foundations_NonceChallengeSecurity

namespace Foundations.DistinctECBChallenger
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine EtMR ElGamalM EtMM CTRR
open DistinctECB.Game PRFOutputBlocks DistinctECBDispatch
open DistinctECBHandler (clock phases answer)
abbrev W := List Bool

noncomputable def handlers (n L : ℕ) (b : Bool) : Fin 1 → Relay.FwdRoutine (42+mTapes Mc0+3) 1 :=
  fun _ => fwdF (DistinctECBHandler.machine n L b) (clock n L b)
noncomputable def machine (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) (A : Machine 1) :=
  (InlineFwd.fwdMachine (handlers p.blockLen L b) A [true] (clock p.blockLen L b) (L*p.blockLen)).fixInput
    (Cipher.paramsWord (publicParams s p L))
noncomputable def factor (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) :=
  fixFactor (Cipher.paramsWord (publicParams s p L)).length *
    (InlineFwd.fwdFactor0 (handlers p.blockLen L b) (clock p.blockLen L b) (L*p.blockLen) 1 * InlineFwd.wsFactor 1)
theorem cost (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) (A : Machine 1) :
    (machine s p L b A).cost≤factor s p L b*A.cost := by
  rw [factor,Nat.mul_assoc]
  exact (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _ (InlineFwd.cost_fwdMachine_le ..))

private theorem length (n L : ℕ) (b d : Bool) (f : W → W) (hf : ∀ x : W,x.length=n → (f x).length=n) (q : W) :
    (answer n L b f q d).1.length≤L*n := by
  unfold answer
  split
  · simp
  · cases e : parse n L q with
    | none => simp
    | some z =>
      change ((points (select z b)).map f).flatten.length≤_
      rw [CBC.length_flatten_of n _ (by
        rintro y hy;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact hf _ (PRF.funWord_length _))]
      simp only [List.length_map,points,List.length_ofFn]
      exact Nat.mul_le_mul_right _ (parse_bound _ _ _ _ e)

noncomputable def host (n L : ℕ) (b : Bool) (f : W → W) (q : Fin 1 × W) (d : Bool) := PMF.pure (answer n L b f q.2 d)

theorem run (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) (A : Machine 1) (hn : 0<p.blockLen)
    (f : W → W) (hf : ∀ x : W,x.length=p.blockLen → (f x).length=p.blockLen) (input : W) :
    (machine s p L b A).runWith (PRF.evalOracle p.blockLen (fun x => PMF.pure (f x))) input () =
      (A.runWith (host p.blockLen L b f) (Cipher.paramsWord (publicParams s p L)) false).map (fun z => (z.1,())) := by
  let n := p.blockLen
  let O := PRF.evalOracle n (fun x => PMF.pure (f x))
  let joint := fun (q : Fin 1 × W) (d : Bool × Unit) =>
    (host n L b f q d.1).map (fun z => (z.1,z.2,d.2))
  have route (o : Fin 1) (q : W) (d : Bool) :
      Relay.FwdRuns O (handlers n L b o) (Inline.layout q [] (mark d))
        (fun t => (joint (o,q) (d,t)).map fun z => (Inline.layout q z.1 (mark z.2.1),z.2.2)) := by
    simp only [layout_G (Mc := Mc0)]
    have h := fwdRuns_of_sruns O _ _ (phases n L hn b) (G Mc0 q (lv [] (mark d))) ⟨q,d,rfl⟩
    simpa only [handlers,joint,host,PMF.pure_map,O,DistinctECBHandler.law n L hn b d f hf q] using h
  rw [machine,Machine.runWith_fixInput,InlineFwd.runWith_fwdMachine (handlers n L b) A [true] (clock n L b) (L*n)
    O mark (fun _ => True) joint (fun _ => le_rfl) (fun o q d _ _ => route o q d) (by
      intro o q d t _ _ z hz
      simp only [joint,host,PMF.pure_map,PMF.mem_support_pure_iff] at hz
      subst z;exact ⟨trivial,length n L b d f hf q⟩) false trivial rfl]
  have h := ProbOracleComp.runWith_map_state (host n L b f) joint (fun d => (d,()))
    (fun _ _ => rfl) (A.machine.runOracle A.time (Cipher.paramsWord (publicParams s p L))) false
  change _ = A.runWith joint _ (false,()) at h
  rw [←h,PMF.map_comp]
  rfl

private theorem collect_eq (p : PRF.Params) (f : W → W) (xs : List W) (hw : ∀ x∈xs,x.length=p.inLen) :
    collect p (fun x => PMF.pure (f x)) xs=PMF.pure (xs.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect,PRF.evalOracle,hw x (.head ..),PMF.pure_map,PMF.pure_bind,ih (fun z hz => hw z (.tail x hz))]

theorem game (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (b : Bool) (A : Machine 1) (hn : 0<p.blockLen)
    (D : PMF (W → PMF W)) (hd : ∀ g∈D.support, ∃ f : W → W,
      (∀ x : W,x.length=p.blockLen → (f x).length=p.blockLen) ∧ g=fun x => PMF.pure (f x)) :
    BlockCipher.bcExp p D (machine s p L b A)=(hybrid s p L D b A).map (fun z => (z.1,())) := by
  unfold BlockCipher.bcExp DistinctECB.Game.hybrid
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro g hg
  obtain ⟨f,hf,rfl⟩ := hd g hg
  rw [run s p L b A hn f hf]
  congr 2
  funext q d
  cases d <;> simp only [host,answer,DistinctECB.Game.oracle,ite_true,Bool.false_eq_true,ite_false]
  cases e : parse p.blockLen L q.2 with
  | none => rfl
  | some z =>
    dsimp only
    rw [collect_eq (PRPSwitch.prfParams 0 p.keyLen p.blockLen) f (points (select z b)) (by intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact PRF.funWord_length _),PMF.pure_map]

end Foundations.DistinctECBChallenger
