import Definitions.Def_Foundations_RSAFDHLiveRow
import Definitions.Def_Foundations_FDHRuntimeWires
import Definitions.Def_Foundations_ChapterThirteenNativeSequence
import Definitions.Def_Foundations_FSCacheTape

/-! # Native memoization of correlated rows on an actual RSA challenge
Each call retains the incoming challenge row on a miss and restores the
previous row on a hit. Empty timeout records are remembered. The input
contains the sampled RSA public data, query, and entire private cache. -/
namespace Foundations.RSAFDHRuntimeCache
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM Turing
open FSCacheTape IDHostCircuit FDHRuntimeWires MerkleBounds
private theorem givenRun (m n : ℕ) (T : Table) (x c : Word) (hm : T.length≤ m)
    (hx : x.length≤n) (hc : c.length≤n) (ht : (wire T).length≤n)
    (hv : ∀ y,T.lookup x=some y → y.length≤n) :
    (given m n).run (encodeTuple [x,wire T,c])=PMF.pure (update T x c) := by
  cases e : T.lookup x with
  | none => simpa only [update,e] using install_law m n T x c e hm hx hc ht
  | some y =>
    have hlen := hv y e
    rw [given,run_parseM _ (by unfold Reserved; decide) _ (given_shape ..).1 (given_shape ..).2 _ _ _ rfl
      (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl <;> unfold bound <;> omega)
      (by simp [encodeTuple_cons,encodeTuple_nil,bound]; omega)]
    simp only [givenCode,run_seq,run_prim]
    -- The parser uses register 6 as a temporary. Blank it again before scanning.
    have he (e) (mem : e ∈ tagged T) : EntOK (bound n) e := by
      have hb : (GGM.encE e).length ≤ n := (Cascade.PacketRoute.field_len _ _ (List.mem_map_of_mem mem)).trans ht
      unfold EntOK bound; omega
    have hstart : (Prim.clear (6 : Fin 42)).apply ((Prim.copy 38 6).apply (ld [10,1,6] [x,wire T,c])) =
        Function.update (ld [10,1] [x,wire T]) 38 c := by
      funext j; simp [Prim.apply,ld,updApp,Function.update_apply]; split_ifs <;> simp_all
    rw [hstart]
    apply congrArg PMF.pure
    let s := Prim.apply (.copy (12 : Fin 42) 1) (Function.update (ld [10,1] [x,wire T]) 38 c)
    change run (scanL (bound n) m ⨾ _) s 41 = _
    rw [run_seq,run_scanL _ _ (tagged T) s (by simpa [tagged] using hm) rfl rfl rfl rfl rfl rfl rfl he,run_ifBlank]
    have other (j : Fin 42) (hj : j≠12 ∧ j≠18 ∧ j≠19 ∧ j≠20 ∧ j≠21 ∧ j≠22 ∧ j≠23) :=
      scanEff_other (tagged T) s j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2.1 hj.2.2.2.2.2.2
    have vals := scanEff_lookup (tagged T) s (by rfl)
    rw [show s 10=x from rfl,FSCacheTape.lookup] at vals
    simp only [e,Option.map_some,Prod.mk.injEq] at vals
    rw [if_neg (by rw [vals.1]; decide),update,e]
    have hy := hv y e
    rw [run_frmL _ _ [20,1] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl
      · rw [vals.2.2]; unfold bound; omega
      · rw [other _ (by decide)]; change (wire T).length ≤ bound n; unfold bound; omega)]
    simp only [List.map_cons,List.map_nil,vals.2.2,other 1 (by decide),other 41 (by decide)]
    rfl

noncomputable def order := tupleW [field 1,field 2,field 0]
noncomputable def memo (M : Machine) (m n B : ℕ) :=
  let R := Carry.onFirst M B
  (R.andThenLin (order.gate R.time).M).andThenLin (given m n)

theorem memoRun (M : Machine) (m n B : ℕ) (T : Table) (x i : Word)
    (hm : T.length≤ m) (hx : x.length≤n) (hc : M.time≤n) (ht : (wire T).length≤n)
    (hv : ∀ y,T.lookup x=some y → y.length≤n) (fit : (encodeTuple [i,x,wire T]).length≤B) :
    (memo M m n B).run (encodeTuple [i,x,wire T])=(M.run i).map (update T x) := by
  let R := Carry.onFirst M B
  have first : R.run (encodeTuple [i,x,wire T])=(M.run i).map (fun c => encodeTuple [c,x,wire T]) :=
    Carry.run_onFirst_of M B i (encodeTuple [x,wire T]) (encodeTuple_cons ..) fit
  apply ChapterThirteenNativeSequence.run R (order.gate R.time).M (given m n) _ _ _
    (fun c => encodeTuple [x,wire T,c]) _ first
  · intro c hc'
    let z := encodeTuple [c,x,wire T]
    have mem : z∈(R.run (encodeTuple [i,x,wire T])).support := by
      rw [first];exact (PMF.mem_support_map_iff ..).mpr ⟨c,hc',rfl⟩
    let d : FDHRuntimeWires.input.D R.time := ⟨z,length_le_time_of_mem R _ _ mem⟩
    apply (order.run R.time d).trans
    rw [order,tuple_value]
    simp [field,value_at,raw,IDHostCircuit.root,FDHRuntimeWires.input,d,z,nth_tuple,List.getD]
  · intro c hc'
    exact givenRun m n T x c hm hx ((length_le_time_of_mem _ _ _ hc').trans hc) ht hv

theorem rsa (w e b fuel N y m n B : ℕ) (mark : Bool) (T : Table) (x : Word)
    (hn : 1<N) (hw : N<2^w) (hy : y<N) (hb : b<N)
    (hm : T.length≤ m) (hx : x.length≤n) (hc : (RSAFDHLiveRow.machine w e b fuel mark).time≤n)
    (ht : (wire T).length≤n) (hv : ∀ v,T.lookup x=some v → v.length≤n)
    (fit : (encodeTuple [RSABlinderTrial.input w N y,x,wire T]).length≤B) :
    (memo (RSAFDHLiveRow.machine w e b fuel mark) m n B).run (encodeTuple [RSABlinderTrial.input w N y,x,wire T]) =
      ((RSARevealRetryMachine.machine w e b fuel).run (RSARevealTableMachine.argWord w N y mark)).map
        (fun r => update T x (RSAFDHLiveRow.row w e N y mark r)) := by
  rw [memoRun _ _ _ _ _ _ _ hm hx hc ht hv fit,RSAFDHLiveRow.run _ _ _ _ _ _ _ hn hw hy hb,PMF.map_comp]
  rfl
theorem timeout {N : ℕ} [NeZero N] (l e fuel y m n B : ℕ) (mark : Bool) (T : Table) (x : Word)
    (hl : 0<l) (hn : 1<N) (hw : N<2^(2*l)) (hy : y<N) (hb : RSARevealRange.bound l<N)
    (interval : N≤4*RSARevealRange.bound l) (u : (ZMod N)ˣ) (mult : (u:ZMod N).val=if mark then y else 1)
    (perm : Function.Bijective (RSARevealRange.image e u)) (hm : T.length≤ m) (hx : x.length≤n)
    (hc : (RSAFDHLiveRow.machine (2*l) e (RSARevealRange.bound l) fuel mark).time≤n)
    (ht : (wire T).length≤n) (fresh : T.lookup x=none)
    (fit : (encodeTuple [RSABlinderTrial.input (2*l) N y,x,wire T]).length≤B) :
    prob ((memo (RSAFDHLiveRow.machine (2*l) e (RSARevealRange.bound l) fuel mark) m n B).run
      (encodeTuple [RSABlinderTrial.input (2*l) N y,x,wire T])) (fun o => nth 0 o=[]) = (3/4:ℝ)^fuel := by
  rw [rsa _ _ _ _ _ _ _ _ _ _ _ _ hn hw hy hb hm hx hc ht (by intro v hit;rw [fresh] at hit;contradiction) fit]
  have exactLoss := RSARevealRetryMachine.timeout l e fuel hl hn hw hb interval u perm
  rw [←exactLoss,←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  apply congrArg ENNReal.toReal
  rw [RSARevealTableMachine.argWord,←mult]
  apply congrArg (PMF.toOuterMeasure _)
  ext r
  have consNe (v : Word) (vs : List Word) : encodeTuple (v::vs)≠[] := by
    intro eq
    have bad := encodeTuple_injective (show encodeTuple (v::vs)=encodeTuple [] from eq)
    cases bad
  by_cases no : r=[] <;>
    simp [FSCacheTape.update,fresh,nth_tuple,List.getD,RSAFDHLiveRow.row,RSARevealRetryMachine.decode,no,consNe]
structure Price where
  M : Machine
  count : ℕ
  words : ℕ
  inputSize : ℕ
def measure (x : Price) := x.M.cost+x.count+x.words+x.inputSize
theorem uniform : ∃ K d : ℕ,∀ x : Price,(memo x.M x.count x.words x.inputSize).cost≤K*(measure x+1)^d := by
  change Poly measure _
  have m : Poly measure (fun x => x.M.cost) := linear (by intro x;dsimp [measure];omega)
  have q : Poly measure Price.count := linear (by intro x;dsimp [measure];omega)
  have n : Poly measure Price.words := linear (by intro x;dsimp [measure];omega)
  have b : Poly measure Price.inputSize := linear (by intro x;dsimp [measure];omega)
  have carry := ((((const 4).mul b).add (const 15921400)).mul m).of_le (fun x => Carry.cost_onFirst_le x.M x.inputSize)
  have t := carry.of_le (fun x => (Carry.onFirst x.M x.inputSize).time_le_cost)
  obtain ⟨C,d,ord⟩ := order.cost
  have gate := ((const C).mul ((t.add (const 1)).pow d)).of_le
    (fun x => (order.gate (Carry.onFirst x.M x.inputSize).time).cost.trans (ord _))
  have merged := (((const 500000).mul carry).mul gate).of_le
    (fun x => Machine.cost_andThenLin_le_mul (Carry.onFirst x.M x.inputSize) (order.gate (Carry.onFirst x.M x.inputSize).time).M)
  have givenC := ((const KM).mul ((((const 500).mul (q.add (const 1))).mul
    (((const 32).mul (n.add (const 1))).add (const 1))).pow 2)).of_le (fun x => given_cost x.count x.words)
  exact (((const 500000).mul merged).mul givenC).of_le (fun x => Machine.cost_andThenLin_le_mul _ _)
end Foundations.RSAFDHRuntimeCache
