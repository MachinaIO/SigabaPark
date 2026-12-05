import Definitions.Def_Foundations_ThresholdBLSBudgetRules
import Definitions.Def_Foundations_ThresholdBLSGroupMachine
import Definitions.Def_Foundations_ThresholdBLSPairedCost
import Definitions.Def_Foundations_ThresholdBLSPrivateCost

/-! Both adaptive answer processors, including owner grouping, and both layers of their ordinary BLS oracle host. -/
namespace Foundations.ThresholdBLSHostBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Pairing MerkleBounds GQCost
open ShamirRoot RSAHashWires RSAHashStages ThresholdBLSBudgetRules ThresholdBLSRowTape GlueP GGMHM
variable {ι : Type} {z : ι → ℕ}
local macro "polycost" : tactic => `(tactic|with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow)
theorem packet (b k l : ι → ℕ) (hb : Poly z b) (hk : Poly z k) (hl : Poly z l) :
    Poly z (fun i => (ThresholdBLSReplyPacket.machine (b i) (k i) (l i)).cost) := by
  apply Poly.of_le _ (fun i => cost_parseM_le [1,2] (ThresholdBLSReplyPacket.flags (b i) (k i) (l i)).1 _ _)
  simp [ThresholdBLSReplyPacket.program,ThresholdBLSReplyPacket.negative,pcount,pcount_rdL,
    pcount_putW,pcount_frmL,GGM.length_encodeTuple']
  polycost

theorem cuts (ks : List ℕ) (len w : ℕ) (ls : List ℕ) (start : ℕ) :
    width len ks (tuple (ThresholdBLSGroupTape.cuts w ls start))≤2*(ls.sum*(2*w+1))+ls.length := by
  induction ls generalizing start with
  | nil => simp [ThresholdBLSGroupTape.cuts,tuple,width]
  | cons a ls ih =>
    have h := ih (start+a*(2*w+1))
    simp only [ThresholdBLSGroupTape.cuts,tuple,width,List.sum_cons,List.length_cons,Nat.add_mul]
    have hm := Nat.min_le_left (a*(2*w+1)) ((ks[0]?).getD 0-start)
    omega

variable (P : ι → Certified.Params) (n b : ι → ℕ)
theorem lengths (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => bytes (ThresholdBLSReply.sizes (P i) (n i))) := by
  have hk := kPoly P hp
  have hg := g1WidthP P hp
  simp [ThresholdBLSReply.sizes,bytes]
  polycost
theorem yes (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => (ThresholdBLSReply.yes (P i) (n i)).bound) := by
  have l := lengths P n hp hn
  exact sqStage (wire l (l.of_le (fun _ => Nat.sub_le ..)))
    (batch P n _ _ (kPoly P hp) hn (g1WidthP P hp) (rows1 P hp))

theorem flatReply (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (hb : Poly z b) :
    Poly z (fun i => (ThresholdBLSReply.machine (P i) (n i) (b i)).cost) := by
  have l := lengths P n hp hn
  apply GenericThresholdSig.KeyGenTape.seqCost (packet b _ _ hb ((kPoly P hp).mul hn) (g1WidthP P hp))
  exact actual (s:=fun i => ThresholdBLSReply.stage (P i) (n i))
    (GQExtractCost.branchP l (yes P n hp hn) (wire l (MerkleBounds.const 0)))

variable (c : (i : ι) → Fin (n i) → ℕ)
theorem groupedReply (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (hb : Poly z b)
    (hr : Poly z (fun i => (List.ofFn (c i)).sum)) :
    Poly z (fun i => (ThresholdBLSGroupReply.machine (c i) (P i) (b i)).cost) := by
  let N := fun i => (ThresholdBLSGroupReply.order (c i)).length
  have hN : Poly z N := by simpa only [N,ThresholdBLSGroupReply.length_order] using hr
  have hg := g1WidthP P hp
  have l := lengths P N hp hN
  have total : Poly z (fun i => ThresholdBLSGroupReply.L (c i) (P i)) :=
    hr.mul (((MerkleBounds.const 2).mul hg).add (MerkleBounds.const 1))
  have group : Poly z (fun i => (ThresholdBLSGroupReply.group (c i) (P i)).bound) := by
    apply sqStage (wire total (((MerkleBounds.const 2).mul total).add (MerkleBounds.const 1)))
    apply rt
    · simp [bytes]; have htotal : Poly z (fun i => ThresholdBLSGroupTape.total (g1Width (P i)) (List.ofFn (c i))) := total; polycost
    · apply (((MerkleBounds.const 2).mul total).add hn).of_le
      intro i
      simpa only [ThresholdBLSGroupReply.L,ThresholdBLSGroupTape.total,List.length_ofFn] using cuts _ _ (g1Width (P i)) (List.ofFn (c i)) 0
  apply GenericThresholdSig.KeyGenTape.seqCost (packet b _ _ hb ((kPoly P hp).mul hN) hg)
  exact actual (s:=fun i => ThresholdBLSGroupReply.stage (c i) (P i))
    (GQExtractCost.branchP l (sqStage (yes P N hp hN) group) (wire l (MerkleBounds.const 0)))

theorem host (I : ι → Machine) (A : ι → Machine 2) (R : ι → Machine) (hi : Poly z (fun i => (I i).cost))
    (ha : Poly z (fun i => (A i).cost)) (hr : Poly z (fun i => (R i).cost))
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) :
    Poly z (fun i => (ThresholdBLSPairedHost.machine (ThresholdBLSPrivateMachine.machine (I i)
      ![R i,ThresholdBLSLocal.hash (ThresholdBLSInstalled.bound (P i) (I i))] (A i) (ThresholdBLSTwistPorts.pointSize (P i))
      (ThresholdBLSLocal.cap (P i))) (g1Width (P i))).cost) := by
  have hg := g1WidthP P hp
  have hn := g2WidthP P hp
  have hc : Poly z (fun i => ThresholdBLSLocal.cap (P i)) := ((MerkleBounds.const 4).mul hg).add (MerkleBounds.const 2)
  let B := fun i => ThresholdBLSInstalled.bound (P i) (I i)
  have hb : Poly z B := (ThresholdBLSBudgetRules.time hi).add hc
  have hhash : Poly z (fun i => (ThresholdBLSLocal.hash (B i)).cost) := by
    apply Poly.of_le _ (fun i => cost_parseM_le [1,2] (Q:=.prim (.copy 41 1)) trivial (B i+1) (4*B i+2))
    simp [pcount]
    polycost
  obtain ⟨a,d,h⟩ := ThresholdBLSPrivateCost.uniform
  let K := fun i => ThresholdBLSPrivateMachine.machine (I i) ![R i,ThresholdBLSLocal.hash (B i)] (A i) (ThresholdBLSTwistPorts.pointSize (P i)) (ThresholdBLSLocal.cap (P i))
  have hh : Poly z (fun i => (K i).cost) :=
    ((MerkleBounds.const a).mul (((((((hi.add hr).add hhash).add ha).add hn).add hc).add (MerkleBounds.const 1)).pow d)).of_le
      (fun i => h ⟨I i,![R i,ThresholdBLSLocal.hash (B i)],A i,_,_⟩)
  obtain ⟨C,e,f⟩ := ThresholdBLSPairedCost.uniform
  exact ((MerkleBounds.const C).mul (((hh.add hg).add (MerkleBounds.const 1)).pow e)).of_le (fun i => f (K i) _)

theorem flat (I : ι → Machine) (A : ι → Machine 2) (hi : Poly z (fun i => (I i).cost))
    (ha : Poly z (fun i => (A i).cost)) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => (ThresholdBLSInstalled.machine (P i) (n i) (I i) (A i)).cost) := by
  let B := fun i => ThresholdBLSInstalled.bound (P i) (I i)
  have hb : Poly z B := (ThresholdBLSBudgetRules.time hi).add (((MerkleBounds.const 4).mul (g1WidthP P hp)).add (MerkleBounds.const 2))
  exact host P I A _ hi ha (flatReply P n B hp hn hb) hp

theorem grouped (I : ι → Machine) (A : ι → Machine 2) (hi : Poly z (fun i => (I i).cost))
    (ha : Poly z (fun i => (A i).cost)) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n)
    (hr : Poly z (fun i => (List.ofFn (c i)).sum)) :
    Poly z (fun i => (ThresholdBLSGroupMachine.machine (c i) (P i) (I i) (A i)).cost) := by
  let B := fun i => ThresholdBLSInstalled.bound (P i) (I i)
  have hb : Poly z B := (ThresholdBLSBudgetRules.time hi).add (((MerkleBounds.const 4).mul (g1WidthP P hp)).add (MerkleBounds.const 2))
  exact host P I A _ hi ha (groupedReply P n B c hp hn hb hr) hp

end Foundations.ThresholdBLSHostBudget
