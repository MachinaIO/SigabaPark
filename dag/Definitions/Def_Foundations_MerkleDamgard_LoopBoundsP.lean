import Definitions.Def_Foundations_MerkleDamgard_Coefficients
/-! # Uniform cost of both Merkle–Damgård loops
The setup and parameter encodings, tape bounds, compiled state counts and
transition-table descriptions all contribute polynomial factors in the six
public dimensions. The base compression cost is raised to the tenth power.
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Foundations.MerkleDamgard.MDU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MDL MDQ MerkleBounds

theorem mBpoly : Poly z (fun i => mB i.q) := chainB.add blockB
theorem fBpoly : Poly z (fun i => fB i.q) := numB.add (const 1)

def scanFixed := outXY.size + 2*skipX.size +
  (Prog.prim (.eq 10 11 5) : Prog 17).size + (Prog.prim (.clear 10) : Prog 17).size +
  (Prog.prim (.clear 11) : Prog 17).size + 3

theorem size_scan (m f : ℕ) :
    (scanCh m f).size ≤ skipX.size+f*(scanFixed+2*(60*(2*m+1))) := by
  have a := size17 _ (loopFree_moveT 4 10 m)
  have b := size17 _ (loopFree_moveT 3 11 m)
  rw [pc_moveT] at a b
  induction f with
  | zero => simp [scanCh]
  | succ f ih =>
    rw [Nat.succ_mul f]
    simp only [scanCh,XProg.size_ifBlank,XProg.size_ifBit,XProg.size_seq,XProg.size_prog]
    unfold scanFixed at *; omega

theorem scanCert : Cert z (fun i => scProg (mB i.q) (fB i.q)) := by
  obtain ⟨K,hK⟩ := MDP.scProg_uniform
  have h := (mBpoly.add fBpoly).add (const 1)
  refine ⟨_,_,(const K).mul (h.pow 5),(const K).mul (h.pow 2),?_,fun i => hK _ _⟩
  let C := 6*(unfrX 0 1 (by decide)).size+(unfrX 0 3 (by decide)).size+(unfrX 0 4 (by decide)).size
  apply ((const (C+skipX.size)).add (fBpoly.mul ((const scanFixed).add
    ((const 120).mul (((const 2).mul mBpoly).add (const 1)))))).of_le
  intro i
  have h' := size_scan (mB i.q) (fB i.q)
  simp only [scProg,XProg.size_seq,C]
  nlinarith

theorem statePoly {ι : Type} {z : ι → ℕ} {p : ι → XProg 17} (hs : Poly z (fun i => (p i).size)) :
    Poly z (fun i => ((p i).toMachineT 0 9 0).states) := by
  simpa only [XProg.states_toMachineT,XProg.card_state] using hs.add (const 4)

theorem descPoly {ι : Type} {z : ι → ℕ} {p : ι → XProg 17} (hs : Poly z (fun i => (p i).size)) :
    Poly z (fun i => ((p i).toMachineT 0 9 0).descLen) := by
  have h := statePoly hs
  apply ((((const 6).mul h).mul (const (3^17))).mul ((const 72).add h)).of_le
  intro i
  have hn := MLoop.size_le_self ((p i).toMachineT 0 9 0).states
  simp only [Machine.descLen,Machine.entryBits,tapes_toMachineT,pow_zero,Nat.mul_one,Nat.size_zero]
  gcongr <;> omega

theorem setupPoly : Poly z (fun i => (setM i.q i.k i.sb).cost) := by
  let p (i : Param) : Prog 17 := putW 9 (encodeTuple [hPw i.q i.k])
  have hc : Poly z (fun i => (p i).pcount) := by
    simpa [p,pcount_putW,encodeTuple_single,Prog.length_frame,Nat.add_assoc] using
      (((const 2).mul hpwB).add (const 2))
  obtain ⟨a,b,ha,hb,hs,h⟩ := leaf (z := z) (p := p) (fun _ => loopFree_putW ..) hc
  have hn : Poly z (fun i => (encodeTuple [mdPw i.q i.sb]).length+1) := by
    simpa [encodeTuple_single,Prog.length_frame,Nat.add_assoc] using
      (((const 2).mul mdpwB).add (const 2))
  apply ((((ha.add ((const 2).mul hb)).add (const 4)).mul (hn.pow 2)).add (descPoly hs)).of_le
  intro i
  unfold setM Machine.cost
  rw [descLen_toMachineT]
  exact Nat.add_le_add_right (time_toMachineT_le (h i) 0 9 _) _

theorem rhoPoly {ι : Type} {z : ι → ℕ} {a b c d κ : ι → ℕ} {R Q : ι → XProg 17}
    (ha : Poly z a) (hb : Poly z b) (hc : Poly z c) (hd : Poly z d) (hk : Poly z κ)
    (hr : Poly z (fun i => (R i).size)) (hq : Poly z (fun i => (Q i).size)) :
    Poly z (fun i => rho (a i) (b i) (c i) (d i) (κ i) (R i) (Q i)) := by
  have rs := statePoly hr; have qs := statePoly hq
  have rd := descPoly hr; have qd := descPoly hq
  unfold rho
  repeat' first | with_reducible apply const | with_reducible assumption | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem LCpoly {ι : Type} {z : ι → ℕ} {r k : ι → ℕ} (hr : Poly z r) (hk : Poly z k) : Poly z (fun i => LC (r i) (k i)) := by
  unfold LC
  repeat' first | with_reducible apply const | with_reducible assumption | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow

theorem recB : Poly z (fun i => recMax i.q) := ((const 2).mul (chainB.add blockB)).mul padB

theorem impl_poly : ∃ K D : ℕ, ∀ i : Param, ∀ implh,
    CRHash.cost (mdLoopImpl i.q i.k i.sb implh) ≤ K*(z i+1)^D*CRHash.cost implh^10 := by
  obtain ⟨a,b,ha,hb,hr,H⟩ := rCert
  obtain ⟨c,d,J⟩ := p2_qProg
  have hp : Poly z (fun i => kap i.q i.k i.sb) := by
    unfold kap x0Bound stBound
    repeat' first | with_reducible apply const | with_reducible exact mdpwB | with_reducible exact hpwB | with_reducible exact chainB | with_reducible exact blockB | with_reducible exact maxB | with_reducible exact padB | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have hρ := rhoPoly ha hb (const c) (const d) hp hr (const qProg.size)
  have bound := ((const 500000).mul setupPoly).add ((const 16).mul (LCpoly hρ (numB.add (const 1))))
  obtain ⟨K,D,h⟩ := bound
  exact ⟨K,D,fun i implh => (impl_cost _ _ _ _ _ _ _ (H i) J implh).trans (Nat.mul_le_mul_right _ (h i))⟩

theorem hash_poly : ∃ K D : ℕ, ∀ i : Param, ∀ (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (hashQ i.q i.k Mh T).cost ≤ K*(z i+1)^D*c^10 := by
  obtain ⟨a,b,ha,hb,hr,H⟩ := cgCert
  obtain ⟨c,d,hc,hd,hq,J⟩ := scanCert
  have hp : Poly z (fun i => kapQ i.q i.k) := by
    unfold kapQ st8B uMax x0B
    repeat' first | with_reducible apply const | with_reducible exact hpwB | with_reducible exact chainB | with_reducible exact blockB | with_reducible exact recB | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have hρ := rhoPoly ha hb hc hd hp hr hq
  obtain ⟨K,D,h⟩ := (const 16).mul (LCpoly hρ (((const 2).mul numB).add (const 1)))
  exact ⟨K,D,fun i Mh T n hn hm ht =>
    (hash_cost _ _ _ _ _ _ (H i) (J i) Mh T n hn hm ht).trans (Nat.mul_le_mul_right _ (h i))⟩

end Foundations.MerkleDamgard.MDU
