import Definitions.Def_Foundations_IDForkBankWires
import Definitions.Def_Foundations_LamportPostU
/-! # Tape operations for variable-length host packets
Duplicating, exchanging, framing and inspecting words preserves empty
fields. The projection instructions also specify behavior on malformed inputs. -/
namespace Foundations.IDHostPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open GGMHM GlueP ElGamalM Cascade.PacketRoute Yao.PrepWriter ShamirRoot
abbrev W := List Bool
def dupP (n : ℕ) : Prog 42 := .prim (.copy 1 0) ⨾ frmL 41 n [0,1]
noncomputable def dup (n : ℕ) : Stage :=
  ⟨pM (dupP n) n,_,cost_pM_le _ (show (dupP n).LoopFree from ⟨trivial,lf_frmL ..⟩) _⟩
theorem dup_run (n : ℕ) (w : W) (hw : w.length≤n) :
    (dup n).M.run w=PMF.pure (encodeTuple [w,w]) := by
  change (pM (dupP n) n).run w=_
  have lf : (dupP n).LoopFree := ⟨trivial,lf_frmL ..⟩
  have cf : (dupP n).CoinFree := Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩
  rw [run_pM_law _ lf _ _ hw,law_eq_run_of_coinFree _ cf,PMF.pure_map,dupP,run_seq,run_prim,
    run_frmL_full _ _ _ _ (by decide) (by decide) (by simp [Prim.apply,inputStore,hw])]
  simp [Prim.apply,inputStore,clrL]
def partP (head : Bool) (n : ℕ) : Prog 42 := rdN 41 0 39 (n+1) ⨾
  (if head then .nop 40 else .prim (.copy 41 0))
theorem part_lf (head : Bool) (n : ℕ) : (partP head n).LoopFree := by
  cases head <;> exact ⟨lf_rdN ..,trivial⟩
theorem part_cf (head : Bool) (n : ℕ) : (partP head n).CoinFree := by
  cases head <;> exact Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,rfl⟩
noncomputable def part (head : Bool) (n : ℕ) : Stage := ⟨pM (partP head n) n,_,cost_pM_le _ (part_lf ..) _⟩
theorem part_run (head : Bool) (n : ℕ) (w : W) (hw : w.length≤n) :
    (part head n).M.run w=PMF.pure (if head then unframe w else dropFrame w) := by
  rw [part,run_pM_law _ (part_lf ..) _ _ hw,law_eq_run_of_coinFree _ (part_cf ..),PMF.pure_map,
    partP,run_seq,HashSignS.run_rdN_gen (by decide) (by decide) (by decide) _ _ (by simp [inputStore]) (by simp [inputStore];omega)]
  cases head <;> simp [run_nop,run_prim,Prim.apply,inputStore]
noncomputable def swap (n : ℕ) := route n [1,2] (tuple [field n 2,field n 1])
theorem swap_run (n : ℕ) (a b : W) (hw : (encodeTuple [a,b]).length≤n) :
    (swap n).M.run (encodeTuple [a,b])=PMF.pure (encodeTuple [b,a]) := by
  have ha := (field_len [a,b] a (by simp)).trans hw
  have hb := (field_len [a,b] b (by simp)).trans hw
  rw [swap,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hw]
  simp [value_tuple,field,slice,env,port,ld,updApp,List.take_of_length_le,ha,hb]
def span (n : ℕ) (f g : Stage) := 10*(n+f.bound+g.bound+1)
noncomputable def pair (n : ℕ) (f g : Stage) :=
  let L := span n f g
  ShamirRoot.seq (dup n) (ShamirRoot.seq (first L f) (ShamirRoot.seq (swap L) (ShamirRoot.seq (first L g) (swap L))))
theorem size_of_support (f : Stage) (x a : W) (ha : a∈(f.M.run x).support) : a.length≤f.bound :=
  (MLoop.length_le_time_of_mem_run f.M x a ha).trans ((Nat.le_add_right f.M.time f.M.descLen).trans f.cost)
theorem pair_run (n : ℕ) (f g : Stage) (w : W) (hw : w.length≤n) :
    (pair n f g).M.run w=(f.M.run w).bind fun a => (g.M.run w).map fun b => encodeTuple [a,b] := by
  rw [pair,followed _ _ _ _ (dup_run _ _ hw),ShamirRoot.seq,Machine.run_andThenLin,
    first_run _ _ _ [w] (by simp [GGM.length_encodeTuple',span];omega),PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  have al := size_of_support _ _ _ ha
  simp only [Function.comp_apply]
  rw [followed _ _ _ _ (swap_run _ _ _ (by simp [GGM.length_encodeTuple',span];omega)),
    ShamirRoot.seq,Machine.run_andThenLin,first_run _ _ _ [a] (by simp [GGM.length_encodeTuple',span];omega),
    PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro b hb
  have bl := size_of_support _ _ _ hb
  exact swap_run _ _ _ (by simp [GGM.length_encodeTuple',span];omega)
end Foundations.IDHostPacket
