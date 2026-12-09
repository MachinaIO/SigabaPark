import Definitions.Def_Foundations_ThresholdCCADriver
import Definitions.Def_Foundations_ThresholdHostTransfer

/-! # Selecting the key embedding and finite capacities of the compiled CCA machine -/
namespace Foundations.ThresholdCCAParameters
open SigabaNeo Cslib Turing Threshold GenericThresholdDecC
open GenericThresholdSig (Word Key iid_support)
open ThresholdAuxiliaryKeys (Pair)
open ThresholdCCAPorts (Data)

structure Instance where
  p : ThresholdDec.Params
  b : PKE.Params
  S : Impl SecretSharing.sig
  E : Impl PKE.sig
  k : ℕ
  A : Machine 3
  j : Fin p.n
  outer : Bool
  x : Pair
  supp : x ∈ (ThresholdAuxiliaryKeys.sample (PKE.keyGen b E) j.val (p.n-j.val-1)).support
  l : List (Fin p.n)
  r : List (Fin p.n)
  order : List.finRange p.n=l++j::r
  index : l.length=j.val

namespace Instance
variable (i : Instance)
def hostCap := 2*(PKE.paramsWord i.b).length+2*PKE.cost i.E+2
noncomputable def time := (ThresholdOracleDriver.driver i.A (ThresholdDec.paramsWord i.p) i.hostCap 1).time
def raw (z : Key) (h : Fin i.p.n) := ((i.x.1++z::i.x.2).getD h.val ([],[])).2
noncomputable def core : Data :=
  ⟨i.p,i.b,i.S,i.E,i.k,i.j,i.outer,i.l,i.r,i.raw ([],[]),encodeTuple (i.x.1.map Prod.fst),
    encodeTuple (i.x.2.map Prod.fst),i.A.time,i.time,0⟩
noncomputable def data : Data := {i.core with B := i.core.allocation}


theorem lengths : i.x.1.length=i.j.val ∧ i.x.2.length=i.p.n-i.j.val-1 := by
  obtain ⟨a,b⟩ := (ThresholdAuxiliaryKeys.valid ..).mp i.supp
  exact ⟨(iid_support _ _ _ a).1,(iid_support _ _ _ b).1⟩

theorem raw_other (z : Key) (h : Fin i.p.n) (off : h≠i.j) : i.raw z h=i.raw ([],[]) h := by
  unfold raw
  by_cases lo : h.val < i.x.1.length
  · simp only [List.getD_append _ _ _ _ lo]
  · have le := Nat.le_of_not_gt lo
    rw [List.getD_append_right _ _ _ _ le,List.getD_append_right _ _ _ _ le]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show h.val-i.x.1.length≠0 by
      have := i.lengths.1;have : h.val≠i.j.val := fun he => off (Fin.ext he);omega)
    rw [hn];rfl

theorem fits : i.data.Fits := by
  obtain ⟨ha,hb⟩ := (ThresholdAuxiliaryKeys.valid ..).mp i.supp
  obtain ⟨la,ka⟩ := iid_support _ _ _ ha
  obtain ⟨lb,kb⟩ := iid_support _ _ _ hb
  have nd : (i.l++i.j::i.r).Nodup := i.order ▸ List.nodup_finRange _
  rw [List.nodup_append] at nd
  have nl : i.j∉i.l := fun hj => nd.2.2 i.j hj i.j (List.mem_cons_self ..) rfl
  have nr := (List.nodup_cons.mp nd.2.1).1
  refine ⟨le_rfl,i.order,nl,nr,i.index,?_,i.x.1.map Prod.fst,i.x.2.map Prod.fst,rfl,rfl,?_⟩
  · intro h hh
    have off : h≠i.j := by intro eq;subst h;exact (List.mem_append.mp hh).elim nl nr
    obtain ⟨z,hz⟩ := (PKE.keyGen i.b i.E).support_nonempty
    let keys := i.x.1++z::i.x.2
    have len : keys.length=i.p.n := by simp [keys,la,lb];omega
    have idx : h.val < keys.length := by rw [len];exact h.isLt
    have mem := List.getElem_mem idx
    have good : keys[h.val] ∈ (PKE.keyGen i.b i.E).support := by
      rcases List.mem_append.mp mem with a|b
      · exact ka _ a
      · rcases List.mem_cons.mp b with a|b
        · exact a ▸ hz
        · exact kb _ b
    refine ⟨keys[h.val],good,?_⟩
    change _=i.raw ([],[]) h
    rw [←i.raw_other z h off]
    simp only [raw,←show keys=i.x.1++z::i.x.2 from rfl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem idx,Option.getD_some]
  · change (i.x.1.map Prod.fst).length+1+(i.x.2.map Prod.fst).length=i.p.n;simp [la,lb];omega

theorem encryption_width (bit : Bool) (z : Key) (q : Word) (s : List Word) (y : Word × List Word)
    (hy : y∈(PKE.ccaOracle i.b i.E false bit z.1 z.2 (PKE.encOp,q) s).support) : y.1.length≤PKE.cost i.E := by
  simp only [PKE.ccaOracle,ite_true,Bool.false_eq_true,false_and,ite_false] at hy
  split at hy
  next μ hm =>
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    unfold PKE.encAnswer at hm
    split at hm
    · split at hm
      · cases hm;exact (ElGamalR.length_out1_le i.E PKE.Alg.enc _ _ c hc).trans (by unfold PKE.cost;omega)
      · cases hm
    · cases hm
  next => obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;simp

end Instance
end Foundations.ThresholdCCAParameters
