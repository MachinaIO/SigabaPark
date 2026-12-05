import Definitions.Def_Foundations_OPRFOneMoreCacheExecution
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Public cache, journal and submachine budgets for the one-more DH tape
Use one public bound for the number of records, address and group sizes, and
digest width. Framing both persistent tables and the candidate list requires
quadratic space in that bound. All four native tape costs are polynomial in
the same public bound, with constants independent of the group and table. -/
namespace Foundations.OPRFOneMoreCacheCapacity
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreOutputTape
open OPRFOneMoreCacheTapes FSCacheTape Cascade.RedLookup MerkleBounds
variable {G Y : Type} [DecidableEq G]

def limit (T : ℕ) := 40*(T+1)^2

theorem table_width (T : ℕ) (t : ROM.Table) (hm : t.length≤T)
    (hk : ∀ e∈t,e.1.length≤4*T+2 ∧ e.2.length≤4*T+2) : (wire t).length≤limit T := by
  have bound := length_tableWord (16*T+14) (FSCacheTape.tagged t) (by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    have a := hk e he
    simp [GGMHM.EntOK,GGM.encE,PRFMAC.length_three];omega)
  change (tableWord (FSCacheTape.tagged t)).length≤_
  apply bound.trans
  simp [FSCacheTape.tagged]
  exact (Nat.mul_le_mul_right _ hm).trans (by unfold limit;nlinarith)

theorem digest_width (T : ℕ) (code : G ↪ Word) (s : Cache Word G Word)
    (ht : s.second.length≤T) (width : ∀ g,(code g).length≤T)
    (entries : ∀ e∈s.second,e.1.1.length≤T ∧ e.2.length≤T) :
    (wire (secondTable code s)).length≤limit T := by
  apply table_width _ _ (by simpa [secondTable] using ht)
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  have a := entries z hz
  have b := width z.1.2
  simp [secondKey,PRFMAC.length_two];omega

theorem journal_width (T : ℕ) (C : Codec G Y) (s : Cache Word G Y)
    (hf : s.first.length≤T) (hs : s.second.length≤T) (width : ∀ g,(C.group g).length≤T) :
    (output C s).length≤limit T := by
  unfold output
  apply (Glue.length_encodeTuple_le _ (4*T+2) ?_).trans
  · simp [rows];exact (Nat.mul_le_mul_right _ hs).trans (by unfold limit;nlinarith)
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
    letI : BEq Word := instBEqOfDecidableEq
    have ix : ((inputs s).idxOf e.1.1) ≤ T := (List.idxOf_le_length ..).trans (by simpa [inputs] using hf)
    have hg := width e.1.2
    simp [row,assign,PRFMAC.length_two,unary];omega

noncomputable def work (T ell : ℕ) := (probe T (limit T)).cost + (given T (limit T)).cost +
  (FSCacheTape.machine T (limit T) ell).cost + (OPRFOneMoreOutputTape.machine (limit T)).cost

theorem cost : ∃ K d : ℕ,∀ T ell,ell≤T → work T ell≤K*(T+1)^d := by
  let z : ℕ → ℕ := id
  have idP : Poly z (fun i => i) := linear (by intro i; exact Nat.le_succ _)
  have n : Poly z limit := (const 40).mul ((idP.add (const 1)).pow 2)
  let F := fun T => GGMHM.KM*((4*limit T+2)+2*(8*((4*limit T+2)+1)+2)+
    (T*(32*(limit T+1)+25)+1+(3*(5*((limit T+1)+1)+2)+1))+2)^2 +
    GGMHM.KM*(500*(T+1)*(FSCacheTape.bound (limit T)+1))^2 +
    GGMHM.KM*(400*(T+1)*(FSCacheTape.bound (limit T)+1)+3*T)^2+
    GGMHM.KM*(300*(limit T+1))^2
  have P : Poly z F := by
    unfold F FSCacheTape.bound
    with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  obtain ⟨K,d,h⟩ := P
  refine ⟨K,d,fun T ell he => ?_⟩
  apply (show work T ell≤F T from ?_).trans (h T)
  apply Nat.add_le_add _ (OPRFOneMoreOutputTape.cost _)
  apply Nat.add_le_add _ ((FSCacheTape.cost T (limit T) ell).trans (by gcongr))
  exact Nat.add_le_add (cost_lookupM ..) (given_cost ..)

end Foundations.OPRFOneMoreCacheCapacity
