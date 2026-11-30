import Definitions.Def_Foundations_CramerShoup_CipherDomain
import Definitions.Def_Foundations_CramerShoup_Clip
import Definitions.Def_Foundations_CramerShoup_Select
import Definitions.Def_Foundations_QFetchU

/-! # A component bundle with distinct cipher and PKE message domains

The symmetric machine returns its one-bit message. The PKE message domain
admits both bits and the symmetric game message domain is empty.
-/
namespace Foundations.CSM.DomainExample
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 4096

private def blank : XProg 1 := .prog (.prim (.clear 0))
private noncomputable def inert {ι : Type} (sig : ι → AlgSig) : Impl sig where
  machine _ := Kit.machineC blank 0 0 0
  deterministic _ _ := Kit.deterministic_machineC _ (by rfl) _ _ _

def group : DLog.ZpParams := ⟨3,2,2,[]⟩
theorem valid : group.Valid := by unfold DLog.ZpParams.Valid group; decide

noncomputable def base : CramerShoup.Comp where
  P := group
  p := ⟨0,{1}⟩
  pH := ⟨0,0,{4*group.width+2},0⟩
  hH := inert _
  pK := ⟨0,{[]},{[]},by simp,by simp,0⟩
  h := inert _
  pC := ⟨0,0,∅⟩
  e := inert _
  ctLen := 1

noncomputable def selectRoute (i : ℕ) (framed : Bool) : Route (Nb base) :=
  (Route.copy 3 0).seq ((Select.fetch i).seq (if framed then Route.write 1 4 else Route.copy 1 4))

theorem select_law (pre : List (List Bool)) (m : List Bool) (f : Bool)
    (hs : Fits base (pre ++ [m])) (hl : (pre ++ [m]).length ≤ 64) :
    ((selectRoute pre.length f).machine base).run (encodeTuple (pre ++ [m])) =
      PMF.pure (if f then encodeTuple [m] else m) := by
  have lens := fits_lt base hs
  have hm := lens m (by simp)
  rw [Route.run_machine_le base _ (fits_input base hs hl),selectRoute,Route.seq,run_seq,
    Route.run_copy 3 0 _ (x := encodeTuple (pre ++ [m])) (by simp [inputStore]),Route.seq,run_seq,
    Select.run_fetch _ pre m [] (by simp) (by simp [inputStore]) (by simp [inputStore])
      (fun w hw => lens w (by simp [hw])) hm]
  cases f
  · simp [Route.copy,run_prim,Prim.apply,inputStore]
  · simp only [ite_true,Bool.true_eq]
    rw [Route.run_write (by decide) _ [] m (by simp [inputStore]) (by simp) hm.le]
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil]

noncomputable def bundle : CramerShoup.Comp := {base with e :=
  {machine := fun _ => (selectRoute 2 true).machine base,
   deterministic := fun _ _ => Route.deterministic _ _}}

theorem domain : ∀ a b : ℕ, a < bundle.P.q → b < bundle.P.q →
    TCRHash.IsMsg bundle.pH (encodeTuple [bundle.P.elt a,bundle.P.elt b]) := by
  intro a b _ _
  change (encodeTuple [base.P.elt a,base.P.elt b]).length ∈ ({4*base.P.width+2} : Finset ℕ)
  simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,length_elt]; omega

theorem echo (b : Bool) : AE.enc bundle.pC bundle.e [] [b] = PMF.pure [b] := by
  have hs : Fits base [pwC base,[],[b]] := by
    have hp : (pwC base).length ≤ Sz base := by unfold Sz; omega
    have h1 := width_le_Sz base
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> (try simp only [List.length_nil,List.length_cons]) <;> omega
  have h := select_law [pwC base,[]] [b] true hs (by simp)
  change ((selectRoute 2 true).machine base).run (encodeTuple [pwC base,[],[b]]) =
    PMF.pure (encodeTuple [[b]]) at h
  simp only [AE.enc,out1,Impl.run,PMF.map_comp]
  change PMF.map _ (((selectRoute 2 true).machine base).run (encodeTuple [pwC base,[],[b]])) = _
  rw [h,PMF.pure_map]
  change PMF.pure ((decodeTuple [[b]].length (encodeTuple [[b]])).getD 0 []) = _
  rw [decodeTuple_encodeTuple]; rfl

def query := encodeTuple [[false],[true]]
def replyBound := 6*group.width+6
noncomputable def readReply := (selectRoute 3 false).machine base
noncomputable def adversary : Machine 2 :=
  QFetchU.machine [] 1 (QFetchU.machine query replyBound readReply)

theorem reply_length (v w tag : List Bool) (b : Bool)
    (hv : v.length = group.width) (hw : w.length = group.width) (ht : tag.length = group.width) :
    (encodeTuple [v,w,tag,[b]]).length ≤ replyBound := by
  simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,hv,hw,ht,replyBound]; omega

theorem read_reply (v w tag : List Bool) (b : Bool)
    (hv : v.length = group.width) (hw : w.length = group.width) (ht : tag.length = group.width) :
    readReply.run (encodeTuple [v,w,tag,[b]]) = PMF.pure [b] := by
  apply select_law [v,w,tag] [b] false
  · have h : group.width+1 ≤ Sz base := width_le_Sz base
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp_all <;> omega
  · simp

end Foundations.CSM.DomainExample
