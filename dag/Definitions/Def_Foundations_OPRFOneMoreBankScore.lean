import Definitions.Def_Foundations_OPRFOneMoreBankExecution

/-! # The physical challenge bank as the first stage of the one-more game
The continuation decodes the bank's public output. The challenger's private
ledger is threaded only into the target experiment. -/
namespace Foundations.OPRFOneMoreBankScore
open SigabaNeo ROM Cslib OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMorePreload
open OPRFOneMoreNativePorts OPRFOneMoreBankExecution
variable {G Y : Type}

noncomputable def tickets (C : Codec G Y) (n : ℕ) (w : Word) : List G :=
  ((decodeArgs n w).bind (List.mapM C.parse)).getD []

theorem parse (C : Codec G Y) (xs : List G) :
    tickets C xs.length (words C xs)=xs := by
  have hd := CPACipher.decodeArgs_encodeTuple (xs.map C.group)
  rw [List.length_map] at hd
  have hp : (xs.map C.group).mapM C.parse=some xs := by
    clear hd
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.mapM_cons,C.groupLaw,ih]; rfl
  simp [tickets,words,hd,hp]

theorem count (U : PMF G) (n : ℕ) : ∀ xs∈(bank U n).support,xs.length=n := by
  induction n with
  | zero => simp [bank]
  | succ n ih =>
    intro xs hx
    obtain ⟨v,_,hv⟩ := (PMF.mem_support_bind_iff ..).mp hx
    obtain ⟨ys,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    simp [ih ys hy]

theorem game [DecidableEq G] (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G)
    (fallback : G) (L : ℕ) (width : ∀ g,(C.group g).length≤L) (A : Machine 3) (x : Word) :
    let P := compile (replay C A A.time (A.machine.initialConfig x)) {}
    (((OPRFOneMoreBankTape.machine A.time L).runWith (oracle C U power) (unary A.time) {}).bind
      fun r => (target U V power (drain fallback P (tickets C A.time r.1)) r.2).map (targetWin power)) =
      (A.runWith (host C U V power) x ({},0)).map (fun r => sourceWin power r.2) := by
  intro P
  rw [joint _ _ _ _ _ width,PMF.bind_map]
  have law := score U V power fallback C A x
  change (target U V power (preload A.time (fun xs => drain fallback P xs)) {}).map (targetWin power) = _ at law
  rw [prefetched,PMF.map_bind] at law
  refine Eq.trans ?_ law
  apply Probability.PMF.bind_congr_on_support
  intro xs hx
  simp only [Function.comp_apply]
  rw [←count U A.time xs hx,parse]

end Foundations.OPRFOneMoreBankScore
