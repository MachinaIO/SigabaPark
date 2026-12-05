import Definitions.Def_Foundations_OAEPOriginalPublic
/-! A public transcript decryption script runs against a single shared
lazy ROM. Re-encryption only evaluates valid checksum candidates, in
log order, stopping on the first matching ciphertext. -/
namespace Foundations.OAEPTranscriptSearch
open SigabaNeo Cslib ROM OAEPPlusROM OAEPJournalInterpreter OAEPSharedScripts OAEPChecksumTables
open OAEPChecksumSearch OAEPHonestChecks OAEPExposureLedger OAEPSharedPorts

def scan (sa : Bool) (w : Widths) (F : Word → Word) (y : Word) : List Witness → Script (Option Word)
  | [] => pure none
  | (r,m)::rs => do
    let x ← padScript sa w m r
    if F x=y then pure (some m) else scan sa w F y rs

theorem mask_word (sa : Bool) (w : Widths) (a t : OAEPExposureLedger.Table w) (r m : Word)
    (hr : r.length=w.seed) (hm : m.length=w.msg) :
    word sa (g sa w (mix w a t)) (h w (mix w a t)) (sumAt w (mix w a t)) r m=
      word sa (g sa w a) (h w a) (checksum w t) r m := by
  have hg : g sa w (mix w a t)=g sa w a := by funext v;simp [g,raw_mix,tagged]
  have hh : h w (mix w a t)=h w a := by funext v;simp [h,raw_mix,tagged]
  rw [hg,hh]
  have sum (x : Word) (fit : (false::true::x).length≤(params w).maxInput) :
      sumAt w (mix w a t) x=checksum w t x := by
    rw [sumAt,raw_mix];simp only [tagged,ite_true,checksum,rawAt,dif_pos fit,OAEPChecksumClient.tag]
  cases sa <;> simp only [word,Bool.false_eq_true,ite_false,ite_true,oaep,saep] <;>
    rw [sum _ (by simp [params,hm,hr];omega)]

theorem scan_law (sa : Bool) (w : Widths) (a t : OAEPExposureLedger.Table w) (F : Word → Word) (y : Word) (rs : List Witness)
    (valid : ∀ rm∈rs,rm.1.length=w.seed ∧ rm.2.length=w.msg) :
    eager (params w) (mix w a t) (scan sa w F y rs) = PMF.pure
      ((rs.find? fun rm => decide (F (word sa (g sa w a) (h w a) (checksum w t) rm.1 rm.2)=y)).map Prod.snd) := by
  induction rs with
  | nil => rfl
  | cons rm rs ih =>
    obtain ⟨r,m⟩ := rm
    obtain ⟨hr,hm⟩ := valid (r,m) (by simp)
    have tail := ih (fun v hv => valid v (List.mem_cons_of_mem _ hv))
    simp only [scan,eager,OracleComp.interpret_bind,Probability.PMF.monad_bind_eq_bind]
    change ((eager _ _ (padScript sa w m r)).bind _) = _
    rw [eager_seal,mask_word sa w a t r m hr hm,PMF.pure_bind]
    by_cases eq : F (word sa (g sa w a) (h w a) (checksum w t) r m)=y
    · simp [eq,List.find?_cons]
    · simpa [eq,List.find?_cons,eager] using tail

theorem public_law (sa : Bool) (w : Widths) (a t : OAEPExposureLedger.Table w) (F : Word → Word) (y : Word) (log : List Word) :
    eager (params w) (mix w a t) (scan sa w F y (log.filterMap (splitKey sa w)))=
      PMF.pure (search sa w (g sa w a) (h w a) (checksum w t) F log y) := by
  apply scan_law;intro rm mem
  obtain ⟨q,_,hq⟩ := List.mem_filterMap.mp mem
  obtain ⟨hr,hm,_⟩ := fields sa w q rm.1 rm.2 hq
  exact ⟨hr,hm⟩
end Foundations.OAEPTranscriptSearch
