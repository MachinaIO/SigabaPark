import Definitions.Def_Foundations_OAEPTDFPublicSearch

/-! # Adaptive exposed-decryption games for fixed eager oracle replies
The public port records accepted addresses. The challenge port stores
each issued ciphertext for replay exclusion. All three services use the
same fixed raw-reply function and all adaptive calls see the updated log. -/
namespace Foundations.OAEPEagerPublicGame
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPPlusROM OAEPTDFPublicSearch
abbrev Journal := List Word × List Word

noncomputable def handler (p : Params) (raw : Word → Word) (valid : Word → Bool)
    (enc : Word → PMF Word) (dec : List Word → Word → Option Word) (bit : Bool)
    (q : Fin 3 × Word) (st : Journal) : PMF (Word × Journal) :=
  if q.1=2 then
    if q.2.length≤p.maxInput then PMF.pure (raw q.2,st.1,q.2::st.2) else PMF.pure ([],st)
  else if q.1=0 then
    match decodeArgs 2 q.2 with
    | some [m,n] => if valid m && valid n && decide (m.length=n.length) then
        (enc (if bit then n else m)).map (fun y => (y,y::st.1,st.2)) else PMF.pure ([],st)
    | _ => PMF.pure ([],st)
  else if q.2∈st.1 then PMF.pure ([],st) else PMF.pure (PKE.encResult (dec st.2 q.2),st)

def addresses (bit : Bool) (log : List Word) := log.filterMap fun q =>
  match q with
  | t::w => if t=bit then some w else none
  | [] => none

noncomputable def guardedDec (useInverse : Bool) (f : Format) (D : Trapdoor) (pk sk : Word)
    (raw : Word → Word) (log : List Word) :=
  let H := fun v => (raw (true::v)).take f.h
  let W := fun r => (raw (false::r)).take f.z
  if useInverse then OAEPGuardedSearch.checked f.h f.z f.digest (forward D pk) (inverse D sk) H W
    (addresses false log) (addresses true log)
  else OAEPGuardedSearch.decryptPublic f.h f.z f.digest (forward D pk) H W
    (addresses false log) (addresses true log)

noncomputable def guardedGame (useInverse : Bool) (f : Format) (D : Trapdoor) (pk sk : Word)
    (raw : Word → Word) (b : Bool) (A : Machine 3) (x : Word) :=
  let enc := fun m => (uniformWord f.h).map fun r => forward D pk (OAEPData.word f.h f.z
    (OAEPMaskingROM.mask (fun v => (raw (true::v)).take f.h) (fun v => (raw (false::v)).take f.z)
      r (OAEPData.block f.z f.digest m)))
  A.runWith (handler (OAEPMaskingROM.params f.h f.z) raw (fun m => decide (OAEPData.valid f.z f.digest m))
    enc (guardedDec useInverse f D pk sk raw) b) x ([],[])

theorem guarded_game (f : Format) (D : Trapdoor) (pk sk : Word) (hc : TDF.Correct D.t D.impl)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (domain : uniformDomain f D)
    (raw : Word → Word) (b : Bool) (A : Machine 3) (x : Word) :
    guardedGame false f D pk sk raw b A x=guardedGame true f D pk sk raw b A x := by
  have eq : guardedDec false f D pk sk raw=guardedDec true f D pk sk raw := by
    funext log y
    simp only [guardedDec,ite_true,Bool.false_eq_true,ite_false]
    apply OAEPTDFPublicSearch.guarded f D hc pk sk hk domain
  unfold guardedGame;rw [eq]

def maskG (w : Widths) (raw : Word → Word) (r : Word) := (raw (false::false::r)).take w.msg
def maskH (w : Widths) (raw : Word → Word) (s : Word) := (raw (true::false::s)).take w.seed
def checkT (w : Widths) (raw : Word → Word) (k : Word) := (raw (false::true::k)).take w.tag

noncomputable def plusDec (useInverse : Bool) (w : Widths) (D : Trapdoor) (pk sk : Word)
    (raw : Word → Word) (log : List Word) :=
  if useInverse then OAEPExposedDecryption.checked false w (maskG w raw) (maskH w raw) (checkT w raw)
    (forward D pk) (inverse D sk) log
  else OAEPChecksumSearch.search false w (maskG w raw) (maskH w raw) (checkT w raw) (forward D pk) log

noncomputable def plusGame (useInverse : Bool) (w : Widths) (D : Trapdoor) (pk sk : Word)
    (raw : Word → Word) (b : Bool) (A : Machine 3) (x : Word) :=
  let enc := fun m => (uniformWord w.seed).map fun r => forward D pk
    (OAEPChecksumSearch.word false (maskG w raw) (maskH w raw) (checkT w raw) r m)
  A.runWith (handler (params w) raw (fun m => decide (m.length=w.msg)) enc
    (plusDec useInverse w D pk sk raw) b) x ([],[])

theorem plus_game (w : Widths) (D : Trapdoor) (pk sk : Word) (hc : TDF.Correct D.t D.impl)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (domain : TDF.samp D.t D.impl pk=uniformWord (w.msg+w.tag+w.seed))
    (raw : Word → Word) (size : ∀ k,(raw k).length=(params w).outLen)
    (b : Bool) (A : Machine 3) (x : Word) :
    plusGame false w D pk sk raw b A x=plusGame true w D pk sk raw b A x := by
  have ht (k) : (checkT w raw k).length=w.tag := by simp [checkT,size,params]
  have eq : plusDec false w D pk sk raw=plusDec true w D pk sk raw := by
    funext log y;exact plus w D hc pk sk hk domain _ _ _ ht log y
  unfold plusGame;rw [eq]
end Foundations.OAEPEagerPublicGame
