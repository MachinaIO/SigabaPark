import Definitions.Def_Foundations_OAEPGuardedCacheGame
import Definitions.Def_Foundations_OAEPTDFPublicSearch

/-! At a fixed cache, the checked guarded decryption reply is determined by
the public forward map and cached mask values. The result covers cache
misses, failed image checks and malformed decoded words. -/
namespace Foundations.OAEPGuardedCacheReply
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPMaskingROM
open OAEPGuardedCacheGame OAEPTDFPublicSearch
open scoped ENNReal

def untag (b : Bool) : Word → Option Word
  | [] => none
  | a::x => if a=b then some x else none
def keys (tab : Table) (b : Bool) := (tab.map Prod.fst).filterMap (untag b)
def maskAt (tab : Table) (b : Bool) (n : ℕ) (x : Word) := ((tab.lookup (b::x)).getD []).take n

theorem present (tab : Table) (b : Bool) (x : Word) :
    x∈keys tab b ↔ (tab.lookup (b::x)).isSome := by
  induction tab with
  | nil => simp [keys]
  | cons kv tab ih =>
    obtain ⟨a,v⟩ := kv
    cases a with
    | nil => simpa [keys,untag,List.lookup] using ih
    | cons t w =>
      by_cases ht : t=b
      · subst t
        by_cases hx : x=w
        · subst x;simp [keys,untag,List.lookup]
        · simpa [keys,untag,List.lookup,hx,beq_eq_false_iff_ne.mpr hx] using ih
      · have ne : b::x≠t::w := by simp [Ne.symm ht]
        simpa [keys,untag,List.lookup,ht,beq_eq_false_iff_ne.mpr ne] using ih

def lookupPair (f : Format) (tab : Table) (t v : Word) :=
  let r := OTP.xorWord t (maskAt tab true f.h v)
  if r∈keys tab false ∧ v∈keys tab true then
    OAEPData.read f.z f.digest (OTP.xorWord v (maskAt tab false f.z r)) else none

theorem pair (f : Format) (t v : Word) (ht : t.length=f.h) (hv : v.length=f.z) (st : ROM.State) :
    (read f t v st).map Prod.fst=PMF.pure (lookupPair f st.table t v) := by
  classical
  cases hr : st.table.lookup (true::v) with
  | none =>
    simp [OAEPGuardedCacheGame.read,lookupPair,present,hr,PMF.map_comp,Function.comp_def]
    exact PMF.map_const ..
  | some raw =>
    let r := OTP.xorWord t (raw.take f.h)
    have rr := hit (params f.h f.z) true v raw f.h st (by simp [code,params,hv]) hr
    have lr : r.length=f.h := by simp [r,ht]
    cases hs : st.table.lookup (false::r) with
    | none =>
      simp only [OAEPGuardedCacheGame.read,unpad,StateT.bind,StateT.pure,bind,pure,rr,PMF.pure_bind,PMF.map_bind,
        PMF.pure_map,show OTP.xorWord t (raw.take f.h)=r from rfl,hs,hr,Option.isSome_none,Option.isSome_some,
        Bool.and_false,ite_false]
      simp [lookupPair,present,maskAt,hr,show OTP.xorWord t (raw.take f.h)=r from rfl,hs,PMF.map,Function.comp_def,PMF.bind_const]
    | some w =>
      have rs := hit (params f.h f.z) false r w f.z (record false st (true::v))
        (by simp [code,params,lr]) (show (record false st (true::v)).table.lookup (code false r)=some w from hs)
      simp only [OAEPGuardedCacheGame.read,unpad,StateT.bind,StateT.pure,bind,pure,rr,PMF.pure_bind,PMF.map_bind,PMF.pure_map,
        show OTP.xorWord t (raw.take f.h)=r from rfl,code]
      simp [rs,lookupPair,present,maskAt,hr,show OTP.xorWord t (raw.take f.h)=r from rfl,hs]

def answer (f : Format) (F : Word → Word) (st : ROM.State) (y : Word) :=
  OAEPGuardedSearch.decryptPublic f.h f.z f.digest F (maskAt st.table true f.h) (maskAt st.table false f.z)
    (keys st.table false) (keys st.table true) y

theorem reply (f : Format) (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (pk sk : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (dom : uniformDomain f D) (c : Word) (st : ROM.State) :
    (decryptCached f D pk sk c st).map Prod.fst=PMF.pure (answer f (forward D pk) st c) := by
  unfold answer
  rw [OAEPTDFPublicSearch.guarded f D hc pk sk hk dom]
  simp only [decryptCached,StateT.bind,StateT.lift,StateT.pure,bind,pure,forward_law,inverse_law,PMF.pure_bind]
  by_cases eq : forward D pk (inverse D sk c)=c
  · cases parsed : OAEPData.split f.h f.z (inverse D sk c) with
    | none => simp [eq,parsed,OAEPGuardedSearch.checked,StateT.pure,pure]
    | some a =>
      obtain ⟨ht,hv,_⟩ := OAEPGuardedSearch.split_spec _ _ _ a.1 a.2 parsed
      simpa [eq,parsed,OAEPGuardedSearch.checked,lookupPair] using pair f a.1 a.2 ht hv st
  · cases parsed : OAEPData.split f.h f.z (inverse D sk c) <;> simp [eq,parsed,OAEPGuardedSearch.checked,StateT.pure,pure]

theorem state_law (f : Format) (D : Trapdoor) (pk sk c : Word) (st : ROM.State) :
    (decryptCached f D pk sk c st).map Prod.snd=(decrypt f D pk sk c st).map Prod.snd := by
  simp only [decryptCached,decrypt,StateT.lift,StateT.bind,bind,pure,forward_law,inverse_law,PMF.pure_bind]
  split
  · rfl
  · cases eq : OAEPData.split f.h f.z (inverse D sk c) with
    | none => rfl
    | some a =>
      obtain ⟨t,v⟩ := a
      simp [OAEPGuardedCacheGame.read,PMF.map_comp,PMF.map_bind,StateT.bind,bind,StateT.pure,pure,
        Function.comp_def,PMF.map,PMF.bind_bind]

theorem replace (f : Format) (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (pk sk : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) (dom : uniformDomain f D) (c : Word) (st : ROM.State) :
    let μ := decrypt f D pk sk c st
    decryptCached f D pk sk c st=μ.map (fun z => (answer f (forward D pk) st c,z.2)) := by
  intro μ
  let H := decryptCached f D pk sk c st
  let v := answer f (forward D pk) st c
  have fixed (z : Option Word × ROM.State) (hz : z∈H.support) : z.1=v := by
    have mem : z.1∈(H.map Prod.fst).support := (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
    rw [show H.map Prod.fst=PMF.pure v from reply f D hc pk sk hk dom c st] at mem
    exact (PMF.mem_support_pure_iff ..).mp mem
  have h : H.map id=H.map (fun z => (v,z.2)) := by
    apply Probability.PMF.map_congr_on_support;intro z hz;rw [←fixed z hz];rfl
  have updated := congrArg (PMF.map (v,·)) (state_law f D pk sk c st)
  rw [PMF.map_id] at h
  have same : H=μ.map (fun z => (v,z.2)) := h.trans (by simpa [PMF.map_comp,Function.comp_def] using updated)
  exact same

noncomputable def refresh (f : Format) (D : Trapdoor) (pk sk c : Word) : ROM.Game (Option Word) :=
  fun st => (decrypt f D pk sk c st).map (fun z => (answer f (forward D pk) st c,z.2))

noncomputable def game (f : Format) (D : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen D.t D.impl).bind fun k =>
    ROM.runAdversary (params f.h f.z) A
      (scheme (fun m => decide (OAEPData.valid f.z f.digest m)) (encrypt f D k.1)
        (refresh f D k.1 k.2) b)
      (encodeTuple [TDF.paramsWord D.t,unary f.h,unary f.z,f.digest,k.1]) ([],empty)

theorem adaptive (f : Format) (D : Trapdoor) (hc : TDF.Correct D.t D.impl) (dom : uniformDomain f D)
    (A : Machine 3) (b : Bool) :
    CloseTo (OAEPGuardedGame.game f D A b) (game f D A b) (A.time*loss f (3*A.time)) := by
  have same : OAEPGuardedCacheGame.game f D A b=game f D A b := by
    apply Probability.PMF.bind_congr_on_support;intro k hk
    have ext : decryptCached f D k.1 k.2=refresh f D k.1 k.2 := by
      funext c st;exact replace f D hc k.1 k.2 hk dom c st
    rw [ext]
  rw [←same];exact OAEPGuardedCacheGame.adaptive f D A b
end Foundations.OAEPGuardedCacheReply
