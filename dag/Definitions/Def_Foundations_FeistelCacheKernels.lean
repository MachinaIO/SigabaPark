import Definitions.Def_Foundations_FeistelCacheWire

namespace Foundations.FeistelCacheKernels
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GGMHM GlueP NonceSealTape
open ROMKDF
def h (n : ℕ) : ROM.Params := ⟨n+2,n⟩
def N (T n : ℕ) (F : Fin 3 → Machine) :=
  T+n+1+CacheEncoding.storeCap (h n) (T+1) (n+2)+∑ i,(F i).time
abbrev good (T n : ℕ) := BoundedHost.Good (h n) (T+1) (n+2)
abbrev enc (T : ℕ) := CacheEncoding.enc (T+1)

noncomputable def swap (B : ℕ) := parseM [1,2] (frmL 41 (width B) [2,1]) (width B) (width B)
theorem swap_law (B : ℕ) (a b : W) (ha : a.length≤B) (hb : b.length≤B) :
    (swap B).run (encodeTuple [a,b])=PMF.pure (encodeTuple [b,a]) := by
  rw [swap,run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  rw [run_frmL_full 41 (width B) [2,1] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp,Function.update_apply,width] <;> omega)]
  simp [ld,updApp,clrL,Function.update_apply]

noncomputable def cached (T n B : ℕ) (j : Fin 3) :=
  (FeistelCacheWire.prep j n B).andThenLin (HashHandler.machine (h n) (T+1) (n+2))
noncomputable def localM (B : ℕ) (M : Machine) := (swap B).andThenLin (Carry.onFirst M (width B))
def addr (n : ℕ) (j : Fin 3) (q : W) := FeistelCacheWire.code n (j,PRF.wordFun n q)
theorem addr_len (n : ℕ) (j : Fin 3) (q : W) : (addr n j q).length=n+2 := by
  simp [addr,FeistelCacheWire.code,FeistelCacheWire.tag,PRF.funWord]
noncomputable def transition (T n : ℕ) (j : Fin 3) (q : W) (s : ROM.State) :=
  BoundedHost.hash (h n) (T+1) (addr n j q) s

theorem cached_law (T n B : ℕ) (j : Fin 3) (q : W) (s : ROM.State) (ok : good T n s)
    (hn : n≤B) (hq : q.length≤B) (hs : (enc T s).length≤B) :
    (cached T n B j).run (encodeTuple [enc T s,q])=
      (transition T n j q s).map (fun z => encodeTuple [z.1,enc T z.2]) := by
  rw [cached,Machine.run_andThenLin,FeistelCacheWire.prepare _ _ _ _ _ hn hq hs,PMF.pure_bind]
  exact HashHandler.law _ _ _ _ _ (by change (addr n j q).length≤_;rw [addr_len];omega) ok

theorem local_law (B : ℕ) (M : Machine) (q st : W) (hq : q.length≤B) (hs : st.length≤B) :
    (localM B M).run (encodeTuple [st,q])=(M.run q).map (fun w => encodeTuple [w,st]) := by
  rw [localM,Machine.run_andThenLin,swap_law _ _ _ hs hq,PMF.pure_bind]
  exact Carry.run_onFirst M (width B) q (encodeTuple [st]) (by simp [GGM.length_encodeTuple',width];omega)

end Foundations.FeistelCacheKernels
