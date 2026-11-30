import Definitions.Def_Foundations_RandomNoncePRFGame
import Definitions.Def_Foundations_NonceOpenTape

/-! Sample the published nonce alongside the raw query. Preserve both until
the fresh-key LOR oracle answers, then check admission before publication. -/
namespace Foundations.RandomNonceExposeWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM NonceSealTape

def route (N : ℕ) : Prog 42 :=
  .prim (.copy 3 2) ⨾ frmL 6 (width N) [3,38] ⨾ frmL 41 (width N) [2,6]
theorem routeF (N : ℕ) : (route N).LoopFree ∧ (route N).CoinFree :=
  ⟨⟨trivial,lf_frmL ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩
noncomputable def pre (N v : ℕ) := parseCM [1,2] v (route N) (width N) (width N)
def fields (q z : W) := (q,encodeTuple [q,z])
theorem pre_law (N v : ℕ) (q : W) (hq : q.length≤N) (hv : v≤N) :
    (pre N v).run (encodeTuple [[],q]) = ((uniformWord v).map (fields q)).map RandomNonceChallengeTape.pack := by
  rw [pre,run_parseCM _ (by unfold Reserved;decide) _ _ (routeF N).1 (routeF N).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega),PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  have := BitString.length_of_mem_support_uniformList hz
  simp only [route,run_seq,run_prim]
  rw [run_frmL_full 6 (width N) [3,38] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Prim.apply,ld,updApp,Function.update_apply,width] <;> omega)]
  rw [run_frmL_full 41 (width N) [2,6] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Prim.apply,ld,updApp,Function.update_apply,clrL,GGM.length_encodeTuple',width] <;> omega)]
  simp [fields,RandomNonceChallengeTape.pack,Prim.apply,ld,updApp,clrL,Function.update_apply]

def unwrap (N : ℕ) : Prog 42 :=
  rdL 1 39 (width N) [4,5] ⨾ frmL 41 (width N) [2,5,3]
theorem unwrapF (N : ℕ) : (unwrap N).LoopFree ∧ (unwrap N).CoinFree :=
  ⟨⟨lf_rdL ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,cf_frmL ..⟩⟩
noncomputable def unwrapM (N : ℕ) := parseM [1,2,3] (unwrap N) (width N) (width N)
theorem unwrap_law (N : ℕ) (o : Option W) (c z : W) (hm : (o.getD []).length≤N) (hc : c.length≤N)
    (hz : z.length≤N) :
    (unwrapM N).run (encodeTuple [MultiKeyQueryTape.packet o,c,z]) =
      PMF.pure (encodeTuple [c,EtMM.flagW o.isSome,z]) := by
  have hf : (EtMM.flagW o.isSome).length≤1 := by cases o <;> simp [EtMM.flagW]
  rw [unwrapM,run_parseM _ (by unfold Reserved;decide) _ (unwrapF N).1 (unwrapF N).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> simp [MultiKeyQueryTape.packet,GGM.length_encodeTuple',width] <;> omega)
    (by simp [MultiKeyQueryTape.packet,GGM.length_encodeTuple',width];omega)]
  congr 1
  simp only [unwrap,run_seq]
  rw [run_rdL (by decide) (width N) [4,5] [encodeTuple [o.getD []],EtMM.flagW o.isSome] [] _ rfl (by decide) (by decide)
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> simp [GGM.length_encodeTuple',width] <;> omega)
    (by simp [ld,updApp,Function.update_apply,MultiKeyQueryTape.packet]) (by simp [ld,updApp,Function.update_apply])]
  rw [run_frmL_full 41 (width N) [2,5,3] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,clrL,Function.update_apply,width] <;> omega)]
  simp [ld,updApp,clrL,Function.update_apply]

noncomputable def post (E : Cipher.Params) (T N : ℕ) :=
  (NonceOpenTape.swapM N).andThenLin ((Carry.onFirst (MultiKeyQueryTape.machine E false T) (width N)).andThenLin
    ((unwrapM N).andThenLin (RandomNonceResponseTape.endM N)))

theorem post_law (E : Cipher.Params) (T N : ℕ) (c q z : W) (hc : c.length≤N) (hq : q.length≤T) (ht : T≤N)
    (hz : z.length≤N) (hm : EtMR.maxL E.msgLens≤N) (hn : 1≤N) :
    (post E T N).run (encodeTuple [c,q,z]) = PMF.pure (encodeTuple [
      RandomNonceResponseTape.publish (EtMM.flagW (CPACipher.lorPair E false q).isSome) c z,[]]) := by
  let o := CPACipher.lorPair E false q
  have hx : (o.getD []).length≤N := by
    cases h : CPACipher.lorPair E false q with
    | none => simp [o,h]
    | some m =>
      obtain ⟨x,y,_,hx,hy,e⟩ := CTRR.lorPair_some E h
      simp only [o,h,Option.getD_some,e]
      split
      · exact (EtMR.le_maxL _ hy).trans hm
      · exact (EtMR.le_maxL _ hx).trans hm
  have hf : (EtMM.flagW o.isSome).length≤1 := by cases o <;> simp [EtMM.flagW]
  have run3 : (Carry.onFirst (MultiKeyQueryTape.machine E false T) (width N)).run (encodeTuple [q,c,z]) =
      ((MultiKeyQueryTape.machine E false T).run q).map (fun y => encodeTuple [y,c,z]) :=
    Carry.run_onFirst _ _ q (encodeTuple [c,z]) (by simp [encodeTuple_cons,encodeTuple_nil,length_frame,width];omega)
  rw [post,Machine.run_andThenLin,NonceOpenTape.swap_law _ _ _ _ hc (hq.trans ht) hz,PMF.pure_bind,
    Machine.run_andThenLin,run3,
    MultiKeyQueryTape.law E false T q hq,PMF.pure_map,PMF.pure_bind,Machine.run_andThenLin,
    unwrap_law N o c z hx hc hz,PMF.pure_bind,RandomNonceResponseTape.end_law N c _ z hc (hf.trans hn) hz]

def preBound (N v : ℕ) := KM*(256*(width N+1)+5*v)^2
def postBound (E : Cipher.Params) (T N : ℕ) :=
  500000*glueBudget N*(500000*(Carry.onFirstFactor (width N)*MultiKeyQueryTape.bound E T)*(500000*glueBudget N*glueBudget N))

theorem pre_cost (N v : ℕ) : (pre N v).cost≤preBound N v := by
  apply (cost_parseCM_le _ _ (routeF N).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [route,pcount,pcount_frmL];omega

theorem post_cost (E : Cipher.Params) (T N : ℕ) : (post E T N).cost≤postBound E T N := by
  have hu : (unwrapM N).cost≤glueBudget N := by
    apply (cost_parseM_le _ (unwrapF N).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [unwrap,pcount,pcount_rdL,pcount_frmL,width];omega
  have he : (RandomNonceResponseTape.endM N).cost≤glueBudget N := by
    apply (cost_parseM_le _ (RandomNonceResponseTape.flags N).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [RandomNonceResponseTape.endP,pcount,pcount_frmL,width];omega
  apply MultiKeyExchangeTape.chain _ _ (NonceOpenTape.swap_cost _)
  apply MultiKeyExchangeTape.chain _ _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (MultiKeyQueryTape.cost ..)))
  exact MultiKeyExchangeTape.chain _ _ hu he

end Foundations.RandomNonceExposeWire
