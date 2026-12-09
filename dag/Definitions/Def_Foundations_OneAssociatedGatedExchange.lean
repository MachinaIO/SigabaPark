import Definitions.Def_Foundations_OneAssociatedHostGate
import Definitions.Def_Foundations_HashSign_SCostR

/-! Physically forward the newly computed ciphertext/AD pair to the MAC
challenger, consume the host signature, and restore the observable answer
and private replay state. The routine is independent of its runtime input. -/
set_option maxRecDepth 4096
namespace Foundations.OneAssociatedGatedExchange
open SigabaNeo Tape Tape.Prog Cslib Turing HashSignS EtMM EtMR ElGamalM SchnorrIDR NumberKit GlueP GGMHM MRoutine
open SaltedForwardViews (ready)
open OneAssociatedGame (W)
open OneAssociatedExchange (finish N B)
noncomputable def first := OneAssociatedHostGate.first
def second (n : ℕ) : Prog 42 := .ifBit 28 (SaltedForwardViews.route n n) (keepP [2])
theorem shapes (p : OneAssociatedGame.Params) (n : ℕ) : (first p).LoopFree ∧ (first p).CoinFree ∧
    (second n).LoopFree ∧ (second n).CoinFree := by
  have ⟨a,b⟩ := OneAssociatedHostGate.shape (OneAssociatedAdmission.casesFor p)
  have ⟨_,_,c,d,_,_⟩ := SaltedForwardViews.shapes [] n n
  have cr := c.1
  have dr : (SaltedForwardViews.route n n).CoinFree := by
    simpa [SaltedForwardViews.second,CoinFree,coinFreeB,show (keepP []).coinFreeB=true from cf_keepP _] using d
  refine ⟨⟨⟨⟨a,trivial⟩,trivial⟩,trivial,lf_keepP _⟩,?_,⟨cr,lf_keepP _⟩,?_⟩
  · simp only [first,OneAssociatedHostGate.first,CoinFree,coinFreeB,Bool.and_eq_true_iff]
    exact ⟨⟨⟨b,trivial⟩,trivial⟩,trivial,cf_keepP _⟩
  · exact Bool.and_eq_true_iff.mpr ⟨dr,cf_keepP _⟩
noncomputable def handler (p : OneAssociatedGame.Params) (M : Machine) (T lim S : ℕ) :=
  let n := N M lim
  gR M M le_rfl T n (first p) (second n) (finish n) (B M T n+S) n
theorem admitted {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : OneAssociatedGame.Params) (M : Machine) (T lim S : ℕ)
    (q d : W) (D : PMF W) (run : M.run q=D.map (fun c => encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]))
    (ok : (OneAssociatedSemantic.parse p q []).isSome=true) (hq : q.length≤T) (bounded : ∀ x u z, z∈(O (0,x) u).support → z.1.length≤lim) :
    Relay.FwdRuns O (handler p M T lim S) (Inline.layout q [] [])
      (fun u => (D).bind fun c => (O (0,encodeTuple [c,d]) u).map fun z =>
        let w := encodeTuple [c,z.1]
        (Inline.layout q w (encodeTuple [encodeTuple [w,d]]),z.2)) := by
  let n := N M lim
  let total := B M T n+S
  let f := first p
  let s := second n
  have before' : v1 T f q []=SaltedForwardViews.before true q := by
    have g := OneAssociatedHostGate.beforeLaw p T q [] hq
    rw [ok] at g
    rw [show encodeTuple []=([] : W) from rfl] at g
    change (OneAssociatedHostGate.first p).run (HashSignS.v0 T q [])=_
    rw [g]
    have empty : EtMR.lv [] []=(fun _ => []) := by funext i;simp [EtMR.lv]
    simp [OneAssociatedHostGate.before,SaltedForwardViews.before,empty]
  have hi (c) (h : c∈(D).support) : (encodeTuple [c,d]).length≤n := by
    have hh : encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]∈(M.run q).support := by
      rw [run];exact (PMF.mem_support_map_iff ..).mpr ⟨c,h,rfl⟩
    exact (SaltedForwardMachine.fieldBounds _ _ _ _ hh).1.trans (by dsimp [n,N];omega)
  have after' (c) (hc : c∈(D).support) :
      v3 T f s q [] (encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]) =
      ready (encodeTuple [c,d]) (MultiTapeTM.frame (encodeTuple [c,d]) ++ List.replicate n true) := by
    unfold v3
    rw [before']
    simpa [s,second,run_ifBit,SaltedForwardViews.before,EtMM.flagW,hd] using SaltedForwardViews.routeLaw n n q (encodeTuple [c,d]) (encodeTuple [c,d]) (hi c hc) (hi c hc)
  obtain ⟨lf1,cf1,lf2,cf2⟩ := shapes p n
  have hyp : GHyp M T n total n f s (finish n) (fun x st => x=q ∧ st=[]) := by
    refine ⟨lf1,cf1,lf2,cf2,(OneAssociatedExchangeTape.shape n).1,(OneAssociatedExchangeTape.shape n).2,by dsimp [total,B];omega,?_,?_,?_⟩
    · rintro x st ⟨hx,hs⟩; subst x; subst st;simp
    · rintro x st ⟨hx,hs⟩; subst x; subst st
      rw [before'];refine ⟨?_,rfl⟩
      intro i;simp only [SaltedForwardViews.before,ℓB,Function.update_apply,EtMM.flagW];split_ifs <;> simp_all [total,B] <;> omega
    · rintro x st ⟨hx,hs⟩ z hz; subst x; subst st
      rw [before'] at hz
      change z∈(M.run q).support at hz
      rw [run] at hz
      obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [after' c hc]
      refine ⟨?_,rfl,rfl,fun _ => ⟨_,rfl,hi c hc⟩⟩
      intro i
      have hc' := hi c hc
      simp only [ready,vQ,ℓB,Function.update_apply]
      split_ifs <;> simp [total,B,length_frame] <;> omega
  rw [layout_G]
  have base := fwdRuns_gR (Mc:=M) (h:=le_rfl) O hyp q [] ⟨rfl,rfl⟩
  convert base using 1 <;> try rfl
  funext u
  symm
  unfold gLaw
  rw [before']
  change (M.run q).bind _=_
  rw [run,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  simp only [Function.comp_apply,after' c hc,ready,vQ,Function.update_of_ne,ne_eq,Fin.reduceEq,not_false_eq_true,
    Function.update_self,List.cons_ne_nil,ite_false]
  rw [MultiTapeTM.unframe_frame_append]
  apply Probability.PMF.map_congr_on_support
  rintro ⟨tag,v⟩ hz
  have htag : tag.length≤lim := bounded _ u _ hz
  have hc' := hi c hc
  rw [PRFMAC.length_two] at hc'
  have len : tag.length≤n := by dsimp [n,N];omega
  change (G M q ((finish n).run (Function.update (ready (encodeTuple [c,d]) _) 37 (tag.take n))),v) = _
  rw [List.take_of_length_le len,OneAssociatedExchangeTape.law n _ c d tag (by omega) (by omega) len,← layout_G]

theorem denied {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : OneAssociatedGame.Params)
    (M : Machine) (T lim S : ℕ) (q : W) (cs : List W)
    (no : OneAssociatedSemantic.parse p q cs=none) (hq : q.length≤T) (hs : (encodeTuple cs).length≤S) :
    Relay.FwdRuns O (handler p M T lim S) (Inline.layout q [] (encodeTuple cs))
      (fun u => PMF.pure (Inline.layout q [] (encodeTuple cs),u)) := by
  let n := N M lim
  let st := encodeTuple cs
  let total := B M T n+S
  let f := first p
  let s := second n
  have v : v1 T f q st=OneAssociatedHostGate.before false q st := by
    change (OneAssociatedHostGate.first p).run (HashSignS.v0 T q st)=_
    simpa [st,no] using OneAssociatedHostGate.beforeLaw p T q cs hq
  have z (w : W) : v3 T f s q st w=lv [] st := by
    rw [v3,v]
    funext i
    by_cases h : i=2 <;> simp [h,s,second,OneAssociatedHostGate.before,run_ifBit,EtMM.flagW,hd,run_keepP,lv]
  obtain ⟨lf1,cf1,lf2,cf2⟩ := shapes p n
  have hyp : GHyp M T n total n f s (finish n) (fun x a => x=q ∧ a=st) := by
    refine ⟨lf1,cf1,lf2,cf2,(OneAssociatedExchangeTape.shape n).1,(OneAssociatedExchangeTape.shape n).2,
      by dsimp [total,OneAssociatedExchange.B];omega,?_,?_,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩;dsimp [st,total];omega
    · rintro _ _ ⟨rfl,rfl⟩;rw [v];refine ⟨?_,rfl⟩
      intro i;simp only [OneAssociatedHostGate.before,lv,ℓB,Function.update_apply,EtMM.flagW] 
      split_ifs <;> simp_all [total,OneAssociatedExchange.B,st] <;> omega
    · rintro _ _ ⟨rfl,rfl⟩ w _;rw [z];refine ⟨?_,rfl,rfl,fun h => False.elim (h rfl)⟩
      exact fits_lv (by simp) (by dsimp [total,st];omega)
  rw [layout_G]
  have base := fwdRuns_gR (Mc:=M) (h:=le_rfl) O hyp q st ⟨rfl,rfl⟩
  convert base using 1 <;> try rfl
  funext u
  simp [gLaw,z,lv,layout_G,st]
end Foundations.OneAssociatedGatedExchange
