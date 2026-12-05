import Definitions.Def_Foundations_OneAssociatedExchangeTape
import Definitions.Def_Foundations_HashSign_SCostR

/-! Physically forward the newly computed ciphertext/AD pair to the MAC
challenger, consume the host signature, and restore the observable answer
and private replay state. The routine is independent of its runtime input. -/
set_option maxRecDepth 4096
namespace Foundations.OneAssociatedExchange
open SigabaNeo Tape Tape.Prog Cslib Turing HashSignS EtMM EtMR ElGamalM SchnorrIDR NumberKit GlueP GGMHM MRoutine
open SaltedForwardViews (first second before ready firstLaw secondLaw)
open OneAssociatedGame (W)
abbrev finish := OneAssociatedExchangeTape.finish
def lens (T : ℕ) := List.range (T+1)
def N (M : Machine) (lim : ℕ) := M.time+lim+1
def B (M : Machine) (T lim : ℕ) := 4*(M.time+T+lim+2)
noncomputable def handler (M : Machine) (T lim : ℕ) := gR M M le_rfl T (N M lim)
  (first (lens T)) (second (N M lim) (N M lim)) (finish (N M lim)) (B M T (N M lim)) (N M lim)

theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (M : Machine) (T lim : ℕ)
    (q d : W) (D : PMF W) (run : M.run q=D.map (fun c => encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]))
    (hq : q.length≤T) (bounded : ∀ x u z, z∈(O (0,x) u).support → z.1.length≤lim) :
    Relay.FwdRuns O (handler M T lim) (Inline.layout q [] [])
      (fun u => (D).bind fun c => (O (0,encodeTuple [c,d]) u).map fun z =>
        let w := encodeTuple [c,z.1]
        (Inline.layout q w (encodeTuple [encodeTuple [w,d]]),z.2)) := by
  let n := N M lim
  let total := B M T n
  let f := first (lens T)
  let s := second n n
  have yes : q.length∈lens T := by simpa [lens,Nat.lt_succ_iff] using hq
  have before' : v1 T f q []=before true q := by simp [v1,f,firstLaw _ T q hq,yes]
  have hi (c) (h : c∈(D).support) : (encodeTuple [c,d]).length≤n := by
    have hh : encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]∈(M.run q).support := by
      rw [run];exact (PMF.mem_support_map_iff ..).mpr ⟨c,h,rfl⟩
    exact (SaltedForwardMachine.fieldBounds _ _ _ _ hh).1.trans (by dsimp [n,N];omega)
  have after' (c) (hc : c∈(D).support) :
      v3 T f s q [] (encodeTuple [encodeTuple [c,d],encodeTuple [c,d]]) =
      ready (encodeTuple [c,d]) (MultiTapeTM.frame (encodeTuple [c,d]) ++ List.replicate n true) := by
    unfold v3
    rw [before']
    simpa [s,yes] using secondLaw n n true q (encodeTuple [c,d]) (encodeTuple [c,d]) (hi c hc) (hi c hc)
  obtain ⟨lf1,cf1,lf2,cf2,_,_⟩ := SaltedForwardViews.shapes (lens T) n n
  have hyp : GHyp M T n total n f s (finish n) (fun x st => x=q ∧ st=[]) := by
    refine ⟨lf1,cf1,lf2,cf2,(OneAssociatedExchangeTape.shape n).1,(OneAssociatedExchangeTape.shape n).2,by dsimp [total,B];omega,?_,?_,?_⟩
    · rintro x st ⟨hx,hs⟩; subst x; subst st;simp
    · rintro x st ⟨hx,hs⟩; subst x; subst st
      rw [before'];refine ⟨?_,rfl⟩
      intro i;simp only [before,ℓB,Function.update_apply,EtMM.flagW];split_ifs <;> simp_all [total,B] <;> omega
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

theorem runs {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Cipher.Params) (E : Impl Cipher.sig)
    (b T lim : ℕ) (ke m d : W) (hp : (Cipher.paramsWord p).length≤b) (hk : ke.length≤b)
    (hm : m.length≤b) (hd : d.length≤b) (ht : (E.machine Cipher.Alg.enc).time≤b)
    (hq : (encodeTuple [m,d]).length≤T)
    (bounded : ∀ x u z, z∈(O (0,x) u).support → z.1.length≤lim) :
    let M := OneAssociatedRequest.machine b p E ke
    let q := encodeTuple [m,d]
    Relay.FwdRuns O (handler M T lim) (Inline.layout q [] [])
      (fun u => (Cipher.enc p E ke m).bind fun c => (O (0,encodeTuple [c,d]) u).map fun z =>
        let w := encodeTuple [c,z.1]
        (Inline.layout q w (encodeTuple [encodeTuple [w,d]]),z.2)) := by
  exact native O _ T lim _ d _ (OneAssociatedRequest.law b p E ke m d hp hk hm hd ht) hq bounded

noncomputable def steps (M : Machine) (T lim : ℕ) :=
  let n := N M lim
  1+(first (lens T)).pcount+(second n n).pcount+(finish n).pcount
theorem costs (M : Machine) (T lim : ℕ) :
    let n := N M lim
    let c := steps M T lim
    let b := B M T n
    Fintype.card (handler M T lim).State ≤ 2*T+83+180*c+20*M.cost^2 ∧
    (handler M T lim).time ≤ 3*T+30+7*n+4*(c*(2*(b+c)+5))+30*M.cost^2 := by
  intro n c b
  obtain ⟨lf1,_,lf2,_,_,_⟩ := SaltedForwardViews.shapes (lens T) n n
  apply gR_bounds <;> first | exact lf1 | exact lf2 | exact (OneAssociatedExchangeTape.shape n).1 | (dsimp [c,steps,n];omega)
end Foundations.OneAssociatedExchange
