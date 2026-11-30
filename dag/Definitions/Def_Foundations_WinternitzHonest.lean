import Definitions.Def_Foundations_WinternitzJobs
import Definitions.Def_Foundations_Winternitz_Machines
import Definitions.Def_Foundations_LamportGenU

/-! # Honest Winternitz key generation and encoder-backed signing on tapes -/
namespace Foundations.WinternitzHonest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

noncomputable def reorder (ins outs : List (Fin 42)) (L : ℕ) :=
  parseM ins (frmL 41 (L+1) outs) (L+1) L

theorem reorder_run (ins outs : List (Fin 42)) (L : ℕ) (ws : List (List Bool))
    (hR : Reserved ins) (hn : outs.Nodup) (h41 : 41∉outs) (hl : ins.length=ws.length)
    (hw : (encodeTuple ws).length≤L) (hout : ∀ i∈outs,(ld ins ws i).length≤L+1)
    (hzero : ld ins ws 41=[]) :
    (reorder ins outs L).run (encodeTuple ws)=PMF.pure (encodeTuple (outs.map (ld ins ws))) := by
  rw [reorder,run_parseM _ hR _ (lf_frmL ..) (cf_frmL ..) _ _ ws hl
    (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hw)) hw,
    run_frmL _ _ _ _ hn h41 hout,hzero,List.nil_append]

def reorderCost (i o L : ℕ) := KM*(L+i*(8*(L+1)+2)+(o*(5*(L+1)+2)+1)+2)^2
theorem reorder_cost (ins outs : List (Fin 42)) (L : ℕ) :
    (reorder ins outs L).cost ≤ reorderCost ins.length outs.length L := by
  simpa [reorder,reorderCost,pcount_frmL] using cost_parseM_le ins (lf_frmL 41 (L+1) outs) (L+1) L

def gCounts (p : Params) := countsWord (List.replicate p.chains p.iters)
theorem gCounts_length (p : Params) : (gCounts p).length=p.chains*(2*p.iters+1) := by
  unfold gCounts countsWord
  rw [Glue.length_encodeTuple_eq _ p.iters (by
    intro z hz;obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz;rw [(List.mem_replicate.mp hc).2];simp [unary])]
  simp

def gb (p : Params) := wordsLen p+p.chains*(2*p.iters+1)+1
def gformat (p : Params) : Prog 42 :=
  .prim (.copy 2 0) ⨾ putW 1 (gCounts p) ⨾ frmL 41 (gb p) [1,2,0]
theorem glf (p : Params) : (gformat p).LoopFree := ⟨trivial,loopFree_putW ..,lf_frmL ..⟩
theorem gcf (p : Params) : (gformat p).CoinFree := by
  have a := coinFree_putW (1 : Fin 42) (gCounts p)
  have b := cf_frmL 41 (gb p) [1,2,0]
  simpa [gformat,CoinFree,coinFreeB] using And.intro a b

noncomputable def gprep (p : Params) := pM (gformat p) (wordsLen p)
theorem gprep_run (p : Params) (u : List Bool) (hu : u.length=wordsLen p) :
    (gprep p).run u=PMF.pure (encodeTuple [gCounts p,u,u]) := by
  rw [gprep,run_pM _ (glf _) (gcf _) _ _ hu.le,gformat,run_seq,run_prim,run_seq,run_putW,
    run_frmL _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> simp [Prim.apply,inputStore,gb,gCounts_length,hu] <;> omega)]
  simp [Prim.apply,inputStore]

noncomputable def gen (p : Params) (k : ℕ) (G : Machine) :=
  (LamportKeysU.machine p.len p.chains (2*(sigPw p).length+1)).andThenLin
    ((gprep p).andThenLin ((WinternitzJobs.evaluate p k (wordsLen p) p.chains G).andThenLin
      (LamportGenU.swapM (4*wordsLen p+3))))

theorem gen_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0<p.len) :
    (gen p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p]) =
      (Lamport.uniformWords p.len p.chains).map fun xs =>
        encodeTuple [encodeTuple (xs.map f^[p.iters]),encodeTuple xs] := by
  rw [gen,Machine.run_andThenLin,LamportKeysU.machine_run _ _ _ _ (by simp [encodeTuple_single]),
    PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hl,hw⟩ := Lamport.mem_support_uniformWords hxs
  have hlen : (encodeTuple xs).length = wordsLen p := by rw [Glue.length_encodeTuple_eq _ _ hw,hl,wordsLen]
  have hy : (encodeTuple (xs.map f^[p.iters])).length = wordsLen p := by
    rw [Glue.length_encodeTuple_eq _ p.len (by
      intro y hy;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy;exact iterate_len hfl _ x (hw x hx))]
    simp [hl,wordsLen]
  simp only [Function.comp_apply,Machine.run_andThenLin]
  rw [gprep_run p _ hlen,PMF.pure_bind,Machine.run_andThenLin,gCounts,
    WinternitzJobs.evaluate_lists p k _ _ g f hf hfl hn _ _ xs hlen.le (by simp) hl
      (fun c hc => ((List.mem_replicate.mp hc).2).le) hw,PMF.pure_bind,sigVals_replicate p f xs hl,
    LamportGenU.swap_run _ _ _ (by rw [PRFMAC.length_two,hlen,hy];omega)]

def carryLen (p : Params) := 2*p.msgLen+2*wordsLen p+3

noncomputable def sign (p : Params) (k : ℕ) (E G : Machine) :=
  (reorder [9,2,1] [1,2,3] (signBound p)).andThenLin
    ((Carry.onFirst E (carryLen p)).andThenLin
      ((WinternitzJobs.evaluate p k 0 p.chains G).andThenLin (reorder [1,2] [2] (2*wordsLen p+2))))

theorem sign_run (p : Params) (k : ℕ) (P : List Bool → List ℕ) (E : Machine)
    (hE : EncoderLaw p P E) (hr : IntoRange p.msgLen p.iters p.chains P)
    (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (hf : Lamport.Computes (owParams k p) g f)
    (hfl : LenPres p.len f) (hn : 0<p.len) (xs : List (List Bool)) (hl : xs.length=p.chains)
    (hw : ∀ x∈xs,x.length=p.len) (m : List Bool) (hm : m.length=p.msgLen) :
    (sign p k E (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p,encodeTuple xs,m]) =
      PMF.pure (encodeTuple [encodeTuple (sigVals f xs (P m))]) := by
  obtain ⟨hc,hd⟩ := hr m hm
  have he : ∀ c∈P m,c≤p.iters := by
    intro c h;obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
    exact le_of_mem_P p P hr hm (List.getElem_mem _)
  have lx : (encodeTuple xs).length=wordsLen p := by rw [Glue.length_encodeTuple_eq _ _ hw,hl,wordsLen]
  let ys := sigVals f xs (P m)
  have ly : (encodeTuple ys).length=wordsLen p := by
    rw [Glue.length_encodeTuple_eq _ p.len (words_sigVals p f hfl xs hl hw _ hc)]
    simp [ys,length_sigVals,hc,wordsLen]
  rw [sign,Machine.run_andThenLin,reorder_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by rw [PRFMAC.length_three,lx,hm,signBound]) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,lx,hm,signBound] <;> omega) (by rfl),PMF.pure_bind,
    Machine.run_andThenLin]
  change ((Carry.onFirst E _).run (MultiTapeTM.frame m ++ encodeTuple [encodeTuple xs,[]])).bind _=_
  rw [run_encoder_with_state hE m _ hm _ (by simp [carryLen,PRFMAC.length_two,lx,hm];omega),PMF.pure_bind,
    Machine.run_andThenLin]
  change ((WinternitzJobs.evaluate p k 0 p.chains _).run (encodeTuple [countsWord (P m),encodeTuple xs,[]])).bind _=_
  rw [WinternitzJobs.evaluate_lists p k _ _ g f hf hfl hn [] _ xs (by simp) hc hl he hw,PMF.pure_bind]
  change (reorder [1,2] [2] _).run (encodeTuple [[],encodeTuple ys])=_
  rw [reorder_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by simp [PRFMAC.length_two,ly]) (by intro i hi;obtain rfl := List.mem_singleton.mp hi;simp [ld,updApp,ly];omega) (by rfl)]
  rfl


def genFactor (p : Params) (k : ℕ) :=
  let W := wordsLen p
  let L := 2*(sigPw p).length+1
  500000*(KM*(L+(p.chains*(8*p.len+3)+1)+1)^2)*
    (500000*(KM*(W+(1+((p.chains*(2*p.iters+1)+1)+(3*(5*gb p+2)+1)))+1)^2)*
      (500000*WinternitzJobs.factor (owPw p k) p.len p.iters W p.chains*LamportGenU.swapCost (4*W+3)))

theorem gen_cost (p : Params) (k : ℕ) (G : Machine) :
    (gen p k G).cost ≤ genFactor p k *G.cost^36 := by
  have hg : (gprep p).cost ≤ KM*(wordsLen p+(1+((p.chains*(2*p.iters+1)+1)+(3*(5*gb p+2)+1)))+1)^2 := by
    simpa [gprep,gformat,pcount,pcount_frmL,pcount_putW,gCounts_length] using cost_pM_le _ (glf p) (wordsLen p)
  have ht := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 500000 (WinternitzJobs.evaluate_cost p k (wordsLen p) p.chains G))
    (LamportGenU.swap_cost (4*wordsLen p+3)))
  have hm := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hg) ht)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (LamportKeysU.machine_cost ..)) hm).trans (le_of_eq ?_)
  unfold genFactor;ring

def signFactor (p : Params) (k : ℕ) :=
  500000*reorderCost 3 3 (signBound p)*
    (500000*(4*carryLen p+15921400)*(500000*WinternitzJobs.factor (owPw p k) p.len p.iters 0 p.chains*
      reorderCost 2 1 (2*wordsLen p+2)))

theorem sign_cost (p : Params) (k : ℕ) (E G : Machine) :
    (sign p k E G).cost ≤ signFactor p k * E.cost * G.cost^36 := by
  have ht := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 500000 (WinternitzJobs.evaluate_cost p k 0 p.chains G))
    (reorder_cost [1,2] [2] (2*wordsLen p+2)))
  have hm := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 500000 (cost_encoder_with_state E (carryLen p))) ht)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (reorder_cost [9,2,1] [1,2,3] (signBound p))) hm).trans (le_of_eq ?_)
  unfold signFactor;simp only [List.length_cons,List.length_nil];ring

end Foundations.WinternitzHonest
