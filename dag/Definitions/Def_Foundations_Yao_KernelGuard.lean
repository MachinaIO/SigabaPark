import Definitions.Def_Foundations_Yao_QueryGuardMachine
import Definitions.Def_Foundations_Yao_HandlerSeed
import Definitions.Def_Foundations_Compose

/-! A guard around the successful-query worker. The saved parse flag and state
are carried past its call, so malformed or repeated queries may run the worker
on an arbitrary input without imposing any law on the worker's answer. -/
namespace Foundations.Yao.KernelGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM Garbling GlueP ElGamalM GGMHM

def triple : List (Fin 42) := [1,2,3]
def orig (q : List Bool) (s : Bool) (bank seed : List Bool) := encodeTuple [q,s::bank,seed]
def bound (p : Params) (κ T : ℕ) := 2*T+2*HandlerSeed.L κ p.gates+2*OneShotSeed.count p κ+3
def setup (N : ℕ) : Prog 42 := .prim (.copy 10 1) ⨾
  .ifBit 2 (.prim (.snoc 11 true)) (.prim (.snoc 11 false)) ⨾
  frmL 9 N triple ⨾ frmL 41 N [10,9,11]
def permute (N : ℕ) := frmL (41 : Fin 42) N [2,1,3]
def close : Prog 42 := .ifBit 3 (NumberKit.emitW 41 (HandlerSeed.pack ([],true)))
  (.ifBit 2 (.prim (.copy 41 1)) (NumberKit.emitW 41 (HandlerSeed.pack ([],false))))

noncomputable def start (N : ℕ) := parseM triple (setup N) (N+1) N
noncomputable def swap (N : ℕ) := parseM triple (permute N) (N+1) (2*N+7)
noncomputable def stop (T : ℕ) := parseM triple close (T+2) (2*T+7)

theorem setup_cert (N : ℕ) : (setup N).LoopFree ∧ (setup N).CoinFree := by
  have h := cf_frmL (9 : Fin 42) N triple
  have g := cf_frmL (41 : Fin 42) N [10,9,11]
  exact ⟨⟨trivial,⟨trivial,trivial⟩,lf_frmL ..,lf_frmL ..⟩, by simp_all [setup,Prog.CoinFree,coinFreeB]⟩

theorem close_cert : close.LoopFree ∧ close.CoinFree := by
  have a := NumberKit.coinFree_emitW (41 : Fin 42) (HandlerSeed.pack ([],true))
  have b := NumberKit.coinFree_emitW (41 : Fin 42) (HandlerSeed.pack ([],false))
  exact ⟨⟨DHM.lf_emitW ..,trivial,DHM.lf_emitW ..⟩,by simp_all [close,Prog.CoinFree,coinFreeB]⟩

theorem run_start (N : ℕ) (q : List Bool) (s : Bool) (bank seed : List Bool)
    (hn : (orig q s bank seed).length ≤ N) :
    (start N).run (orig q s bank seed) = PMF.pure (encodeTuple [q,orig q s bank seed,[s]]) := by
  have hz := hn
  simp only [orig,PRFMAC.length_three,List.length_cons] at hz
  rw [orig,start,run_parseM _ (by unfold triple Reserved;decide) _ (setup_cert ..).1 (setup_cert ..).2 _ _ _ rfl
    (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl <;> (try simp only [List.length_cons]) <;> omega) hn]
  let u := ld triple [q,s::bank,seed]
  let v := Function.update (Function.update u (10 : Fin 42) q) 11 [s]
  have hv : run (.ifBit 2 (.prim (.snoc 11 true)) (.prim (.snoc 11 false)))
      (run (.prim (.copy 10 1)) u) = v := by
    cases s <;> simp [run_ifBit,run_prim,Prim.apply,v,u,triple,ld,updApp]
  let z := Function.update (clrL v triple) (9 : Fin 42) (orig q s bank seed)
  have hf : run (frmL 9 N triple) v = z := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro r hr
      simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> simp [v,u,triple,ld,updApp] <;> omega)]
    simp [z,v,u,triple,ld,updApp,orig]
  change PMF.pure (run (setup N) u 41) = _
  rw [setup,run_seq,run_seq,hv,run_seq,hf,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [z,v,u,triple,clrL,ld,updApp,hn] <;> omega)]
  simp [z,v,u,triple,clrL,ld,updApp,orig]

theorem run_swap (N : ℕ) (ok s : Bool) (x : List Bool) (hx : x.length ≤ N) (hn : 1 ≤ N) :
    (swap N).run (encodeTuple [[ok],x,[s]]) = PMF.pure (encodeTuple [x,[ok],[s]]) := by
  rw [swap,permute,run_parseM _ (by unfold triple Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl <;> (try simp) <;> omega) (by simp [PRFMAC.length_three];omega)]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [triple,ld,updApp,hx,hn])]
  simp [triple,ld,updApp]

theorem run_stop (T : ℕ) (ok s : Bool) (w : List Bool) (hw : w.length ≤ T) :
    (stop T).run (encodeTuple [w,[ok],[s]]) = PMF.pure
      (if s then HandlerSeed.pack ([],true) else if ok then w else HandlerSeed.pack ([],false)) := by
  rw [stop,run_parseM _ (by unfold triple Reserved;decide) _ close_cert.1 close_cert.2 _ _ _ rfl
    (by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl <;> (try simp) <;> omega) (by simp [PRFMAC.length_three];omega)]
  cases s <;> cases ok <;> simp [close,run_ifBit,NumberKit.run_emitW,run_prim,Prim.apply,triple,ld,updApp]

noncomputable def machine (p : Params) (κ T : ℕ) (S : Machine) :=
  let N := bound p κ T
  (start N).andThenLin ((Carry.onFirst (QueryGuardMachine.machine p T) (4*N+5)).andThenLin
    ((swap N).andThenLin ((Carry.onFirst S (2*N+7)).andThenLin (stop S.time))))

def Success (S : Machine) (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (j : ℕ)
    (b : Bool) (T : ℕ) : Prop :=
  ∀ q bank seed f x, q.length ≤ T → bank.length+1 ≤ HandlerSeed.L κ p.gates →
    HandlerSeed.Cached ι p.gates κ bank → seed.length = OneShotSeed.count p κ → OneShotParse.parse p b q = some (f,x) →
    S.run (orig q false bank seed) = PMF.pure (HandlerSeed.pack (OneShotSeed.result p ι κ F j b false q bank seed))

theorem realizes {p : Params} {κ ι j T : ℕ} {F : List Bool → List Bool → List Bool} {b : Bool} {S : Machine}
    (hS : Success S p ι κ F j b T) : HandlerSeed.KernelRuns (machine p κ T S) p ι κ F j b T := by
  intro q s bank seed hq hb hc hs
  let N := bound p κ T
  let x := orig q s bank seed
  let ok := (OneShotParse.parse p b q).isSome
  have hx : x.length ≤ N := by simp only [x,orig,N,bound,PRFMAC.length_three,List.length_cons];omega
  have hqN : q.length ≤ N := by dsimp [N,bound];omega
  have hN : 1 ≤ N := by dsimp [N,bound];omega
  have h₁ := Carry.run_onFirst (QueryGuardMachine.machine p T) (4*N+5) q (encodeTuple [x,[s]]) (by
    simp only [List.length_append,Turing.MultiTapeTM.length_frame,PRFMAC.length_two,List.length_singleton];omega)
  rw [QueryGuardMachine.run_machine p b T q hq,PMF.pure_map] at h₁
  have h₂ := Carry.run_onFirst S (2*N+7) x (encodeTuple [[ok],[s]]) (by
    simp only [List.length_append,Turing.MultiTapeTM.length_frame,PRFMAC.length_two,List.length_singleton];omega)
  change (machine p κ T S).run x = _
  rw [machine,Machine.run_andThenLin,run_start _ q s bank seed hx,PMF.pure_bind,Machine.run_andThenLin]
  change ((Carry.onFirst _ _).run (frame q ++ encodeTuple [x,[s]])).bind _ = _
  rw [h₁,PMF.pure_bind,Machine.run_andThenLin]
  change ((swap N).run (encodeTuple [[ok],x,[s]])).bind _ = _
  rw [run_swap _ _ _ _ hx hN,PMF.pure_bind,Machine.run_andThenLin]
  change ((Carry.onFirst S _).run (frame x ++ encodeTuple [[ok],[s]])).bind _ = _
  rw [h₂,PMF.bind_map]
  have hn (w : List Bool) (hw : w ∈ (S.run x).support) := MLoop.length_le_time_of_mem_run S x w hw
  have hr (w : List Bool) (hw : w ∈ (S.run x).support) := run_stop S.time ok s w (hn w hw)
  change (S.run x).bind (fun w => (stop S.time).run (encodeTuple [w,[ok],[s]])) = _
  cases s with
  | true =>
    apply (Probability.PMF.bind_congr_on_support (S.run x) _ _ (fun w hw => hr w hw)).trans
    simp [OneShotSeed.result]
  | false =>
    cases hp : OneShotParse.parse p b q with
    | none =>
      apply (Probability.PMF.bind_congr_on_support (S.run x) _ _ (fun w hw => hr w hw)).trans
      simp [ok,hp,OneShotSeed.result]
    | some fx =>
      obtain ⟨f,y⟩ := fx
      have ht := hS q bank seed f y hq hb hc hs hp
      change S.run x = _ at ht
      have hw : HandlerSeed.pack (OneShotSeed.result p ι κ F j b false q bank seed) ∈ (S.run x).support := by simp [ht]
      rw [ht,PMF.pure_bind,hr _ hw]
      simp [ok,hp]

end Foundations.Yao.KernelGuard
