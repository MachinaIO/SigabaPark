import Definitions.Def_Foundations_IDMarkedPost
/-! # Physical four-channel marked-slot handler family
At each request the original machine resumes after at most one external
call. The selected slot is redirected to the matching external channel. -/
set_option maxRecDepth 2500
namespace Foundations.IDMarkedFamily
open SigabaNeo Cslib IDHostCircuit IDNormalizedPorts IDCheckedRegisters
structure Setting where
  k : Config
  j : Fin k.r
  lim : ℕ
def N0 (i : Setting) := 8*(i.k.T+stateSize i.k+i.lim+1)
def config (i : Setting) : IDMarkedPost.Job := ⟨i.k,i.j,4*(N0 i+i.k.h+1)⟩
noncomputable def D (i : Setting) (ch : Fin 4) := IDStateRouter.decision ⟨N0 i,i.k.r⟩ ch (some i.j)
noncomputable def P (i : Setting) (ch : Fin 4) := ((IDMarkedCoins.stage (N0 i) i.k.h).M).andThenLin
  (((IDMarkedPost.install ch).gate (config i)).M)
noncomputable def ports (i : Setting) : IDWholeRelay.Ports 4 4 :=
  ⟨IDCarrier.scan (D i 0) (IDCarrier.all (D i) (P i)),D i,P i,IDCarrier.preFit _ _ _,IDCarrier.postFit _ _ _,id,i.lim,stateSize i.k⟩
theorem caps (i : Setting) (q vk w : W) (s : IDSessionResume.State i.k.r i.k.h) (c : IDNamedFork.C i.k.h)
    (key : vk.length≤ i.k.keySize) (hs : IDSessionSpace.Inv i.k.T i.k.U s) (hq : q.length≤ i.k.T) (hw : w.length≤ i.lim) :
    (source q vk s).length≤N0 i ∧ (IDContinuationRun.packed q (store vk s) w).length≤N0 i ∧
    (encodeTuple [IDContinuationRun.packed q (store vk s) w,List.ofFn c]).length≤(config i).N := by
  have h := stateFit i.k vk s key hs
  simp only [N0,config,source,IDContinuationRun.packed,GGMRoutine.len_pair,List.length_ofFn];omega
attribute [local irreducible] IDStateRouter.decision IDMarkedPost.install
theorem decision (i : Setting) (ch : Fin 4) (q vk : W) (s : IDSessionResume.State i.k.r i.k.h)
    (key : vk.length≤ i.k.keySize) (hs : IDSessionSpace.Inv i.k.T i.k.U s) (hq : q.length≤ i.k.T) :
    (D i ch).run (source q vk s)=PMF.pure (IDRequestRoute.optionWord (IDMarkedResume.request i.j ch q s)) :=
  IDStateRouter.execution ⟨N0 i,i.k.r⟩ ch (some i.j) q vk s (caps i q vk [] s (fun _ => false) key hs hq (Nat.zero_le _)).1
private theorem followed (N h : ℕ) (M : Machine) (u : W) (hu : u.length≤N) (f : IDNamedFork.C h → W)
    (law : ∀ c,M.run (encodeTuple [u,List.ofFn c])=PMF.pure (f c)) :
    (((IDMarkedCoins.stage N h).M).andThenLin M).run u=(Probability.PMF.uniformOfFintype (IDNamedFork.C h)).map f := by
  rw [Machine.run_andThenLin,IDMarkedCoins.run _ _ _ hu,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _);funext c;exact law c
theorem installed (i : Setting) (ch : Fin 4) (q vk w : W) (s : IDSessionResume.State i.k.r i.k.h)
    (key : vk.length≤ i.k.keySize) (hs : IDSessionSpace.Inv i.k.T i.k.U s) (hq : q.length≤ i.k.T) (hw : w.length≤ i.lim)
    (keep : W → W) (g : W → W → W → Prop) (law : IDDirectBridge.Laws i.k.p i.k.I i.k.h vk keep g) :
    (P i ch).run (IDContinuationRun.packed q (store vk s) w) =
      (Probability.PMF.uniformOfFintype (IDNamedFork.C i.k.h)).map (fun c =>
        let a := IDMarkedResume.after i.j g ch q s w c;encodeTuple [a.1,store vk a.2]) := by
  have fit := caps i q vk w s (fun _ => false) key hs hq hw
  apply followed (N0 i) i.k.h ((IDMarkedPost.install ch).gate (config i)).M _ fit.2.1
  intro c
  let v : IDMarkedPost.Data (config i) := ⟨q,vk,s,w,c,keep,g,law,(caps i q vk w s c key hs hq hw).2.2⟩
  exact IDMarkedPost.execution (config i) ch v
end Foundations.IDMarkedFamily
