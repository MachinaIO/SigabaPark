import Definitions.Def_Foundations_ParallelLiveRelay
import Definitions.Def_Foundations_ParallelInnerDraw

/-! Adaptive full-message PMAC evaluation by one mask-sampling inner-oracle machine. -/
namespace Foundations.ParallelLiveTag
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open ParallelRuntimeVector (host bytes)
open SigabaNeo.Lattices.Algo (val)
noncomputable def relay (n L : ℕ) (E : Machine) (A : Machine 1) :=
  ParallelReplyRelay.machine (ParallelInnerTag.post A.time n L E) A (L*n)
noncomputable def vector (w n L : ℕ) (E : Machine) (A : Machine 1) :=
  ParallelRuntimeVector.machine (2*w) n L (relay n L E A)
noncomputable def machine (w p t n L : ℕ) (E : Machine) (A : Machine 1) (x : W) :=
  let V := vector w n L E A
  let B := ParallelLiveRelay.cap t (Fetch.fetch V).time
  ParallelLiveRelay.machine (ParallelLiveOffset.machine w p B) t n V x
noncomputable def oracle (w p n L T : ℕ) (E : Machine) (f : W → W) (k : W) :=
  ParallelReplyRelay.oracle (ParallelInnerTag.post T n L E) (L*n)
    (host (bytes (2*w) n (fun q => f (ParallelLiveOffset.code w p (q++k))) L))
theorem run (w p t n L : ℕ) (E : Machine) (A : Machine 1) (f : W → W)
    (width : ∀ q,(f q).length≤n) (x input : W) :
    (machine w p t n L E A x).runWith (host f) input ()=(uniformWord t).bind
      (fun k => A.runWith (oracle w p n L A.time E f k) x ()) := by
  let V := vector w n L E A
  let B := ParallelLiveRelay.cap t (Fetch.fetch V).time
  rw [machine,ParallelLiveRelay.run _ _ _ _ _ (ParallelLiveOffset.code w p) (ParallelLiveOffset.eval w p B) _
    (by intro q s z hz;rw [host,PMF.mem_support_pure_iff] at hz;subst z;apply width)]
  apply congrArg (PMF.bind _);funext k
  change (ParallelRuntimeVector.machine _ _ _ _).runWith (host (fun q => f (ParallelLiveOffset.code w p (q++k)))) _ _=_
  rw [ParallelRuntimeVector.law,relay,ParallelReplyRelay.run]
  rfl

theorem dataset {p L n : ℕ} [NeZero p] (w : ℕ) (hw : 0<w) (room : 2*p≤2^w) (idx : Fin L ↪ ZMod p)
    (k : W) (f : Block w → Block n) (q : ParallelMACGame.Msg p L) :
    let raw := (HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)
    let g := fun y => PRF.funWord (f (PRF.wordFun w y))
    bytes (2*w) n (fun y => g (ParallelLiveOffset.code w p (y++k))) L raw =
      bytes (2*w) n (g ∘ ParallelOffsetCompiler.code w p ((val k:ZMod p).val)) L raw := by
  classical
  let xs := (HashIndexedXor.positions q).toList
  let pkt := ParallelRuntimeTag.packet w idx
  intro raw g
  have len : xs.length≤L := by simpa [xs] using HashIndexedXor.position_count q
  have width : ∀ u∈xs.map pkt,u.length=2*w := by
    intro y hy;obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    simp [pkt,ParallelRuntimeTag.packet,ParallelOffsetRelay.word,Lattices.Algo.length_toBits,two_mul]
  change bytes _ _ _ _ (xs.map pkt).flatten=bytes _ _ _ _ (xs.map pkt).flatten
  rw [ParallelInnerRuntime.packets _ _ _ (by omega) _ _ (by simpa using len) width,
      ParallelInnerRuntime.packets _ _ _ (by omega) _ _ (by simpa using len) width]
  apply List.flatMap_congr
  intro u hu;obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
  let key : ZMod p := val k
  let word := ParallelOffsetRelay.word (p:=p) w
  have size : p<2^w := by have := NeZero.pos p;omega
  have hi : val (word (idx z.1))=(idx z.1).val := ModArith.toBits_lt_val ((idx z.1).val_lt.trans size)
  have hx : val (word z.2)=z.2.val := ModArith.toBits_lt_val (z.2.val_lt.trans size)
  have live := ParallelLiveOffset.canonical w p (word (idx z.1)) (word z.2) k
    (Lattices.Algo.length_toBits ..) (Lattices.Algo.length_toBits ..) hw room size
    (hi.trans_lt (idx z.1).val_lt) (hx.trans_lt z.2.val_lt)
  have value : (ParallelMaskPrime.offset idx key z).val=(z.2.val+(idx z.1).val*val k)%p := by
    simp only [ParallelMaskPrime.offset,key,ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod,Nat.add_mod_mod]
  change (g (ParallelLiveOffset.code w p ((word (idx z.1)++word z.2)++k))).take n=
    (g (ParallelOffsetCompiler.code w p key.val (word (idx z.1)++word z.2))).take n
  rw [live,hi,hx,ParallelOffsetCompiler.canonical w hw room idx key z]
  simp [ParallelOffsetRelay.word,value]
theorem reply {p L n : ℕ} [NeZero p] (w T : ℕ) (hw : 0<w) (hn : 0<n) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (k : W) (E : Machine) (f : Block w → Block n) (g : Block n → Block n)
    (outer : ∀ z,E.run (PRF.funWord z)=PMF.pure (PRF.funWord (g z))) (q : ParallelMACGame.Msg p L)
    (limit : ((HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)).length≤T) :
    let raw := (HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)
    let inner := fun y => PRF.funWord (f (PRF.wordFun w y))
    oracle w p n L T E inner k (0,raw) ()=
      PMF.pure (PRF.funWord (g (ParallelMACGame.hash (f ∘ ParallelMessageTag.address w idx (val k : ZMod p)) q)),()) := by
  intro raw inner
  have h := ParallelInnerTag.reply w T hw hn room idx (val k:ZMod p) E f g outer q limit
  dsimp only at h
  refine Eq.trans ?_ h
  simp only [oracle,ParallelInnerTag.oracle,ParallelReplyRelay.oracle,host,PMF.pure_bind]
  rw [dataset w hw room idx k f q]
theorem cost (w p t n L : ℕ) (E : Machine) (A : Machine 1) (x : W) :
    let P := ParallelInnerTag.post A.time n L E
    let D := relay n L E A
    let V := vector w n L E A
    let T := (Fetch.fetch V).time
    let M := ParallelLiveOffset.machine w p (ParallelLiveRelay.cap t T)
    let H := ParallelRuntimeVector.port D.time (2*w) n L
    (machine w p t n L E A x).cost≤
      (InlineFwd.fwdFactor0 (ParallelLiveRelay.ports M t T n x) (ParallelLiveRelay.clock M t T n x) (n+x.length) 0*
        InlineFwd.wsFactor 0)*(111*((InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time (L*n) 0*
          InlineFwd.wsFactor 0)*(ParallelReplyRelay.factor P A.time (L*n)*A.cost))) := by
  intro P D V T M H
  apply (ParallelLiveRelay.cost M t n V x).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact (ParallelRuntimeVector.budget (2*w) n L D).trans
    (Nat.mul_le_mul_left _ (ParallelReplyRelay.cost P A (L*n)))
end Foundations.ParallelLiveTag
