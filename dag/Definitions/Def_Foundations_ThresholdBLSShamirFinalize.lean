import Definitions.Def_Foundations_ThresholdBLSInstallTape
import Definitions.Def_Foundations_ThresholdBLSShamirRoutes
import Definitions.Def_Foundations_ThresholdBLSShamirSetup
import Definitions.Def_Foundations_ThresholdBLSDisclose

/-! Finish a runtime Shamir installation by exposing the selected shares and keeping the compact coefficients private. -/
namespace Foundations.ThresholdBLSShamirFinalize
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open PrimeShamirTapeSchemes (pack)
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSTwistPorts
open Cascade.PacketChain
variable (P : Certified.Params) (N : ℕ)
def layout := ThresholdBLSInstallTape.layout P N++[k P*N]
def expr :=
  let chunks := List.ofFn fun i : Fin N => ThresholdBLSInstallTape.chunk P i
  tuple [.reg 0,.reg 2,.reg 3,ThresholdBLSMaskWords.concat chunks,tuple chunks]
noncomputable def compact := route (layout P N) (expr P N)
def shares (a : Fin N → F P) := encodeTuple (List.ofFn fun i => bits P (a i))
def packet (pub : Fin N → W) (pk c : W) (a : Fin N → F P) :=
  encodeTuple [encodeTuple (List.ofFn pub),pk,c,pack (k P) a,shares P N a]
theorem compact_run (pub : Fin N → W) (pk c : W) (a : Fin N → F P) (hp : ∀ i,(pub i).length=pointSize P)
    (hk : pk.length=pointSize P) (hc : c.length=k P*N) :
    (compact P N).M.run (encodeTuple [encodeTuple (List.ofFn pub),pack (ThresholdBLSSetupMatrix.wordWidth P) a,pk,c])=
      PMF.pure (packet P N pub pk c a) := by
  let ps := encodeTuple (List.ofFn pub)
  let ws := [ps,pack (ThresholdBLSSetupMatrix.wordWidth P) a,pk,c]
  have lp := ThresholdBLSGroupTape.block_len (pointSize P) (List.ofFn pub)
    (by intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact hp i)
  have len : ws.map List.length=layout P N := by simp [ws,ps,layout,ThresholdBLSInstallTape.layout,lp,hk,hc]
  have part (i : Fin N) : eval id (encodeTuple ws) ws (ThresholdBLSInstallTape.chunk P i)=bits P (a i) :=
    ThresholdBLSInstallTape.chunk_run P ps pk a i
  rw [compact,route_run _ _ ws len,expr,eval_tuple]
  simp only [ThresholdBLSMaskWords.eval_concat,eval_tuple,List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def,part]
  rfl

noncomputable def filter : Stage := ⟨ThresholdBLSDisclose.machine N (2*k P+1),_,ThresholdBLSDisclose.cost ..⟩
noncomputable def finish (B : ℕ) := chain (ThresholdBLSShamirRoutes.openDraw B) fun L =>
  carry (ThresholdBLSShamirRoutes.disclose L) (fun _ => filter P N) ThresholdBLSShamirRoutes.install

theorem finish_run (B : ℕ) (pub : Fin N → W) (pk c state : W) (a : Fin N → F P) (b : Fin N → Bool)
    (hl : (encodeTuple [packet P N pub pk c a,List.ofFn b,state]).length≤B) :
    (finish P N B).M.run (encodeTuple [packet P N pub pk c a,List.ofFn b,state])=
      PMF.pure (encodeTuple [c,pack (k P) a,encodeTuple [state,pk,encodeTuple (List.ofFn pub),
        encodeTuple (List.ofFn (fun i => if b i then bits P (a i) else []))]]) := by
  let bs := List.ofFn b
  let ps := encodeTuple (List.ofFn pub)
  let raw := pack (k P) a
  let rs := List.ofFn (fun i : Fin N => (b i,bits P (a i)))
  have hfilter := ThresholdBLSDisclose.law (k P) rs (by intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact length_toBits ..)
  simp only [rs,List.length_ofFn,List.map_ofFn,Function.comp_def] at hfilter
  apply pure_chain _ _ _ _ (ThresholdBLSShamirRoutes.openDraw_run B _ _ _ hl)
  intro h1
  have eq : packet P N pub pk c a++encodeTuple [bs,state]=encodeTuple [ps,pk,c,raw,shares P N a,bs,state] := by
    simp [packet,ps,raw,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq] at h1 ⊢
  apply pure_carry _ _ _ _ (encodeTuple [bs,shares P N a]) _ [state,pk,ps,c,raw]
    (ThresholdBLSShamirRoutes.disclose_run _ _ _ _ _ _ _ _ h1)
  · intro _;exact hfilter
  intro h2
  exact ThresholdBLSShamirRoutes.install_run _ _ _ _ _ _ _ h2

end Foundations.ThresholdBLSShamirFinalize
