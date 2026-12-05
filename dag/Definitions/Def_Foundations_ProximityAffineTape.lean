import Definitions.Def_Foundations_PrimeShamirLinearWords
import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_ModuloChallenge
import Definitions.Def_Foundations_ProximityPartyViews

/-! A uniform native observer for Figure 4.17. Split each PRF output into two
equal-width words, reduced modulo the prime. For fixed multipliers, every server
message, including the reply, is affine in these chunks. All four field words
are emitted for every round in the public counter order. -/
namespace Foundations.ProximityAffineTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog GlueP
open PrimeShamirWords ProximityComparison Cascade.PacketRoute Yao.PrepWriter
variable {P : ℕ} [NeZero P]

def left {t : ℕ} (i : Fin t) : Fin (2*t) := ⟨2*i.val,by omega⟩
def right {t : ℕ} (i : Fin t) : Fin (2*t) := ⟨2*i.val+1,by omega⟩

def atCoord {t : ℕ} (i : Fin t) (a : ZMod P) (j : Fin t) := if j=i then a else 0

def forms {t : ℕ} (a b r : Fin t → ZMod P) : List (Form P (2*t)) :=
  (List.ofFn fun i : Fin t =>
    [(r i,fun _ => 0),
     (a i,atCoord (left i) 1),
     (r i*b i,fun j => atCoord (left i) (r i) j + atCoord (right i) 1 j),
     (r i*(a i-b i),atCoord (right i) (-1))]).flatten

def rawView (w : ℕ) {t : ℕ} (a b r : Fin t → ZMod P) (m : Fin (2*t) → ZMod P) :=
  (List.ofFn fun i : Fin t =>
    let s := server (a i) (b i) (r i,m (left i),m (right i))
    [s.1,s.2.1,s.2.2,response s]).flatten.flatMap fun z => toBits w z.val

private theorem localSum {n : ℕ} (i : Fin n) (v : ZMod P) (m : Fin n → ZMod P) :
    (∑ j, atCoord i v j*m j) = v*m i := by
  classical
  simp [atCoord,ite_mul]

theorem words_eq (w : ℕ) {t : ℕ} (a b r : Fin t → ZMod P) (m : Fin (2*t) → ZMod P) :
    output w (forms a b r) 1 m = rawView w a b r m := by
  classical
  simp only [output,forms,rawView,List.flatMap_def,List.map_flatten,List.map_map,List.map_ofFn,Function.comp_apply]
  congr 1
  congr 1
  apply congrArg List.ofFn
  funext i
  simp [eval,localSum,add_mul,Finset.sum_add_distrib,server,response,List.flatMap,Function.comp_def]
  congr 1 <;> first | (ring_nf <;> simp) | congr 1 <;> ring

def writer (m : ℕ) := cat (lit [true]) (slice 2 0 m)

noncomputable def prep (Q : PRG.Params) := route (ModuloChallenge.inputLen Q) [1,2] (writer Q.outLen)
private theorem prep_law (Q : PRG.Params) (z : List Bool) (hz : z.length=Q.outLen) :
    (prep Q).M.run (PRG.challengeWord Q z) = PMF.pure (true::z) := by
  have hi : (PRG.challengeWord Q z).length ≤ ModuloChallenge.inputLen Q := by
    simp [PRG.challengeWord,ModuloChallenge.inputLen,ModuloChallenge.prefixLen,encodeTuple_cons,
      encodeTuple_nil,length_frame,hz]; omega
  rw [prep,PRG.challengeWord,route_run _ [1,2] [PRG.paramsWord Q,z] _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hi]
  simp [writer,cat,lit,slice,env,port,GlueP.ld,GlueP.updApp,List.take_of_length_le hz.le]

noncomputable def machine (Q : PRG.Params) (w b n : ℕ) (cs : List (Form P n)) :=
  (prep Q).M.andThenLin (PrimeShamirTape.sampler w (1+b*n) 0 (cs.map (coeffs 1 b)))

noncomputable def budget (Q : PRG.Params) (w b n m : ℕ) :=
  500000*(prep Q).bound*(1000000000000000000*(1+b*n+PrimeShamirTape.work w (1+b*n) m 0+10)^3)

theorem cost (Q : PRG.Params) (w b n : ℕ) (cs : List (Form P n)) :
    (machine Q w b n cs).cost ≤ budget Q w b n cs.length := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (prep Q).cost)
  simpa using PrimeShamirTape.cost w (1+b*n) 0 (cs.map (coeffs 1 b))

theorem run (Q : PRG.Params) (w b n : ℕ) (cs : List (Form P n)) (hw : 2*P ≤ 2^w)
    (z : List Bool) (hz : z.length=Q.outLen) (hQ : Q.outLen=b*n) :
    (machine Q w b n cs).run (PRG.challengeWord Q z) =
      PMF.pure (output w cs 1 (LinearSigma.unpack P b n z)) := by
  rw [machine,Machine.run_andThenLin,prep_law _ _ hz,PMF.pure_bind]
  have hlen : (true::z).length = 1+b*n := by simp [hz,hQ];omega
  have h := PrimeShamirTape.law hw (cs.map (coeffs 1 b)) (true::z) 0 (by omega)
  rw [hlen] at h
  rw [h, BitString.uniformList_zero, PMF.pure_map]
  congr 1
  unfold PrimeShamirTape.value output
  simp only [List.append_nil,List.map_map,Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply,coeffs]
  rw [row_score _ _ _ (by simp) hlen]
  simp [powers,score, chunks_score b n c.2 z (hz.trans hQ),eval]

end Foundations.ProximityAffineTape
