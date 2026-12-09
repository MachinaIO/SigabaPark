import Definitions.Def_Foundations_WinternitzHandlerU
import Definitions.Def_Foundations_Impl_GGM_RoutineMach

/-! # Inlining the uniform two-channel Winternitz oracle -/
namespace Foundations.WinternitzRoutineU
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzR Foundations.GGMRoutine Foundations.MRoutine
variable (p : Params) (E : Machine)

noncomputable abbrev M (o : Fin 2) := WinternitzHandlerU.machine p E o
noncomputable abbrev tapes := 42+mTapes (M p E 0)
theorem width_eq (o : Fin 2) : 42+mTapes (M p E o)=tapes p E := by
  have h (o : Fin 2) : (WinternitzRouteU.machine p o).tapes=42 := rfl
  simp only [tapes,mTapes,M,WinternitzHandlerU.machine,Machine.tapes_andThenLin,h]

def castR {m n : ℕ} (e : m=n) (R : Routine (m+3)) : Routine (n+3) := e ▸ R
theorem cast_states {m n : ℕ} (e : m=n) (R : Routine (m+3)) : (castR e R).states=R.states := by subst n;rfl
theorem cast_runs {m n : ℕ} (e : m=n) (R : Routine (m+3)) (q s : List Bool) (F : PMF (List Bool × LamportR.St))
    (T : ℕ) (h : R.RunsIn T (layout q [] s) (F.map fun r => layout q r.1 (LamportR.encSt r.2))) :
    (castR e R).RunsIn T (layout q [] s) (F.map fun r => layout q r.1 (LamportR.encSt r.2)) := by subst n;exact h
noncomputable def H (o : Fin 2) : Routine (tapes p E+3) :=
  castR (width_eq p E o) (routM p.msgLen (stLenW p) (M p E o) 0)

def X := p.msgLen+stLenW p+WinternitzHandlerU.factor p*E.cost+1
def time := 5703*X p E^2

theorem XX_le (o : Fin 2) : XX p.msgLen (stLenW p) (M p E o) ≤ X p E := by
  unfold XX X;gcongr;exact WinternitzHandlerU.cost p E o

theorem typed_runs (L B : ℕ) (M : Machine) (q es : List Bool) (he : es.length≤B)
    (F : PMF (List Bool × LamportR.St))
    (hLaw : M.run (encodeTuple [q.take (L+1),es]) = F.map (fun y => encodeTuple [y.1,LamportR.encSt y.2])) :
    (routM L B M 0).RunsIn (tT L B M) (layout q [] es)
      (F.map fun y => layout q y.1 (LamportR.encSt y.2)) := by
  have h := runsIn_routM L B M 0 q es he
  rw [hLaw,PMF.map_comp] at h
  have key : F.map ((fun w => EtMR.G M q (run (stC (NN L B M)) (Function.update (vA (q.take (L+1)) es) 41 w))) ∘
        fun y : List Bool × LamportR.St => encodeTuple [y.1,LamportR.encSt y.2]) =
      F.map (fun y => layout q y.1 (LamportR.encSt y.2)) := by
    rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    have hw : encodeTuple [y.1,LamportR.encSt y.2] ∈ (M.run (encodeTuple [q.take (L+1),es])).support := by
      rw [hLaw];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
    have hl := MLoop.length_le_time_of_mem_run M _ _ hw
    rw [len_pair] at hl
    simp only [Function.comp_apply]
    rw [run_stC _ _ _ y.1 (LamportR.encSt y.2) (by unfold NN;omega) (by unfold NN;omega),← EtMR.layout_G]
  rw [key] at h;exact h

theorem runs (P : List Bool → List ℕ) (hE : EncoderLaw p P E) (hr : IntoRange p.msgLen p.iters p.chains P)
    (o : Fin 2) (q : List Bool) (v : LamportR.St) (hv : InvW p v) :
    (H p E o).RunsIn (time p E) (layout q [] (LamportR.encSt v))
      ((jointOW p P (o,q) v).map fun r => layout q r.1 (LamportR.encSt r.2)) := by
  have hlaw := WinternitzHandlerU.machine_run p P E hE hr o (q.take (p.msgLen+1)) v hv (List.length_take_le _ _)
  rw [WinternitzHandlerU.take_joint] at hlaw
  have h := typed_runs p.msgLen (stLenW p) (M p E o) q _ (length_encSt_le p v hv) _ hlaw
  exact cast_runs (width_eq p E o) _ q _ _ _ (h.mono ((tT_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (XX_le p E o) 2))))

theorem handles (P : List Bool → List ℕ) (hE : EncoderLaw p P E) (hr : IntoRange p.msgLen p.iters p.chains P)
    (A : Machine 2) : HandlesP A (H p E) (jointOW p P) LamportR.encSt (InvW p) (time p E) 0 (ansBoundW p) where
  runs o q v _ hv := by simpa using runs p E P hE hr o q v hv
  inv o q v _ hv r h := inv_jointOW p P o q v hv r h

def ZB := 1+2*(9+3692*X p E^2)
def desc := 360*(3^51*(X p E)^2)*(ZB p E+4)*(4*(51+2*X p E)+14+ZB p E)

theorem desc_le : linDescFactor (H p E)≤desc p E := by
  let M := M p E 0
  let Z := 1+∑ o,(9+((H p E) o).states)
  have hs (o : Fin 2) : ((H p E) o).states≤3692*X p E^2 := by
    rw [H,cast_states]
    exact (states_routM_le p.msgLen (stLenW p) _ 0).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (XX_le p E o) 2))
  have hz : Z≤ZB p E := by
    simp only [Z,ZB,Fin.sum_univ_two,two_mul]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left (hs 0) _) (Nat.add_le_add_left (hs 1) _)) _
  have hsz : Z.size ≤ ZB p E := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have hM : M.cost≤X p E := (GGMRoutine.cost_le_XX p.msgLen (stLenW p) M).trans (XX_le p E 0)
  have h₁ : 3^M.tapes≤X p E := (pow_tapes_le' M).trans hM
  have h₂ : M.tapes≤X p E := (tapes_le' M).trans hM
  have he : 2*2+2+tapes p E=51+2*M.tapes := by change 6+(42+(M.tapes+M.tapes+1+2))=_;omega
  have hpow : 3^(2*2+2+tapes p E)≤3^51*(X p E)^2 := by
    rw [he,pow_add,pow_mul'];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)
  change 360*3^(2*2+2+tapes p E)*(Z+4)*(4*(2*2+2+tapes p E)+14+Z.size)≤_
  unfold desc
  have hlen : 4*(2*2+2+tapes p E)+14+Z.size ≤ 4*(51+2*X p E)+14+ZB p E := by rw [he];omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 360 hpow) (Nat.add_le_add_right hz 4)) hlen

def initCost := 10*desc p E*fixFactor 0+(time p E+2*ansBoundW p+4*2+17)+4*stLenW p+21
theorem init_bound {m : ℕ} (H : Fin 2 → Routine (m+3)) (q L B D : ℕ)
    (h : linDescFactor H ≤ D) :
    initFactorP H q 0 L 0 B ≤ 10*D*fixFactor 0+(q+2*L+4*2+17)+4*B+21 := by
  unfold initFactorP initFactor
  simp only [Nat.zero_mul,Nat.add_zero]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h)) _) _) _

theorem init_le :
    initFactorP (m := tapes p E) (ops := 2) (H p E) (time p E) 0 (ansBoundW p) 0 (stLenW p) ≤ initCost p E :=
  init_bound (m := tapes p E) (H p E) (time p E) (ansBoundW p) (stLenW p) (desc p E) (desc_le p E)

end Foundations.WinternitzRoutineU
