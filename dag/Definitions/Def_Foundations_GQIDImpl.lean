import Definitions.Def_Foundations_GQIDAlgorithms
import Definitions.Def_Foundations_GQIDAcceptance
import Definitions.Def_Foundations_GQIdentificationGame
/-! # A five-machine GQ identification implementation
The parameter k represents group word width k+1. Both honest nonce and secret
sampling take eight trials per precision bit. Verification accepts exactly the
canonical unit equation for all three-channel attack inputs. -/
namespace Foundations.GQIDImpl
open SigabaNeo SigabaNeo.Lattices.Algo Cslib GQIDAlgorithms GQIDVerifier GQTape
open RSATDF.MachAssembly
noncomputable def impl (p : ID.Params) (k h n e s : ℕ) : Impl ID.sig where
  machine i := let P := (ID.paramsWord p).length; let w := k+1
    ![(generate P k n e s []).M,(generate P k n e s [w]).M,GQIDVerifier.first P w h,
      (respond P w h n).M,fixed (last P w h n e)] i
  deterministic i hi := by
    fin_cases i
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact fixed_det _
variable (p : ID.Params) (k h n e s : ℕ) [NeZero n]
theorem gen (hn : 1<n) (hw : n<2^(k+1)) (he : e<2^(k+1)) :
    ID.gen p (impl p k h n e s)=(GQSample.coins (k+1) s n).map (GQThreeChannel.key (k+1) e) := by
  exact out2_of_run_map _ _ _ _ _ (fun r => word (k+1) (r^e)) (word (k+1)) rfl
    (gen_run (ID.paramsWord p) k n e s hn hw he [])
theorem prove1 (hn : 1<n) (hw : n<2^(k+1)) (he : e<2^(k+1)) (x : U n) :
    ID.prove1 p (impl p k h n e s) (word (k+1) x)=
      (GQSample.coins (k+1) s n).map (GQThreeChannel.key (k+1) e) := by
  apply out2_of_run_map _ _ _ _ _ (fun r => word (k+1) (r^e)) (word (k+1)) rfl
  have a := gen_run (ID.paramsWord p) k n e s hn hw he [word (k+1) x]
  change (generate (ID.paramsWord p).length k n e s [k+1]).M.run _=_
  simpa only [List.map_cons,List.map_nil,word,length_toBits] using a
theorem verify1 (y : U n) (u : List Bool) :
    ID.verify1 p (impl p k h n e s) (word (k+1) y) u=
      (uniformWord h).map (fun c => (c,SchnorrID.vstOf (cut (k+1) u) c)) :=
  out2_of_run_map _ _ _ _ _ id (SchnorrID.vstOf (cut (k+1) u)) rfl (first_run _ _ _ _ _ (by simp [word]))
theorem prove2 (hw : n<2^(k+1)) (x r : U n) (c : List Bool) (hc : c.length=h) :
    ID.prove2 p (impl p k h n e s) (word (k+1) x) (word (k+1) r) c=
      PMF.pure (word (k+1) (r*x^(val c))) :=
  out1_of_run_pure _ _ _ _ _ rfl (response_run _ _ h n hw x r c hc)
open Classical in
theorem verify2 (hn : 1<n) (hw : n<2^(k+1)) (he : e<2^(k+1)) (hh : h≤k+1)
    (y : U n) (u c z : List Bool) (hc : c.length=h) :
    ID.verify2 p (impl p k h n e s) (word (k+1) y) (SchnorrID.vstOf (cut (k+1) u) c) z=
      PMF.pure (encBit (decide (GQThreeChannel.Good (k+1) h e (cut (k+1)) y u c z))) :=
  out1_of_run_pure _ _ _ _ _ rfl (fixed_run _ _ _ (last_run _ _ _ _ _ hn hw he hh _ rfl y u c z hc))

theorem laws (hn : 1<n) (hw : n<2^(k+1)) (he : e<2^(k+1)) (hh : h≤k+1) (y : U n) :
    IDDirectBridge.Laws p (impl p k h n e s) h (word (k+1) y) (cut (k+1)) (GQThreeChannel.Good (k+1) h e (cut (k+1)) y) := by
  classical
  refine ⟨verify1 p k h n e s y,?_⟩
  intro u c z hc b hb
  rw [verify2 p k h n e s hn hw he hh y u c z hc,PMF.mem_support_pure_iff] at hb
  subst b
  simp [encBit]

theorem direct (p : ID.Params) (k h l r e s : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r))
    (he : e<2^(k+1)) (hh : 0<h) (hlen : h≤k+1) (hp : e.Prime) (cop : (Nat.card (U (l*r))).Coprime e)
    (A : Machine 3) :
    prob (ID.exp p (impl p k h (l*r) e s) ID.Attack.direct A) (fun x => x.2.won=true) ≤
      (1/2:ℝ)^s+1/2^h+Real.sqrt (((Probability.PMF.uniformOfFintype (U (l*r))).bind
        (GQThreeChannel.solve p (k+1) h (l*r) e A)) true).toReal := by
  have hn : 1<l*r := by nlinarith [hl.two_le,hr.two_le]
  exact GQIdentificationGame.finite_bits p _ _ _ _ _ _ s hl hr apart hw tight hh hp cop _
    (laws p k h (l*r) e s hn hw he hlen) (gen p k h (l*r) e s hn hw he) A
end Foundations.GQIDImpl
