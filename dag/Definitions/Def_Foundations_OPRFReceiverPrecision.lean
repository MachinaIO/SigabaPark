import Definitions.Def_Foundations_OPRFReceiverRun
import Definitions.Def_Foundations_ConversationHybridError
import Definitions.Def_Foundations_SigmaScalarDraw

/-! # Statistical error of the single OPRF receiver tape
Replace each fair-bit residue by a uniform residue. The blinder is one plus a
uniform element of the interval 0,…,q−2, and the additive mask is uniform
modulo q. The two explicit rounding losses survive adaptive sender replies
and every finite observation of the returned digest and host state. -/
namespace Foundations.OPRFReceiverPrecision
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF OPRFReceiverAssembly OPRFReceiverRun
open OPRFRegisterPower (num)
variable {S B : Type} [Fintype B]

noncomputable def drawn (m bits : ℕ) := (BitString.uniformList bits).map (fun w => (val w : ZMod m))
theorem distance (m bits : ℕ) [NeZero m] :
    dist (drawn m bits) (uniformOfFintype (ZMod m)) ≤ ((2^bits%m : ℕ):ℝ)/2^bits := by
  have eq : drawn m bits=(uniformOfFintype (Fin (2^bits))).map (fun x => (x.val : ZMod m)) := by
    change (BitString.uniformList bits).map ((Nat.cast : ℕ → ZMod m) ∘ val)=_
    rw [←PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp]
    rfl
  rw [eq]
  simpa using dist_map_natCast_uniformOfFintype_le (2^bits) m

noncomputable def observed (w p q g u : ℕ) (x : W) (h send : W → StateT S PMF (Fin p))
    (last : W → StateT S PMF W) (s : S) (see : W × S → B) (j : ZMod (q-1)) (t : ZMod q) :=
  let r := j.val+1
  (h x s).bind fun y => (send (num w ((y.1.val^r%p)*g^t.val%p)) y.2).bind fun z =>
    (last (encodeTuple [x,num w ((z.1.val*(u^(q-1)%p)^t.val%p)^(r^(q-2)%q)%p)]) z.2).map see

theorem full (k w p q g u bits L : ℕ) [NeZero q] [NeZero (q-1)] (x : W) (hx : x.length=k)
    (room : 2*p≤2^w) (hq : 1<q) (qp : q≤p) (hg : g<p) (hu : u<p)
    (h send : W → StateT S PMF (Fin p)) (last : W → StateT S PMF W) (s : S) (see : W × S → B)
    (cap : ∀ b st,∀ z ∈ (last b st).support,z.1.length≤L) :
    dist (((machine k w p q g u bits L).runWith (ports p w h send last) x s).map see)
      ((uniformOfFintype (ZMod (q-1))).bind fun j => (uniformOfFintype (ZMod q)).bind
        (observed w p q g u x h send last s see j)) ≤
      ((2^bits%(q-1) : ℕ):ℝ)/2^bits + ((2^bits%q : ℕ):ℝ)/2^bits := by
  let F := observed w p q g u x h send last s see
  let go := fun j => (drawn q bits).bind (F j)
  have eq : ((protocol w p q g u bits x h send last s).map see) = (drawn (q-1) bits).bind go := by
    simp [protocol,drawn,go,F,observed,PMF.bind_map,PMF.map_bind,Function.comp_def,ZMod.val_natCast]
  rw [run k w p q g u bits L x hx room hq qp hg hu h send last s cap,eq]
  apply (dist_triangle _ ((uniformOfFintype (ZMod (q-1))).bind go) _).trans
  exact add_le_add ((dist_bind_le ..).trans (distance (q-1) bits))
    (ConversationHybridError.mix _ _ _ _ (fun j => (dist_bind_le _ _ (F j)).trans (distance q bits)))

end Foundations.OPRFReceiverPrecision
