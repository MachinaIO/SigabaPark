import Definitions.Def_Foundations_OPRFOneMoreCacheCapacity
import Definitions.Def_Foundations_ThresholdOracleClock

/-! # Clocked export of the one-more answer journal
The last local port ignores the adversary's output and returns the encoded
journal. Its public cap is computed before execution from the source clock
and group word width. All challenge and solve operations precede export. -/
namespace Foundations.OPRFOneMoreTerminalTape
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreOutputTape OPRFOneMoreCacheCapacity
variable {G Y : Type} [DecidableEq G]

private theorem fstep (U : PMF G) (s : Cache Word G Y) (x : Word) (r : G × Cache Word G Y)
    (h : r ∈ (firstLaw U s x).support) :
    r.2.first.length≤s.first.length+1 ∧ r.2.second=s.second := by
  unfold firstLaw at h;split at h
  · rw [PMF.mem_support_pure_iff] at h;subst r;simp
  · obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h;simp [putFirst]

private theorem sstep (V : PMF Y) (s : Cache Word G Y) (x : Word) (v : G) (r : Y × Cache Word G Y)
    (h : r ∈ (secondLaw V s x v).support) :
    r.2.first=s.first ∧ r.2.second.length≤s.second.length+1 := by
  unfold secondLaw at h;split at h
  · rw [PMF.mem_support_pure_iff] at h;subst r;simp
  · obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h;simp [putSecond]

theorem lengths (U : PMF G) (V : PMF Y) (power : G → G) (P : Receiver Word G Y) (t : ℕ)
    (b : Budget P t) (s : Cache Word G Y) (n : ℕ) (r : Trace G Y) (hr : r∈(source U V power P s n).support) :
    r.1.first.length≤s.first.length+t ∧ r.1.second.length≤s.second.length+t := by
  induction b generalizing s n with
  | done => rw [source,PMF.mem_support_pure_iff] at hr;subst r;simp
  | coin _ ih =>
    obtain ⟨v,_,hv⟩ := (PMF.mem_support_bind_iff ..).mp hr;exact ih v _ _ hv
  | sender _ ih => obtain ⟨a,b⟩ := ih _ _ _ hr;constructor <;> omega
  | @first x k t _ ih =>
    obtain ⟨v,hv,hm⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨a,b⟩ := ih _ _ _ hm;obtain ⟨c,d⟩ := fstep U s x v hv
    rw [d] at b;constructor <;> omega
  | @second x w k t _ ih =>
    obtain ⟨v,hv,hm⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨y,hy,hm⟩ := (PMF.mem_support_bind_iff ..).mp hm
    obtain ⟨a,b⟩ := ih _ _ _ hm;obtain ⟨c,d⟩ := fstep U s x v hv;obtain ⟨e,f⟩ := sstep V v.2 x w y hy
    rw [e] at a;rw [d] at f;constructor <;> omega

noncomputable def machine (A : Machine 3) (T : ℕ) := OutQ.outQuery (ThresholdOracleClock.machine A) (limit T)
noncomputable def ports (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G) (T : ℕ)
    (z : Fin 4 × Word) (s : Trace G Y) : PMF (Word × Trace G Y) :=
  Fin.lastCases (PMF.pure ((output C s.1).take (limit T),s)) (fun o => host C U V power (o,z.2) s) z.1

theorem exports (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G) (A : Machine 3)
    (T : ℕ) (time : A.time≤T) (width : ∀ g,(C.group g).length≤T) (x : Word) :
    ((machine A T).runWith (ports C U V power T) x ({},0)).map
      (fun r => (readOutput C r.1,(view r.2).2)) =
    (target U V power (compile (replay C A A.time (A.machine.initialConfig x)) {}) {}).map
      (fun r => (some r.1,r.2)) := by
  let P := replay C A A.time (A.machine.initialConfig x)
  have eq : target U V power (compile P {}) {} = (source U V power P {} 0).map view := exact_law U V power P {} 0
  have cap (b : Word) (s : Trace G Y) (r : Word × Trace G Y)
      (hr : r∈(ports C U V power T (Fin.last 3,b) s).support) : r.1.length ≤ limit T := by
    simp only [ports,Fin.lastCases_last,PMF.mem_support_pure_iff] at hr
    rw [hr];exact List.length_take_le ..
  rw [machine,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _) cap,ThresholdOracleClock.law]
  have head : (fun z : Fin 3 × Word => ports C U V power T (z.1.castSucc,z.2)) = host C U V power := by
    funext z s;simp [ports]
  rw [head]
  change ((A.runWith (host C U V power) x ({},0)).bind (fun r => PMF.pure ((output C r.2.1).take (limit T),r.2))).map _ =
    (target U V power (compile P {}) {}).map _
  rw [eq,←machine_law C A U V power x]
  simp only [PMF.map_bind,PMF.pure_map,PMF.map_comp,←PMF.bind_pure_comp]
  simp only [PMF.bind_bind,Function.comp_def,PMF.pure_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have ht : r.2∈(source U V power P {} 0).support := by
    rw [←machine_law C A U V power x]
    exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  have sz := lengths U V power P A.time (clock ..) {} 0 r.2 ht
  have lim := journal_width T C r.2.1 (by simpa using sz.1.trans (by simpa using time)) (by simpa using sz.2.trans (by simpa using time)) width
  simp [List.take_of_length_le lim,reads,view,Function.comp_def]

theorem cost (A : Machine 3) (T : ℕ) : (machine A T).cost ≤
    (limit T+29)*(2*(A.time+2)^2*A.cost) :=
  (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost _))

end Foundations.OPRFOneMoreTerminalTape
