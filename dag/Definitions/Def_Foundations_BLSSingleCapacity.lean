import Definitions.Def_Foundations_BLSAccess

/-! # Persistent-state size and public reply bounds for single BLS -/
namespace Foundations.BLSSingleCapacity
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSRecognition BLSGroupROM BLSArithmetic
open BLSQuotaRefinement BLSQuotaMachine BLSQuotaPorts Cascade.RedLookup
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

def n := 2*P.val.curve.width+1
def k := 4*P.val.curve.width+1
def inner (Q L N : ℕ) := 2*(k P+2*n P+Q+N*(2*BLSRecognizedLookup.entryBound P L+1))+5
def cap (Q L N : ℕ) := 2*(N+inner P Q L N)+2
def packet (Q L N V : ℕ) := 2*(V+cap P Q L N)+2

def inv (N : ℕ) (s : ℕ × S (I:=I) P) := s.1+s.2.2.length ≤ N
def enc (a b : Scalar P) (Q : ℕ) (s : ℕ × S (I:=I) P) :=
  BLSFuelMachine.envelope s.1 (encode P code (P.val.g2 a.val) (P.val.g1 a.val) (P.val.g1 b.val) Q s.2)

theorem inner_len (a b : Scalar P) (Q L N : ℕ) (s : S (I:=I) P)
    (bound : ∀ i,(code i).length ≤ L) (hs : s.2.length ≤ N) :
    (encode P code (P.val.g2 a.val) (P.val.g1 a.val) (P.val.g1 b.val) Q s).length ≤ inner P Q L N := by
  have ht := length_tableWord (BLSRecognizedLookup.entryBound P L)
    (BLSCacheMachine.repr code (BLSPrivateLookup.wire P) s.2) (by
      intro x hx; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact BLSRecognizedLookup.fitEntry P L _ _ (bound y.1))
  rw [show (BLSCacheMachine.repr code (BLSPrivateLookup.wire P) s.2).length=s.2.length from by simp [BLSCacheMachine.repr]] at ht
  have hc := ht.trans (Nat.mul_le_mul_right _ hs)
  change (table P code s.2).length  ≤  _ at hc
  have hpk := BLSReference.g2_len P a.val
  have hu : (P.val.g1 a.val).length=n P := CurvePoint.point_len .. 
  have hv : (P.val.g1 b.val).length=n P := CurvePoint.point_len ..
  simp only [encode,state,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,
    quota,List.length_replicate,hu,hv,hpk,inner,k]
  omega

theorem cap_len (a b : Scalar P) (Q L N : ℕ) (s : ℕ × S (I:=I) P)
    (bound : ∀ i,(code i).length ≤ L) (hs : inv P N s) : (enc P code a b Q s).length ≤ cap P Q L N := by
  unfold inv at hs
  have h := inner_len P code a b Q L N s.2 bound (by omega)
  simp only [enc,BLSFuelMachine.envelope,PRFMAC.length_two,List.length_replicate,cap];omega

noncomputable def step (a b : Scalar P) (Q t : ℕ) :=
  BLSSharedHost.step P (BLSBoundedReduction.entries P Q t) (BLSOnlineReduction.handle P code Q (point P a.val) (point P b.val))

theorem growth (a b : Scalar P) (Q t : ℕ) (q : Fin 2 × Word) (s : S (I:=I) P)
    (z : Word × S (I:=I) P) (hz : z∈(step P code a b Q t q s).support) :
    z.2.2.length ≤ s.2.length+1 ∧ z.1.length ≤ n P := by
  unfold step BLSSharedHost.step BLSOnlineReduction.handle at hz
  cases hm : decodeBy code q.2 with
  | none => simp [hm,ProbOracleComp.runWith_pure] at hz;subst z;simp
  | some i =>
    simp only [hm,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.mem_support_map_iff,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨y,⟨⟨e,tab⟩,hc,hy⟩,rfl⟩ := hz
    have htab : tab.length ≤ s.2.length+1 := by
      rcases (RandomOracle.mem_support_memoize_iff ..).mp hc with ⟨_,hh⟩|⟨_,_,hh⟩ <;> dsimp only at hh <;> rw [hh] <;> simp
    by_cases hp : q.1=1 <;> by_cases hq : s.1.length<Q <;> simp [hp,hq,ProbOracleComp.runWith_pure] at hy
    all_goals subst y; refine ⟨htab,?_⟩
    all_goals first | exact (CurvePoint.point_len ..).le | simp [BLSSimulation.hashWord_eq] | simp
    all_goals first | exact (CurvePoint.point_len ..).le | split <;> first | exact (CurvePoint.point_len ..).le | simp

noncomputable def guarded (a b : Scalar P) (Q t : ℕ) :=
  BLSFuel.port (step P code a b Q t) (fun _ => [])

theorem stable (a b : Scalar P) (Q t N : ℕ) (s : ℕ × S (I:=I) P) (hs : inv P N s)
    (q : Fin 2 × Word) (z : Word × (ℕ × S (I:=I) P))
    (hz : z∈(guarded P code a b Q t q s).support) : inv P N z.2 ∧ z.1.length ≤ n P := by
  rcases s with ⟨g,s⟩
  unfold guarded BLSFuel.port BLSFuel.guard at hz
  cases g with
  | zero => simp at hz;subst z;exact ⟨hs,Nat.zero_le _⟩
  | succ g =>
    simp only [show 1 ≤ g+1 from by omega,if_true,Nat.add_one_sub_one,PMF.mem_support_map_iff] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    obtain ⟨hy₁,hy₂⟩ := growth P code a b Q t q s y hy
    exact ⟨by unfold inv at *;dsimp only at *;omega,hy₂⟩

end Foundations.BLSSingleCapacity
