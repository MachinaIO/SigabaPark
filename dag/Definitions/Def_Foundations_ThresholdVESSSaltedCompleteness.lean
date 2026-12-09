import Definitions.Def_Foundations_ThresholdVESSSaltedROM

/-! Every honest salted dealer proof contains an accepting transcript for
the challenge at its commitment address in the resulting shared table.
The exact input width is public and independent of the dealer randomness. -/
namespace Foundations.ThresholdVESSSaltedCompleteness
open SigabaNeo Cslib Cslib.Probability.PMF ROM ThresholdVESSBitPlan ThresholdVESSProgrammedProof
open ThresholdVESSFirstRound ThresholdVESSSaltedROM ThresholdVESSSimSchedule ElGamalStatementSigma
open RSAHashStages (bytes enc_len)
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)

def cap (N k d w b n : ℕ) :=
  bytes [bytes [bytes (ThresholdVESSRawWires.rawWidths N k d w b),b*N], count (Coord N d)*(2*w+1),n]

theorem width (B : B (N:=N) (k:=k) (d:=d) H) (w b : ℕ) (a : Strategy (Additive H) q N d) (c salt : Word) :
    (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head (encoded H g pk x B w b a c)) salt).length=
      cap N k d w b salt.length := by
  have four (l m n s : Word) : head (encodeTuple [l,m,n,s])=l := by
    unfold head;rw [show 4=[l,m,n,s].length from rfl,decodeTuple_encodeTuple];rfl
  rw [encoded,ThresholdVESSSimLaw.output,four]
  simp only [addr,ThresholdVESSSaltedROM.statement,cap,enc_len,List.map_cons,List.map_nil,
    ThresholdVESSRawWires.fields_len,PrimeShamirTapeSchemes.pack_length]
  congr 2
  simp [bytes,ThresholdRSAUnitTape.word,List.map_ofFn,List.ofFn_const,Function.comp_def,Nat.mul_comm] <;> ring

theorem valid_first (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (hd : q≤2^d) (c : ZMod q)
    (z : Strategy (Additive H) q N d) (hz : z∈(first g pk x a r).support) :
    ThresholdVESSSigma.accepts g pk x (plan g pk x a r) c (answer z c) := by
  have mem : answer z c∈(ThresholdVESSSigma.simulate g pk x (plan g pk x a r) c).support := by
    rw [ThresholdVESSSigma.simulation _ _ _ _ _ _ hd,←view]
    exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  obtain ⟨bits,hbit,h⟩ := (PMF.mem_support_bind_iff ..).mp mem
  obtain ⟨links,hlink,he⟩ := (PMF.mem_support_bind_iff ..).mp h
  have eq : answer z c=(bits,links) := (PMF.mem_support_pure_iff ..).mp he
  rw [eq]
  exact ⟨fun i j => (bit_laws g _).2.1 _ c _ ((mem_support_pi_iff ..).mp hbit (i,j)),
    fun i => (cp_laws g _).2.1 _ c _ ((mem_support_pi_iff ..).mp hlink i)⟩

private theorem lookup (h : ROM.Params) (s : ROM.State) (x : Word) (fit : x.length≤h.maxInput)
    (y : Word × ROM.State) (hy : y∈(hash h false x s).support) : y.2.table.lookup x=some y.1 := by
  cases hh : s.table.lookup x with
  | none =>
    rw [hash_fresh h false x s fit hh] at hy
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    simp [program]
  | some a =>
    rw [hash_hit h false x a s fit hh] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    exact hh

theorem completeness (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b n : ℕ) (hd : q≤2^d)
    (h : ROM.Params) (fit : cap N k d w b n≤h.maxInput) (s : ROM.State) (y : Word × ROM.State)
    (hy : y∈(prover H g pk x a r w b n h s).support) :
    let B := plan g pk x a r
    ∃ salt ch v, salt.length=n ∧ v∈(ThresholdVESSSigma.simulate g pk x B (ThresholdVESSSaltedROM.challenge q ch)).support ∧
      ThresholdVESSSigma.accepts g pk x B (ThresholdVESSSaltedROM.challenge q ch) v ∧
      let raw := ThresholdVESSSimLaw.output H g pk x B w b (ThresholdVESSSaltedROM.challenge q ch) v
      y.1=reply salt raw ∧ (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt).length≤h.maxInput ∧
      y.2.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt)=some ch := by
  intro B
  obtain ⟨z,hz,rest⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨salt,hs,step⟩ := (PMF.mem_support_bind_iff ..).mp rest
  have len := BitString.length_of_mem_support_uniformList hs
  have fits := (width H g pk x B w b z [] salt).le.trans (len ▸ fit)
  dsimp only at step
  rw [if_pos fits] at step
  obtain ⟨cs,hcs,rfl⟩ := (PMF.mem_support_map_iff ..).mp step
  refine ⟨salt,cs.1,answer z _,len,?_,valid_first H g pk x a r hd _ z hz,rfl,?_,?_⟩
  · rw [ThresholdVESSSigma.simulation _ _ _ _ _ _ hd,←view]
    exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  · change (addr _ (head (encoded H g pk x B w b z cs.1)) salt).length≤_
    rwa [stable H g pk x B w b z cs.1]
  change cs.2.table.lookup (addr _ (head (encoded H g pk x B w b z cs.1)) salt)=some cs.1
  rw [stable H g pk x B w b z cs.1]
  exact lookup h s _ fits cs hcs
end Foundations.ThresholdVESSSaltedCompleteness
