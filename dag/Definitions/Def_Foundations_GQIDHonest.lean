import Definitions.Def_Foundations_GQIDImpl
import Definitions.Def_Foundations_IDTranscript
/-! # Honest conversations and correctness of the compiled identification protocol
The nonce, challenge and response come from the ID algorithms. Every response
verifies when the entire binary challenge space is contained in the exponent range. -/
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace Foundations.GQIDImpl
open SigabaNeo SigabaNeo.Lattices.Algo Cslib GQTape GQIDVerifier
open scoped ENNReal
def view {n : ℕ} (w e : ℕ) (x r : U n) (c : List Bool) :=
  encodeTuple [word w (r^e),c,word w (r*x^(val c))]
private theorem transcript_of (p : ID.Params) (I : Impl ID.sig) (w h n e s : ℕ) [NeZero n] (x : U n)
    (step1 : ID.prove1 p I (word w x)=(GQSample.coins w s n).map (GQThreeChannel.key w e))
    (step2 : ∀ r : U n, ∀ c : List Bool, c.length=h →
      ID.prove2 p I (word w x) (word w r) c=PMF.pure (word w (r*x^(val c))))
    (stepV : ∀ u,ID.verify1 p I (word w (x^e)) u=(uniformWord h).map
      (fun c => (c,SchnorrID.vstOf (cut w u) c))) :
    IDTranscript.transcript p I (word w (x^e)) (word w x)=
      (uniformWord h).bind fun c => (GQSample.coins w s n).map fun r => view w e x r c := by
  unfold IDTranscript.transcript ID.honestRun
  rw [step1,PMF.bind_map,PMF.map_bind]
  simp only [Function.comp_apply,GQThreeChannel.key,stepV,PMF.bind_map,PMF.map_bind,PMF.map_comp]
  rw [PMF.bind_comm]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  rw [step2 r c (BitString.length_of_mem_support_uniformList hc),PMF.pure_bind]
  simp only [Function.comp_def,view]
  exact PMF.map_const ..

theorem transcript (p : ID.Params) (k h n e s : ℕ) [NeZero n] (hn : 1<n)
    (hw : n<2^(k+1)) (he : e<2^(k+1)) (x : U n) :
    IDTranscript.transcript p (impl p k h n e s) (word (k+1) (x^e)) (word (k+1) x)=
      (uniformWord h).bind fun c => (GQSample.coins (k+1) s n).map fun r => view (k+1) e x r c := by
  exact transcript_of p _ _ h n e s x (prove1 p k h n e s hn hw he x)
    (prove2 p k h n e s hw x) (verify1 p k h n e s (x^e))

open Classical in
private theorem correct_of (p : ID.Params) (I : Impl ID.sig) (w h n e s : ℕ) [NeZero n] (hc : 2^h≤e)
    (keylaw : ID.gen p I=(GQSample.coins w s n).map (GQThreeChannel.key w e))
    (a : ∀ x : U n,ID.prove1 p I (word w x)=(GQSample.coins w s n).map (GQThreeChannel.key w e))
    (b : ∀ (y : U n) u,ID.verify1 p I (word w y) u=(uniformWord h).map
      (fun c => (c,SchnorrID.vstOf (cut w u) c)))
    (d : ∀ x r : U n, ∀ c : List Bool, c.length=h →
      ID.prove2 p I (word w x) (word w r) c=PMF.pure (word w (r*x^(val c))))
    (f : ∀ (y : U n) (u c z : List Bool), c.length=h →
      ID.verify2 p I (word w y) (SchnorrID.vstOf (cut w u) c) z=
      PMF.pure (encBit (decide (GQThreeChannel.Good w h e (cut w) y u c z)))) :
    ID.Correct p I := by
  intro K hk o ho
  rw [keylaw,PMF.mem_support_map_iff] at hk
  obtain ⟨x,hx,rfl⟩ := hk
  change o∈(ID.honestRun p _ (word w (x^e)) (word w x)).support at ho
  rw [ID.honestRun,a x,PMF.bind_map,PMF.mem_support_bind_iff] at ho
  obtain ⟨r,hr,ho⟩ := ho
  simp only [Function.comp_apply,GQThreeChannel.key,b,PMF.bind_map,PMF.mem_support_bind_iff] at ho
  obtain ⟨c,hc',ho⟩ := ho
  have len := BitString.length_of_mem_support_uniformList hc'
  obtain ⟨z,hz,ho⟩ := ho
  rw [d x r c len,PMF.mem_support_pure_iff] at hz
  subst z
  rw [f _ _ c _ len,
    PMF.pure_map,PMF.mem_support_pure_iff] at ho
  have lt : val c<2^h := len ▸ val_lt c
  have good : GQThreeChannel.Good w h e (cut w) (x^e) (word w (r^e)) c (word w (r*x^(val c))) :=
    ⟨r^e,r*x^(val c),⟨val c,lt.trans_le hc⟩,by simp [cut,word],RSATDF.InvModP.word_eq len rfl,rfl,lt,
      by rw [mul_pow];simp only [←pow_mul,Nat.mul_comm]⟩
  subst o
  simp [good]
theorem correct (p : ID.Params) (k h n e s : ℕ) [NeZero n] (hn : 1<n)
    (hw : n<2^(k+1)) (he : e<2^(k+1)) (hc : 2^h≤e) (hh : h≤k+1) :
    ID.Correct p (impl p k h n e s) := by
  exact correct_of p _ _ h n e s hc (gen p k h n e s hn hw he)
    (prove1 p k h n e s hn hw he) (verify1 p k h n e s)
    (prove2 p k h n e s hw) (verify2 p k h n e s hn hw he hh)
end Foundations.GQIDImpl
