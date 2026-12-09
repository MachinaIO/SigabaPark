import Definitions.Def_Foundations_SigChallengeID
import Definitions.Def_Foundations_SchnorrID_LawsVoid

/-! # Honest execution of the challenge–response machines

A single explicit width covers both parameter words, the challenge, generated
keys and honest responses. All decoded words are bounded by their machine clock.
-/
namespace Foundations.SigChallengeID
open SigabaNeo SigabaNeo.Tape.Prog GlueP PasswordMoves Cslib
open Turing.MultiTapeTM GGMHM
set_option maxRecDepth 4096

def limit (p : ID.Params) (pw : Word) (n keys tags : ℕ) :=
  (ID.paramsWord p).length + pw.length + n + keys + tags

def total (p : ID.Params) (n N : ℕ) (pw : Word) (g s v : ℕ) :=
  g + (KM+6*3^42*65*241)*((encodeTuple [[],[]]).length+3)^2 +
  MACChallengeID.challengeCost p n + 500000*routeCost false pw N*s + 500000*routeCost true pw N*v

theorem total_cost (p : ID.Params) (n N : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic) :
    ID.cost (implementation p n N pw G S V hv) ≤ total p n N pw G.cost S.cost V.cost := by
  unfold ID.cost
  rw [Fin.sum_univ_five]
  change G.cost + (wordMP (encodeTuple [[],[]])).cost + (MACChallengeID.challenge p n).cost +
    (call false pw N S).cost + (call true pw N V).cost ≤ _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (cost_wordMP _)) (MACChallengeID.challenge_cost ..)) (call_cost ..)) (call_cost ..)

private theorem first (p : ID.Params) (n N : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic)
    (sk : Word) : ID.prove1 p (implementation p n N pw G S V hv) sk = PMF.pure ([],[]) := by
  change ((wordMP _).run _ |>.map _ |>.map _) = _
  rw [run_wordMP,PMF.pure_map,PMF.pure_map]
  change PMF.pure (((decodeTuple 2 (encodeTuple [[],[]])).getD 0 []),
    ((decodeTuple 2 (encodeTuple [[],[]])).getD 1 [])) = _
  rw [show 2 = ([[],[]] : List Word).length from rfl,decodeTuple_encodeTuple]; rfl

theorem uniform_challenge (p : ID.Params) (n N : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic)
    (vk t : Word) : ID.verify1 p (implementation p n N pw G S V hv) vk t =
    (uniformWord n).map (fun c => (c,c)) := by
  change ((MACChallengeID.challenge p n).run _ |>.map _ |>.map _) = _
  rw [MACChallengeID.run_challenge,PMF.map_comp,PMF.map_comp]
  congr 1; funext c
  change ((decodeTuple 2 (encodeTuple [c,c])).getD 0 [],(decodeTuple 2 (encodeTuple [c,c])).getD 1 []) = _
  rw [show 2 = [c,c].length from rfl,decodeTuple_encodeTuple]; rfl

noncomputable abbrev output (M : Machine) (x : Word) := (M.run x).map (fun w => (decodeTuple 1 w).getD 0 [])

theorem output_size (M : Machine) (x y : Word) (hy : y ∈ (output M x).support) : y.length ≤ M.time := by
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact (SchnorrID.length_getD_decodeTuple_le ..).trans (MLoop.length_le_time_of_mem_run _ _ _ hw)

theorem response (p : ID.Params) (n N : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic)
    (sk c : Word) (ha : (ID.paramsWord p).length≤N) (hp : pw.length≤N) (hk : sk.length≤N) (hc : c.length≤N) :
    ID.prove2 p (implementation p n N pw G S V hv) sk [] c =
    output S (encodeTuple [pw,sk,c]) := by
  change (((call false pw N S).run (encodeTuple [ID.paramsWord p,sk,[],c])).map _ |>.map _) = _
  rw [call_run _ _ _ _ _ _ _ _ ha hk (by simp) hc hp,PMF.map_comp]
  rfl

theorem decision (p : ID.Params) (n N : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic)
    (vk c z : Word) (ha : (ID.paramsWord p).length≤N) (hp : pw.length≤N) (hk : vk.length≤N) (hc : c.length≤N) (hz : z.length≤N) :
    ID.verify2 p (implementation p n N pw G S V hv) vk c z =
    output V (encodeTuple [pw,vk,c,z]) := by
  change (((call true pw N V).run (encodeTuple [ID.paramsWord p,vk,c,z])).map _ |>.map _) = _
  rw [call_run _ _ _ _ _ _ _ _ ha hk hc hz hp,PMF.map_comp]
  rfl

private theorem honest_of_moves (p : ID.Params) (I : Impl ID.sig) (vk sk : Word)
    (n : ℕ) (F : Word → PMF Word) (B : Word → Word → PMF Word)
    (h1 : ID.prove1 p I sk = PMF.pure ([],[]))
    (h2 : ID.verify1 p I vk [] = (uniformWord n).map (fun c => (c,c)))
    (h3 : ∀ c, c.length=n → ID.prove2 p I sk [] c = F c)
    (h4 : ∀ c, c.length=n → ∀ z ∈ (F c).support, ID.verify2 p I vk c z = B c z)
    (yes : ∀ c, c.length=n → ∀ z ∈ (F c).support, ∀ b ∈ (B c z).support, b = encBit true) :
    ∀ r ∈ (ID.honestRun p I vk sk).support, r.2 = encBit true := by
  intro r hr
  rw [ID.honestRun,h1,PMF.pure_bind,h2,PMF.bind_map] at hr
  obtain ⟨c,hc,h⟩ := (PMF.mem_support_bind_iff ..).mp hr
  have len := BitString.length_of_mem_support_uniformList hc
  obtain ⟨z,hz,hb⟩ := (PMF.mem_support_bind_iff ..).mp h
  change z ∈ (ID.prove2 p I sk [] c).support at hz
  rw [h3 c len] at hz
  obtain ⟨b,hdec,rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
  change b ∈ (ID.verify2 p I vk c z).support at hdec
  rw [h4 c len z hz] at hdec
  exact yes c len z hz b hdec

theorem honest (p : ID.Params) (pw : Word) (n keys : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (vk sk : Word) (hvk : vk.length ≤ keys) (hsk : sk.length ≤ keys)
    (ok : ∀ c, c.length=n → ∀ z ∈ (output S (encodeTuple [pw,sk,c])).support,
       ∀ b ∈ (output V (encodeTuple [pw,vk,c,z])).support, b = encBit true) :
    let I := implementation p n (limit p pw n keys S.time) pw G S V hv
    ∀ r ∈ (ID.honestRun p I vk sk).support, r.2 = encBit true := by
  let N := limit p pw n keys S.time
  intro I
  apply honest_of_moves p I vk sk n (fun c => output S (encodeTuple [pw,sk,c]))
    (fun c z => output V (encodeTuple [pw,vk,c,z])) (first ..) (uniform_challenge ..) _ _ ok
  · intro c hc
    apply response <;> dsimp [limit] <;> omega
  · intro c hc z hz
    have zl := output_size _ _ _ hz
    apply decision <;> dsimp [limit] <;> omega

theorem correct_from_auth (p : ID.Params) (pw : Word) (n keys : ℕ) (G S V : Machine)
    (hv : V.Deterministic) (D : PMF (Word × Word))
    (hD : ID.gen p (implementation p n (limit p pw n keys S.time) pw G S V hv) = D)
    (sizes : ∀ k ∈ D.support, k.1.length≤keys ∧ k.2.length≤keys)
    (ok : ∀ k ∈ D.support, ∀ c, c.length=n → ∀ z ∈ (output S (encodeTuple [pw,k.2,c])).support,
      ∀ b ∈ (output V (encodeTuple [pw,k.1,c,z])).support, b = encBit true) :
    ID.Correct p (implementation p n (limit p pw n keys S.time) pw G S V hv) := by
  intro k hk
  have mem : k ∈ D.support := hD ▸ hk
  exact honest p pw n keys G S V hv k.1 k.2 (sizes k mem).1 (sizes k mem).2 (ok k mem)

theorem mac_gen (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n N : ℕ) :
    ID.gen p (symmetric p q J n N) = (uniformWord q.keyLen).map (fun w => (w,w)) := by
  change (((draw p q.keyLen).run _).map _ |>.map _) = _
  rw [run_draw,PMF.map_comp,PMF.map_comp]
  congr 1; funext w
  change ((decodeTuple 2 (encodeTuple [w,w])).getD 0 [],(decodeTuple 2 (encodeTuple [w,w])).getD 1 []) = _
  rw [show 2 = [w,w].length from rfl,decodeTuple_encodeTuple]; rfl

theorem sig_gen (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n N : ℕ) :
    ID.gen p (asymmetric p q J n N) = Signature.keyGen q J := by
  change (((wordMP _ |>.andThenLin (J.machine Signature.Alg.keyGen)).run _).map _ |>.map _) = _
  rw [Machine.run_andThenLin,run_wordMP,PMF.pure_bind]; rfl

theorem sig_sizes (q : Signature.Params) (J : Impl Signature.sig) (k : Word × Word)
    (hk : k ∈ (Signature.keyGen q J).support) :
    k.1.length ≤ (J.machine Signature.Alg.keyGen).time ∧ k.2.length ≤ (J.machine Signature.Alg.keyGen).time := by
  simp only [Signature.keyGen,out2,Impl.run,PMF.map_comp,PMF.mem_support_map_iff] at hk
  obtain ⟨w,hw,rfl⟩ := hk
  have hl := MLoop.length_le_time_of_mem_run _ _ _ hw
  exact ⟨(SchnorrID.length_getD_decodeTuple_le ..).trans hl,(SchnorrID.length_getD_decodeTuple_le ..).trans hl⟩

end Foundations.SigChallengeID
