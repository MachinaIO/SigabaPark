import Definitions.Def_Foundations_CipherPredictions

open Foundations SigabaNeo Cslib.Probability.PMF CipherPredictions

theorem solution (p : Cipher.Params) (impl : Impl Cipher.sig)
    (known : PMF (List (List Bool) × List (List Bool))) (m : List Bool) :
    (known.bind fun ks => (uniformWord p.keyLen).bind fun k =>
      (layers p impl (ks.1 ++ k :: ks.2) m).map (fun c => (ks,c))) =
    (known.bind fun ks => (layers p impl ks.1 m).bind fun inner =>
      (Cipher.cipherLaw p impl inner).bind fun c =>
        (layers p impl ks.2 c).map (fun out => (ks,out))) := by
  congr 1
  funext ks
  simp only [layers_append,layers,PMF.map_bind]
  rw [PMF.bind_comm]
  simp [Cipher.cipherLaw,PMF.bind_bind]
