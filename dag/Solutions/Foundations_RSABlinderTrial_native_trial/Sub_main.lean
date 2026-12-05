import Definitions.Def_Foundations_RSABlinderTrial

open Foundations Foundations.RSABlinderTrial SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo

theorem solution (w e b n u : ℕ) (hn : 1<n) (hw : n<2^w) (hu : u<n) (hb : b<n) :
    (machine w e b).run (input w n u)=(uniformWord w).map (result e b n u) := by
  exact Foundations.RSABlinderTrial.law w e b n u hn hw hu hb
