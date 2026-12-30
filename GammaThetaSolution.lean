/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GraphCounterexamples.GammaTheta

/-! The proof of the statement in `GammaThetaChallenge`. -/

@[expose] public section

open SimpleGraph

namespace EternalDomination

/-- The Gamma-Theta conjecture is false; see the Challenge for the statement in words. -/
theorem gamma_theta_conjecture :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.dominationNumber = eternalDominationNumber G →
        (eternalDominationNumber G : ℕ∞) = Gᶜ.chromaticNumber :=
  GammaTheta.main

end EternalDomination
