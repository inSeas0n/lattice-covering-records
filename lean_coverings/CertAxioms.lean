import LeanCoverings

/-! Axiom audit for ALL 9 pure-`Init` kernel-checked exact covering certificates
(8 world-record beats + 1 ground-truth control).
Arithmetic `lambda1_lb_ok` / `gamma_beat_ok` / `theta_beat_ok` theorems depend on ZERO axioms;
tree-level `cert_ok` theorems depend ONLY on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO `native_decide`! -/

#print axioms LeanCoverings.Control_L12_5.cert_ok
#print axioms LeanCoverings.Theta13.cert_ok
#print axioms LeanCoverings.Theta13.theta_beat_ok
#print axioms LeanCoverings.Gamma13.cert_ok
#print axioms LeanCoverings.Gamma13.lambda1_lb_ok
#print axioms LeanCoverings.Gamma13.gamma_beat_ok
#print axioms LeanCoverings.Theta15.cert_ok
#print axioms LeanCoverings.Theta15.theta_beat_ok
#print axioms LeanCoverings.Gamma15.cert_ok
#print axioms LeanCoverings.Gamma15.lambda1_lb_ok
#print axioms LeanCoverings.Gamma15.gamma_beat_ok
#print axioms LeanCoverings.Gamma18.cert_ok
#print axioms LeanCoverings.Gamma18.lambda1_lb_ok
#print axioms LeanCoverings.Gamma18.gamma_beat_ok
#print axioms LeanCoverings.Gamma19.cert_ok
#print axioms LeanCoverings.Gamma19.lambda1_lb_ok
#print axioms LeanCoverings.Gamma19.gamma_beat_ok
#print axioms LeanCoverings.Gamma21.cert_ok
#print axioms LeanCoverings.Gamma21.lambda1_lb_ok
#print axioms LeanCoverings.Gamma21.gamma_beat_ok
#print axioms LeanCoverings.Theta21.cert_ok
#print axioms LeanCoverings.Theta21.theta_beat_ok
