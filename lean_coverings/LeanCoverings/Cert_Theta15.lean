import LeanCoverings.ExactChecker
import LeanCoverings.Cert_Theta15_Params
import LeanCoverings.Cert_Theta15_Iv0
import LeanCoverings.Cert_Theta15_Iv1
import LeanCoverings.Cert_Theta15_Iv2

/-!
# Machine-Checked Exact Certificate: `Theta_15` (`L_15,6(13/25)`)

Generated from `cert_Theta_15_L15_6_13_25.json` (1652 total leaves,
zero `sorry`, zero `native_decide`, pure Lean 4.36.0 kernel `rfl`).
-/

namespace LeanCoverings.Theta15

def cert : ExactCert := { params := params, intervals := [iv_0, iv_1, iv_2] }

theorem cert_ok : verifyCert cert = true :=
  verifyCert_intro cert rfl rfl (listAll_cons_intro (checkInterval params) iv_0 _ iv_0_ok (listAll_cons_intro (checkInterval params) iv_1 _ iv_1_ok (listAll_cons_intro (checkInterval params) iv_2 _ iv_2_ok (listAll_nil_intro (checkInterval params)))))

theorem theta_beat_ok : checkThetaSqBeat params 3141593 1000000 7441367484769 62500000000 = true := rfl

end LeanCoverings.Theta15
