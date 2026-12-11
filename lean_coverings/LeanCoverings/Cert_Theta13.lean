import LeanCoverings.ExactChecker
import LeanCoverings.Cert_Theta13_Params
import LeanCoverings.Cert_Theta13_Iv0
import LeanCoverings.Cert_Theta13_Iv1
import LeanCoverings.Cert_Theta13_Iv2
import LeanCoverings.Cert_Theta13_Iv3
import LeanCoverings.Cert_Theta13_Iv4
import LeanCoverings.Cert_Theta13_Iv5
import LeanCoverings.Cert_Theta13_Iv6

/-!
# Machine-Checked Exact Certificate: `Theta_13` (`L_13,5(19/20)`)

Generated from `cert_Theta_13_L13_5_19_20.json` (1039 total leaves,
zero `sorry`, zero `native_decide`, pure Lean 4.36.0 kernel `rfl`).
-/

namespace LeanCoverings.Theta13

def cert : ExactCert := { params := params, intervals := [iv_0, iv_1, iv_2, iv_3, iv_4, iv_5, iv_6] }

theorem cert_ok : verifyCert cert = true :=
  verifyCert_intro cert rfl rfl (listAll_cons_intro (checkInterval params) iv_0 _ iv_0_ok (listAll_cons_intro (checkInterval params) iv_1 _ iv_1_ok (listAll_cons_intro (checkInterval params) iv_2 _ iv_2_ok (listAll_cons_intro (checkInterval params) iv_3 _ iv_3_ok (listAll_cons_intro (checkInterval params) iv_4 _ iv_4_ok (listAll_cons_intro (checkInterval params) iv_5 _ iv_5_ok (listAll_cons_intro (checkInterval params) iv_6 _ iv_6_ok (listAll_nil_intro (checkInterval params)))))))))

theorem theta_beat_ok : checkThetaSqBeat params 3141593 1000000 60250305079449 1000000000000 = true := rfl

end LeanCoverings.Theta13
