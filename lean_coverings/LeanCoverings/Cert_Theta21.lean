import LeanCoverings.ExactChecker
import LeanCoverings.Cert_Theta21_Params
import LeanCoverings.Cert_Theta21_Iv0
import LeanCoverings.Cert_Theta21_Iv1
import LeanCoverings.Cert_Theta21_Iv2
import LeanCoverings.Cert_Theta21_Iv3
import LeanCoverings.Cert_Theta21_Iv4
import LeanCoverings.Cert_Theta21_Iv5
import LeanCoverings.Cert_Theta21_Iv6
import LeanCoverings.Cert_Theta21_Iv7
import LeanCoverings.Cert_Theta21_Iv8
import LeanCoverings.Cert_Theta21_Iv9
import LeanCoverings.Cert_Theta21_Iv10

/-!
# Machine-Checked Exact Certificate: `Theta_21` (`L_21,8(4/5)`)

Generated from `cert_Theta_21_L21_8_4_5.json` (3193 total leaves,
zero `sorry`, zero `native_decide`, pure Lean 4.36.0 kernel `rfl`).
-/

namespace LeanCoverings.Theta21

def cert : ExactCert := { params := params, intervals := [iv_0, iv_1, iv_2, iv_3, iv_4, iv_5, iv_6, iv_7, iv_8, iv_9, iv_10] }

theorem cert_ok : verifyCert cert = true :=
  verifyCert_intro cert rfl rfl (listAll_cons_intro (checkInterval params) iv_0 _ iv_0_ok (listAll_cons_intro (checkInterval params) iv_1 _ iv_1_ok (listAll_cons_intro (checkInterval params) iv_2 _ iv_2_ok (listAll_cons_intro (checkInterval params) iv_3 _ iv_3_ok (listAll_cons_intro (checkInterval params) iv_4 _ iv_4_ok (listAll_cons_intro (checkInterval params) iv_5 _ iv_5_ok (listAll_cons_intro (checkInterval params) iv_6 _ iv_6_ok (listAll_cons_intro (checkInterval params) iv_7 _ iv_7_ok (listAll_cons_intro (checkInterval params) iv_8 _ iv_8_ok (listAll_cons_intro (checkInterval params) iv_9 _ iv_9_ok (listAll_cons_intro (checkInterval params) iv_10 _ iv_10_ok (listAll_nil_intro (checkInterval params)))))))))))))

theorem theta_beat_ok : checkThetaSqBeat params 3141593 1000000 1928368263649 2500000000 = true := rfl

end LeanCoverings.Theta21
