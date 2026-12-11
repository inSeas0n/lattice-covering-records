import LeanCoverings.ExactChecker
import LeanCoverings.Cert_Gamma19_Params
import LeanCoverings.Cert_Gamma19_Iv0
import LeanCoverings.Cert_Gamma19_Iv1
import LeanCoverings.Cert_Gamma19_Iv2
import LeanCoverings.Cert_Gamma19_Iv3
import LeanCoverings.Cert_Gamma19_Iv4
import LeanCoverings.Cert_Gamma19_Iv5
import LeanCoverings.Cert_Gamma19_Iv6
import LeanCoverings.Cert_Gamma19_Iv7
import LeanCoverings.Cert_Gamma19_Iv8
import LeanCoverings.Cert_Gamma19_Iv9

/-!
# Machine-Checked Exact Certificate: `gamma_19` (`L_19,7(1)`)

Generated from `cert_gamma_19_L19_7_1.json` (482 total leaves,
zero `sorry`, zero `native_decide`, pure Lean 4.36.0 kernel `rfl`).
-/

namespace LeanCoverings.Gamma19

def cert : ExactCert := { params := params, intervals := [iv_0, iv_1, iv_2, iv_3, iv_4, iv_5, iv_6, iv_7, iv_8, iv_9] }

theorem cert_ok : verifyCert cert = true :=
  verifyCert_intro cert rfl rfl (listAll_cons_intro (checkInterval params) iv_0 _ iv_0_ok (listAll_cons_intro (checkInterval params) iv_1 _ iv_1_ok (listAll_cons_intro (checkInterval params) iv_2 _ iv_2_ok (listAll_cons_intro (checkInterval params) iv_3 _ iv_3_ok (listAll_cons_intro (checkInterval params) iv_4 _ iv_4_ok (listAll_cons_intro (checkInterval params) iv_5 _ iv_5_ok (listAll_cons_intro (checkInterval params) iv_6 _ iv_6_ok (listAll_cons_intro (checkInterval params) iv_7 _ iv_7_ok (listAll_cons_intro (checkInterval params) iv_8 _ iv_8_ok (listAll_cons_intro (checkInterval params) iv_9 _ iv_9_ok (listAll_nil_intro (checkInterval params))))))))))))

theorem lambda1_lb_ok : checkLambda1SqLb params 2 1 = true := rfl
theorem gamma_beat_ok : checkGammaSqBeat params 2 1 96 25 = true := rfl

end LeanCoverings.Gamma19
