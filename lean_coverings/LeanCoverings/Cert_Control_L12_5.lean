import LeanCoverings.ExactChecker
import LeanCoverings.Cert_Control_L12_5_Params
import LeanCoverings.Cert_Control_L12_5_Iv0
import LeanCoverings.Cert_Control_L12_5_Iv1
import LeanCoverings.Cert_Control_L12_5_Iv2
import LeanCoverings.Cert_Control_L12_5_Iv3
import LeanCoverings.Cert_Control_L12_5_Iv4
import LeanCoverings.Cert_Control_L12_5_Iv5

/-!
# Machine-Checked Exact Certificate: `control_Theta_12` (`L_12,5(79/100)`)

Generated from `cert_control_L12_5_79_100.json` (979 total leaves,
zero `sorry`, zero `native_decide`, pure Lean 4.36.0 kernel `rfl`).
-/

namespace LeanCoverings.Control_L12_5

def cert : ExactCert := { params := params, intervals := [iv_0, iv_1, iv_2, iv_3, iv_4, iv_5] }

theorem cert_ok : verifyCert cert = true :=
  verifyCert_intro cert rfl rfl (listAll_cons_intro (checkInterval params) iv_0 _ iv_0_ok (listAll_cons_intro (checkInterval params) iv_1 _ iv_1_ok (listAll_cons_intro (checkInterval params) iv_2 _ iv_2_ok (listAll_cons_intro (checkInterval params) iv_3 _ iv_3_ok (listAll_cons_intro (checkInterval params) iv_4 _ iv_4_ok (listAll_cons_intro (checkInterval params) iv_5 _ iv_5_ok (listAll_nil_intro (checkInterval params))))))))

end LeanCoverings.Control_L12_5
