import LeanCoverings.ExactChecker
import LeanCoverings.Cert_Theta13_Params

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace LeanCoverings.Theta13

private def vor_6 : List (Int × Int) := [(12675, 1335), (37700, 2670), (16068, 534), (31083, 1869), (58448, 3204), (25272, 1068), (42627, 2403), (20267, 267), (27612, 1602), (47307, 2937), (13403, 801), (23088, 2136)]
private def box_6_root : List BoxEntry := [(0, 1331200, 0, 1228825), (0, 1331200, 0, 2252900), (0, 1331200, 0, 3072225), (0, 1331200, 0, 3686475), (0, 1331200, 0, 4096300), (0, 1331200, 0, 4301050), (0, 1331200, 0, 4301050), (0, 1331200, 0, 4096300), (0, 1331200, 0, 3686475), (0, 1331200, 0, 3072225), (0, 1331200, 0, 2252900), (0, 1331200, 0, 1228825)]
private def tree_6_0 : BnbTree := (.tighten [.uhV 0 (-205824)] .leafInfeasBox)
private theorem ok_6_0 : checkTree params vor_6 box_6_root 5632 6656 tree_6_0 = true := rfl
def iv_6 : IntervalCert := {
  xLo := 5632
  xHi := 6656
  qShifts := [0, 0, (-1), (-1), (-1), (-2), (-2), (-3), (-3), (-3), (-4), (-4)]
  rootSHi := [1331200, 1331200, 1331200, 1331200, 1331200, 1331200, 1331200, 1331200, 1331200, 1331200, 1331200, 1331200]
  rootSDuals := [⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩]
  rootUHi := [1228825, 2252900, 3072225, 3686475, 4096300, 4301050, 4301050, 4096300, 3686475, 3072225, 2252900, 1228825]
  rootUDuals := [⟨13, [(0, 12)]⟩, ⟨13, [(0, 22)]⟩, ⟨13, [(0, 30)]⟩, ⟨13, [(0, 36)]⟩, ⟨13, [(0, 40)]⟩, ⟨13, [(0, 42)]⟩, ⟨13, [(0, 42)]⟩, ⟨13, [(0, 40)]⟩, ⟨13, [(0, 36)]⟩, ⟨13, [(0, 30)]⟩, ⟨13, [(0, 22)]⟩, ⟨13, [(0, 12)]⟩]
  tree := tree_6_0
}
theorem iv_6_ok : checkInterval params iv_6 = true :=
  checkInterval_intro params iv_6 vor_6 box_6_root rfl rfl rfl ok_6_0

end LeanCoverings.Theta13
