import LeanCoverings.ExactChecker
import LeanCoverings.Cert_Gamma13_Params

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace LeanCoverings.Gamma13

private def vor_6 : List (Int × Int) := [(650, 70), (1950, 140), (806, 28), (1586, 98), (3016, 168), (1274, 56), (2184, 126), (1014, 14), (1404, 84), (2444, 154), (676, 42), (1196, 112)]
private def box_6_root : List BoxEntry := [(0, 266240, 0, 245765), (0, 266240, 0, 450580), (0, 266240, 0, 614445), (0, 266240, 0, 737295), (0, 266240, 0, 819260), (0, 266240, 0, 860210), (0, 266240, 0, 860210), (0, 266240, 0, 819260), (0, 266240, 0, 737295), (0, 266240, 0, 614445), (0, 266240, 0, 450580), (0, 266240, 0, 245765)]
private def tree_6_0 : BnbTree := (.tighten [.uhV 0 (-49152)] .leafInfeasBox)
private theorem ok_6_0 : checkTree params vor_6 box_6_root 2816 3328 tree_6_0 = true := rfl
def iv_6 : IntervalCert := {
  xLo := 2816
  xHi := 3328
  qShifts := [0, 0, (-1), (-1), (-1), (-2), (-2), (-3), (-3), (-3), (-4), (-4)]
  rootSHi := [266240, 266240, 266240, 266240, 266240, 266240, 266240, 266240, 266240, 266240, 266240, 266240]
  rootSDuals := [⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩]
  rootUHi := [245765, 450580, 614445, 737295, 819260, 860210, 860210, 819260, 737295, 614445, 450580, 245765]
  rootUDuals := [⟨13, [(0, 12)]⟩, ⟨13, [(0, 22)]⟩, ⟨13, [(0, 30)]⟩, ⟨13, [(0, 36)]⟩, ⟨13, [(0, 40)]⟩, ⟨13, [(0, 42)]⟩, ⟨13, [(0, 42)]⟩, ⟨13, [(0, 40)]⟩, ⟨13, [(0, 36)]⟩, ⟨13, [(0, 30)]⟩, ⟨13, [(0, 22)]⟩, ⟨13, [(0, 12)]⟩]
  tree := tree_6_0
}
theorem iv_6_ok : checkInterval params iv_6 = true :=
  checkInterval_intro params iv_6 vor_6 box_6_root rfl rfl rfl ok_6_0

end LeanCoverings.Gamma13
