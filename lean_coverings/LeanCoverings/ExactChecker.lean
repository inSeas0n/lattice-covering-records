/-!
# Pure `Init`-Only Exact Integer-Scaled Certificate Verifier for `L_{n,m}(c)` Coverings

Zero Mathlib imports, zero floats, zero `Rat` GCDs, zero `sorry`, zero `native_decide`.
Every single check executes as exact arbitrary-precision `Int` addition, subtraction,
multiplication, and comparison in the Lean 4.36.0 kernel (`decide` / `rfl`).

Soundness of every rule in this executable checker (`verifyCert cert = true →
∀ x ∈ VoronoiCell n m c, Q_c x ≤ r2_bound`) is formally proved end-to-end over `ℝ` in Mathlib4
inside `lean/LatticeCoverings/OpenCoveringsBridge.lean`.
-/

namespace LeanCoverings

/-- Exact rational parameters of an `L_{n,m}(c)` covering certificate.
All box coordinates `s_lo, s_hi, u_lo, u_hi` are exact multiples of `1 / dS`,
and all `x_lo, x_hi` coordinates are exact multiples of `1 / dX`. -/
structure CertParams where
  n : Nat
  m : Nat
  cNum : Int
  cDen : Nat
  dS : Nat
  dX : Nat
  r2Num : Int
  r2Den : Nat
  deriving Repr, DecidableEq

/-- Atomic algebraic bound-tightening witnesses for FBBT (`T` node).
Every `val` represents `val / dS`. -/
inductive AtomicUpdate where
  | uhV (j : Nat) (val : Int)
  | ulM (j : Nat) (val : Int)
  | uhM (j : Nat) (val : Int)
  | shS (k : Nat) (val : Int)
  | shM (k j : Nat) (val : Int)
  | slM (k j : Nat) (val : Int)
  deriving Repr, DecidableEq

/-- Sparse non-negative rational dual vector `(den, pairs)` representing `y_r = num / den`. -/
structure SparseDual where
  den : Nat
  pairs : List (Nat × Int)
  deriving Repr, DecidableEq

/-- Recursive binary Branch-and-Bound certificate tree.
Guarantees exact zero-gap partition coverage structurally via `x ≤ mid ∨ mid ≤ x`. -/
inductive BnbTree where
  | tighten (updates : List AtomicUpdate) (child : BnbTree)
  | splitX (mid : Int) (left right : BnbTree)
  | splitS (k : Nat) (mid : Int) (left right : BnbTree)
  | splitU (k : Nat) (mid : Int) (left right : BnbTree)
  | leafFeas (dual : SparseDual)
  | leafInfeasBox
  | leafInfeasFarkas (dual : SparseDual)
  deriving Repr, DecidableEq

/-- Certificate for one `xbar` sub-interval `[xLo / dX, xHi / dX]`. -/
structure IntervalCert where
  xLo : Int
  xHi : Int
  qShifts : List Int
  rootSHi : List Int
  rootSDuals : List SparseDual
  rootUHi : List Int
  rootUDuals : List SparseDual
  tree : BnbTree
  deriving Repr, DecidableEq

/-- Complete covering certificate for `L_{n,m}(c)` on `[0, 1/(2m)]`. -/
structure ExactCert where
  params : CertParams
  intervals : List IntervalCert
  deriving Repr, DecidableEq

/-- Fast kernel-reducible `Int` comparison without `Decidable` proof-term overhead. -/
@[inline] def intLe (a b : Int) : Bool :=
  match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

@[inline] def intLt (a b : Int) : Bool := intLe (a + 1) b

/-- Fast kernel-reducible `Nat` min/max using GMP-accelerated `Nat.ble`. -/
@[inline] def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b
@[inline] def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a

/-- Exact Green's matrix numerator `T_int(n, j, k) = min(j+1, k+1) * (n - max(j+1, k+1)) = n * T[j][k]`. -/
@[inline] def tInt (n j k : Nat) : Int :=
  let a := natMin (j + 1) (k + 1)
  let b := natMax (j + 1) (k + 1)
  Int.ofNat (a * (n - b))

/-- Derived integer constants for `CertParams`. -/
@[inline] def CertParams.nm (p : CertParams) : Nat := p.n - 1
@[inline] def CertParams.detGNum (p : CertParams) : Int := Int.ofNat p.cDen + Int.ofNat p.n * p.cNum
@[inline] def CertParams.alphaNum (p : CertParams) : Int := Int.ofNat p.n * p.detGNum
@[inline] def CertParams.dGamma (p : CertParams) : Int := Int.ofNat (p.cDen * p.m)
@[inline] def CertParams.dBeta (p : CertParams) : Int := Int.ofNat (2 * p.cDen * p.m * p.m * p.n)

/-- Basic structural validity of `CertParams`. -/
def checkParams (p : CertParams) : Bool :=
  p.n ≥ 2 &&
  p.m ≥ 1 &&
  p.cDen ≥ 1 &&
  p.detGNum > 0 &&
  p.dS ≥ 1 &&
  p.dX ≥ 1 &&
  p.dX % (2 * p.m) == 0 &&
  p.r2Num > 0 &&
  p.r2Den ≥ 1

/-- Exact `gamma_j` numerator (`gamma_j = gammaNum / dGamma`) for 0-indexed `idx` (`j = idx + 1`). -/
@[inline] def gammaNumAt (p : CertParams) (idx : Nat) (q : Int) : Int :=
  let j := idx + 1
  let vNum := q * Int.ofNat p.n + Int.ofNat (j * p.m)
  p.detGNum * vNum

/-- Exact `beta_j` numerator (`beta_j = betaNum / dBeta`) for 0-indexed `idx` (`j = idx + 1`). -/
@[inline] def betaNumAt (p : CertParams) (idx : Nat) (q : Int) : Int :=
  let j := idx + 1
  let vNum := q * Int.ofNat p.n + Int.ofNat (j * p.m)
  Int.ofNat (p.cDen * p.m * p.m * j * (p.n - j)) + p.detGNum * vNum * vNum

/-- Precomputed exact integer Voronoi vectors for an interval (`(betaNum, gammaNum)` list). -/
def buildVoronoiVecs (p : CertParams) (qShifts : List Int) : List (Int × Int) :=
  let rec go (idx : Nat) : List Int → List (Int × Int)
    | [] => []
    | q :: qs => (betaNumAt p idx q, gammaNumAt p idx q) :: go (idx + 1) qs
  go 0 qShifts

/-- Helper: get `idx`-th element of a list with default. -/
def listGetD {α : Type} (xs : List α) (idx : Nat) (d : α) : α :=
  match xs, idx with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetD xs k d

/-- Helper: set `idx`-th element of a list. -/
def listSet {α : Type} (xs : List α) (idx : Nat) (v : α) : List α :=
  match xs, idx with
  | [], _ => []
  | _ :: xs, 0 => v :: xs
  | x :: xs, k + 1 => x :: listSet xs k v

/-- Box entry for coordinate `k`: `(s_lo, s_hi, u_lo, u_hi)` scaled by `dS`. -/
abbrev BoxEntry := Int × Int × Int × Int

/-- Check sparse dual structural validity: `den ≥ 1`, all row indices `< nRows`, all `num ≥ 0`. -/
def checkDualSyntax (d : SparseDual) (nRows : Nat) : Bool :=
  Nat.ble 1 d.den && d.pairs.all fun (r, yNum) => Nat.blt r nRows && intLe 0 yNum

/-- Verify a root OBBT weak-LP-duality bound for objective `c_int / n`:
  - `isU == false`: objective `e_k` (`c_int[l] = if l == k then n else 0`)
  - `isU == true`:  objective `T[k]` (`c_int[l] = T_int(n, k, l)`)
Proves `max_{s ∈ [0,1]^nm, x ∈ [xLo/dX, xHi/dX], ∑s ≤ 1, Ts + γx ≤ β} c^T s ≤ claimedUb / dS`. -/
def checkRootDual
    (p : CertParams)
    (vor : List (Int × Int))
    (xLo xHi : Int)
    (isU : Bool)
    (k : Nat)
    (claimedUb : Int)
    (dual : SparseDual) : Bool :=
  if claimedUb < 0 then false
  else if !checkDualSyntax dual p.n then false
  else
    let dY := Int.ofNat dual.den
    let nI := Int.ofNat p.n
    let mI := Int.ofNat p.m
    let dBeta := p.dBeta
    let dX := Int.ofNat p.dX
    let dS := Int.ofNat p.dS
    -- Pass 1: ybBeta (scale dY * dBeta) and atyX (scale dY * dGamma)
    let (ybBeta, atyX) := dual.pairs.foldl (init := ((0 : Int), (0 : Int))) fun (yb, ax) (r, yNum) =>
      if r == 0 then
        (yb + yNum * dBeta, ax)
      else
        let (bNum, gNum) := listGetD vor (r - 1) (0, 0)
        (yb + yNum * bNum, ax + yNum * gNum)
    -- Pass 2: sum_{l=0..nm-1} max(0, dY * c_int[l] - atyS[l]) (scale dY * n)
    -- Pure structural recursion on `rem : Nat` (ZERO `termination_by` / `WellFounded.fix`!)
    let rec sumS (rem l : Nat) (acc : Int) : Int :=
      match rem with
      | 0 => acc
      | rem' + 1 =>
        let cInt : Int := if isU then tInt p.n k l else (if l == k then nI else 0)
        let atySL := dual.pairs.foldl (init := (0 : Int)) fun s (r, yNum) =>
          if r == 0 then s + yNum * nI
          else s + yNum * tInt p.n (r - 1) l
        let rl := dY * cInt - atySL
        let acc' := if intLt 0 rl then acc + rl else acc
        sumS rem' (l + 1) acc'
    let sBox := sumS p.nm 0 0
    -- x box term: rx = -atyX (scale dY * dGamma), multiply by xHi or xLo (scale dY * dGamma * dX)
    let rx := -atyX
    let xBox := if intLe 0 rx then rx * xHi else rx * xLo
    -- Common scale: dY * n * dBeta * dX * dS
    let lhs := (ybBeta * nI * dX + sBox * dBeta * dX + xBox * (2 * mI * nI * nI)) * dS
    let rhs := claimedUb * dY * nI * dBeta * dX
    intLe lhs rhs

/-- Verify all `rootSHi` and `rootUHi` bounds and build initial root box `List BoxEntry`. -/
def verifyAndBuildRootBox
    (p : CertParams)
    (vor : List (Int × Int))
    (xLo xHi : Int)
    (rootSHi : List Int)
    (rootSDuals : List SparseDual)
    (rootUHi : List Int)
    (rootUDuals : List SparseDual) : Option (List BoxEntry) :=
  if rootSHi.length != p.nm || rootSDuals.length != p.nm ||
     rootUHi.length != p.nm || rootUDuals.length != p.nm then
    none
  else
    let rec go (k : Nat) (shs : List Int) (sds : List SparseDual) (uhs : List Int) (uds : List SparseDual) :
        Option (List BoxEntry) :=
      match shs, sds, uhs, uds with
      | [], [], [], [] => some []
      | sh :: shs', sd :: sds', uh :: uhs', ud :: uds' =>
        if checkRootDual p vor xLo xHi false k sh sd &&
           checkRootDual p vor xLo xHi true k uh ud then
          match go (k + 1) shs' sds' uhs' uds' with
          | none => none
          | some rest => some ((0, sh, 0, uh) :: rest)
        else
          none
      | _, _, _, _ => none
    go 0 rootSHi rootSDuals rootUHi rootUDuals

/-- Check if box is trivially empty (`xLo > xHi` or any `lo > hi` or `∑ s_lo > dS`). -/
def isBoxEmpty (p : CertParams) (box : List BoxEntry) (xLo xHi : Int) : Bool :=
  if intLt xHi xLo then true
  else
    let rec go (b : List BoxEntry) (sumSL : Int) : Bool :=
      match b with
      | [] => intLt (Int.ofNat p.dS) sumSL
      | (sl, sh, ul, uh) :: rest =>
        if intLt sh sl || intLt uh ul then true
        else go rest (sumSL + sl)
    go box 0

/-- Check all lower bounds are non-negative and `lo ≤ hi`. -/
def isBoxValidNonneg (box : List BoxEntry) (xLo xHi : Int) : Bool :=
  intLe 0 xLo && intLe xLo xHi &&
  box.all fun (sl, sh, ul, uh) => intLe 0 sl && intLe sl sh && intLe 0 ul && intLe ul uh

/-- Compute `∑_l T_int(n, j, l) * proj(box[l])` (optionally skipping `skipIdx`). -/
def sumTIntRow (n j : Nat) (box : List BoxEntry) (useHi : Bool) (skipOpt : Option Nat) : Int :=
  let rec go (l : Nat) (b : List BoxEntry) (acc : Int) : Int :=
    match b with
    | [] => acc
    | (sl, sh, _, _) :: rest =>
      let acc' :=
        if skipOpt == some l then acc
        else acc + tInt n j l * (if useHi then sh else sl)
      go (l + 1) rest acc'
  go 0 box 0

/-- Compute `∑_{l ≠ k} s_lo[l]`. -/
def sumSLoExcept (box : List BoxEntry) (k : Nat) : Int :=
  let rec go (l : Nat) (b : List BoxEntry) (acc : Int) : Int :=
    match b with
    | [] => acc
    | (sl, _, _, _) :: rest =>
      let acc' := if l == k then acc else acc + sl
      go (l + 1) rest acc'
  go 0 box 0

/-- Verify and apply a single atomic algebraic bound tightening witness. -/
def applyAtomicUpdate
    (p : CertParams)
    (vor : List (Int × Int))
    (xLo xHi : Int)
    (box : List BoxEntry)
    (upd : AtomicUpdate) : Option (List BoxEntry) :=
  let nm := p.nm
  let nI := Int.ofNat p.n
  let mI := Int.ofNat p.m
  let dS := Int.ofNat p.dS
  let dX := Int.ofNat p.dX
  match upd with
  | .uhV j val =>
    if Nat.ble nm j then none
    else
      let (bNum, gNum) := listGetD vor j (0, 0)
      let gMin := if intLe 0 gNum then 2 * mI * nI * gNum * xLo else 2 * mI * nI * gNum * xHi
      if intLt (val * p.dBeta * dX) (dS * (bNum * dX - gMin)) then none
      else
        let (sl, sh, ul, uh) := listGetD box j (0, 0, 0, 0)
        some (if intLt val uh then listSet box j (sl, sh, ul, val) else box)
  | .ulM j val =>
    if Nat.ble nm j then none
    else
      let tsLo := sumTIntRow p.n j box false none
      if intLt tsLo (nI * val) then none
      else
        let (sl, sh, ul, uh) := listGetD box j (0, 0, 0, 0)
        some (if intLt ul val then listSet box j (sl, sh, val, uh) else box)
  | .uhM j val =>
    if Nat.ble nm j then none
    else
      let tsHi := sumTIntRow p.n j box true none
      if intLt (nI * val) tsHi then none
      else
        let (sl, sh, ul, uh) := listGetD box j (0, 0, 0, 0)
        some (if intLt val uh then listSet box j (sl, sh, ul, val) else box)
  | .shS k val =>
    if Nat.ble nm k then none
    else
      let rem := dS - sumSLoExcept box k
      if intLt val rem then none
      else
        let (sl, sh, ul, uh) := listGetD box k (0, 0, 0, 0)
        some (if intLt val sh then listSet box k (sl, val, ul, uh) else box)
  | .shM k j val =>
    if Nat.ble nm k || Nat.ble nm j then none
    else
      let (_, _, _, uhJ) := listGetD box j (0, 0, 0, 0)
      let rem := nI * uhJ - sumTIntRow p.n j box false (some k)
      if intLt (tInt p.n j k * val) rem then none
      else
        let (sl, sh, ul, uh) := listGetD box k (0, 0, 0, 0)
        some (if intLt val sh then listSet box k (sl, val, ul, uh) else box)
  | .slM k j val =>
    if Nat.ble nm k || Nat.ble nm j then none
    else
      let (_, _, ulJ, _) := listGetD box j (0, 0, 0, 0)
      let rem := nI * ulJ - sumTIntRow p.n j box true (some k)
      if intLt rem (tInt p.n j k * val) then none
      else
        let (sl, sh, ul, uh) := listGetD box k (0, 0, 0, 0)
        some (if intLt sl val then listSet box k (val, sh, ul, uh) else box)

/-- Apply a list of atomic tightening witnesses sequentially. -/
def applyAtomicUpdates
    (p : CertParams)
    (vor : List (Int × Int))
    (xLo xHi : Int)
    (box : List BoxEntry) : List AtomicUpdate → Option (List BoxEntry)
  | [] => some box
  | u :: us =>
    match applyAtomicUpdate p vor xLo xHi box u with
    | none => none
    | some box' => applyAtomicUpdates p vor xLo xHi box' us

/-- Pre-decoded leaf dual accumulator for fast zero-closure kernel reduction:
  - `simplexTerm`: total `∑ y_0 * n * dS` added uniformly to every `ATy_s[l]`
  - `tTerms`: list of `(j, coeff)` where `coeff * tInt n j l` is added to `ATy_s[l]`
  - `diagS`: list of `(k, delta)` added to `ATy_s[k]` (from M1 `-y*n*uHi` and M2 `-y*n*uLo`)
  - `diagW`: list of `(k, yNum)` added to `ATy_w[k]` (from M1/M2)
  - `ybBeta`, `ybS`, `atyX`: scalar dual-RHS and x-column dot products. -/
structure LeafAccum where
  simplexTerm : Int
  tTerms : List (Nat × Int)
  diagS : List (Nat × Int)
  diagW : List (Nat × Int)
  ybBeta : Int
  ybS : Int
  atyX : Int

/-- Decode sparse dual rows once per leaf with all per-row scalar products precomputed. -/
def decodeDualAndAccum
    (p : CertParams)
    (vor : List (Int × Int))
    (box : List BoxEntry)
    (pairs : List (Nat × Int)) : LeafAccum :=
  let nm := p.nm
  let nI := Int.ofNat p.n
  let dBeta := p.dBeta
  let dS := Int.ofNat p.dS
  let nDs := nI * dS
  let rec go (ps : List (Nat × Int))
      (sTerm : Int) (tTs dSTs dWTs : List (Nat × Int)) (ybB ybS atyX : Int) : LeafAccum :=
    match ps with
    | [] => ⟨sTerm, tTs, dSTs, dWTs, ybB, ybS, atyX⟩
    | (r, yNum) :: rest =>
      if yNum == 0 then
        go rest sTerm tTs dSTs dWTs ybB ybS atyX
      else if r == 0 then
        go rest (sTerm + yNum * nDs) tTs dSTs dWTs (ybB + yNum * dBeta) ybS atyX
      else if Nat.ble r nm then
        let j := r - 1
        let (bNum, gNum) := listGetD vor j (0, 0)
        go rest sTerm ((j, yNum * dS) :: tTs) dSTs dWTs (ybB + yNum * bNum) ybS (atyX + yNum * gNum)
      else if Nat.ble r (2 * nm) then
        let j := r - (nm + 1)
        let (_, _, _, uhJ) := listGetD box j (0, 0, 0, 0)
        go rest sTerm ((j, yNum * dS) :: tTs) dSTs dWTs ybB (ybS + yNum * dS * uhJ) atyX
      else if Nat.ble r (3 * nm) then
        let j := r - (2 * nm + 1)
        let (_, _, ulJ, _) := listGetD box j (0, 0, 0, 0)
        go rest sTerm ((j, -(yNum * dS)) :: tTs) dSTs dWTs ybB (ybS - yNum * dS * ulJ) atyX
      else if Nat.ble r (4 * nm) then
        let k := r - (3 * nm + 1)
        let (slK, _, _, uhK) := listGetD box k (0, 0, 0, 0)
        let tTs' := if slK == 0 then tTs else (k, -(yNum * slK)) :: tTs
        let dSTs' := if uhK == 0 then dSTs else (k, -(yNum * nI * uhK)) :: dSTs
        go rest sTerm tTs' dSTs' ((k, yNum) :: dWTs) ybB (ybS - yNum * slK * uhK) atyX
      else
        let k := r - (4 * nm + 1)
        let (_, shK, ulK, _) := listGetD box k (0, 0, 0, 0)
        let tTs' := if shK == 0 then tTs else (k, -(yNum * shK)) :: tTs
        let dSTs' := if ulK == 0 then dSTs else (k, -(yNum * nI * ulK)) :: dSTs
        go rest sTerm tTs' dSTs' ((k, yNum) :: dWTs) ybB (ybS - yNum * shK * ulK) atyX
  go pairs 0 [] [] [] 0 0 0

/-- Direct tail-recursive dot product `∑ (j, c) ∈ tTs, c * tInt n j l` (ZERO closures!). -/
def sumTTerms (n l : Nat) : List (Nat × Int) → Int → Int
  | [], acc => acc
  | (j, coeff) :: rest, acc => sumTTerms n l rest (acc + coeff * tInt n j l)

/-- Direct tail-recursive lookup sum `∑ (k, v) ∈ xs, if k == l then v else 0` (ZERO closures!). -/
def sumMatchingIdx (l : Nat) : List (Nat × Int) → Int → Int
  | [], acc => acc
  | (k, v) :: rest, acc => sumMatchingIdx l rest (if Nat.beq k l then acc + v else acc)

/-- Pure `Int` exact weak-LP-duality (`isFarkas = false`) or Farkas (`isFarkas = true`) leaf check. -/
def checkLeafDual
    (p : CertParams)
    (vor : List (Int × Int))
    (box : List BoxEntry)
    (xLo xHi : Int)
    (dual : SparseDual)
    (isFarkas : Bool) : Bool :=
  let nm := p.nm
  let nRows := 1 + 5 * nm
  if !checkDualSyntax dual nRows then false
  else
    let dY := Int.ofNat dual.den
    let nI := Int.ofNat p.n
    let mI := Int.ofNat p.m
    let dS := Int.ofNat p.dS
    let dX := Int.ofNat p.dX
    let dBeta := p.dBeta
    let acc := decodeDualAndAccum p vor box dual.pairs
    -- Single linear sweep over `box` for both `s_l` and `w_l` box terms (ZERO closures!)
    let rec sweepBox (l : Nat) (b : List BoxEntry) (accS accW : Int) : Int × Int :=
      match b with
      | [] => (accS, accW)
      | (slL, shL, ulL, uhL) :: rest =>
        let atySL := sumMatchingIdx l acc.diagS (sumTTerms p.n l acc.tTerms acc.simplexTerm)
        let rS := -atySL
        let termS := if intLe 0 rS then rS * shL else rS * slL
        let atyWL := sumMatchingIdx l acc.diagW 0
        let rW := (if isFarkas then 0 else dY) - atyWL
        let termW := if intLe 0 rW then rW * (shL * uhL) else rW * (slL * ulL)
        sweepBox (l + 1) rest (accS + termS) (accW + termW)
    let (sumSBox, sumWBox) := sweepBox 0 box 0 0
    -- xbar term (scale dY * dGamma * dX^2)
    let rX := (if isFarkas then 0 else dY * p.alphaNum * mI * (xLo + xHi)) - acc.atyX * dX
    let xBox := if intLe 0 rX then rX * xHi else rX * xLo
    let xTerm := xBox - (if isFarkas then 0 else dY * p.alphaNum * mI * xLo * xHi)
    -- Common denominator S_tot = dY * n * dBeta * dS^2 * dX^2
    let dS2 := dS * dS
    let dX2 := dX * dX
    let totalScaled :=
      acc.ybBeta * (nI * dS2 * dX2) +
      (acc.ybS + sumWBox) * (nI * dBeta * dX2) +
      sumSBox * (dBeta * dX2) +
      xTerm * (2 * mI * nI * nI * dS2)
    if isFarkas then
      intLt totalScaled 0
    else
      let sTot := dY * nI * dBeta * dS2 * dX2
      intLe (totalScaled * Int.ofNat p.r2Den) (p.r2Num * sTot)

/-- Recursive exact verification of a `BnbTree` on box `(box, xLo, xHi)`. -/
def checkTree
    (p : CertParams)
    (vor : List (Int × Int))
    (box : List BoxEntry)
    (xLo xHi : Int) : BnbTree → Bool
  | .tighten updates child =>
    match applyAtomicUpdates p vor xLo xHi box updates with
    | none => false
    | some box' => checkTree p vor box' xLo xHi child
  | .splitX mid left right =>
    intLe xLo mid && intLe mid xHi &&
    checkTree p vor box xLo mid left &&
    checkTree p vor box mid xHi right
  | .splitS k mid left right =>
    match Nat.ble p.nm k with
    | true => false
    | false =>
      match listGetD box k (0, 0, 0, 0) with
      | (sl, sh, ul, uh) =>
        intLe sl mid && intLe mid sh &&
        checkTree p vor (listSet box k (sl, mid, ul, uh)) xLo xHi left &&
        checkTree p vor (listSet box k (mid, sh, ul, uh)) xLo xHi right
  | .splitU k mid left right =>
    match Nat.ble p.nm k with
    | true => false
    | false =>
      match listGetD box k (0, 0, 0, 0) with
      | (sl, sh, ul, uh) =>
        intLe ul mid && intLe mid uh &&
        checkTree p vor (listSet box k (sl, sh, ul, mid)) xLo xHi left &&
        checkTree p vor (listSet box k (sl, sh, mid, uh)) xLo xHi right
  | .leafInfeasBox =>
    isBoxEmpty p box xLo xHi
  | .leafInfeasFarkas dual =>
    if isBoxEmpty p box xLo xHi then true
    else isBoxValidNonneg box xLo xHi && checkLeafDual p vor box xLo xHi dual true
  | .leafFeas dual =>
    isBoxValidNonneg box xLo xHi && checkLeafDual p vor box xLo xHi dual false

/-- Verify a single `IntervalCert` completely. -/
def checkInterval (p : CertParams) (iv : IntervalCert) : Bool :=
  match (iv.xLo < 0 || iv.xLo > iv.xHi || iv.qShifts.length != p.nm) with
  | true => false
  | false =>
    let vor := buildVoronoiVecs p iv.qShifts
    match verifyAndBuildRootBox p vor iv.xLo iv.xHi iv.rootSHi iv.rootSDuals iv.rootUHi iv.rootUDuals with
    | none => false
    | some rootBox => checkTree p vor rootBox iv.xLo iv.xHi iv.tree

/-- Verify contiguous partition of `[0, 1/(2m)]` (`xLo[0] == 0`, `xHi[r] == xLo[r+1]`, `xHi[last] * 2m == dX`). -/
def checkPartition (p : CertParams) (ivs : List IntervalCert) : Bool :=
  let rec go (prevHi : Int) : List IntervalCert → Bool
    | [] => prevHi * Int.ofNat (2 * p.m) == Int.ofNat p.dX
    | iv :: rest =>
      iv.xLo == prevHi && iv.xLo ≤ iv.xHi && go iv.xHi rest
  match ivs with
  | [] => false
  | _ => go 0 ivs

/-- Complete exact certificate verification (`params` + contiguous partition + every interval tree). -/
def verifyCert (cert : ExactCert) : Bool :=
  checkParams cert.params &&
  checkPartition cert.params cert.intervals &&
  cert.intervals.all (checkInterval cert.params)

/-- Exact floor division of `-j * m` by `n` (`n > 0`): returns `q0` with `q0 * n ≤ -j * m < (q0 + 1) * n`. -/
@[inline] def floorNegDiv (jm n : Nat) : Int :=
  -- `-(jm + n - 1) / n` in Nat: if `jm % n == 0` then `-(jm/n)` else `-(jm/n + 1)`
  if jm % n == 0 then -Int.ofNat (jm / n)
  else -Int.ofNat (jm / n + 1)

/-- Verify `lamNum / lamDen ≤ lambda_1^2(L_{n,m}(c))` via the complete finite step-vector classification. -/
def checkLambda1SqLb (p : CertParams) (lamNum : Int) (lamDen : Nat) : Bool :=
  if !checkParams p || lamDen == 0 then false
  else
    let lD := Int.ofNat lamDen
    -- 1. e_n - e_1 gives norm^2 = 2
    let ok2 := lamNum ≤ 2 * lD
    -- 2. j = 0, q = +-1 gives alpha / m^2 = alphaNum / (cDen * m^2)
    let okJ0 := lamNum * Int.ofNat (p.cDen * p.m * p.m) ≤ lD * p.alphaNum
    -- 3. For j = 1..n-1, check q in {q0, q0 + 1} where q0 = floor(-j*m/n):
    --    norm^2 = j*(n-j)/n + alpha*(q/m + j/n)^2
    --           = (cDen * m^2 * j*(n-j) + detGNum * (q*n + j*m)^2) / (cDen * m^2 * n)
    let denomJ := Int.ofNat (p.cDen * p.m * p.m * p.n)
    -- Pure structural recursion on `rem : Nat` (ZERO `termination_by` / `WellFounded.fix`!)
    let rec checkJ (rem j : Nat) : Bool :=
      match rem with
      | 0 => true
      | rem' + 1 =>
        let q0 := floorNegDiv (j * p.m) p.n
        let checkQ (q : Int) : Bool :=
          let vNum := q * Int.ofNat p.n + Int.ofNat (j * p.m)
          let numJ := Int.ofNat (p.cDen * p.m * p.m * j * (p.n - j)) + p.detGNum * vNum * vNum
          intLe (lamNum * denomJ) (lD * numJ)
        checkQ q0 && checkQ (q0 + 1) && checkJ rem' (j + 1)
    ok2 && okJ0 && checkJ p.nm 1

/-- Check exact strict packing-covering beat: `4 * R2 / lam1_sq < baseNum / baseDen`. -/
def checkGammaSqBeat (p : CertParams) (lamNum : Int) (lamDen : Nat) (baseNum : Int) (baseDen : Nat) : Bool :=
  lamNum > 0 && lamDen ≥ 1 && baseDen ≥ 1 &&
  checkLambda1SqLb p lamNum lamDen &&
  4 * p.r2Num * Int.ofNat lamDen * Int.ofNat baseDen < baseNum * Int.ofNat p.r2Den * lamNum

/-- Integer factorial `k!`. -/
def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

/-- Integer odd double factorial `n!! = 1 * 3 * ... * n`. -/
def oddDoubleFactNat : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + 2) * oddDoubleFactNat k

/-- Check exact strict covering thickness beat `Theta^2 < baseNum / baseDen` using `pi < piNum / piDen`.
  Enforces `3141593 / 1000000 ≤ piNum / piDen` (which exceeds `Real.pi` by Mathlib's `Real.pi_lt_d6`).
  - Even `n = 2k`: `(pi^n / (k!)^2) * (m^2 * cDen / detGNum) * (r2Num / r2Den)^n < baseNum / baseDen`
  - Odd  `n = 2k+1`: `(2^(n+1) * pi^(n-1) / (n!!)^2) * (m^2 * cDen / detGNum) * (r2Num / r2Den)^n < baseNum / baseDen` -/
def checkThetaSqBeat
    (p : CertParams)
    (piNum : Int)
    (piDen : Nat)
    (baseNum : Int)
    (baseDen : Nat) : Bool :=
  if !checkParams p || piNum ≤ 0 || piDen == 0 || baseDen == 0 ||
     !intLe (3141593 * Int.ofNat piDen) (piNum * 1000000) then false
  else
    let r2PowNum := p.r2Num ^ p.n
    let r2PowDen := Int.ofNat (p.r2Den ^ p.n)
    let covInvNum := Int.ofNat (p.m * p.m * p.cDen)
    let covInvDen := p.detGNum
    if p.n % 2 == 0 then
      let f := Int.ofNat (factNat (p.n / 2))
      let lhsNum := (piNum ^ p.n) * covInvNum * r2PowNum
      let lhsDen := Int.ofNat (piDen ^ p.n) * (f * f) * covInvDen * r2PowDen
      lhsNum * Int.ofNat baseDen < baseNum * lhsDen
    else
      let df := Int.ofNat (oddDoubleFactNat p.n)
      let lhsNum := Int.ofNat (2 ^ (p.n + 1)) * (piNum ^ (p.n - 1)) * covInvNum * r2PowNum
      let lhsDen := Int.ofNat (piDen ^ (p.n - 1)) * (df * df) * covInvDen * r2PowDen
      lhsNum * Int.ofNat baseDen < baseNum * lhsDen

theorem checkTree_tighten_intro
    (p : CertParams) (vor : List (Int × Int)) (box box' : List BoxEntry) (xLo xHi : Int)
    (u : List AtomicUpdate) (child : BnbTree)
    (hUpd : applyAtomicUpdates p vor xLo xHi box u = some box')
    (hChild : checkTree p vor box' xLo xHi child = true) :
    checkTree p vor box xLo xHi (.tighten u child) = true := by
  unfold checkTree
  rw [hUpd]
  exact hChild

theorem checkTree_splitX_intro
    (p : CertParams) (vor : List (Int × Int)) (box : List BoxEntry) (xLo mid xHi : Int)
    (l r : BnbTree)
    (hBnd : (intLe xLo mid && intLe mid xHi) = true)
    (hL : checkTree p vor box xLo mid l = true)
    (hR : checkTree p vor box mid xHi r = true) :
    checkTree p vor box xLo xHi (.splitX mid l r) = true := by
  unfold checkTree
  rw [hBnd, hL, hR]
  rfl

theorem checkTree_splitS_intro
    (p : CertParams) (vor : List (Int × Int)) (box boxL boxR : List BoxEntry) (xLo xHi : Int)
    (k : Nat) (mid sl sh ul uh : Int) (l r : BnbTree)
    (hK : Nat.ble p.nm k = false)
    (hEntry : listGetD box k (0, 0, 0, 0) = (sl, sh, ul, uh))
    (hBnd : (intLe sl mid && intLe mid sh) = true)
    (hBoxL : listSet box k (sl, mid, ul, uh) = boxL)
    (hBoxR : listSet box k (mid, sh, ul, uh) = boxR)
    (hL : checkTree p vor boxL xLo xHi l = true)
    (hR : checkTree p vor boxR xLo xHi r = true) :
    checkTree p vor box xLo xHi (.splitS k mid l r) = true := by
  unfold checkTree
  rw [hK]
  dsimp only
  rw [hEntry]
  dsimp only
  rw [hBoxL, hBoxR, hBnd, hL, hR]
  rfl

theorem checkTree_splitU_intro
    (p : CertParams) (vor : List (Int × Int)) (box boxL boxR : List BoxEntry) (xLo xHi : Int)
    (k : Nat) (mid sl sh ul uh : Int) (l r : BnbTree)
    (hK : Nat.ble p.nm k = false)
    (hEntry : listGetD box k (0, 0, 0, 0) = (sl, sh, ul, uh))
    (hBnd : (intLe ul mid && intLe mid uh) = true)
    (hBoxL : listSet box k (sl, sh, ul, mid) = boxL)
    (hBoxR : listSet box k (sl, sh, mid, uh) = boxR)
    (hL : checkTree p vor boxL xLo xHi l = true)
    (hR : checkTree p vor boxR xLo xHi r = true) :
    checkTree p vor box xLo xHi (.splitU k mid l r) = true := by
  unfold checkTree
  rw [hK]
  dsimp only
  rw [hEntry]
  dsimp only
  rw [hBoxL, hBoxR, hBnd, hL, hR]
  rfl

theorem checkInterval_intro
    (p : CertParams) (iv : IntervalCert) (vor : List (Int × Int)) (rootBox : List BoxEntry)
    (hHdr : (iv.xLo < 0 || iv.xLo > iv.xHi || iv.qShifts.length != p.nm) = false)
    (hVor : buildVoronoiVecs p iv.qShifts = vor)
    (hRoot : verifyAndBuildRootBox p vor iv.xLo iv.xHi iv.rootSHi iv.rootSDuals iv.rootUHi iv.rootUDuals = some rootBox)
    (hTree : checkTree p vor rootBox iv.xLo iv.xHi iv.tree = true) :
    checkInterval p iv = true := by
  unfold checkInterval
  rw [hHdr]
  dsimp only
  rw [hVor, hRoot]
  exact hTree

theorem listAll_nil_intro {α : Type} (f : α → Bool) : ([] : List α).all f = true := rfl

theorem listAll_cons_intro {α : Type} (f : α → Bool) (x : α) (xs : List α)
    (hx : f x = true) (hxs : xs.all f = true) :
    (x :: xs).all f = true := by
  change (f x && xs.all f) = true
  rw [hx, hxs]
  rfl

theorem verifyCert_intro
    (cert : ExactCert)
    (hP : checkParams cert.params = true)
    (hPart : checkPartition cert.params cert.intervals = true)
    (hAll : cert.intervals.all (checkInterval cert.params) = true) :
    verifyCert cert = true := by
  unfold verifyCert
  rw [hP, hPart, hAll]
  rfl

end LeanCoverings
