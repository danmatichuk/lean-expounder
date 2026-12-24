import Main
import BandLimitsSplit
import ComplexShellsSplit
import FixedLinesSplit
import KernelReductionSplit
import LiftCharactersSplit
import NormalizationPullbackSplit
import TestEnvelopeSplit
import TestCoverSplit
import CrystallineCongruenceSplit
import GaloisRepSplit
import CrystallineFrobRelSplit
import GRHBridge
import GRHPort
import Lean

/-
The names of all classes (structures declared with `class`, Lean.isClass) in the environment the
exports were taken from (the imports of KReplay.lean / export/ConeMods8.lean), one per line, to
CLASSES_OUT. expounder reads the list (EXPOUND_CLASSES) to decide how a projection function is
compared with itself applied to other arguments: under a class projection the arguments first,
under the projection of a data structure both sides unfolded (tc.sml, the table `inspects`).
Names are global, so one list serves the core, mod8 and the cone exports.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let path := (← IO.getEnv "CLASSES_OUT").getD "classes.txt"
  let mut names : Array String := #[]
  for (n, _) in env.constants.toList do
    -- as the export writes names (Dump.lean, nm): unescaped; one per line, UTF-8
    if isClass env n then names := names.push (n.toString (escape := false))
  IO.FS.writeFile path ("\n".intercalate (names.qsort (· < ·)).toList ++ "\n")
  IO.println s!"{names.size} classes written to {path}"
