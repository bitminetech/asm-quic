import Expected.QuicSetLossTimerRISCV64Stack
import Expected.QuicSetLossTimerRISCV64Setup
import Expected.QuicSetLossTimerRISCV64ClockSave
import Expected.QuicSetLossTimerRISCV64Branch
import Expected.QuicSetLossTimerRISCV64CallEdge
import Expected.QuicSetLossTimerRISCV64DataRead
import Expected.QuicSetLossTimerRISCV64Epilogue
import Expected.QuicSetLossTimerRISCV64LookupPointers
import Expected.QuicSetLossTimerRISCV64Mask
import Expected.QuicSetLossTimerRISCV64PeriodControl
import Expected.QuicSetLossTimerRISCV64Scalar
import Expected.QuicSetLossTimerRISCV64ScratchStore

namespace Quic.SetLossTimer.RISCV64

def stackOffsets : List Nat := [0, 14] ++ (List.finRange 5).map saveOffset

def initialOffsets : List Nat := (List.finRange 3).map initOffset

def registerOffsets : List Nat :=
  (List.finRange 4).map pointerOffset ++ (List.finRange 33).map (fun i => (scalarSite i).site) ++
  [maskOffset false, maskOffset true]

def controlOffsets : List Nat :=
  (List.finRange 16).map (fun i => (branchSite i).site) ++ (List.finRange 4).map callOffset ++
  [statusBranchOffset false, statusBranchOffset true, statusJumpOffset false, statusJumpOffset true]

def accessOffsets : List Nat :=
  (List.finRange 4).map scratchSite ++ (List.finRange 13).map (fun i => (loadSite i).site)

def returnOffsets : List Nat := [240, 244, 248, 260, 262] ++ (List.finRange 5).map restoreOffset

def checkedOffsets : List Nat :=
  stackOffsets ++ initialOffsets ++ registerOffsets ++ controlOffsets ++ accessOffsets ++ returnOffsets

def CoverageExpected : Prop :=
  checkedOffsets.all offsets.contains = true ∧ offsets.all checkedOffsets.contains = true ∧
    checkedOffsets.length = offsets.length

end Quic.SetLossTimer.RISCV64
