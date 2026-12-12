import Expected.QuicIdleResetRISCV64Baseline

open Quic.IdleReset
open Quic.PTOPeriodUncapped.Linked (Profile)

def main : IO Unit := do
  let profile : Profile := .linuxRV
  let base := Linked.entry profile - Linked.ptoDistance profile
  let bytes := Quic.PTOPeriodUncapped.RISCV64.bytes ++ Registered.fetchTail profile
  IO.println base.toNat
  IO.FS.writeBinFile "idle-reset-rv64-pto.bin" ⟨bytes.toArray⟩
