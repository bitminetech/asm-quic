import Expected.QuicTPIntRISCV64ByteLoop
import Models.QuicVputRISCV64

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Vput.RISCV64 (Observation)

def observeRetire (exec : instruction → SailM ExecutionResult) : SailM (Option (List Observation)) := do
  let some inst ← fetchDecode | return none
  let events ← Quic.Vput.RISCV64.observe (Quic.Vput.RISCV64.expand inst)
  if ← retireFetched exec then return some events else return none

def byteEvents (base : Address) (stage : Fin 4) (v : ByteCopyData) (i : Fin 7) :
    List Observation :=
  .fetch (bytePC base stage i.val) ::
    if i.val = 1 then [.read v.src 1] else if i.val = 2 then [.write v.dst 1] else []

def ByteTraceExpected : Prop :=
  ∀ s base stage v, ByteCopyEntry s base stage v →
    ∀ i : Fin 7, (observeRetire executeByteCopy).run (byteState s base stage v i.val) =
      .ok (some (byteEvents base stage v i)) (byteState s base stage v (i.val+1))

end Quic.TPInt.RISCV64
