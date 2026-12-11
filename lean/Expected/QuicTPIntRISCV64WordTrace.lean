import Expected.QuicTPIntRISCV64ByteTrace
import Expected.QuicTPIntRISCV64WordLoop

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Vput.RISCV64 (Observation)

def wordEvents (base : Address) (stage : Fin 4) (v : WordCopyData) (i : Fin 7) :
    List Observation :=
  .fetch (wordPC base stage i.val) ::
    if i.val = 1 then [.read v.src 8] else if i.val = 2 then [.write v.dst 8] else []

def WordTraceExpected : Prop :=
  ∀ s base stage v, WordCopyEntry s base stage v →
    ∀ i : Fin 7, (observeRetire executeWordCopy).run (wordState s base stage v i.val) =
      .ok (some (wordEvents base stage v i)) (wordState s base stage v (i.val+1))

end Quic.TPInt.RISCV64
