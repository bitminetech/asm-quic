import Requirements.QuicPut16RISCV64Scoped
import Proofs.QuicPut16RISCV64

noncomputable section
namespace Quic.Put16.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- The initial fetch comes from the independently stated code grant and the
pinned Sail fetch semantics. -/
theorem entry_fetch0 (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (entry : ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope) :
    (fetch ()).run s = .ok (.F_Base 0x00056603) s := by
  have h := fetch_from_mapping pc 0x6603 0x0005 entry.atPC entry.instructionAlignment
    (zca_enabled s entry.misa) (initialFetchGranules_to_fetchGranules entry.fetch0)
  simpa [isRVC] using h

end Quic.Put16.RISCV64
