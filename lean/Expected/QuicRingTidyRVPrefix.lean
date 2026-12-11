import Models.QuicRingTidyRVPrefix

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def PrefixExecutionExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc metadata : Address),
    let s0 := prefixNext s pc .x12 (mappedBytes mapping (metadata + 0) 8)
    let s1 := prefixNext s0 (pc + 2) .x13 (mappedBytes mapping (metadata + 8) 8)
    PrefixLoadGrant mapping s pc metadata 0 0x6110 0x6514 →
    PrefixLoadGrant mapping s0 (pc + 2) metadata 8 0x6514 0x6918 →
    PrefixLoadGrant mapping s1 (pc + 2 + 2) metadata 16 0x6918 0xcf11 →
    threeLoads.run s = .ok true (PrefixState mapping s pc metadata)

end Quic.RingTidy.RISCV64
