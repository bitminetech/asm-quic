import Models.QuicRingTidyRVSuffix

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def SuffixExecutionExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine)
    (pc metadata head count headPhysical countPhysical target : Address),
    let s0 := suffixStore s pc headPhysical head
    let s1 := suffixStore s0 (pc + 2) countPhysical count
    let s2 := suffixStatus s1 (pc + 2 + 2)
    SuffixStoreGrant mapping s pc metadata 8 headPhysical head (r 13) 0xe514 0xe918 →
    SuffixStoreGrant mapping s0 (pc + 2) metadata 16 countPhysical count (r 14) 0xe918 0x4501 →
    SuffixFetchGrant mapping s1 (pc + 2 + 2) 0x4501 0x8082 →
    SuffixReturnGrant mapping s2 (pc + 2 + 2 + 2) target →
    storesAndReturn.run s = .ok true (suffixReturn s2 (pc + 2 + 2 + 2) target)

end Quic.RingTidy.RISCV64
