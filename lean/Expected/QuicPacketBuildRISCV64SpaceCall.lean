import Expected.QuicPacketBuildSpaceCall
import Expected.QuicPacketBuildRISCV64SpaceImage

noncomputable section
namespace Quic.PacketBuild.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)

def spaceChildren (a : Invocation) (rest : Children RAMMachine) :=
  withSpace rest spaceRaw fun s t es =>
    ∃ i : Site .linuxRV, (callSite i).kind = .space ∧
      ∃ c : Space.RISCV64.Context, c.p.entry = s ∧ c.mapping = mapping a s ∧
        c.p.physical = a.physical (a.b.fp .linuxRV + 216) ∧
        Space.RISCV64.Entry (a.calls i) ⟨c,s⟩ ∧
        Space.RISCV64.registered.fetched (a.calls i) ⟨c,s⟩ es ⟨c,t⟩ ∧
        Space.Registered.Footprint .linuxRV (Space.RISCV64.registered.publicKey (a.calls i) ⟨c,s⟩)

end Quic.PacketBuild.RISCV64
