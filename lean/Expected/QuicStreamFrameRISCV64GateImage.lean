import Expected.QuicStreamFrameRISCV64GateCall

noncomputable section
namespace Quic.StreamFrame.RISCV64
open Quic.StreamFrame.Registered
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Put24.Contract (Load Access)
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open MayElicit.RVImage

structure GateRAM (u : Args) : Prop where
  isa : u.initial.regs.get? .misa = some 0x800000000014112d#64
  user : u.initial.regs.get? .cur_privilege = some .User
  supervisor : u.initial.regs.get? .senvcfg = some 0#64
  machine : u.initial.regs.get? .menvcfg = some 0#64
  fetches : ∀ s, Frame u s → ∀ i : Nat, i ≤ 8 →
    InitialFetchGranules u.mapping s (atOffset (2 * i)) (MayElicit.RVImage.halfword (2 * i))
      (MayElicit.RVImage.halfword (2 * i + 2))
  writes : ∀ s, Frame u s → ∀ k ∈ slots, OrdinaryWordWrite s (stack u + k) (dest u k)
  terminalPadding : Quic.RingFree.RISCV64.highHalf u.mapping MayElicit.RVCall.target 20 = 0x0013
  ram : Nonempty (RingMapping u)
  slotsApart : ∀ k ∈ stackOffsets, ∀ l ∈ stackOffsets, k ≠ l →
    ∀ i j, i < 8 → j < 8 →
      (dest u k + BitVec.ofNat 64 i).toNat ≠ (dest u l + BitVec.ofNat 64 j).toNat
  platform : ∀ s, RingFrame u s → StackOnly u s → Nonempty (LiveView u s)
  separate : physicalSeparation u

structure GateImage (a : Invocation) (ring : Load .linuxRV) : Prop where
  binding : GateLoad a.caller ring a.b
  fixed : ring.slide = 0
  fetch : ∀ i ∈ [MayElicit.Resources.Area.gate,.ring],
    ∀ v, (gateRegion .linuxRV a.b ring i).Contains v → a.executable v
  ram : ∀ s, PlatformFrame a s →
    (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
      mappedRead a.physical s v = mappedRead a.physical a.initial v) →
    GateRAM (gateArgs a s)

end Quic.StreamFrame.RISCV64
