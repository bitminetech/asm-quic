import Expected.QuicFrameAckRISCV64SingleTrace

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
variable {i : Nat}

structure SingleConfig where
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  status : BitVec 64
  mode : SATPMode

def singleContext (a : Invocation) (s : RAMMachine) (d : SingleConfig) :
    Quic.Vget.RISCV64.Context where
  mapping := mapping a s
  footprint := a.footprint
  scope := d.scope
  initial := s
  base := a.b.child .single
  input := a.b.slot .linuxRV
  capacity := arg .linuxRV a.b 8
  output := arg .linuxRV a.b 16
  physical := a.physical (arg .linuxRV a.b 16)
  target := resume a.b .first
  stack := a.b.fp .linuxRV
  upper := 0x0013
  status := d.status
  mode := d.mode

structure SingleGrant (a : Invocation) : Prop where
  apart : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .single,Quic.Vget.RISCV64.imageBytes.length⟩
  padded : (Quic.Baseline.Region.mk (a.b.child .single) (Quic.Vget.RISCV64.imageBytes.length + 2)).Valid
  separate : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .single,Quic.Vget.RISCV64.imageBytes.length + 2⟩
  contiguous : ∀ i < 16, a.physical (relativeAddress (arg .linuxRV a.b 16) i) =
    relativeAddress (a.physical (arg .linuxRV a.b 16)) i
  available : ∀ s, CallFrame a s → ∃ d : SingleConfig,
    Decoder.Environment (singleContext a s d) ∧
    ∀ v n, inside (a.b.scratch .linuxRV) v n → 0 < n → n ≤ 8 → d.scope v n (.Load .Data)

end Quic.FrameAck.RISCV64
