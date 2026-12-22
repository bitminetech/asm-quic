import Expected.QuicFrameAckRISCV64PairGuest

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.Vget (relativeAddress)
open PairCall (stack)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {i n : Nat} {v : Address}

def pairMap (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s,a.executable,(a.b.scratch .linuxRV).Contains⟩

def pairFPAddr (b : Buffers) (i : Nat) := relativeAddress (stack .linuxRV b).base i

structure PairGrant (l : Load .linuxRV) (a : Invocation) : Prop where
  images : PairCall.Images l a.b (fun v => a.executable v ∧ a.footprint (a.physical v).toNat) (mappedRead a.physical a.initial)
    (V2.RISCV64.bytes.map UInt8.ofBitVec) (Vget.RISCV64.imageBytes.map UInt8.ofBitVec)
  padding : mappedRead a.physical a.initial (a.b.child .pair+186) = 0x13 ∧
    mappedRead a.physical a.initial (a.b.child .pair+187) = 0
  protectedPad : a.footprint (a.physical (a.b.child .pair+186)).toNat ∧
    a.footprint (a.physical (a.b.child .pair+187)).toNat
  contiguous : ∀ i < 16, a.physical (pairFPAddr a.b (128 + i)) =
    relativeAddress (a.physical (pairFPAddr a.b 128)) i
  physical : (Region.mk (a.physical (pairFPAddr a.b 128)) 16).Valid
  fetch : ∀ t, PlatformFrame a t → ∀ j ∈ V2.RISCV64.sites,
    InitialFetchGranules (pairMap a t) t (relativeAddress (a.b.child .pair) j.offset)
      (V2.RISCV64.halfword j.offset) (V2.RISCV64.halfword (j.offset+2))
  leaf : ∀ t, PlatformFrame a t → ∀ off ∈ Vget.RISCV64.sites,
    InitialFetchGranules (pairMap a t) t (relativeAddress (a.b.child .single) off)
      (Vget.RISCV64.halfword off) (if off = 58 then 0x0013 else Vget.RISCV64.halfword (off+2))
  ram : ∀ s t, PlatformFrame a s → PlatformFrame a t → (pairGuest a s).n.toNat ≤ 16 →
    StableOrdinaryRAM t (pairMap a t) (V2.RISCV64.protect (pairGuest a s))
      (V2.RISCV64.leafScope (pairGuest a s))
  words : ∀ t, PlatformFrame a t → StableWordRAM t (V2.RISCV64.protect (pairGuest a t))

end Quic.FrameAck.RISCV64
