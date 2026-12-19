import Proofs.QuicTPReadRISCV64Arrival

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def enterLog (k : ReadKind) (b : Buffers) (cur : Address) (wire : Wire) :=
  stageLog k b cur wire ++ passLog k b ++ invokeLog k b

theorem enterLog_public (k : ReadKind) (b : Buffers) (cur : Address) (x y : Wire)
    (eq : x.length = y.length) : enterLog k b cur x = enterLog k b cur y := by
  rw [enterLog,enterLog,stageLog_public k b cur x y eq]

theorem enter (k : ReadKind) (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a s) cur last wire) (ne : wire ≠ [])
    (pc : At (a := a) l s (readOffset k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (src : HasWord s 10 cur) (bound : HasWord s 11 last) :
    ∃ t, Route engine .linuxRV a.b c ((enterLog k a.b cur wire).map Observation.step) s t ∧
      Arrived a k s t cur last wire := by
  obtain ⟨u,first,copy⟩ := stageWindow k e c seg ne pc sp src bound
  obtain ⟨v,second,ready⟩ := pass e c copy
  obtain ⟨t,lastStep,arrived⟩ := arrive e c ready
  rw [enterLog,List.map_append,List.map_append]
  exact ⟨t,(first.append second).append lastStep,arrived⟩

variable {k : ReadKind} {origin : RAMMachine}

open Quic.Baseline (Region)

/-- The decoder uses the caller's live mapping and stack. The grant supplies
    only platform data, translation and fetch conditions. -/
structure DecoderConfig where
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  status : BitVec 64
  mode : SATPMode

def decoderContext (a : Invocation) (k : ReadKind) (s : RAMMachine) (d : DecoderConfig) :
    Quic.Vget.RISCV64.Context where
  mapping := mapping a s
  footprint := a.footprint
  scope := d.scope
  initial := s
  base := a.b.child .varint
  input := a.b.slot .linuxRV
  capacity := arg .linuxRV a.b 8
  output := arg .linuxRV a.b 16
  physical := a.physical (arg .linuxRV a.b 16)
  target := resume k a.b
  stack := a.b.fp .linuxRV
  upper := 0x0013
  status := d.status
  mode := d.mode

structure DecoderGrant (a : Invocation) : Prop where
  apart : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .varint,Quic.Vget.RISCV64.imageBytes.length⟩
  padded : (Region.mk (a.b.child .varint) (Quic.Vget.RISCV64.imageBytes.length + 2)).Valid
  separate : (a.b.stack .linuxRV).Disjoint ⟨a.b.child .varint,Quic.Vget.RISCV64.imageBytes.length + 2⟩
  contiguous : ∀ i < 16, a.physical (relativeAddress (arg .linuxRV a.b 16) i) =
    relativeAddress (a.physical (arg .linuxRV a.b 16)) i
  available : ∀ k s, CallFrame a s → ∃ d : DecoderConfig,
    Decoder.Environment (decoderContext a k s d) ∧
    ∀ v n, inside (a.b.scratch .linuxRV) v n → 0 < n → n ≤ 8 → d.scope v n (.Load .Data)

theorem Arrived.entry (h : Arrived a k origin s cur last wire) (e : Loaded l a)
    (z : DecoderGrant a) : ∃ d, Quic.Vget.RISCV64.Entry (decoderContext a k s d) := by
  obtain ⟨d,env,read⟩ := z.available k s h.frame
  have bound : (Quic.Vget.RISCV64.available (decoderContext a k s d)).toNat ≤ 8 := by
    change (mappedBytes (mapping a s) (arg .linuxRV a.b 8) 8).toNat ≤ 8
    rw [h.size,count_eq,copy_size];omega
  exact ⟨d,Decoder.entry e.geometry env h.pc h.returning h.input h.capacity h.output h.sp
    rfl rfl rfl rfl bound z.apart read⟩

end Quic.TPRead.RISCV64
