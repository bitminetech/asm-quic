import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Mapped
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

def savedValue (s : RAMMachine) : Nat → Address
  | 0 => reg s .x1
  | 1 => reg s .x8
  | 2 => reg s .x9
  | 3 => reg s .x18
  | 4 => reg s .x19
  | 5 => reg s .x20
  | 6 => reg s .x21
  | 7 => reg s .x22
  | 8 => reg s .x23
  | 9 => reg s .x24
  | 10 => reg s .x25
  | 11 => reg s .x26
  | _ => reg s .x27

abbrev View (c : Call) (data : Bytes) (n : Nat) (s : RAMMachine) :=
  MemoryView c.g.d (mappedBytesView c.g.physical c.g.s) (savedValue c.g.s) data n (mappedBytesView c.g.physical s)

structure Ready (c : Call) (data : Bytes) (s : RAMMachine) : Prop where
  view : View c data 13 s
  stable : stable c.g s
  frame : Frame c s
  sp : s.regs.get? .x2 = some (RVBody.frame c.g.d.b).base

def location : Phase → Nat
  | .start | .returned _ => 0
  | .nonzero => 36
  | .bounded => 44
  | .pressure => 94
  | .ring _ => 118
  | .history _ _ => 164
  | .count => 182
  | .allocate => 192
  | .allocated => 210
  | .compare _ _ => 238
  | .setup _ _ => 246
  | .copying _ _ _ => 248
  | .publishing _ _ => 284
  | .release => 300
  | .success => 312
  | .failure => 316

def Registers (c : Call) (s : RAMMachine) : Phase → Prop
  | .start | .returned _ => True
  | .nonzero =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x9 = some (BitVec.ofNat 64 (c.g.d.key.g.slots)) ∧
      s.regs.get? .x11 = some (c.g.d.b.request)
  | .bounded =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x9 = some (BitVec.ofNat 64 (c.g.d.key.g.slots)) ∧
      s.regs.get? .x11 = some (c.g.d.b.request)
  | .pressure =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x9 = some (BitVec.ofNat 64 (c.g.d.key.g.slots)) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (c.g.d.key.g.capacity)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.times.length)) ∧
      s.regs.get? .x18 = some (Offset c.g.d.b.state (c.g.d.key.g.connection)) ∧
      s.regs.get? .x5 = some (Offset c.g.d.b.state (c.g.d.key.g.sent))
  | .ring i =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x9 = some (BitVec.ofNat 64 (c.g.d.key.g.slots)) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (c.g.d.key.g.capacity)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.times.length)) ∧
      s.regs.get? .x5 = some (Offset c.g.d.b.state (c.g.d.key.g.sent)) ∧
      s.regs.get? .x28 = some (Offset c.g.d.b.state (c.g.d.key.g.slot i)) ∧
      s.regs.get? .x29 = some (BitVec.ofNat 64 (c.g.d.key.g.ring.length - i)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.old))
  | .history t i =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x9 = some (BitVec.ofNat 64 (c.g.d.key.g.slots)) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (c.g.d.key.g.capacity)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.times.length - i)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.old + 24 * i)) ∧
      s.regs.get? .x30 = some (BitVec.ofNat 64 (t))
  | .count =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x9 = some (BitVec.ofNat 64 (c.g.d.key.g.slots)) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (c.g.d.key.g.capacity)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source))
  | .allocate =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x9 = some (BitVec.ofNat 64 (c.g.d.key.g.slots)) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (c.g.d.key.g.capacity)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source)) ∧
      s.regs.get? .x6 = some (BitVec.ofNat 64 (c.g.d.key.g.slots + c.g.d.key.g.count))
  | .allocated =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source)) ∧
      readLE (mappedBytesView c.g.physical s) c.g.d.allocBuffers.payload.toNat 8 = (response c.g.d.a).payload
  | .compare dest cap =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
      s.regs.get? .x24 = some (BitVec.ofNat 64 (dest)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (cap)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source))
  | .setup dest cap =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
      s.regs.get? .x24 = some (BitVec.ofNat 64 (dest)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (cap)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source)) ∧
      s.regs.get? .x5 = some (Offset c.g.d.b.state (dest))
  | .copying dest cap i =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
      s.regs.get? .x24 = some (BitVec.ofNat 64 (dest)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (cap)) ∧
      s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source + 24 * i)) ∧
      s.regs.get? .x5 = some (Offset c.g.d.b.state (dest + 24 * i)) ∧
      s.regs.get? .x6 = some (BitVec.ofNat 64 (c.g.d.key.g.count - i))
  | .publishing dest cap =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
      s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
      s.regs.get? .x24 = some (BitVec.ofNat 64 (dest)) ∧
      s.regs.get? .x21 = some (BitVec.ofNat 64 (cap))
  | .release =>
      s.regs.get? .x25 = some (c.g.d.b.state) ∧
      s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old))
  | .success => True
  | .failure => True

def Invariant (c : Call) (phase : Phase) (data : Bytes) (s : RAMMachine) : Prop :=
  match phase with
  | .start => s = c.g.s ∧ data = c.g.d.a.readByte
  | .returned status => ABI c s ∧ Frame c s ∧ s.regs.get? .x10 = some (BitVec.ofNat 64 status) ∧
      Matches (mappedBytesView c.g.physical s) c.g.d.b.ram data
  | q => Ready c data s ∧ s.regs.get? .PC = some (Offset c.g.d.b.entry (location q)) ∧ Registers c s q

def Reaches (c : Call) (s : RAMMachine) (z : Part) (q : Phase) (data : Bytes) :=
  ∃ t, Invariant c q data t ∧ Route c s (events c.g.d.key z) t ∧
    (events c.g.d.key z).length ≤ z.limit

theorem finishBlock {q z data} (h : Invariant c q data t)
    (path : Route c s (events c.g.d.key z) t)
    (limit : Budget c.g.d.key z) : Reaches c s z q data :=
  ⟨t,h,path,eventLimit limit⟩

theorem terminal {result : Result} (h : Invariant c (.returned result.status) result.bytes t) :
    model.stop c t ∧ ABI c t ∧ Frame c t ∧ Gives model c t result :=
  ⟨h.1.1,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

end Quic.HistoryReserve.RVBody
