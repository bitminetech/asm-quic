import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Mapped

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

def savedValue (s : State) (i : Nat) := reg s (BitVec.ofNat 5 (if i < 2 then i+29 else i+17))

abbrev View (c : Call os) (data : Bytes) (n : Nat) (s : State) :=
  MemoryView c.d (bytes c.s.mem) (savedValue c.s) data n (bytes s.mem)

structure Ready (c : Call os) (data : Bytes) (s : State) : Prop where
  view : View c data 12 s
  permission : Permission c.d.b s.mem
  frame : Frame c s
  live : s.status = .Running
  sp : s.sp = fp c.d.b
  vectors : s.vregs = c.s.vregs
  platform : reg s 18 = reg c.s 18 ∧ s.regs.read 31 = c.s.regs.read 31

def location : Phase → Nat
  | .start | .returned _ => 0
  | .nonzero => 40
  | .bounded => 52
  | .pressure => 96
  | .ring _ => 112
  | .history _ _ => 172
  | .count => 200
  | .allocate => 216
  | .allocated => 244
  | .compare _ _ => 284
  | .setup _ _ => 296
  | .copying _ _ _ => 300
  | .publishing _ _ => 336
  | .release => 352
  | .success => 372
  | .failure => 380

def Registers (c : Call os) (s : State) : Phase → Prop
  | .start | .returned _ => True
  | .nonzero =>
      reg s 27 = c.d.b.state ∧
      reg s 19 = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      reg s 1 = c.d.b.request
  | .bounded =>
      reg s 27 = c.d.b.state ∧
      reg s 19 = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      reg s 1 = c.d.b.request
  | .pressure =>
      reg s 27 = c.d.b.state ∧
      reg s 19 = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 23 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.times.length) ∧
      reg s 20 = Offset c.d.b.state (c.d.key.g.connection) ∧
      reg s 9 = Offset c.d.b.state (c.d.key.g.sent)
  | .ring i =>
      reg s 27 = c.d.b.state ∧
      reg s 19 = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 23 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.times.length) ∧
      reg s 9 = Offset c.d.b.state (c.d.key.g.sent) ∧
      reg s 12 = Offset c.d.b.state (c.d.key.g.slot i) ∧
      reg s 13 = BitVec.ofNat 64 (c.d.key.g.ring.length - i) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.old)
  | .history t i =>
      reg s 27 = c.d.b.state ∧
      reg s 19 = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 23 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.times.length - i) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.old + 24 * i) ∧
      reg s 14 = BitVec.ofNat 64 (t)
  | .count =>
      reg s 27 = c.d.b.state ∧
      reg s 19 = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 23 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.source)
  | .allocate =>
      reg s 27 = c.d.b.state ∧
      reg s 19 = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 23 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.source) ∧
      reg s 10 = BitVec.ofNat 64 (c.d.key.g.slots + c.d.key.g.count)
  | .allocated =>
      reg s 27 = c.d.b.state ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.source) ∧
      readLE (bytes s.mem) c.d.allocBuffers.payload.toNat 8 = (response c.d.a).payload
  | .compare dest cap =>
      reg s 27 = c.d.b.state ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      reg s 26 = BitVec.ofNat 64 (dest) ∧
      reg s 23 = BitVec.ofNat 64 (cap) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.source)
  | .setup dest cap =>
      reg s 27 = c.d.b.state ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      reg s 26 = BitVec.ofNat 64 (dest) ∧
      reg s 23 = BitVec.ofNat 64 (cap) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.source) ∧
      reg s 9 = Offset c.d.b.state (dest)
  | .copying dest cap i =>
      reg s 27 = c.d.b.state ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      reg s 26 = BitVec.ofNat 64 (dest) ∧
      reg s 23 = BitVec.ofNat 64 (cap) ∧
      reg s 25 = Offset c.d.b.state (c.d.key.g.source + 24 * i) ∧
      reg s 9 = Offset c.d.b.state (dest + 24 * i) ∧
      reg s 10 = BitVec.ofNat 64 (c.d.key.g.count - i)
  | .publishing dest cap =>
      reg s 27 = c.d.b.state ∧
      reg s 21 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      reg s 24 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      reg s 26 = BitVec.ofNat 64 (dest) ∧
      reg s 23 = BitVec.ofNat 64 (cap)
  | .release =>
      reg s 27 = c.d.b.state ∧
      reg s 22 = BitVec.ofNat 64 (c.d.key.g.old)
  | .success => True
  | .failure => True

def Invariant (c : Call os) (phase : Phase) (data : Bytes) (s : State) : Prop :=
  match phase with
  | .start => s = c.s ∧ data = c.d.a.readByte
  | .returned status => ABI c s ∧ Frame c s ∧ reg s 0 = BitVec.ofNat 64 status ∧
      Matches (bytes s.mem) c.d.b.ram data
  | q => Ready c data s ∧ s.pc = Offset c.d.b.entry (location q) ∧ Registers c s q

def Reaches (c : Call os) (s : State) (z : Part) (q : Phase) (data : Bytes) :=
  ∃ t, Invariant c q data t ∧ Route c s (events os c.d.key z) t ∧
    (events os c.d.key z).length ≤ z.limit

theorem finishBlock {q z data} (h : Invariant c q data t)
    (path : Route c s (events os c.d.key z) t)
    (limit : Budget os c.d.key z) : Reaches c s z q data :=
  ⟨t,h,path,eventLimit limit⟩

theorem terminal {result : Result} (h : Invariant c (.returned result.status) result.bytes t) :
    (model os).stop c t ∧ ABI c t ∧ Frame c t ∧ Gives (model os) c t result :=
  ⟨h.1.2.1,h.1,h.2.1,congrArg some h.2.2.1,h.2.2.2⟩


end Quic.HistoryReserve.ARM64
