import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Mapped

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

def savedValue (s : Cpu) : Nat → Val
  | 0 => s.regs.rbx
  | 1 => s.regs.rbp
  | 2 => s.regs.r12
  | 3 => s.regs.r13
  | 4 => s.regs.r14
  | _ => s.regs.r15

def localWord (c : Call os) (s : Cpu) (i : Nat) := s.mem.readSize .q (Offset (fp c.d.b) i)

abbrev View (c : Call os) (data : Bytes) (n : Nat) (s : Cpu) :=
  MemoryView c.d (bytes c.s.mem) (savedValue c.s) data n (bytes s.mem)

structure Ready (c : Call os) (data : Bytes) (s : Cpu) : Prop where
  view : View c data 6 s
  code : Code c.d.b s.mem
  frame : Frame c s
  live : s.ms = none
  sp : s.regs.rsp = fp c.d.b
  ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s

def location : Phase → Nat
  | .start | .returned _ => 0
  | .nonzero => 30
  | .bounded => 43
  | .pressure => 112
  | .ring _ => 142
  | .history _ _ => 199
  | .count => 231
  | .allocate => 250
  | .allocated => 277
  | .compare _ _ => 327
  | .setup _ _ => 345
  | .copying _ _ _ => 350
  | .publishing _ _ => 390
  | .release => 423
  | .success => 444
  | .failure => 448

def Registers (c : Call os) (s : Cpu) : Phase → Prop
  | .start | .returned _ => True
  | .nonzero =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.rbx = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      s.regs.rsi = c.d.b.request
  | .bounded =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.rbx = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      s.regs.rsi = c.d.b.request
  | .pressure =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.rbx = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 0 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.times.length) ∧
      s.regs.rbp = Offset c.d.b.state (c.d.key.g.connection) ∧
      s.regs.r8 = Offset c.d.b.state (c.d.key.g.sent)
  | .ring i =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.rbx = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 0 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.times.length) ∧
      s.regs.r8 = Offset c.d.b.state (c.d.key.g.sent) ∧
      s.regs.r10 = Offset c.d.b.state (c.d.key.g.slot i) ∧
      s.regs.r11 = BitVec.ofNat 64 (c.d.key.g.ring.length - i) ∧
      localWord c s 16 = Offset c.d.b.state (c.d.key.g.old)
  | .history t i =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.rbx = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 0 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.times.length - i) ∧
      localWord c s 16 = Offset c.d.b.state (c.d.key.g.old + 24 * i) ∧
      s.regs.rdx = BitVec.ofNat 64 (t)
  | .count =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.rbx = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 0 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      localWord c s 16 = Offset c.d.b.state (c.d.key.g.source)
  | .allocate =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.rbx = BitVec.ofNat 64 (c.d.key.g.slots) ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 0 = BitVec.ofNat 64 (c.d.key.g.capacity) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      localWord c s 16 = Offset c.d.b.state (c.d.key.g.source) ∧
      s.regs.rdi = BitVec.ofNat 64 (c.d.key.g.slots + c.d.key.g.count)
  | .allocated =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      localWord c s 16 = Offset c.d.b.state (c.d.key.g.source) ∧
      readLE (bytes s.mem) c.d.allocBuffers.payload.toNat 8 = (response c.d.a).payload
  | .compare dest cap =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      localWord c s 24 = BitVec.ofNat 64 (dest) ∧
      localWord c s 0 = BitVec.ofNat 64 (cap) ∧
      localWord c s 16 = Offset c.d.b.state (c.d.key.g.source)
  | .setup dest cap =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      localWord c s 24 = BitVec.ofNat 64 (dest) ∧
      localWord c s 0 = BitVec.ofNat 64 (cap) ∧
      s.regs.rsi = Offset c.d.b.state (c.d.key.g.source) ∧
      s.regs.rdi = Offset c.d.b.state (dest)
  | .copying dest cap i =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      localWord c s 24 = BitVec.ofNat 64 (dest) ∧
      localWord c s 0 = BitVec.ofNat 64 (cap) ∧
      s.regs.rsi = Offset c.d.b.state (c.d.key.g.source + 24 * i) ∧
      s.regs.rdi = Offset c.d.b.state (dest + 24 * i) ∧
      s.regs.rcx = BitVec.ofNat 64 (c.d.key.g.count - i)
  | .publishing dest cap =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.r12 = Offset c.d.b.state (c.d.key.g.trailer) ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old) ∧
      localWord c s 8 = BitVec.ofNat 64 (c.d.key.g.count) ∧
      localWord c s 24 = BitVec.ofNat 64 (dest) ∧
      localWord c s 0 = BitVec.ofNat 64 (cap)
  | .release =>
      s.regs.r15 = c.d.b.state ∧
      s.regs.r13 = BitVec.ofNat 64 (c.d.key.g.old)
  | .success => True
  | .failure => True

def Invariant (c : Call os) (phase : Phase) (data : Bytes) (s : Cpu) : Prop :=
  match phase with
  | .start => s = c.s ∧ data = c.d.a.readByte
  | .returned status => ABI c s ∧ Frame c s ∧ s.regs.rax = BitVec.ofNat 64 status ∧
      Matches (bytes s.mem) c.d.b.ram data
  | q => Ready c data s ∧ s.rip = Offset c.d.b.entry (location q) ∧ Registers c s q

def Reaches (c : Call os) (s : Cpu) (z : Part) (q : Phase) (data : Bytes) :=
  ∃ t, Invariant c q data t ∧ Route c s (events os c.d.key z) t ∧
    (events os c.d.key z).length ≤ z.limit

theorem finishBlock {q z data} (h : Invariant c q data t)
    (path : Route c s (events os c.d.key z) t)
    (limit : Budget os c.d.key z) : Reaches c s z q data :=
  ⟨t,h,path,eventLimit limit⟩

theorem terminal {result : Result} (h : Invariant c (.returned result.status) result.bytes t) :
    (model os).stop c t ∧ ABI c t ∧ Frame c t ∧ Gives (model os) c t result :=
  ⟨h.1.2.1,h.1,h.2.1,congrArg some h.2.2.1,h.2.2.2⟩


end Quic.HistoryReserve.X86_64
