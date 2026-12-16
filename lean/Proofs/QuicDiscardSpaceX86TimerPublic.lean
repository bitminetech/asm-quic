import Proofs.QuicDiscardSpaceCompare
import Proofs.QuicDiscardSpaceX86ReleaseTrace
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {b : Invocation os} {l' : Load os.profile} {z : Deployment l a} {z' : Deployment l' b}

set_option maxHeartbeats 400000
theorem timer_limit (e : Loaded l a) : (req a).connection + 2520 ≤ 2^64 := by
  have area := a.input.toNode.range.2
  have room := a.input.heap.containsHeap.2
  change a.input.heap.start + HeapAlloc.blockBytes a.input.heap.top ≤ (buffers a).extent at room
  have top : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
  change (req a).connection + 2520 ≤ a.input.heap.start at area
  omega

theorem timer_entry_same (le : Loaded l a) (re : Loaded l' b) (same : Agrees a.input b.input) :
    z.timer.load.base = z'.timer.load.base :=
  (timer_target le z.timer).1.trans ((congrArg (fun p => childEntry p .timer) same.buffers).trans
    (timer_target re z'.timer).1.symm)

theorem timer_plan (target : SetLossTimer.RFC9002.X86_64.OS) :
    SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.X86_64.registered target) := by
  cases target
  · exact SetLossTimer.RFC9002.X86_64.linux_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.X86_64.windows_baseline_equal.publicControlAndAddresses
  · exact SetLossTimer.RFC9002.X86_64.macos_baseline_equal.publicControlAndAddresses

theorem timer_register_reads (h : TimerStart a s) (e : Loaded l a) {m : Bytes}
    (v : View (buffers a) (arena a s) m) (j : Nat) (hj : j ∈ publicSlots) :
    s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (DropSpaceRecords.readWord m ((req a).connection + j)) := by
  have fit := public_slot_bounds hj
  have read : s.mem.readSize .q (connection a + BitVec.ofNat 64 j) =
      RangesAdd.readWord m (connIndex (bytes a.initial.mem) (buffers a) + j) :=
    prior_word v e (a.input.connField j fit.1 fit.2)
  rw [h.conn]
  have index : connIndex (bytes a.initial.mem) (buffers a) = (req a).connection := by
    unfold connIndex req; simp only [DropSpaceRecords.decode]
  rw [index] at read
  exact read

theorem timer_clock_read (h : TimerStart a s) (e : Loaded l a) {m : Bytes}
    (v : View (buffers a) (arena a s) m) :
    s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 (DropSpaceRecords.readWord m 208) := by
  rw [h.now]
  exact prior_word v e a.input.clock

end Quic.DiscardSpace.Machine.X86_64
