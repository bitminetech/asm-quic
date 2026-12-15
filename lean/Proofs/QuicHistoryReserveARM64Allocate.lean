import Proofs.QuicHeapAllocARM64Baseline
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64CalleeFrame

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

open Quic.StreamDropRx.ARM64 (MemoryFrame)

def allocEvents (os : OS) (k : Public) :=
  (HeapAlloc.ARM64.canonicalTrace (k.alloc (k.b.allocArgs os.profile)) k.pick).map Event.allocate

structure Allocated (c : Call os) (s t : State) : Prop where
  run : Route c s (allocEvents os c.d.key) t
  bound : (allocEvents os c.d.key).length ≤ 1400
  pc : t.pc = HeapAlloc.Registered.returnPC c.d.allocLoad
  live : t.status = s.status
  sp : t.sp = s.sp
  vec : t.vregs = s.vregs
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r
  memory : bytes t.mem = HeapAlloc.Registered.outputBytes (bytes s.mem) c.d.allocBuffers
  frame : MemoryFrame (changed c.d.allocBuffers) s.mem t.mem
  payload : readLE (bytes t.mem) c.d.allocBuffers.payload.toNat 8 = (response c.d.a).payload
  result : Matches (bytes t.mem) c.d.b.ram ((response c.d.a).after c.d.a.readByte)

theorem runAllocator (pc : s.pc = c.d.b.allocator)
    (live : s.status = .Running) (permission : Permission c.d.b s.mem)
    (image : Holds s.mem.read8 (c.d.b.code os.profile) (text os.profile))
    (args : HeapAlloc.ARM64.buffers c.d.allocLoad.actualEntry (allocInvocation c s) = c.d.allocBuffers)
    (state : Matches (bytes s.mem) c.d.b.ram c.d.a.readByte)
    (rq : HeapAlloc.Registered.requestWord (bytes s.mem) c.d.allocBuffers = requestBytes c.d.a) :
    ∃ t, Allocated c s t := by
  have h := c.data.loaded
  obtain ⟨heap,key,value,result⟩ := allocationInput (d := c.d) h state rq
  have e := allocEntry (c := c) pc live permission image args heap
  obtain ⟨t,ok⟩ := HeapAlloc.ARM64.realizes_reference e
  have frame := allocMemory (p := HeapAlloc.ARM64.buffers c.d.allocLoad.actualEntry (allocInvocation c s))
    ok.run e.image e.leases ok.access
  have mem := ok.memory
  rw [args] at frame mem
  change bytes t.mem = HeapAlloc.Registered.outputBytes (bytes s.mem) c.d.allocBuffers at mem
  have run : Route c s ((HeapAlloc.ARM64.referenceTrace (bytes s.mem)
      (HeapAlloc.ARM64.buffers c.d.allocLoad.actualEntry (allocInvocation c s))).map Event.allocate) t :=
    .allocate (a := allocInvocation c s) rfl e (by rw [← h.allocatorPC];exact ok.run)
      (by rw [← h.allocatorPC];exact ok.access) ok.pc
  have length := ok.bound
  have eq : (HeapAlloc.ARM64.referenceTrace (bytes s.mem)
      (HeapAlloc.ARM64.buffers c.d.allocLoad.actualEntry (allocInvocation c s))).map Event.allocate =
      allocEvents os c.d.key := by
    unfold HeapAlloc.ARM64.referenceTrace
    rw [args,key,pickActual (d := c.d) state rq];rfl
  refine ⟨t,?_,?_,ok.pc,ok.live,ok.sp,ok.vectors,ok.registers,mem,frame,?_,?_⟩
  · rw [← eq];exact run
  · rw [← eq,List.length_map];exact length
  · rw [mem];exact value
  · rw [mem];exact result


end Quic.HistoryReserve.ARM64
