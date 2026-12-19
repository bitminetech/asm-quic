import Proofs.QuicHeapAllocRISCV64
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Grants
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

open Quic.HeapAlloc.Registered (offset_in inside_offset route_valid record route)
open Quic.HeapAlloc.RISCV64 (buffers imageBytes Steps)

theorem allocScope {base : Address} {es}
    (valid : (Region.mk base imageBytes.length).Valid)
    (run : Steps base es s t) :
    ∀ e ∈ es, inside ⟨base,imageBytes.length⟩ e.pc e.width := by
  induction run with
  | nil => simp
  | @next s _ _ i tail site _ _ _ ih =>
    intro evt mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact inside_offset valid (w := 4) (HeapAlloc.RISCV64.image_extent i site).2.1 (by decide)
    exact ih _ rest

def allocEvents (k : Public) :=
  (AllocTrace.trace true .linuxRV k).map Event.allocate

structure Allocated (c : Call) (s t : RAMMachine) : Prop where
  run : Route c s (allocEvents c.g.d.key) t
  bound : (allocEvents c.g.d.key).length ≤ 1400
  pc : t.regs.get? .PC = some (HeapAlloc.Registered.returnPC c.g.d.allocLoad)
  frame : ResidentFrame (protectedBytes c.g) s t
  memory : mappedBytesView c.g.physical t = HeapAlloc.Registered.outputBytes (mappedBytesView c.g.physical s) c.g.d.allocBuffers
  payload : readLE (mappedBytesView c.g.physical t) c.g.d.allocBuffers.payload.toNat 8 = (response c.g.d.a).payload
  result : Matches (mappedBytesView c.g.physical t) c.g.d.b.ram ((response c.g.d.a).after c.g.d.a.readByte)

theorem runAllocator (pc : s.regs.get? .PC = some c.g.d.b.allocator)
    (st : stable c.g s)
    (x10 : s.regs.get? .x10 = some c.g.d.allocBuffers.state)
    (x11 : s.regs.get? .x11 = some c.g.d.allocBuffers.requested)
    (x12 : s.regs.get? .x12 = some c.g.d.allocBuffers.payload)
    (x2 : s.regs.get? .x2 = some c.g.d.allocBuffers.stack)
    (x1 : s.regs.get? .x1 = some (HeapAlloc.Registered.returnPC c.g.d.allocLoad))
    (args : HeapAlloc.RISCV64.buffers c.g.d.allocLoad.actualEntry (allocInvocation c s) = c.g.d.allocBuffers)
    (state : Matches (mappedBytesView c.g.physical s) c.g.d.b.ram c.g.d.a.readByte)
    (rq : HeapAlloc.Registered.requestWord (mappedBytesView c.g.physical s) c.g.d.allocBuffers = requestBytes c.g.d.a) :
    ∃ t, Allocated c s t := by
  have h := c.loaded.entry.loaded
  obtain ⟨heap,key,value,result⟩ := allocationInput (d := c.g.d) h state rq
  have e := allocEntry (c := c) pc st x10 x11 x12 x2 x1 heap
  let a := allocInvocation c s
  let l := c.g.d.allocLoad
  let m := mappedBytesView c.g.physical s
  let b := buffers l.actualEntry a
  obtain ⟨he⟩ := e.heap
  obtain ⟨t,run,pc',_,frame,_,mem⟩ :=
    (HeapAlloc.RISCV64.simulation e).exec (route_valid he).1 (s := s) ⟨rfl,rfl⟩
  change Steps l.actualEntry (record true b (route m b)) s t at run
  have v : (Region.mk l.actualEntry imageBytes.length).Valid :=
    e.leases.valid _ (by simp [buffers,l])
  obtain ⟨scope,length⟩ := AllocTrace.scope (rv := true) he e.leases (allocScope v run)
  have eq : record true b (route m b) = AllocTrace.trace true .linuxRV c.g.d.key := by
    unfold b a l
    rw [args]
    exact AllocTrace.actual _ (d := c.g.d) h state rq
  have path : Route c s ((record true b (route m b)).map Event.allocate) t :=
    .allocate (a := a) rfl rfl e (by rw [← h.allocatorPC];exact run)
      (by rw [← h.allocatorPC];exact scope) pc'
  change mappedBytesView c.g.physical t = HeapAlloc.Registered.outputBytes m b at mem
  rw [show b = c.g.d.allocBuffers from args] at mem
  refine ⟨t,?_,?_,pc',frame,mem,?_,?_⟩
  · unfold allocEvents;rw [← eq];exact path
  · unfold allocEvents;rw [← eq,List.length_map];exact length
  · rw [mem];exact value
  · rw [mem];exact result

end Quic.HistoryReserve.RVBody
