import Proofs.QuicHeapAllocX86
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Ambient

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

open Quic.HeapAlloc.Registered (offset_in inside_offset route_valid record route)
open Quic.HeapAlloc.X86_64 (buffers image Steps)

theorem allocScope {base : Val} {es}
    (valid : (Region.mk base HeapAlloc.X86_64.image.length).Valid)
    (run : Steps base es s t) :
    ∀ e ∈ es, inside ⟨base,image.length⟩ e.pc e.width := by
  induction run with
  | nil => simp
  | @next s _ i ins tail site _ _ _ _ ih =>
    intro evt mem
    rcases List.mem_cons.mp mem with rfl | rest
    · have size := HeapAlloc.X86_64.sized site
      exact inside_offset valid size.1 size.2
    exact ih _ rest

def allocEvents (os : OS) (k : Public) :=
  (AllocTrace.trace false os.profile k).map Event.allocate

structure Allocated (c : Call os) (s t : Cpu) : Prop where
  run : Route c s (allocEvents os c.d.key) t
  bound : (allocEvents os c.d.key).length ≤ 1400
  pc : t.rip = HeapAlloc.Registered.returnPC c.d.allocLoad
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  ambient : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s
  regs : ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = s.regs.get r
  memory : bytes t.mem = HeapAlloc.Registered.outputBytes (bytes s.mem) c.d.allocBuffers
  payload : readLE (bytes t.mem) c.d.allocBuffers.payload.toNat 8 = (response c.d.a).payload
  result : Matches (bytes t.mem) c.d.b.ram ((response c.d.a).after c.d.a.readByte)

theorem runAllocator (pc : s.rip = c.d.b.allocator) (live : s.ms = none)
    (code : Code c.d.b s.mem)
    (image : Holds s.mem.read (c.d.b.code os.profile) (text os.profile))
    (args : HeapAlloc.X86_64.buffers c.d.allocLoad.actualEntry (allocInvocation c s) = c.d.allocBuffers)
    (state : Matches (bytes s.mem) c.d.b.ram c.d.a.readByte)
    (rq : HeapAlloc.Registered.requestWord (bytes s.mem) c.d.allocBuffers = requestBytes c.d.a) :
    ∃ t, Allocated c s t := by
  have h := c.data.loaded
  obtain ⟨heap,key,value,result⟩ := allocationInput (d := c.d) h state rq
  have e := allocEntry (c := c) pc live code image args heap
  let a := allocInvocation c s
  let l := c.d.allocLoad
  let m := bytes s.mem
  let b := buffers l.actualEntry a
  obtain ⟨he⟩ := e.heap
  obtain ⟨t,run,ret,_,stack,ms,saved,mem⟩ :=
    (HeapAlloc.X86_64.simulation e).exec (route_valid he).1 (s := s) ⟨rfl,rfl⟩
  change Steps l.actualEntry (record false b (route m b)) s t at run
  have v : (Region.mk l.actualEntry HeapAlloc.X86_64.image.length).Valid :=
    e.leases.valid _ (by simp [buffers,l])
  obtain ⟨scope,length⟩ := AllocTrace.scope (rv := false) he e.leases (allocScope v run)
  have eq : record false b (route m b) = AllocTrace.trace false os.profile c.d.key := by
    unfold b a l
    rw [args]
    exact AllocTrace.actual _ (d := c.d) h state rq
  have pc' := ret.trans (HeapAlloc.X86_64.continuation e)
  have path : Route c s ((record false b (route m b)).map Event.allocate) t :=
    .allocate (a := a) rfl e (by rw [← h.allocatorPC];exact run)
      (by rw [← h.allocatorPC];exact scope) pc'
  change bytes t.mem = HeapAlloc.Registered.outputBytes m b at mem
  rw [show b = c.d.allocBuffers from args] at mem
  refine ⟨t,?_,?_,pc',ms,stack,allocAmbient run e.image e.leases scope,saved,mem,?_,?_⟩
  · unfold allocEvents;rw [← eq];exact path
  · unfold allocEvents;rw [← eq,List.length_map];exact length
  · rw [mem];exact value
  · rw [mem];exact result


end Quic.HistoryReserve.X86_64
