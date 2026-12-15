import Proofs.QuicHistoryReserveReady
import Proofs.QuicHeapFreeRISCV64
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

variable {base want order : Nat}

def releaseBuffers (c : Call) (s : RAMMachine) : HeapFree.Registered.Buffers :=
  ⟨c.g.d.freeLoad.actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,c.g.d.b.extent⟩

noncomputable def freeEvents (k : Public) (base want order : Nat) :=
  (FreeTrace.trace HeapFree.RISCV64.traceFor
    (k.free (k.b.freeArgs .linuxRV) base want order)).map Event.release

structure Released (c : Call)
    (ok : selection c.g.d.l.resources = some (want,order,base)) (s t : RAMMachine) : Prop where
  run : Route c s (freeEvents c.g.d.key base want order) t
  bound : (freeEvents c.g.d.key base want order).length ≤ 2400
  pc : t.regs.get? .PC = some (HeapFree.Registered.returnPC c.g.d.freeLoad)
  frame : ProtectedFrame (protectedBytes c.g) s t
  outside : ∀ i, ¬ (c.g.d.b.state.toNat ≤ i ∧ i < c.g.d.b.state.toNat + c.g.d.b.extent) →
    mappedBytesView c.g.physical t i = mappedBytesView c.g.physical s i
  result : Matches (mappedBytesView c.g.physical t) c.g.d.b.ram (replacement c.g.d.l ok).bytes

theorem runRelease (pc : s.regs.get? .PC = some c.g.d.b.release) (st : stable c.g s)
    (x10 : s.regs.get? .x10 = some c.g.d.freeBuffers.state)
    (x11 : s.regs.get? .x11 = some c.g.d.freeBuffers.offset)
    (x2 : s.regs.get? .x2 = some c.g.d.freeBuffers.stack)
    (x1 : s.regs.get? .x1 = some (HeapFree.Registered.returnPC c.g.d.freeLoad))
    (args : releaseBuffers c s = c.g.d.freeBuffers)
    (ok : selection c.g.d.l.resources = some (want,order,base))
    (state : Matches (mappedBytesView c.g.physical s) c.g.d.b.ram (acquired c.g.d.a c.g.d.l.cap base want))
    (rq : HeapFree.Registered.offsetWord (mappedBytesView c.g.physical s) c.g.d.freeBuffers = payload c.g.d.a.historyBlock) :
    ∃ t, Released c ok s t := by
  have h := c.loaded.entry.loaded
  obtain ⟨heap,valid,key,result,other⟩ := releaseReady (d := c.g.d) h ok state rq args
  let a : HeapFree.RISCV64.Invocation := freeInvocation c s heap
  have e : HeapFree.RISCV64.LoadedEntry c.g.d.freeLoad a :=
    freeEntry (c := c) pc st x10 x11 x2 x1 heap valid
  let es := HeapFree.RISCV64.traceFor (m := mappedBytesView c.g.physical s) (releaseBuffers c s) heap
  have eq : es.map Event.release = freeEvents c.g.d.key base want order :=
    congrArg (List.map Event.release) (FreeTrace.actual HeapFree.RISCV64.traceFor
      HeapFree.RISCV64.traceFor_eq valid key)
  have run : ∃ t, HeapFree.RISCV64.Steps c.g.d.freeLoad.actualEntry es s t ∧
      HeapFree.RISCV64.Scoped (releaseBuffers c s) es ∧ es.length ≤ 2400 ∧
      mappedBytesView c.g.physical t = HeapFree.Registered.outputBytes (mappedBytesView c.g.physical s) (releaseBuffers c s) heap ∧
      t.regs.get? .PC = some (HeapFree.Registered.returnPC c.g.d.freeLoad) ∧
      ProtectedFrame (protectedBytes c.g) s t := by
    obtain ⟨t,f⟩ := HeapFree.RISCV64.witness e
    exact ⟨t,f.run.2.1,f.scope,f.bound,f.bytes,f.abi.1,f.abi.2.2⟩
  obtain ⟨t,steps,scope,length,mem,ret,frame⟩ := run
  have path : Route c s (es.map Event.release) t :=
    .release (a := a) rfl rfl e (by rw [← h.releasePC];exact steps)
      (by rw [← h.releasePC];exact scope) ret
  refine ⟨t,?_,?_,ret,frame,?_,?_⟩
  · rw [← eq];exact path
  · rw [← eq,List.length_map];exact length
  · rw [mem];exact other
  · rw [mem];exact result

end Quic.HistoryReserve.RVBody
