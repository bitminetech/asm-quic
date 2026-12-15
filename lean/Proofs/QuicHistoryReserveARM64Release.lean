import Proofs.QuicHistoryReserveReady
import Proofs.QuicHeapFreeARM64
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

variable {base want order : Nat}
open Quic.StreamDropRx.ARM64 (MemoryFrame)

def releaseBuffers (c : Call os) (s : State) : HeapFree.Registered.Buffers :=
  ⟨c.d.freeLoad.actualEntry, reg s 0, reg s 1, s.sp, reg s 30, c.d.b.extent⟩

noncomputable def freeEvents (os : OS) (k : Public) (base want order : Nat) :=
  (FreeTrace.trace HeapFree.ARM64.traceFor
    (k.free (k.b.freeArgs os.profile) base want order)).map Event.release

structure Released (c : Call os)
    (ok : selection c.d.l.resources = some (want,order,base)) (s t : State) : Prop where
  run : Route c s (freeEvents os c.d.key base want order) t
  bound : (freeEvents os c.d.key base want order).length ≤ 2400
  pc : t.pc = HeapFree.Registered.returnPC c.d.freeLoad
  live : t.status = .Running
  sp : t.sp = s.sp
  vec : t.vregs = s.vregs
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r
  frame : MemoryFrame c.d.b.ram.Contains s.mem t.mem
  outside : ∀ i, ¬ (c.d.b.state.toNat ≤ i ∧ i < c.d.b.state.toNat + c.d.b.extent) →
    bytes t.mem i = bytes s.mem i
  result : Matches (bytes t.mem) c.d.b.ram (replacement c.d.l ok).bytes

theorem runRelease (pc : s.pc = c.d.b.release)
    (live : s.status = .Running) (permission : Permission c.d.b s.mem)
    (image : Holds s.mem.read8 (c.d.b.code os.profile) (text os.profile))
    (args : releaseBuffers c s = c.d.freeBuffers)
    (ok : selection c.d.l.resources = some (want,order,base))
    (state : Matches (bytes s.mem) c.d.b.ram (acquired c.d.a c.d.l.cap base want))
    (rq : HeapFree.Registered.offsetWord (bytes s.mem) c.d.freeBuffers = payload c.d.a.historyBlock) :
    ∃ t, Released c ok s t := by
  have h := c.data.loaded
  obtain ⟨heap,valid,key,result,other⟩ := releaseReady (d := c.d) h ok state rq args
  let a : HeapFree.ARM64.Invocation := ⟨s,c.d.b.extent,heap⟩
  have e : HeapFree.ARM64.LoadedEntry c.d.freeLoad a :=
    freeEntry (c := c) (a := a) rfl pc live permission image args valid
  let es := HeapFree.ARM64.traceFor (m := bytes s.mem) (releaseBuffers c s) heap
  have eq : es.map Event.release = freeEvents os c.d.key base want order :=
    congrArg (List.map Event.release) (FreeTrace.actual HeapFree.ARM64.traceFor
      HeapFree.ARM64.traceFor_eq valid key)
  have run : ∃ t, HeapFree.ARM64.Steps c.d.freeLoad.actualEntry es s t ∧
      HeapFree.ARM64.Scoped (releaseBuffers c s) es ∧ es.length ≤ 2400 ∧
      bytes t.mem = HeapFree.Registered.outputBytes (bytes s.mem) (releaseBuffers c s) heap ∧
      t.pc = HeapFree.Registered.returnPC c.d.freeLoad ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧ t.vregs = s.vregs := by
    cases os
    · obtain ⟨t,f⟩ := HeapFree.ARM64.witness (os := .linux) e
      exact ⟨t,f.run.1,f.scope,f.bound,f.bytes,f.abi⟩
    · obtain ⟨t,f⟩ := HeapFree.ARM64.witness (os := .windows) e
      exact ⟨t,f.run.1,f.scope,f.bound,f.bytes,f.abi⟩
    · obtain ⟨t,f⟩ := HeapFree.ARM64.witness (os := .macos) e
      exact ⟨t,f.run.1,f.scope,f.bound,f.bytes,f.abi⟩
  obtain ⟨t,steps,scope,length,mem,ret,sp,live',regs,ambient⟩ := run
  have frame := Quic.StreamDropRx.ARM64.callee_memory
    (p := releaseBuffers c s) steps e.image e.leases scope
  change MemoryFrame (releaseBuffers c s).stateRegion.Contains s.mem t.mem at frame
  rw [args] at frame
  have path : Route c s (es.map Event.release) t :=
    .release (a := a) rfl e (by rw [← h.releasePC];exact steps)
      (by rw [← h.releasePC];exact scope) ret
  refine ⟨t,?_,?_,ret,live',sp,ambient,regs,frame,?_,?_⟩
  · rw [← eq];exact path
  · rw [← eq,List.length_map];exact length
  · rw [mem];exact other
  · rw [mem];exact result


end Quic.HistoryReserve.ARM64
