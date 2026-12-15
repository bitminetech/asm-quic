import Proofs.QuicHistoryReserveReady
import Proofs.QuicHeapFreeX86
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Grants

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

variable {base want order : Nat}

def releaseBuffers (c : Call os) (s : Cpu) : HeapFree.Registered.Buffers :=
  ⟨c.d.freeLoad.actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,c.d.b.extent⟩

noncomputable def freeEvents (os : OS) (k : Public) (base want order : Nat) :=
  (FreeTrace.trace HeapFree.X86_64.traceFor
    (k.free (k.b.freeArgs os.profile) base want order)).map Event.release

structure Released (c : Call os)
    (ok : selection c.d.l.resources = some (want,order,base)) (s t : Cpu) : Prop where
  run : Route c s (freeEvents os c.d.key base want order) t
  bound : (freeEvents os c.d.key base want order).length ≤ 2400
  pc : t.rip = HeapFree.Registered.returnPC c.d.freeLoad
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  ambient : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s
  regs : ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = s.regs.get r
  outside : ∀ i, ¬ (c.d.b.state.toNat ≤ i ∧ i < c.d.b.state.toNat + c.d.b.extent) →
    bytes t.mem i = bytes s.mem i
  result : Matches (bytes t.mem) c.d.b.ram (replacement c.d.l ok).bytes

theorem runRelease (pc : s.rip = c.d.b.release)
    (live : s.ms = none) (code : Code c.d.b s.mem) (direction : s.flags.df = false)
    (image : Holds s.mem.read (c.d.b.code os.profile) (text os.profile))
    (args : releaseBuffers c s = c.d.freeBuffers)
    (ok : selection c.d.l.resources = some (want,order,base))
    (state : Matches (bytes s.mem) c.d.b.ram (acquired c.d.a c.d.l.cap base want))
    (rq : HeapFree.Registered.offsetWord (bytes s.mem) c.d.freeBuffers = payload c.d.a.historyBlock) :
    ∃ t, Released c ok s t := by
  have h := c.data.loaded
  obtain ⟨heap,valid,key,result,other⟩ := releaseReady (d := c.d) h ok state rq args
  let a : HeapFree.X86_64.Invocation := ⟨s,c.d.b.extent,heap,c.d.loan.readable,c.d.loan.exclusive,c.d.loan.executable⟩
  have e : HeapFree.X86_64.LoadedEntry c.d.freeLoad a :=
    freeEntry (c := c) (a := a) rfl rfl rfl rfl direction pc live code image args valid
  let es := HeapFree.X86_64.traceFor (m := bytes s.mem) (releaseBuffers c s) heap
  have eq : es.map Event.release = freeEvents os c.d.key base want order :=
    congrArg (List.map Event.release) (FreeTrace.actual HeapFree.X86_64.traceFor
      HeapFree.X86_64.traceFor_eq valid key)
  have run : ∃ t, HeapFree.X86_64.Steps c.d.freeLoad.actualEntry es s t ∧
      HeapFree.X86_64.Scoped (releaseBuffers c s) es ∧ es.length ≤ 2400 ∧
      bytes t.mem = HeapFree.Registered.outputBytes (bytes s.mem) (releaseBuffers c s) heap ∧
      t.rip = HeapFree.Registered.returnPC c.d.freeLoad ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      (∀ r, HeapFree.X86_64.preserved r → t.regs.get r = s.regs.get r) ∧
      HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s := by
    cases os
    · obtain ⟨t,f⟩ := HeapFree.X86_64.witness (os := .linux) e
      exact ⟨t,f.run.1,f.scope,f.bound,f.bytes,f.abi⟩
    · obtain ⟨t,f⟩ := HeapFree.X86_64.witness (os := .macos) e
      exact ⟨t,f.run.1,f.scope,f.bound,f.bytes,f.abi⟩
    · obtain ⟨t,f⟩ := HeapFree.X86_64.witness (os := .windows) e
      exact ⟨t,f.run.1,f.scope,f.bound,f.bytes,f.abi⟩
  obtain ⟨t,steps,scope,length,mem,ret,sp,live',regs,ambient⟩ := run
  have path : Route c s (es.map Event.release) t :=
    .release (a := a) rfl e (by rw [← h.releasePC];exact steps)
      (by rw [← h.releasePC];exact scope) ret
  refine ⟨t,?_,?_,ret,live',sp,ambient,regs,?_,?_⟩
  · rw [← eq];exact path
  · rw [← eq,List.length_map];exact length
  · rw [mem];exact other
  · rw [mem];exact result


end Quic.HistoryReserve.X86_64
