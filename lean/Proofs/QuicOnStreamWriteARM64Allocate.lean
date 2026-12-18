import Proofs.QuicOnStreamWriteARM64AllocSystem
import Proofs.QuicOnStreamWriteAllocKey
import Proofs.QuicHistoryReserveARM64Allocate

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (outputBytes)

def allocEvents (a : Invocation os) :=
  Quic.HeapAlloc.ARM64.canonicalTrace (allocKey os.profile a.b a.x) (pick a.x)

structure Allocated (a : Invocation os) (s t : State) : Prop where
  witness : allocationWitness a s t (allocEvents a)
  bound : (allocEvents a).length ≤ 1400
  memory : bytes t.mem = outputBytes (bytes s.mem) (a.b.allocBuffers os.profile)
  live : t.status = s.status
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  registers : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r
  system : (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr)
  frame : Quic.StreamDropRx.ARM64.MemoryFrame (Quic.HistoryReserve.ARM64.changed
    (a.b.allocBuffers os.profile)) s.mem t.mem

theorem allocate (e : Loaded load a) (k : AllocReady a s) (nz : a.x.offset ≠ 0) :
    ∃ t, Allocated a s t := by
  have entry := alloc_entry e k nz
  have args := alloc_args e k
  have agree := k.held.view.transfer e.geometry e.input
  obtain ⟨key,which⟩ := agree.allocationKey nz k.amount
  let d := allocInvocation a s
  let l := a.calls.alloc
  let b := Quic.HeapAlloc.ARM64.buffers l.actualEntry d
  let m := bytes s.mem
  have bp : b = a.b.allocBuffers os.profile := args
  have eq : Quic.HeapAlloc.ARM64.buffers a.b.alloc d = a.b.allocBuffers os.profile := by
    rw [e.located.alloc]; exact args
  have grant : Quic.HeapAlloc.ARM64.LoadedEntry (heapLoad os a.calls.alloc) d := by
    cases os <;> exact entry
  obtain ⟨t,ok⟩ := Quic.HeapAlloc.ARM64.realizes_reference entry
  have trace : Quic.HeapAlloc.ARM64.referenceTrace m b = allocEvents a := by
    unfold Quic.HeapAlloc.ARM64.referenceTrace
    rw [bp,key,which]
    rfl
  have frame := Quic.HistoryReserve.ARM64.allocMemory (p := b) ok.run entry.image entry.leases ok.access
  have system := alloc_system (p := b) ok.run entry.image entry.leases ok.access
  have mem : bytes t.mem = outputBytes m b := ok.memory
  rw [bp] at frame mem
  refine ⟨t,⟨⟨d,rfl,eq,grant,?_,ok.pc⟩,?_,mem,ok.live,ok.sp,ok.vectors,ok.registers,system,frame⟩⟩
  · rw [← trace,e.located.alloc]
    exact ok.run
  · rw [← trace]; exact ok.bound

theorem Allocated.path (e : Loaded load a) (k : AllocReady a s) (h : Allocated a s t) :
    Route engine os.profile a.b (children a) [.alloc (allocEvents a)] s t :=
  alloc_route e.geometry (return_sites e.link e.located e.incoming.1).2.1
    (congrArg some k.pc) h.witness

end Quic.OnStreamWrite.ARM64
