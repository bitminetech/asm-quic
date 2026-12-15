import Proofs.QuicStreamAckedX86First
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)
def Fixed (a : Invocation os) (s : Cpu) : Prop :=
  ambient s = ambient a.initial ∧ s.regs.r14 = a.initial.regs.r14 ∧ s.regs.r15 = a.initial.regs.r15

structure Boot (a : Invocation os) (s : Cpu) : Prop where
  pc : s.rip = addr (buffers a).entry 10
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a)
  state : s.regs.rdi = (buffers a).state
  arg : s.regs.rsi = (buffers a).request
  fixed : Fixed a s
  spills : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem boot (e : Loaded l a) (targets : Targets (buffers a)) :
    ∃ s, Steps (buffers a).entry (firstTrace (buffers a)) a.initial s ∧ Boot a s := by
  obtain ⟨spills,writes⟩ := saved e.geometry a.initial a.initial.mem rfl
  obtain ⟨path,pc,sp,running,mem⟩ := first_run e targets
  rw [← mem] at spills writes
  refine ⟨_,path,pc,running,sp,rfl,rfl,?_,spills,writes⟩
  exact ⟨rfl,rfl,rfl⟩

structure Saved (p : Buffers) (s : Cpu) (v : Address) (m : Mem) : Prop extends Spills p s m where
  offset : m.readSize .q (slot p 24) = v
  state : m.readSize .q (slot p 32) = p.state

theorem save_offset (g : Geometry os.profile p) {m : Mem} (h : Spills p s m) (v : Address) :
    Saved p s v ((m.writeSize .q (slot p 32) p.state).writeSize .q (slot p 24) v) := by
  let mid := m.writeSize .q (slot p 32) p.state
  constructor
  · constructor
    · exact (stack_keep g mid 64 24 (by decide) (by decide) (by decide) v).trans
        ((stack_keep g m 64 32 (by decide) (by decide) (by decide) p.state).trans h.savedrbx)
    · exact (stack_keep g mid 56 24 (by decide) (by decide) (by decide) v).trans
        ((stack_keep g m 56 32 (by decide) (by decide) (by decide) p.state).trans h.savedrbp)
    · exact (stack_keep g mid 48 24 (by decide) (by decide) (by decide) v).trans
        ((stack_keep g m 48 32 (by decide) (by decide) (by decide) p.state).trans h.savedr12)
    · exact (stack_keep g mid 40 24 (by decide) (by decide) (by decide) v).trans
        ((stack_keep g m 40 32 (by decide) (by decide) (by decide) p.state).trans h.savedr13)
    · exact (stack_keep g mid 72 24 (by decide) (by decide) (by decide) v).trans
        ((stack_keep g m 72 32 (by decide) (by decide) (by decide) p.state).trans h.link)
  · exact stack_written g mid 24 (by decide) v
  · exact (stack_keep g mid 32 24 (by decide) (by decide) (by decide) v).trans
      (stack_written g m 32 (by decide) p.state)

end Quic.StreamAcked.X86_64
