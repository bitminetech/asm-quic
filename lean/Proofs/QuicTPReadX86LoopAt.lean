import Proofs.QuicTPReadX86Prologue
import Proofs.QuicTPReadLoop

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

structure LoopAt (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address)
    (wire : Wire) (q : Pending) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + BitVec.ofNat 64 off
  sp : s.regs.rsp = a.b.fp os.profile
  conn : s.regs.rbx = a.b.connection
  cursor : s.regs.r12 = cur
  stop : s.regs.r13 = a.b.stop
  stage : s.regs.rbp = a.b.stage os.profile
  df : s.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  mem : LoopMemory os.profile a.b (bytes a.initial.mem) (bytes s.mem) cur wire q
    ((0,mask q.seen) :: saved a.initial)

theorem loopStart (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
    LoopAt a t 108 a.b.start (incomingWire a.b (bytes a.initial.mem)) {} := by
  obtain ⟨t,r,f,words,sp,pc,conn,cur,stop,stage,live,df,ambient⟩ := prologue e c
  refine ⟨t,r,f,live,pc,sp,conn,cur,stop,stage,df,ambient,LoopMemory.start e.geometry ?_⟩
  rw [show stageOffset os.profile = 96 by cases os <;> rfl]
  exact words

end Quic.TPRead.X86_64
