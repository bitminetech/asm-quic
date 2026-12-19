import Proofs.QuicTPReadARM64Prologue
import Proofs.QuicTPReadLoop

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

structure LoopAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address)
    (wire : Wire) (q : Pending) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 off
  sp : s.sp = a.b.fp os.profile
  conn : reg s 19 = a.b.connection
  cursor : reg s 21 = cur
  stop : reg s 22 = a.b.stop
  seen : reg s 23 = mask q.seen
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  mem : LoopMemory os.profile a.b (bytes a.initial.mem) (bytes s.mem) cur wire q
    (saved a.initial)

theorem loopStart (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
    LoopAt a t 92 a.b.start (incomingWire a.b (bytes a.initial.mem)) {} := by
  obtain ⟨t,r,f,words,sp,pc,conn,cur,stop,seen,live,ambient⟩ := prologue e c
  refine ⟨t,r,f,live,pc,sp,conn,cur,stop,seen,ambient,LoopMemory.start e.geometry ?_⟩
  rw [show stageOffset os.profile = 160 by cases os <;> rfl]
  exact words

end Quic.TPRead.ARM64
