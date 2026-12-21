import Proofs.QuicOnAckX86Setup
import Proofs.QuicOnAckX86RestoreFrame
import Proofs.QuicOnAckX86TimerSites

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

structure Ending (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + 927
  sp : s.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)

def successLog (b : Buffers) : List Event :=
  [⟨b.entry+927,2,[]⟩]

theorem successScope (e : Loaded l a) : Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 927)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def endLog (os : OS) (b : Buffers) := successLog b ++ restoreLog os.profile b

theorem finish (e : Loaded l a) (h : Ending a s) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((endLog os a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ bytes t.mem = bytes s.mem := by
  let u := inst927 s
  have path : Path engine os.profile a.b (successLog a.b) s u := by
    have z := at_inst927 e h.frame h.live h.pc
    change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u at z
    rw [h.pc] at z
    exact z
  have pc : u.rip = a.b.entry + 929 := by
    change s.rip+2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have ready : Ready a u := ⟨h.frame,h.live,pc,h.sp,h.ambient,h.bank⟩
  have status : u.regs.rax = 0 := rfl
  obtain ⟨t,route,done,zero,same⟩ := epilogue e ready c status
  unfold endLog
  rw [List.map_append]
  exact ⟨t,.append (.block path (successScope e)) route,done,zero,by rw [same];rfl⟩

end Quic.OnAck.X86_64
