import Proofs.QuicStreamFrameGateInput
import Proofs.QuicStreamFrameARM64Invoke

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}

structure LiveGate (a : Invocation os) (t : Arm64.State) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.child .admission
  returning : reg t 30 = resume a.b .gate
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    ((112,1)::saved a.initial)
  sp : t.sp = childSP os.profile a.b
  arena : reg t 27 = a.b.arena
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  output : reg t 21 = a.b.output
  report : reg t 25 = a.b.report
  connection : reg t 19 = a.b.connection
  space : reg t 26 = a.b.request + 40
  arg0 : reg t 0 = a.b.connection
  arg1 : reg t 1 = a.b.packet + 40
  arg2 : reg t 2 = a.b.request + 40
  arg3 : reg t 3 = localPtr os.profile a.b 112
  arg4 : reg t 4 = localPtr os.profile a.b 120
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

theorem localCell (d : Nat) : cell os.profile a.b d = localPtr os.profile a.b d := by
  rw [cell,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl,Nat.zero_add]

theorem enterGate (e : Loaded l a) (h : BeforeGate a s) :
    ∃ t, Path engine os.profile a.b [callEvent a.b .gate] s t ∧ LiveGate a t := by
  have path := invokePath .gate e h.frame h.pc h.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have needs := h.arg3.trans (localCell 112)
  have out := h.arg4.trans (localCell 120)
  exact ⟨_,path,h.frame,rfl,rfl,h.bank,h.sp.trans top.symm,h.arena,h.stream,h.request,h.packet,
    h.output,h.report,h.connection,h.space,h.arg0,h.arg1,h.arg2,needs,out,h.live,h.vectors,h.platform⟩

def entering (p : Profile) (a : Invocation os) : List Event :=
  firstEvent a.b :: (gatePrefix p a.b ++ [callEvent a.b .gate])

theorem launchGate (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((entering os.profile a).map Observation.step) a.initial t ∧
      LiveGate a t := by
  obtain ⟨u,head,h⟩ := gateSetup e c
  obtain ⟨t,call,live⟩ := enterGate e h
  refine ⟨t,?_,live⟩
  rw [entering,List.map_cons,List.map_append]
  exact .append head (.block call (callScope e .gate))

end Quic.StreamFrame.ARM64
