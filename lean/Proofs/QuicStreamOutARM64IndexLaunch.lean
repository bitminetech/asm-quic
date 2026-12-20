import Proofs.QuicStreamOutIndexReplay
import Proofs.QuicStreamOutARM64IndexSetup

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}

structure LiveIndex (a : Invocation os) (t : Arm64.State) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.child .index
  returning : reg t 30 = resume a.b .lookup
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (indexSlots a)
  sp : t.sp = childSP os.profile a.b
  arena : reg t 27 = a.b.arena
  packet : reg t 23 = a.b.packet
  stream : reg t 20 = a.b.stream
  connection : reg t 19 = a.b.connection
  cursor : reg t 21 = a.b.cursor
  limit : reg t 22 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  report : reg t 28 = a.b.report
  space : reg t 26 = a.b.request+16
  table : reg t 0 = tablePtr a.b
  input : reg t 1 = indexInput os.profile a.b
  output : reg t 2 = indexOutput os.profile a.b
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

theorem enterIndex (e : Loaded l a) (h : BeforeIndex a s) :
    ∃ t, Path engine os.profile a.b [callEvent a.b .lookup] s t ∧ LiveIndex a t := by
  have path := invokePath .lookup e h.frame h.pc h.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  exact ⟨_,path,h.frame,rfl,rfl,h.bank,h.sp.trans top.symm,h.arena,h.packet,h.stream,h.connection,
    h.cursor,h.limit,h.report,h.space,h.table,h.input,h.output,h.live,h.vectors,h.platform⟩

def indexEntryLog (p : Profile) (a : Invocation os) : List Event :=
  firstEvent a.b :: (indexPrefix p a.b ++ [callEvent a.b .lookup])

theorem launchIndex (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((indexEntryLog os.profile a).map Observation.step) a.initial t ∧
      LiveIndex a t := by
  obtain ⟨u,head,h⟩ := indexSetup e c
  obtain ⟨t,call,live⟩ := enterIndex e h
  refine ⟨t,?_,live⟩
  rw [indexEntryLog,List.map_cons,List.map_append]
  exact .append head (.block call (callScope e .lookup))

end Quic.StreamOut.ARM64
