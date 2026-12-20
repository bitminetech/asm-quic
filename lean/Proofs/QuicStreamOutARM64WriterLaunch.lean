import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Staging

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {layout : WriterMap os.profile} {tag : Address}

theorem enterWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (h : BeforeWriter a m q job sel tag s) :
    let t := invoke a.b .data s
    Path engine os.profile a.b [callEvent a.b .data] s t ∧
      AtWriter a m q job (stagedSlots a tag) t := by
  intro t
  have act := h.active
  have path := invokePath .data e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  exact ⟨path,act.frame,h.bank,rfl,act.live,act.sp.trans top.symm,rfl,
    h.arena,h.stream,h.request,h.packet,h.output,h.report⟩

def setupWriterLog (p : Profile) (b : Buffers) : List Event :=
  stageStreamLog p b ++
  stageConnectionLog p b ++
  stageCapacityLog p b ++
  stageArgumentsLog p b ++ [callEvent b .data]

theorem prepareWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (src : Selected a m q job sel s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ tag v, let t := invoke a.b .data v
             BeforeWriter a m q job sel tag v ∧
             AtWriter a m q job (stagedSlots a tag) t ∧
             Path engine os.profile a.b (setupWriterLog os.profile a.b) s t ∧
             Scoped os.profile a.b (setupWriterLog os.profile a.b) := by
  obtain ⟨tag,u1,r1,h1,hf1⟩ := stageStream e src data
  obtain ⟨u2,r2,h2,hf2⟩ := stageConnection e h1 data
  obtain ⟨u3,r3,h3,hf3⟩ := stageCapacity e h2 data
  obtain ⟨v,r4,h4,hf4⟩ := stageArguments e h3 data
  obtain ⟨r5,h5⟩ := enterWriter e z h4
  exact ⟨tag,v,h4,h5,(((r1.append r2).append r3).append r4).append r5,
    (((hf1.append hf2).append hf3).append hf4).append (callScope e .data)⟩

end Quic.StreamOut.ARM64
