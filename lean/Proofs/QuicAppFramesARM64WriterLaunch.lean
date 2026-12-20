import Proofs.QuicAppFramesARM64Staging
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


variable {m : Bytes} {job : Stream} {next : Address} {layout : WriterMap os.profile}

theorem enterWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (h : BeforeWriter a m q job next s) :
    let t := invoke a.b .stream s
    Path engine os.profile a.b [callEvent a.b .stream] s t ∧
      AtWriter a m q job (dataSlots a) t := by
  intro t
  have act := h.active
  have path := invokePath .stream e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  exact ⟨path,act.frame,h.bank,rfl,act.live,act.sp.trans top.symm,rfl,
    h.arena,h.request,h.packet,h.output,h.report⟩

end Quic.AppFrames.ARM64
