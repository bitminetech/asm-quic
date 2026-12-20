import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64PutArgs

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

def idDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+156,4,[]⟩]

theorem idDoneScope (e : Loaded l a) : Scoped os.profile a.b (idDoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem idDone (e : Loaded l a) {fit : representable a.b.q} (res : PutResult a fit .streamID s) :
    ∃ t, Path engine os.profile a.b (idDoneLog a.b) s t ∧
      Active a t 160 ∧ Staged a fit .streamOffset t := by
  have h : Active a s 156 := res.active
  have path := at_inst156 e h.frame h.live h.pc
  have zero : reg s 0 = 0 := res.zero
  have pc : s.pc+4 = a.b.entry+160 := by rw [h.pc,BitVec.add_assoc];rfl
  rw [inst156,if_neg (not_not_intro zero)] at path
  exact ⟨_,path,⟨h.frame,pc,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.vectors,h.platform⟩,res.slots,fun _ => res.current⟩

def offsetDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+176,4,[]⟩]

theorem offsetDoneScope (e : Loaded l a) : Scoped os.profile a.b (offsetDoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 176)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsetDone (e : Loaded l a) {fit : representable a.b.q} (res : PutResult a fit .streamOffset s) :
    ∃ t, Path engine os.profile a.b (offsetDoneLog a.b) s t ∧
      Active a t 180 ∧ Encoded os.profile a.b fit .streamID (bytes t.mem) ∧
      Encoded os.profile a.b fit .streamOffset (bytes t.mem) := by
  have h : Active a s 176 := res.active
  have path := at_inst176 e h.frame h.live h.pc
  have zero : reg s 0 = 0 := res.zero
  have pc : s.pc+4 = a.b.entry+180 := by rw [h.pc,BitVec.add_assoc];rfl
  rw [inst176,if_neg (not_not_intro zero)] at path
  exact ⟨_,path,⟨h.frame,pc,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.vectors,h.platform⟩,res.prior rfl,res.current⟩

end Quic.StreamFrame.ARM64
