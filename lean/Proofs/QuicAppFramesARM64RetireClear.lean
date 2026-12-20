import Proofs.QuicAppFramesClear
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64RetireClearSites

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

variable {flags : UInt64} {m : Bytes} {n : Nat}


def retireClearLog (b : Buffers) : List Event :=
  [⟨b.entry+408,4,[]⟩,⟨b.entry+412,4,[(.write,b.connection+224,8)]⟩]

theorem clearRetire (e : Loaded l a) (h : Active a s 408 n) (pre : Prepared a m s .retire) :
    ∃ t, Path engine os.profile a.b (retireClearLog a.b) s t ∧
      Active a t 416 n ∧ Prepared a (retireClear a.b m) t .retire ∧
      Scoped os.profile a.b (retireClearLog a.b) := by
  have g := e.geometry
  have wr := retireWrite os.profile a.b
  have hit := g.connectionRead (i := 224) (by decide)
  have p0 : s.pc = a.b.entry+408 := h.pc
  let u := inst408 s
  have r0 := at_inst408 e h.frame h.live p0
  have p1 : u.pc = a.b.entry+412 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let t := inst412 u
  have r1 := at_inst412 (s := u) e h.frame h.live p1
    (h.frame.write e _ _ (by rw [show reg u 19 = a.b.connection from h.connection];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+412,4,[(.write,reg s 19+224,8)]⟩] u t at r1
  rw [h.connection] at r1
  have pc : t.pc = a.b.entry+416 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨f,mem⟩ := store_at e h.frame (t := t) (w := 0xffffffffffffffff) wr (by rw [← h.connection];rfl)
  refine ⟨t,r0.append r1,⟨f,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,
    ⟨pre.1.writeState g hit mem,pre.2⟩,?_⟩
  refine Scoped.cons (g.observed (d := 408) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.cons (g.observed (d := 412) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,a.b.connection+224,8)) wr)) .empty

end Quic.AppFrames.ARM64
