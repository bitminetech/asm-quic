import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64TestAdvance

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


variable {tag : Address} {ans : StreamFrame.Result}

def advanceCursorLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1148,4,[]⟩]

theorem advanceCursorScope (e : Loaded l a) : Scoped os.profile a.b (advanceCursorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem advanceCursor (e : Loaded l a) (h : Active a s 1148 q.wire.length)
    (amount : reg s 1 = BitVec.ofNat 64 ans.report.2)
    (count : reg s 0 = BitVec.ofNat 64 ans.report.1)
    (selWord : reg s 24 = sel.word) :
    ∃ t, Path engine os.profile a.b (advanceCursorLog os.profile a.b) s t ∧
      Active a t 1152 (afterFrame a.b q job ans).wire.length ∧
      bytes t.mem = bytes s.mem ∧ reg t 24 = sel.word ∧ reg t 0 = BitVec.ofNat 64 ans.report.1 := by
  have p0 : s.pc = a.b.entry+1148 := h.pc
  have path := at_inst1148 e h.frame h.live p0
  have pc : s.pc+4 = a.b.entry+1152 := by rw [p0,BitVec.add_assoc];rfl
  have cursor : reg s 21+reg s 1 = a.b.atByte (afterFrame a.b q job ans).wire.length := by
    rw [h.cursor,amount,frameCursor]
  exact ⟨_,path,⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,selWord,count⟩

end Quic.StreamOut.ARM64
