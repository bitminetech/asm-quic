import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86PutArgs

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

def idDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+141,2,[]⟩,
   ⟨b.entry+143,6,[]⟩]

theorem idDoneScope (e : Loaded l a) : Scoped os.profile a.b (idDoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 141)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 143)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem idDone (e : Loaded l a) {fit : representable a.b.q} (res : PutResult a fit .streamID s) :
    ∃ t, Path engine os.profile a.b (idDoneLog a.b) s t ∧
      Active a t 149 ∧ Staged a fit .streamOffset t := by
  have h : Active a s 141 := res.active
  let u := inst141 s
  have r0 := at_inst141 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+143 := by
    change s.rip+2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst143 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (idDoneLog a.b) s (inst143 u) := by
    have p0 : s.rip = a.b.entry+141 := h.pc
    simpa [idDoneLog,observe,p0,p1] using r0.append r1
  have zero : Cc.ne.eval u.flags = false := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [res.zero];rfl
  have pc : u.rip+6 = a.b.entry+149 := by rw [p1,BitVec.add_assoc];rfl
  rw [inst143,if_neg (by rw [zero];decide)] at path
  exact ⟨_,path,⟨h.frame,pc,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.direction,h.ambient⟩,res.slots,fun _ => res.current⟩

def offsetDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+165,2,[]⟩,
   ⟨b.entry+167,6,[]⟩]

theorem offsetDoneScope (e : Loaded l a) : Scoped os.profile a.b (offsetDoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 165)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 167)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsetDone (e : Loaded l a) {fit : representable a.b.q} (res : PutResult a fit .streamOffset s) :
    ∃ t, Path engine os.profile a.b (offsetDoneLog a.b) s t ∧
      Active a t 173 ∧ Encoded os.profile a.b fit .streamID (bytes t.mem) ∧
      Encoded os.profile a.b fit .streamOffset (bytes t.mem) := by
  have h : Active a s 165 := res.active
  let u := inst165 s
  have r0 := at_inst165 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+167 := by
    change s.rip+2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst167 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (offsetDoneLog a.b) s (inst167 u) := by
    have p0 : s.rip = a.b.entry+165 := h.pc
    simpa [offsetDoneLog,observe,p0,p1] using r0.append r1
  have zero : Cc.ne.eval u.flags = false := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [res.zero];rfl
  have pc : u.rip+6 = a.b.entry+173 := by rw [p1,BitVec.add_assoc];rfl
  rw [inst167,if_neg (by rw [zero];decide)] at path
  exact ⟨_,path,⟨h.frame,pc,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.direction,h.ambient⟩,res.prior rfl,res.current⟩

end Quic.StreamFrame.X86_64
