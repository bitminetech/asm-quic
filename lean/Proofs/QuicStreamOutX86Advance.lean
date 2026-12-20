import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86TestAdvance

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def advanceCursorLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1278,3,[]⟩,
   ⟨b.entry+1281,5,[(.read,localPtr p b 64,8)]⟩]

theorem advanceCursorScope (e : Loaded l a) : Scoped os.profile a.b (advanceCursorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1278)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1281)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 64,8)) (g.reportRead (d := 64) (by decide)))) ?_
  exact .empty


theorem advanceCursor (e : Loaded l a) (h : Active a s 1278 q.wire.length)
    (amount : s.regs.rdx = BitVec.ofNat 64 ans.report.2)
    (count : wordAt (bytes s.mem) (localPtr os.profile a.b 64) = BitVec.ofNat 64 ans.report.1) :
    ∃ t, Path engine os.profile a.b (advanceCursorLog os.profile a.b) s t ∧
      Active a t 1286 (afterFrame a.b q job ans).wire.length ∧
      bytes t.mem = bytes s.mem ∧ t.regs.rax = BitVec.ofNat 64 ans.report.1 := by
  have p0 : s.rip = a.b.entry+1278 := h.pc
  let u := inst1278 s
  have r0 := at_inst1278 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1281 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc : u.regs.rsp+64 = localPtr os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];cases os <;> rfl
  have read : u.mem.readSize .q (u.regs.rsp+64) = BitVec.ofNat 64 ans.report.1 := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (e.geometry.reportValid (d := 64) (by decide))]
    exact count
  have r1 := at_inst1281 (s := u) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u.rip,5,[(.read,u.regs.rsp+64,8)]⟩] u (inst1281 u) at r1
  rw [p1,loc] at r1
  have pc : u.rip+5 = a.b.entry+1286 := by rw [p1,BitVec.add_assoc];rfl
  have cursor : s.regs.r12+s.regs.rdx = a.b.atByte (afterFrame a.b q job ans).wire.length := by
    rw [h.cursor,amount,frameCursor]
  exact ⟨_,r0.append r1,⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,read⟩

end Quic.StreamOut.X86_64
