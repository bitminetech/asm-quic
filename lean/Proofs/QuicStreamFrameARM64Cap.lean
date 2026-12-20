import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64AfterPut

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

def capLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+132,4,[]⟩,
   ⟨b.entry+136,4,[(.write,Field.cap p b,8)]⟩]

theorem capScope (e : Loaded l a) : Scoped os.profile a.b (capLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.cap os.profile a.b,8)) (show writes os.profile a.b (Field.cap os.profile a.b) 8
        from Field.capWrite g))) ?_
  exact .empty

theorem setCap (e : Loaded l a) (fit : representable a.b.q)
    (h : Active a s 132) :
    ∃ t, Path engine os.profile a.b (capLog os.profile a.b) s t ∧
      Active a t 140 ∧ Staged a fit .streamID t := by
  have g := e.geometry
  have cap : s.sp = Field.cap os.profile a.b := by
    rw [h.sp,Field.cap,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl]
    simp
  let u := inst132 s
  let t := inst136 u
  have r0 := at_inst132 e h.frame h.live h.pc
  have pc1 : u.pc = a.b.entry+136 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have al : u.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change s.sp.toNat % 16 = 0
    rw [h.sp];exact g.fp_aligned
  have r1 := at_inst136 (s := u) e h.frame h.live pc1 al (h.frame.write e _ _ (by
    change writes os.profile a.b s.sp 8
    rw [cap]; exact Field.capWrite g))
  have path : Path engine os.profile a.b (capLog os.profile a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+136,4,[(.write,s.sp,8)]⟩] u t at r1
    rw [cap] at r1
    exact r0.append r1
  have pc : t.pc = a.b.entry+140 := by
    change u.pc+4 = _
    rw [pc1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := 8) (Field.capWrite g)
    (by rw [← cap];rfl)
  have bank := h.bank.setCapacity g (savedOutside a.initial os) mem
  exact ⟨t,path,⟨frame,pc,bank.tail,h.sp,h.arena,h.stream,h.request,h.packet,h.output,
    h.report,h.live,h.vectors,h.platform⟩,bank,by simp⟩

end Quic.StreamFrame.ARM64
