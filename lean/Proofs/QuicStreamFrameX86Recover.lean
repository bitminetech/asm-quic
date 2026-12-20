import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86MarkBack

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

variable {fit : representable a.b.q} {t : Cpu}

def recoverLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+467,5,[(.read,localPtr p b 40,8)]⟩,
   ⟨b.entry+472,5,[(.read,localPtr p b 120,8)]⟩,
   ⟨b.entry+477,2,[]⟩]

theorem recoverScope (e : Loaded l a) : Scoped os.profile a.b (recoverLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 467)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 40,8)) (show reads os.profile a.b (localPtr os.profile a.b 40) 8 from
        .inr (.inr (.inr (.inr (g.localInside (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 120,8)) (show reads os.profile a.b (localPtr os.profile a.b 120) 8 from
        .inr (.inr (.inr (.inr (g.localInside (by decide) (by decide)))))))) ?_
  exact Scoped.cons (g.observed (d := 477) (by rw [size os];decide) (by decide) noAccess) .empty

theorem recoverCounts (e : Loaded l a) (w : AfterMark a fit s) :
    ∃ t, Path engine os.profile a.b (recoverLog os.profile a.b) s t ∧ ToReport a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have loc0 : s.regs.rsp+40 = localPtr os.profile a.b 40 := by rw [h.sp];exact localCell 40
  have loc1 : s.regs.rsp+120 = localPtr os.profile a.b 120 := by rw [h.sp];exact localCell 120
  let u := inst467 s
  let v := inst472 u
  have p1 : u.rip = a.b.entry+472 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : v.rip = a.b.entry+477 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r0 := at_inst467 e h.frame h.live h.pc
  have r1 := at_inst472 (s := u) e h.frame h.live p1
  have r2 := at_inst477 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (recoverLog os.profile a.b) s (inst477 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,h.pc] at r0
    change Path engine os.profile a.b [⟨a.b.entry+467,5,[(.read,s.regs.rsp+40,8)]⟩] s u at r0
    rw [loc0] at r0
    simp [observe,Ea.addr,Ea.offset,Regs.get,p1] at r1
    change Path engine os.profile a.b [⟨a.b.entry+472,5,[(.read,s.regs.rsp+120,8)]⟩] u v at r1
    rw [loc1] at r1
    simpa [recoverLog,observe,p2] using r0.append (r1.append r2)
  have dest : v.rip+2+4 = a.b.entry+483 := by rw [p2];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+483) = true :=
    (e.executable _ (g.site (d := 483) (by rw [size os];decide))).2
  rw [inst477,dest,Cpu.setRipChecked,if_pos canon] at path
  refine ⟨_,path,⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,w.published,w.report,?_,?_⟩
  · change s.mem.readSize .q (s.regs.rsp+40) = _
    rw [loc0,Quic.TPWrite.X86_64.read_word _ _ (g.localValid (by decide) (by decide))]
    exact w.keep.count
  · change s.mem.readSize .q (s.regs.rsp+120) = _
    rw [loc1,Quic.TPWrite.X86_64.read_word _ _ (g.localValid (by decide) (by decide))]
    exact w.keep.total (by cases os <;> rfl)

end Quic.StreamFrame.X86_64
