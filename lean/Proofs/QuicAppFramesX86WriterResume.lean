import Proofs.QuicAppFramesX86WriterBack
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {next : Address} {i d : Nat}

def writerResumeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1013,5,[(.read,cell p b 48,8)]⟩,
   ⟨b.entry+1018,5,[]⟩]

theorem writerResume (e : Loaded l a) (h : Active a s 1013 i)
    (bank : Installed os.profile a.b (bytes s.mem) (bytes s.mem) ((64,next)::dataSlots a))
    (amt : wordAt (bytes s.mem) (cell os.profile a.b 48) = BitVec.ofNat 64 d) :
    ∃ t, Path engine os.profile a.b (writerResumeLog os.profile a.b) s t ∧
      AtIndex a t (bytes s.mem) (i+d) next ∧ Scoped os.profile a.b (writerResumeLog os.profile a.b) := by
  have g := e.geometry
  have hit : inside (a.b.scratch os.profile) (cell os.profile a.b 48) 8 :=
    g.frameWord (off := 48) (by cases os <;> decide) (by decide)
  have rd : reads os.profile a.b (cell os.profile a.b 48) 8 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) hit)))
  have plus : a.b.atByte i + BitVec.ofNat 64 d = a.b.atByte (i+d) := atByte_add _ _ _
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by rw [h.sp];rfl
  have load : s.mem.readSize .q (s.regs.rsp+48) = BitVec.ofNat 64 d := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.scratch hit)]
    exact amt
  let u := inst1013 s
  have r0 := at_inst1013 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+48,8)]⟩] s u at r0
  have pc : s.rip = a.b.entry+1013 := h.pc
  rw [pc,loc] at r0
  have pc1 : u.rip = a.b.entry+1018 := by
    change s.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have path := at_inst1018 (s := u) e h.frame h.live pc1
  change Path engine os.profile a.b [⟨u.rip,5,[]⟩] u (inst1018 u) at path
  have dest : u.rip+5+(-156) = a.b.entry+867 := by rw [pc1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+867) = true :=
    (e.executable _ (g.site (d := 867) (by rw [size os];decide))).2
  rw [pc1,inst1018,dest,Cpu.setRipChecked,if_pos canon] at path
  have cursor : u.regs.r12 = a.b.atByte (i+d) := by
    change s.regs.r12 + s.mem.readSize .q (s.regs.rsp+48) = _
    rw [h.cursor,load,plus]
  refine ⟨_,r0.append path,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,cursor,h.limit,h.live,h.direction,h.ambient⟩,bank⟩,?_⟩
  refine Scoped.cons (g.observed (d := 1013) (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 48,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 1018) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.AppFrames.X86_64
