import Proofs.QuicAppFramesARM64WriterBack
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


open Quic.StreamFree.Registered (wordAt)
variable {next : Address} {i d : Nat}

def writerResumeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+880,4,[(.read,cell p b 40,8)]⟩,
   ⟨b.entry+884,4,[]⟩,
   ⟨b.entry+888,4,[]⟩]

theorem writerResume (e : Loaded l a) (h : Active a s 880 i)
    (bank : Installed os.profile a.b (bytes s.mem) (bytes s.mem) (dataSlots a))
    (amt : wordAt (bytes s.mem) (cell os.profile a.b 40) = BitVec.ofNat 64 d)
    (link : reg s 24 = next) :
    ∃ t, Path engine os.profile a.b (writerResumeLog os.profile a.b) s t ∧
      AtIndex a t (bytes s.mem) (i+d) next ∧ Scoped os.profile a.b (writerResumeLog os.profile a.b) := by
  have g := e.geometry
  have hit : inside (a.b.scratch os.profile) (cell os.profile a.b 40) 8 :=
    g.frameWord (off := 40) (by cases os <;> decide) (by decide)
  have rd : reads os.profile a.b (cell os.profile a.b 40) 8 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) hit)))
  have plus : a.b.atByte i + BitVec.ofNat 64 d = a.b.atByte (i+d) := atByte_add _ _ _
  have loc : s.sp+40 = cell os.profile a.b 40 := by rw [h.sp];rfl
  have load : s.mem.read64 (s.sp+40) = BitVec.ofNat 64 d := by
    rw [loc,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.scratch hit)]
    exact amt
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst880 s
  have r0 := at_inst880 e h.frame h.live h.pc al (h.frame.read e _ _ (by rw [loc];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+880,4,[(.read,s.sp+40,8)]⟩] s u at r0
  rw [loc] at r0
  have pc : s.pc = a.b.entry+880 := h.pc
  have pc1 : u.pc = a.b.entry+884 := by
    change s.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  let v := inst884 u
  have r1 := at_inst884 (s := u) e h.frame h.live pc1
  have pc2 : v.pc = a.b.entry+888 := by
    change u.pc+4 = _
    rw [pc1,BitVec.add_assoc];rfl
  have r2 := at_inst888 (s := v) e h.frame h.live pc2
  have dest : (inst888 v).pc = a.b.entry+768 := by
    change v.pc+(-120) = _
    rw [pc2,BitVec.add_assoc];rfl
  have cursor : reg (inst888 v) 21 = a.b.atByte (i+d) := by
    change reg s 21 + s.mem.read64 (s.sp+40) = _
    rw [h.cursor,load,plus]
  refine ⟨inst888 v,r0.append (r1.append r2),⟨⟨h.frame,dest,h.sp,h.arena,h.packet,h.connection,cursor,h.limit,
    h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,link⟩,?_⟩
  refine Scoped.cons (g.observed (d := 880) (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 40,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 884) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 888) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.AppFrames.ARM64
