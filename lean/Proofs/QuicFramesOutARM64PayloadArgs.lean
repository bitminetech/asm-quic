import Proofs.QuicFramesOutARM64PayloadSites
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


structure PayloadArgs (a : Invocation os) (s : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 816 (sizeCursor a.b q)
  dst : reg s 0 = (a.b.atByte (payloadStart a.b q))
  src : reg s 1 = (sourceAt a.b q)
  count : reg s 2 = (sendWord a.b q)
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (headerState a.b q)

def payloadArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+796,4,[(.read,b.sprec+368,8)]⟩,
   ⟨b.entry+800,4,[]⟩,
   ⟨b.entry+804,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+808,4,[]⟩,
   ⟨b.entry+812,4,[]⟩]

theorem payloadArgsScope (e : Loaded l a) : Scoped os.profile a.b (payloadArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 796)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+368,8)) (show reads os.profile a.b (a.b.sprec+368) 8 from .inl (g.spaceRead (i := 368) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 800)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,16)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 808)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 812)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem payloadArgs (e : Loaded l a) (before : BeforePayload a s q) :
    ∃ t, Path engine os.profile a.b (payloadArgsLog os.profile a.b) s t ∧ PayloadArgs a t q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have hit0 : (80,q.sent.toBitVec) ∈ cryptoSlots a q := .tail _ (.head _)
  have hit1 : (88,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have data := view.cryptoWords g e.fields (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit) bank (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)
  have loc0 : s.sp+80 = cell os.profile a.b 80 := by rw [h.sp];rfl
  have load0 : s.mem.read64 (s.sp+80) = q.sent.toBitVec := by
    rw [loc0,read_word _ _ (bank.cellValid g hit0)]
    exact bank.value _ _ hit0
  have loc1 : s.sp+88 = cell os.profile a.b 88 := by rw [h.sp];rfl
  have load1 : s.mem.read64 (s.sp+80+8) = sendWord a.b q := by
    rw [BitVec.add_assoc,show (80:Address)+8 = 88 from rfl,loc1,read_word _ _ (bank.cellValid g hit1)]
    exact bank.value _ _ hit1
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have lo : s.mem.canRead (s.sp+80) 8 = true := by
    rw [loc0];exact h.frame.read e _ _ (bank.cellRead g hit0)
  have hi : s.mem.canRead (s.sp+80+8) 8 = true := by
    rw [BitVec.add_assoc,show (80:Address)+8 = 88 from rfl,loc1];exact h.frame.read e _ _ (bank.cellRead g hit1)
  have p0 : s.pc = a.b.entry+796 := h.pc
  let u1 := inst796 s
  have r0 := at_inst796 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by rw [h.sprec];exact .inl (g.spaceRead (i := 368) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+796,4,[(.read,reg s 26+368,8)]⟩] s u1 at r0
  rw [h.sprec] at r0
  have p1 : u1.pc = a.b.entry+800 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst800 u1
  have r1 := at_inst800 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+800,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+804 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst804 u2
  have r2 := at_inst804 (s := u2) e h.frame h.live p2 al lo hi
  change Path engine os.profile a.b [⟨a.b.entry+804,4,[(.read,s.sp+80,16)]⟩] u2 u3 at r2
  rw [loc0] at r2
  have p3 : u3.pc = a.b.entry+808 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst808 u3
  have r3 := at_inst808 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+808,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+812 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst812 u4
  have r4 := at_inst812 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+812,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+816 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨h.frame,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,before.dst,?_,load1,m,bank,view⟩
  change reg s 27+s.mem.read64 (reg s 26+368)+s.mem.read64 (s.sp+80) = _
  rw [h.sprec,h.arena,data.offset,load0]
  rfl

end Quic.FramesOut.ARM64
