import Proofs.QuicPacketBuildARM64ZeroSites
import Proofs.QuicPacketBuildSelection

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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
def zeroSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+76,4,[(.read,cell p b 152,8)]⟩,
   ⟨b.entry+80,4,[]⟩,
   ⟨b.entry+84,4,[]⟩,
   ⟨b.entry+88,4,[]⟩,
   ⟨b.entry+92,4,[]⟩,
   ⟨b.entry+96,4,[(.write,cell p b 160,8)]⟩,
   ⟨b.entry+100,4,[]⟩]

theorem zeroSetupScope (e : Loaded l a) : Scoped os.profile a.b (zeroSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (g.slotRead (i := 152) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 160,8)) (g.cellWrite (i := 160) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def zeroSlots (a : Invocation os) :=
  (160,(160 : Address)) :: dataSlots a

theorem zeroSetup (e : Loaded l a) (h : Active a s 76 (BitVec.ofNat 64 a.b.start))
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((152,a.b.selection.offset)::dataSlots a)) :
    ∃ t, Path engine os.profile a.b (zeroSetupLog os.profile a.b) s t ∧
      Active a t 104 (BitVec.ofNat 64 a.b.start) ∧
      Installed os.profile a.b m (bytes t.mem) (zeroSlots a) ∧
      reg t 0 = a.b.packet ∧ reg t 1 = cell os.profile a.b 160 ∧
      reg t 26 = a.b.sprec := by
  have g := e.geometry
  have fit := bank.cellValid g List.mem_cons_self
  have got := bank.value _ _ List.mem_cons_self
  have loc : s.sp+152 = cell os.profile a.b 152 := by rw [h.sp];rfl
  have value : s.mem.read64 (s.sp+152) = a.b.selection.offset := by
    rw [loc,Quic.TPWrite.ARM64.read_word _ _ fit];exact got
  have cnt : s.sp+160 = cell os.profile a.b 160 := by rw [h.sp];rfl
  have wr := g.cellWrite (i := 160) (by cases os <;> decide)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have p0 : s.pc = a.b.entry+76 := h.pc
  let u1 := inst76 s
  have r0 := at_inst76 (s := s) e h.frame h.live p0 al (h.frame.read e _ _ (by rw [loc];exact bank.cellRead g List.mem_cons_self))
  change Path engine os.profile a.b [⟨a.b.entry+76,4,[(.read,s.sp+152,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+80 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst80 u1
  have r1 := at_inst80 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+80,4,[]⟩] u1 u2 at r1
  have ptr : reg u2 0 = a.b.sprec := by
    change reg s 19 + s.mem.read64 (s.sp+152) = _
    rw [value,h.connection];exact g.selection.2
  have p2 : u2.pc = a.b.entry+84 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst84 u2
  have r2 := at_inst84 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+84,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+88 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst88 u3
  have r3 := at_inst88 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+88,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+92 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst92 u4
  have r4 := at_inst92 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+92,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+96 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst96 u5
  have r5 := at_inst96 (s := u5) e h.frame h.live p5 al (h.frame.write e _ _ (by change writes _ _ (s.sp+160) 8;rw [cnt];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+96,4,[(.write,s.sp+160,8)]⟩] u5 u6 at r5
  rw [cnt] at r5
  obtain ⟨frame,bytesEq⟩ := store_at e (s := u5) h.frame (t := u6) (w := 160) wr
    (by rw [← cnt];rfl)
  have pushed := bank.drop.push (i := 160) (w := 160) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) bytesEq
  have p6 : u6.pc = a.b.entry+100 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst100 u6
  have r6 := at_inst100 (s := u6) e frame h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+100,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+104 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨frame,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,
    pushed,h.packet,cnt,ptr⟩

end Quic.PacketBuild.ARM64
