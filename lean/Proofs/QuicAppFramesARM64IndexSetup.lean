import Proofs.QuicAppFramesARM64IndexSites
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


variable {x : Slot} {m : Bytes} {n : Nat}

def indexSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+776,4,[]⟩,
   ⟨b.entry+780,4,[(.write,cell p b 160,8)]⟩,
   ⟨b.entry+784,4,[]⟩,
   ⟨b.entry+788,4,[]⟩,
   ⟨b.entry+792,4,[]⟩]

theorem setupLookup (e : Loaded l a) (x : Slot) (h : Active a s 776 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (value : reg s 24 = BitVec.ofNat 64 x.index.toNat) :
    ∃ t, Path engine os.profile a.b (indexSetupLog os.profile a.b) s t ∧
      BeforeLookup a m n x t ∧ Scoped os.profile a.b (indexSetupLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry+776 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst776 s
  have r0 := at_inst776 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+776,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+780 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst780 u1
  have loc : u1.sp+160 = cell os.profile a.b 160 := by
    change s.sp+160 = _
    rw [h.sp];rfl
  have r1 := at_inst780 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+780,4,[(.write,u1.sp+160,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 x.index.toNat) wr
    (by rw [← loc,← value];rfl)
  have pushed := bank.push (i := 160) (w := BitVec.ofNat 64 x.index.toNat) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry+784 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst784 u2
  have r2 := at_inst784 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+784,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry+788 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst788 u3
  have r3 := at_inst788 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+788,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry+792 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst792 u4
  have r4 := at_inst792 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+792,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry+796 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have active : Active a u5 796 n :=
    ⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩
  have table : reg u5 0 = tablePtr a.b := by
    change reg s 27+928 = _
    rw [h.arena];rfl
  have inp : reg u5 1 = indexInput os.profile a.b := by
    change s.sp+160 = _
    rw [h.sp];cases os <;> rfl
  have out : reg u5 2 = indexOutput os.profile a.b := by
    change s.sp+168 = _
    rw [h.sp];cases os <;> rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),⟨active,?_,table,inp,out⟩,?_⟩
  · unfold lookupSlots
    rw [show indexOffset os.profile = 160 by cases os <;> rfl]
    exact pushed
  refine Scoped.cons (g.observed (d := 776)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 780)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 784)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 788)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 792)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.AppFrames.ARM64
