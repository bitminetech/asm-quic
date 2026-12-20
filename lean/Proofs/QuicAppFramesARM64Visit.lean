import Proofs.QuicAppFramesARM64VisitSites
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

open Arm64

open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes} {n : Nat} {next id : Address}

def visitLog (p : Profile) (b : Buffers) (x : Slot) : List Event :=
  [⟨b.entry+800,4,[(.read,cell p b 168,8)]⟩,
   ⟨b.entry+804,4,[]⟩,
   ⟨b.entry+808,4,[(.read,b.stream x.index+24,8)]⟩,
   ⟨b.entry+812,4,[(.read,b.stream x.index+32,8)]⟩,
   ⟨b.entry+816,4,[]⟩,
   ⟨b.entry+820,4,[]⟩]

theorem visit (e : Loaded l a) (hx : x ∈ a.b.slots)
    (h : Active a s 800 n)
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((168,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a))
    (link : wordAt m (a.b.stream x.index + 24) = next)
    (field : wordAt m (a.b.stream x.index + 32) = id) :
    ∃ t, Path engine os.profile a.b (visitLog os.profile a.b x) s t ∧
      Active a t (if id = 0xffffffffffffffff then 768 else 824) n ∧
      Installed os.profile a.b m (bytes t.mem) (dataSlots a) ∧
      reg t 24 = next ∧ reg t 0 = a.b.stream x.index ∧
      Scoped os.profile a.b (visitLog os.profile a.b x) := by
  have g := e.geometry
  have hit : (168,BitVec.ofNat 64 (a.b.streamOffset x.index)) ∈
      (168,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a := List.mem_cons_self
  have scope : Scoped os.profile a.b (visitLog os.profile a.b x) := by
    refine Scoped.cons (g.observed (d := 800)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 168,8)) (bank.cellRead g hit))) ?_
    refine Scoped.cons (g.observed (d := 804)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 808)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.stream x.index+24,8)) (show reads os.profile a.b _ 8 from .inl (g.streamRead hx (i := 24) (by decide))))) ?_
    refine Scoped.cons (g.observed (d := 812)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.stream x.index+32,8)) (show reads os.profile a.b _ 8 from .inl (g.streamRead hx (i := 32) (by decide))))) ?_
    refine Scoped.cons (g.observed (d := 816)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 820)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  have load24 : wordAt (bytes s.mem) (a.b.stream x.index+24) = next :=
    (sameWord g.state (g.streamRead hx (i := 24) (by decide)) (fun _ => bank.state g)).trans link
  have load32 : wordAt (bytes s.mem) (a.b.stream x.index+32) = id :=
    (sameWord g.state (g.streamRead hx (i := 32) (by decide)) (fun _ => bank.state g)).trans field
  have loc : s.sp+168 = cell os.profile a.b 168 := by rw [h.sp];rfl
  have value : s.mem.read64 (s.sp+168) = BitVec.ofNat 64 (a.b.streamOffset x.index) := by
    rw [loc,Quic.TPWrite.ARM64.read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have p0 : s.pc = a.b.entry + 800 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst800 s
  have r0 := at_inst800 (s := s) e h.frame h.live p0 al
    (h.frame.read e _ _ (by rw [loc];exact bank.cellRead g hit))
  change Path engine os.profile a.b [⟨a.b.entry+800,4,[(.read,s.sp+168,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry + 804 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst804 u1
  have r1 := at_inst804 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+804,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 808 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have ptr : reg u2 0 = a.b.stream x.index := by
    change reg s 27 + s.mem.read64 (s.sp+168) = _
    rw [h.arena,value];rfl
  have ptr24 : reg u2 0 = a.b.stream x.index := ptr
  have read24 : u2.mem.read64 (reg u2 0+24) = next := by
    rw [ptr24,Quic.TPWrite.ARM64.read_word _ (a.b.stream x.index+24) (subvalid g.state (g.streamRead hx (i := 24) (by decide)))]
    exact load24
  let u3 := inst808 u2
  have r2 := at_inst808 (s := u2) e h.frame h.live p2
    (Framed.read (s := u2) e h.frame _ _ (by rw [ptr24];exact .inl (g.streamRead hx (i := 24) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+808,4,[(.read,reg u2 0+24,8)]⟩] u2 u3 at r2
  rw [ptr24] at r2
  have p3 : u3.pc = a.b.entry + 812 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have ptr32 : reg u3 0 = a.b.stream x.index := ptr
  have read32 : u3.mem.read64 (reg u3 0+32) = id := by
    rw [ptr32,Quic.TPWrite.ARM64.read_word _ (a.b.stream x.index+32) (subvalid g.state (g.streamRead hx (i := 32) (by decide)))]
    exact load32
  let u4 := inst812 u3
  have r3 := at_inst812 (s := u3) e h.frame h.live p3
    (Framed.read (s := u3) e h.frame _ _ (by rw [ptr32];exact .inl (g.streamRead hx (i := 32) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+812,4,[(.read,reg u3 0+32,8)]⟩] u3 u4 at r3
  rw [ptr32] at r3
  have p4 : u4.pc = a.b.entry + 816 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst816 u4
  have r4 := at_inst816 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+816,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry + 820 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst820 u5
  have r5 := at_inst820 (s := u5) e h.frame h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+820,4,[]⟩] u5 u6 at r5
  have path : Path engine os.profile a.b (visitLog os.profile a.b x) s (inst820 u5) :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  have branch : ConditionHolds .EQ u5.pstate = decide (id = 0xffffffffffffffff) := by
    change ConditionHolds .EQ (AddWithCarry64 (u3.mem.read64 (reg u3 0+32)) 1 false).2 = _
    rw [read32,pendingTest];rfl
  rw [inst820,branch] at path
  by_cases chosen : id = 0xffffffffffffffff
  · have target : u5.pc+(-52) = a.b.entry+768 := by
      rw [p5];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.tail,read24,ptr,scope⟩
  · have target : u5.pc+4 = a.b.entry+824 := by rw [p5,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank.tail,read24,ptr,scope⟩

end Quic.AppFrames.ARM64
