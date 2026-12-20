import Proofs.QuicAppFramesX86VisitSites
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
variable {x : Slot} {m : Bytes} {n : Nat} {next id : Address}

def visitLog (p : Profile) (b : Buffers) (x : Slot) : List Event :=
  [⟨b.entry+909,5,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+914,4,[]⟩,
   ⟨b.entry+918,4,[(.read,b.stream x.index+24,8)]⟩,
   ⟨b.entry+922,5,[(.write,cell p b 64,8)]⟩,
   ⟨b.entry+927,5,[(.read,b.stream x.index+32,8)]⟩,
   ⟨b.entry+932,2,[]⟩]

theorem visit (e : Loaded l a) (hx : x ∈ a.b.slots)
    (h : Active a s 909 n)
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((88,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a))
    (link : wordAt m (a.b.stream x.index + 24) = next)
    (field : wordAt m (a.b.stream x.index + 32) = id) :
    ∃ t, Path engine os.profile a.b (visitLog os.profile a.b x) s t ∧
      Active a t (if id = 0xffffffffffffffff then 867 else 934) n ∧
      Installed os.profile a.b m (bytes t.mem) ((64,next) :: dataSlots a) ∧
      t.regs.rax = a.b.stream x.index ∧
      Scoped os.profile a.b (visitLog os.profile a.b x) := by
  have g := e.geometry
  have hit : (88,BitVec.ofNat 64 (a.b.streamOffset x.index)) ∈
      (88,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a := List.mem_cons_self
  have scope : Scoped os.profile a.b (visitLog os.profile a.b x) := by
    refine Scoped.cons (g.observed (d := 909)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 88,8)) (bank.cellRead g hit))) ?_
    refine Scoped.cons (g.observed (d := 914)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 918)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.stream x.index+24,8)) (show reads os.profile a.b _ 8 from .inl (g.streamRead hx (i := 24) (by decide))))) ?_
    refine Scoped.cons (g.observed (d := 922)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 64,8)) (g.cellWrite (i := 64) (by cases os <;> decide)))) ?_
    refine Scoped.cons (g.observed (d := 927)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.stream x.index+32,8)) (show reads os.profile a.b _ 8 from .inl (g.streamRead hx (i := 32) (by decide))))) ?_
    refine Scoped.cons (g.observed (d := 932)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  have load24 : wordAt (bytes s.mem) (a.b.stream x.index+24) = next :=
    (sameWord g.state (g.streamRead hx (i := 24) (by decide)) (fun _ => bank.state g)).trans link
  have load32 : wordAt (bytes s.mem) (a.b.stream x.index+32) = id :=
    (sameWord g.state (g.streamRead hx (i := 32) (by decide)) (fun _ => bank.state g)).trans field
  have loc : s.regs.rsp+88 = cell os.profile a.b 88 := by rw [h.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+88) = BitVec.ofNat 64 (a.b.streamOffset x.index) := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have p0 : s.rip = a.b.entry + 909 := h.pc
  let u1 := inst909 s
  have r0 := at_inst909 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+88,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry + 914 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst914 u1
  have r1 := at_inst914 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 918 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have ptr : u2.regs.rax = a.b.stream x.index := by
    change s.regs.r15 + s.mem.readSize .q (s.regs.rsp+88) = _
    rw [h.arena,value];rfl
  have ptr24 : u2.regs.rax = a.b.stream x.index := ptr
  have read24 : u2.mem.readSize .q (u2.regs.rax+24) = next := by
    rw [ptr24,Quic.TPWrite.X86_64.read_word _ (a.b.stream x.index+24) (subvalid g.state (g.streamRead hx (i := 24) (by decide)))]
    exact load24
  let u3 := inst918 u2
  have r2 := at_inst918 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.rax+24,8)]⟩] u2 u3 at r2
  rw [p2,ptr24] at r2
  have p3 : u3.rip = a.b.entry + 922 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have local64 : u3.regs.rsp+64 = cell os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];rfl
  let u4 := inst922 u3
  have r3 := at_inst922 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,u3.regs.rsp+64,8)]⟩] u3 u4 at r3
  rw [p3,local64] at r3
  obtain ⟨f4,mem⟩ := store_at e (s := u3) h.frame (t := u4) (w := next)
    (g.cellWrite (i := 64) (by cases os <;> decide)) (by rw [← local64,← read24];rfl)
  have pushed := bank.tail.push (i := 64) (w := next) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p4 : u4.rip = a.b.entry + 927 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  have ptr32 : u4.regs.rax = a.b.stream x.index := ptr
  have read32 : u4.mem.readSize .q (u4.regs.rax+32) = id := by
    rw [ptr32,Quic.TPWrite.X86_64.read_word _ (a.b.stream x.index+32) (subvalid g.state (g.streamRead hx (i := 32) (by decide)))]
    exact (sameWord g.state (g.streamRead hx (i := 32) (by decide)) (fun _ => pushed.state g)).trans field
  let u5 := inst927 u4
  have r4 := at_inst927 (s := u4) e f4 h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.read,u4.regs.rax+32,8)]⟩] u4 u5 at r4
  rw [p4,ptr32] at r4
  have p5 : u5.rip = a.b.entry + 932 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst932 u5
  have r5 := at_inst932 (s := u5) e f4 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,2,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have path : Path engine os.profile a.b (visitLog os.profile a.b x) s (inst932 u5) :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  have branch : Cc.e.eval u5.flags = decide (id = 0xffffffffffffffff) := by
    change Cc.e.eval (Flags.sub .q (u4.mem.readSize .q (u4.regs.rax+32)) 18446744073709551615 u4.flags) = _
    rw [cmpEq,read32]
  rw [inst932,branch] at path
  by_cases chosen : id = 0xffffffffffffffff
  · have target : u5.rip+2+(-67) = a.b.entry+867 := by
      rw [p5];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+867) = true :=
      (e.executable _ (g.site (d := 867) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,⟨f4,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,ptr,scope⟩
  · have target : u5.rip+2 = a.b.entry+934 := by rw [p5,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,⟨f4,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,ptr,scope⟩

end Quic.AppFrames.X86_64
