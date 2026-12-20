import Proofs.QuicAppFramesX86RoomDone

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu} {n : Nat}

def flagRetireLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+288,7,[(.read,b.connection+224,8)]⟩,
   ⟨b.entry+295,5,[(.write,cell p b 64,8)]⟩,
   ⟨b.entry+300,4,[]⟩,
   ⟨b.entry+304,6,[]⟩]

theorem flagRetireScope (e : Loaded l a) : Scoped os.profile a.b (flagRetireLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 288)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+224,8)) (show reads os.profile a.b (a.b.connection+224) 8 from .inl (g.connectionRead (i := 224) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 295)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (g.cellWrite (i := 64) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagRetire (e : Loaded l a) (h : Active a s 288 n) {flags : Address}
    {m : Bytes} (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (data : s.mem.readSize .q (a.b.connection+224) = flags) :
    ∃ t, Path engine os.profile a.b (flagRetireLog os.profile a.b) s t ∧
      Installed os.profile a.b m (bytes t.mem) ((64,flags)::controlSlots a) ∧
      Active a t (if flags = 0xffffffffffffffff then 485 else 310) n := by
  have p0 : s.rip = a.b.entry + 288 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+224) = flags := by
    rw [h.connection]; exact data
  let u1 := inst288 s
  have r0 := at_inst288 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+224,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 295 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst295 u1
  have r1 := at_inst295 (s := u1) e h.frame h.live p1
  have loc : u1.regs.rsp+64 = cell os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+64,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  have g := e.geometry
  obtain ⟨f2,mem⟩ := store_at e (s := u1) h.frame (t := u2) (w := flags)
    (g.cellWrite (i := 64) (by cases os <;> decide)) (by rw [← loc,← value];rfl)
  have pushed := bank.push (i := 64) (w := flags) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p2 : u2.rip = a.b.entry + 300 := by
    change u1.rip + 5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst300 u2
  have r2 := at_inst300 (s := u2) e f2 h.live p2
  have p3 : u3.rip = a.b.entry + 304 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst304 (s := u3) e f2 h.live p3
  have path : Path engine os.profile a.b (flagRetireLog os.profile a.b) s (inst304 u3) := by
    simpa [flagRetireLog,observe,p2,p3] using r0.append (r1.append (r2.append r3))
  have branch : Cc.e.eval u3.flags = decide (flags = 0xffffffffffffffff) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+224)) 18446744073709551615 s.flags) = _
    rw [cmpEq,value]
  rw [inst304,branch] at path
  by_cases chosen : flags = 0xffffffffffffffff
  · have target : u3.rip+6+175 = a.b.entry+485 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+485) = true :=
      (e.executable _ (e.geometry.site (d := 485) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,pushed,⟨f2,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+310 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,pushed,⟨f2,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.AppFrames.X86_64
