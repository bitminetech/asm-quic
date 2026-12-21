import Proofs.QuicFramesOutX86AckFlags
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

theorem Opened.ackData {i : Nat} (e : Loaded l a) (h : Opened a s i) :
    AckFields a.b (s.mem.readSize .q) :=
  h.2.ackFields e.geometry e.fields (fun v fit => Quic.TPWrite.X86_64.read_word _ _ fit) (fun v fit => Quic.TPWrite.X86_64.read_word _ _ fit)

def loadCountLog (b : Buffers) : List Event :=
  [⟨b.entry+87,4,[(.read,b.sprec+40,8)]⟩]

theorem loadCountScope (e : Loaded l a) : Scoped os.profile a.b (loadCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 87)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+40,8)) (show reads os.profile a.b (a.b.sprec+40) 8 from .inl (g.spaceRead (i := 40) (by decide))))) ?_
  exact .empty

theorem loadCount (e : Loaded l a) (h : Opened a s 87) :
    ∃ t, Path engine os.profile a.b (loadCountLog a.b) s t ∧
      Opened a t 91 ∧ CountReg t a.b.ackCount.toBitVec := by
  have g := e.geometry
  have value := (h.ackData e).count
  have act := h.1
  let t := inst87 s
  have r := at_inst87 e act.frame act.live act.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.r14+40,8)]⟩] s t at r
  rw [act.pc,act.sprec] at r
  have pc : t.rip = a.b.entry+91 := by
    change s.rip+4 = _
    rw [act.pc,BitVec.add_assoc];rfl
  refine ⟨t,r,⟨⟨act.frame,pc,act.sp,act.arena,act.sprec,act.space,act.connection,act.cursor,act.limit,act.live,act.direction,act.ambient⟩,h.2⟩,?_⟩
  change s.mem.readSize .q (s.regs.r14+40) = _
  rw [act.sprec];exact value

def countTestLog (b : Buffers) : List Event :=
  [⟨b.entry+100,3,[]⟩,
   ⟨b.entry+103,6,[]⟩]

theorem countTestScope (e : Loaded l a) : Scoped os.profile a.b (countTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 103)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem countTest (e : Loaded l a) (h : Active a s 100 n)
    (value : CountReg s a.b.ackCount.toBitVec) :
    ∃ t, Path engine os.profile a.b (countTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.ackCount = 0 then 608 else 109) n := by
  have eq : a.b.ackCount.toBitVec = 0 ↔ a.b.ackCount = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  unfold CountReg at value
  let u := inst100 s
  have r0 := at_inst100 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+103 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst103 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (countTestLog a.b) s (inst103 u) := by
    simpa [countTestLog,observe,h.pc,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (a.b.ackCount = 0) := by
    change Cc.e.eval (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags) = _
    rw [logicZero,value];exact decide_eq_decide.mpr eq
  rw [inst103,flag] at path
  by_cases z : a.b.ackCount = 0
  · have target : u.rip+6+499 = a.b.entry+608 := by rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+608) = true := (e.executable _ (e.geometry.site (d := 608) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos z] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+6 = a.b.entry+109 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg z,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
