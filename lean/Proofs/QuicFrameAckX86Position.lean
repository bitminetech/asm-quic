import Proofs.QuicFrameAckX86Truncated
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86ResultSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def positionLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+734,3,[]⟩,
   ⟨b.entry+737,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+745,2,[]⟩]

theorem positionScope (e : Loaded l a) : Scoped os.profile a.b (positionLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 734)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 737)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 745)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {s : Cpu}

theorem returnPosition (e : Loaded l a) (h : AtResult a s 734) {next err : Address}
    (cur : s.regs.rbp = a.b.packet+next)
    (code : s.regs.rdx = err) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((positionLog os a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next err := by
  have g := e.geometry
  have p0 := h.pc
  have pkt : wordAt (bytes s.mem) (cell os.profile a.b 152) = a.b.packet :=
    h.bank.value _ _ (by simp [held])
  have r0 := at_inst734 (s := s) e h.frame h.live p0
  let u1 := inst734 s
  have p1 : u1.rip = a.b.entry+737 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have loc : u1.regs.rsp+152 = cell os.profile a.b 152 := congrArg (fun y : Address => y+152) h.sp
  have value : u1.mem.readSize .q (u1.regs.rsp+152) = a.b.packet := by
    rw [loc,read_word _ _ (g.frameFit (d := 152) (by cases os <;> decide))]
    exact pkt
  have r1 := at_inst737 (s := u1) e h.frame h.live p1
  let u2 := inst737 u1
  have p2 : u2.rip = a.b.entry+745 := by
    change u1.rip+8 = _
    rw [p1,BitVec.add_assoc];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,8,[(.read,u1.regs.rsp+152,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  have r2 := at_inst745 (s := u2) e h.frame h.live p2
  have canon : canonical (a.b.entry+754) = true :=
    (e.executable _ (g.site (d := 754) (by rw [size os];decide))).2
  have tgt : u2.rip+2+7 = a.b.entry+754 := by
    rw [p2];simp only [BitVec.add_assoc];rfl
  unfold inst745 at r2
  erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
  let u3 := {u2 with rip := a.b.entry+754}
  have p3 : u3.rip = a.b.entry+754 := rfl
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have ready : AtResult a u3 754 := ⟨h.frame,p3,h.sp,h.live,h.ambient,h.bank⟩
  have low : u3.regs.rax = next := by
    change s.regs.rbp - u1.mem.readSize .q (u1.regs.rsp+152) = _
    rw [cur,value,BitVec.add_comm,BitVec.add_sub_cancel]
  obtain ⟨t,tail,abi,status,out⟩ := publish e ready low (err := err) code c
  have path : Path engine os.profile a.b (positionLog os a.b) s u3 := r0.append (r1.append (r2))
  rw [List.map_append]
  exact ⟨t,(Route.block path (positionScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.X86_64
