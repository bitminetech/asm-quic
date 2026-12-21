import Proofs.QuicFrameAckX86Setup
import Proofs.QuicFrameAckX86ResultSites
import Proofs.QuicFrameAckX86RestoreFrame
import Proofs.QuicFrameAckOutput

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 7000000


open Quic.HeapFree.Registered (Event)


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu} {next err : Address}

structure AtResult (a : Invocation os) (s : Cpu) (i : Nat) : Prop where
  frame : Framed a s
  pc : s.rip = a.b.entry + BitVec.ofNat 64 i
  sp : s.regs.rsp = a.b.fp os.profile
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  bank : Saved os.profile a.b (bytes s.mem) (held a)

theorem Active.result {q : Input} {i : Nat}
    (h : Active a q s i) (bank : Saved os.profile a.b (bytes s.mem) (held a)) :
    AtResult a s i :=
  ⟨h.frame,h.pc,h.sp,h.live,h.ambient,bank⟩

theorem AtResult.kept {i : Nat} (h : AtResult a s i)
    (e : Loaded l a) {t : Quic.HeapAlloc.Bytes}
    (out : t = finishBytes a.b (bytes s.mem) next err) :
    Saved os.profile a.b t (saved a.initial) := by
  refine finishSaved h.bank.tail.tail.tail e.geometry ?_ out
  intro j w mem
  have fs : Registered.frame os.profile = 216 := by cases os <;> rfl
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rw [fs];omega

def resultLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+754,8,[(.read,cell os.profile b 144,8)]⟩,
   ⟨b.entry+762,3,[(.write,b.result,8)]⟩,
   ⟨b.entry+765,4,[(.write,b.result+8,8)]⟩,
   ⟨b.entry+769,2,[]⟩]

theorem resultScope (e : Loaded l a) : Scoped os.profile a.b (resultLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 754) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,cell os.profile a.b 144,8)) (show reads os.profile a.b (cell os.profile a.b 144) 8 from
      .inr (.inr (.inr (.inr (g.frameRead (d := 144) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 762) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,a.b.result,8)) g.outputWrite)) ?_
  refine Scoped.cons (g.observed (d := 765) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,a.b.result+8,8)) g.outputWriteHigh)) ?_
  refine Scoped.cons (g.observed (d := 769) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem publish (e : Loaded l a) (h : AtResult a s 754)
    (lo : s.regs.rax = next) (hi : s.regs.rdx = err)
    (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c (((resultLog os a.b) ++ restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧
      bytes t.mem = finishBytes a.b (bytes s.mem) next err := by
  have g := e.geometry
  have bank := h.bank.value 144 a.b.result (by simp [held])
  have loc : s.regs.rsp+144 = cell os.profile a.b 144 :=
    congrArg (fun w : Address => w+144) h.sp
  have r0 := at_inst754 e h.frame h.live h.pc
  let u1 := inst754 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rsp+144,8)]⟩] s u1 at r0
  rw [h.pc,loc] at r0
  have ptr : u1.regs.rcx = a.b.result := by
    change s.mem.readSize .q (s.regs.rsp+144) = _
    rw [loc,read_word _ _ (g.frameFit (d := 144) (by cases os <;> decide))]
    exact bank
  have p1 : u1.rip = a.b.entry+762 := by
    change s.rip+8 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let u2 := inst762 u1
  have r1 := at_inst762 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,3,[(.write,u1.regs.rcx,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  obtain ⟨f2,w1⟩ := store_at (s := u1) (t := u2) (w := next) e h.frame g.outputWrite
    (by rw [← ptr,← lo];rfl)
  have p2 : u2.rip = a.b.entry+765 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst765 u2
  have r2 := at_inst765 (s := u2) e f2 h.live p2
  have ptr2 : u2.regs.rcx = a.b.result := ptr
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.write,u2.regs.rcx+8,8)]⟩] u2 u3 at r2
  rw [p2,ptr2] at r2
  obtain ⟨f3,w2⟩ := store_at (s := u2) (t := u3) (w := err) e f2 g.outputWriteHigh
    (by rw [← ptr2,← hi];rfl)
  have p3 : u3.rip = a.b.entry+769 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst769 u3
  have r3 := at_inst769 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+771 := by
    change u3.rip+2 = _
    rw [p3,BitVec.add_assoc];rfl
  have out : bytes u4.mem = finishBytes a.b (bytes s.mem) next err := by
    rw [w1] at w2;exact w2
  have ready : Ready a u4 := ⟨f3,h.live,p4,h.sp,h.ambient,h.kept e out⟩
  have path : Path engine os.profile a.b (resultLog os a.b) s u4 :=
    r0.append (r1.append (r2.append r3))
  obtain ⟨t,tail,restored,status,same⟩ := epilogue e ready c (status := 0) rfl
  rw [List.map_append]
  exact ⟨t,(Route.block path (resultScope e)).append tail,restored,status,by rw [same];exact out⟩

end Quic.FrameAck.X86_64
