import Proofs.QuicStreamTellX86Ready

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

private theorem exitEnv1 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit1 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit1 s).mem = s.mem ∧ (exit1 s).ms = s.ms ∧ (exit1 s).regs.rax = s.regs.rax :=
  ⟨by simp only [Quic.HeapFree.X86_64.ambient,exit1,Flags.add,Flags.fromResult],rfl,rfl,rfl⟩

private theorem exitEnv2 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit2 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit2 s).mem = s.mem ∧ (exit2 s).ms = s.ms ∧ (exit2 s).regs.rax = s.regs.rax :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem exitEnv3 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit3 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit3 s).mem = s.mem ∧ (exit3 s).ms = s.ms ∧ (exit3 s).regs.rax = s.regs.rax :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem exitEnv4 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit4 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit4 s).mem = s.mem ∧ (exit4 s).ms = s.ms ∧ (exit4 s).regs.rax = s.regs.rax :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem exitEnv5 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit5 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit5 s).mem = s.mem ∧ (exit5 s).ms = s.ms ∧ (exit5 s).regs.rax = s.regs.rax :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem exitEnv6 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit6 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit6 s).mem = s.mem ∧ (exit6 s).ms = s.ms ∧ (exit6 s).regs.rax = s.regs.rax :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem exitEnv7 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit7 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit7 s).mem = s.mem ∧ (exit7 s).ms = s.ms ∧ (exit7 s).regs.rax = s.regs.rax :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem exitEnv8 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (exit8 s) = Quic.HeapFree.X86_64.ambient s ∧
    (exit8 s).mem = s.mem ∧ (exit8 s).ms = s.ms ∧ (exit8 s).regs.rax = s.regs.rax :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem epilogue (e : Loaded l a) (h : Ready a s) (c : Children Cpu)
    {status : Address} (result : s.regs.rax = status) :
    ∃ t, Route engine os.profile a.b c ((restoreLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = status ∧ t.mem = s.mem := by
  have g := e.geometry
  have p0 := h.pc
  have sp0 := h.sp
  let u1 := exit1 s
  have info1 := exitEnv1 s
  have m1 : u1.mem = s.mem := info1.2.1
  have live1 : u1.ms = none := info1.2.2.1.trans h.live
  have r0 := atExit1 (s := s) e h.frame h.live p0
  have path0 : Path engine os.profile a.b [⟨a.b.entry+1136,4,[]⟩] s u1 := by
    simpa only [observe,p0] using r0
  have p1 : u1.rip = a.b.entry + 1140 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have f1 : Framed a u1 := h.frame.sameMem rfl
  let u2 := exit2 u1
  have info2 := exitEnv2 u1
  have m2 : u2.mem = s.mem := info2.2.1.trans m1
  have live2 : u2.ms = none := info2.2.2.1.trans live1
  have sp1 : u1.regs.rsp = cell os.profile a.b 104 := by
    change s.regs.rsp + 104 = _
    rw [sp0]
    rfl
  have v1 : u1.mem.readSize .q u1.regs.rsp = a.initial.regs.r15 := by
    rw [sp1,m1,read_word _ _ (g.frameFit (d := 104) (by cases os <;> decide))]
    exact h.bank.value 104 _ (by simp [saved])
  have r1 := atExit2 (s := u1) e f1 live1 p1
  have path1 : Path engine os.profile a.b [⟨a.b.entry+1140,2,[(.read,cell os.profile a.b 104,8)]⟩] u1 u2 := by
    simpa only [observe,p1,sp1] using r1
  have p2 : u2.rip = a.b.entry + 1142 := by
    change u1.rip + 2 = _
    rw [p1,BitVec.add_assoc];rfl
  have f2 : Framed a u2 := f1.sameMem rfl
  let u3 := exit3 u2
  have info3 := exitEnv3 u2
  have m3 : u3.mem = s.mem := info3.2.1.trans m2
  have live3 : u3.ms = none := info3.2.2.1.trans live2
  have sp2 : u2.regs.rsp = cell os.profile a.b 112 := by
    change u1.regs.rsp + 8 = _
    rw [sp1]
    unfold cell;rw [BitVec.add_assoc];rfl
  have v2 : u2.mem.readSize .q u2.regs.rsp = a.initial.regs.r14 := by
    rw [sp2,m2,read_word _ _ (g.frameFit (d := 112) (by cases os <;> decide))]
    exact h.bank.value 112 _ (by simp [saved])
  have r2 := atExit3 (s := u2) e f2 live2 p2
  have path2 : Path engine os.profile a.b [⟨a.b.entry+1142,2,[(.read,cell os.profile a.b 112,8)]⟩] u2 u3 := by
    simpa only [observe,p2,sp2] using r2
  have p3 : u3.rip = a.b.entry + 1144 := by
    change u2.rip + 2 = _
    rw [p2,BitVec.add_assoc];rfl
  have f3 : Framed a u3 := f2.sameMem rfl
  let u4 := exit4 u3
  have info4 := exitEnv4 u3
  have m4 : u4.mem = s.mem := info4.2.1.trans m3
  have live4 : u4.ms = none := info4.2.2.1.trans live3
  have sp3 : u3.regs.rsp = cell os.profile a.b 120 := by
    change u2.regs.rsp + 8 = _
    rw [sp2]
    unfold cell;rw [BitVec.add_assoc];rfl
  have v3 : u3.mem.readSize .q u3.regs.rsp = a.initial.regs.r13 := by
    rw [sp3,m3,read_word _ _ (g.frameFit (d := 120) (by cases os <;> decide))]
    exact h.bank.value 120 _ (by simp [saved])
  have r3 := atExit4 (s := u3) e f3 live3 p3
  have path3 : Path engine os.profile a.b [⟨a.b.entry+1144,2,[(.read,cell os.profile a.b 120,8)]⟩] u3 u4 := by
    simpa only [observe,p3,sp3] using r3
  have p4 : u4.rip = a.b.entry + 1146 := by
    change u3.rip + 2 = _
    rw [p3,BitVec.add_assoc];rfl
  have f4 : Framed a u4 := f3.sameMem rfl
  let u5 := exit5 u4
  have info5 := exitEnv5 u4
  have m5 : u5.mem = s.mem := info5.2.1.trans m4
  have live5 : u5.ms = none := info5.2.2.1.trans live4
  have sp4 : u4.regs.rsp = cell os.profile a.b 128 := by
    change u3.regs.rsp + 8 = _
    rw [sp3]
    unfold cell;rw [BitVec.add_assoc];rfl
  have v4 : u4.mem.readSize .q u4.regs.rsp = a.initial.regs.r12 := by
    rw [sp4,m4,read_word _ _ (g.frameFit (d := 128) (by cases os <;> decide))]
    exact h.bank.value 128 _ (by simp [saved])
  have r4 := atExit5 (s := u4) e f4 live4 p4
  have path4 : Path engine os.profile a.b [⟨a.b.entry+1146,2,[(.read,cell os.profile a.b 128,8)]⟩] u4 u5 := by
    simpa only [observe,p4,sp4] using r4
  have p5 : u5.rip = a.b.entry + 1148 := by
    change u4.rip + 2 = _
    rw [p4,BitVec.add_assoc];rfl
  have f5 : Framed a u5 := f4.sameMem rfl
  let u6 := exit6 u5
  have info6 := exitEnv6 u5
  have m6 : u6.mem = s.mem := info6.2.1.trans m5
  have live6 : u6.ms = none := info6.2.2.1.trans live5
  have sp5 : u5.regs.rsp = cell os.profile a.b 136 := by
    change u4.regs.rsp + 8 = _
    rw [sp4]
    unfold cell;rw [BitVec.add_assoc];rfl
  have v5 : u5.mem.readSize .q u5.regs.rsp = a.initial.regs.rbp := by
    rw [sp5,m5,read_word _ _ (g.frameFit (d := 136) (by cases os <;> decide))]
    exact h.bank.value 136 _ (by simp [saved])
  have r5 := atExit6 (s := u5) e f5 live5 p5
  have path5 : Path engine os.profile a.b [⟨a.b.entry+1148,1,[(.read,cell os.profile a.b 136,8)]⟩] u5 u6 := by
    simpa only [observe,p5,sp5] using r5
  have p6 : u6.rip = a.b.entry + 1149 := by
    change u5.rip + 1 = _
    rw [p5,BitVec.add_assoc];rfl
  have f6 : Framed a u6 := f5.sameMem rfl
  let u7 := exit7 u6
  have info7 := exitEnv7 u6
  have m7 : u7.mem = s.mem := info7.2.1.trans m6
  have live7 : u7.ms = none := info7.2.2.1.trans live6
  have sp6 : u6.regs.rsp = cell os.profile a.b 144 := by
    change u5.regs.rsp + 8 = _
    rw [sp5]
    unfold cell;rw [BitVec.add_assoc];rfl
  have v6 : u6.mem.readSize .q u6.regs.rsp = a.initial.regs.rbx := by
    rw [sp6,m6,read_word _ _ (g.frameFit (d := 144) (by cases os <;> decide))]
    exact h.bank.value 144 _ (by simp [saved])
  have r6 := atExit7 (s := u6) e f6 live6 p6
  have path6 : Path engine os.profile a.b [⟨a.b.entry+1149,1,[(.read,cell os.profile a.b 144,8)]⟩] u6 u7 := by
    simpa only [observe,p6,sp6] using r6
  have p7 : u7.rip = a.b.entry + 1150 := by
    change u6.rip + 1 = _
    rw [p6,BitVec.add_assoc];rfl
  have f7 : Framed a u7 := f6.sameMem rfl
  let u8 := exit8 u7
  have info8 := exitEnv8 u7
  have m8 : u8.mem = s.mem := info8.2.1.trans m7
  have live8 : u8.ms = none := info8.2.2.1.trans live7
  have sp7 : u7.regs.rsp = a.b.sp := by
    change u6.regs.rsp + 8 = _
    rw [sp6]
    unfold cell
    rw [BitVec.add_assoc]
    have fs : frame os.profile = 152 := by cases os <;> rfl
    rw [Buffers.fp,fs]
    exact BitVec.sub_add_cancel _ _
  have v7 : u7.mem.readSize .q u7.regs.rsp = a.b.ret := by
    rw [sp7]; exact returnValue e f7
  have r7 := atExit8 (s := u7) e f7 live7 p7 (by rw [v7];exact e.canonicalReturn)
  have path7 : Path engine os.profile a.b [⟨a.b.entry+1150,1,[(.read,a.b.sp,8)]⟩] u7 u8 := by
    simpa only [observe,p7,sp7] using r7
  have steps : Path engine os.profile a.b (restoreLog os.profile a.b) s u8 :=
    path0.append (path1.append (path2.append (path3.append (path4.append (path5.append (path6.append path7))))))
  have ambient := info8.1.trans (info7.1.trans (info6.1.trans (info5.1.trans (info4.1.trans (info3.1.trans (info2.1.trans (info1.1)))))))
  have statusEq := info8.2.2.2.trans (info7.2.2.2.trans (info6.2.2.2.trans (info5.2.2.2.trans (info4.2.2.2.trans (info3.2.2.2.trans (info2.2.2.2.trans (info1.2.2.2.trans (result))))))))
  refine ⟨u8,.block steps (restoreScope e),⟨v7,?_,live8,?_,ambient.trans h.ambient⟩,statusEq,m8⟩
  · change u7.regs.rsp + 8 = _
    rw [sp7,e.stack]
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact v6
    · exact v5
    · exact v4
    · exact v3
    · exact v2
    · exact v1

end Quic.StreamTell.X86_64
