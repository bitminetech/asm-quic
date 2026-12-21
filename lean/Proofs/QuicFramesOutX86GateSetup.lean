import Proofs.QuicFramesOutGateContext
import Proofs.QuicFramesOutX86GateSites
import Proofs.QuicFramesOutX86Invoke

namespace Quic.FramesOut.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

variable {n : Nat} {m : Bytes}

structure BeforeGate (a : Invocation os) (t : Cpu) (c : GateUse) (n : Nat) (m : Bytes) : Prop where
  active : Active a t (callOffset (gateCall c)) n
  bank : Installed os.profile a.b m (bytes t.mem) ((112,c.need.toBitVec)::dataSlots a)
  arg0 : t.regs.rdi = a.b.connection
  arg1 : t.regs.rsi = a.b.packet + 40
  arg2 : t.regs.rdx = gateSpace os.profile a.b
  arg3 : t.regs.rcx = localPtr os.profile a.b 48
  arg4 : t.regs.r8 = localPtr os.profile a.b 56

def gateStart : GateUse → Nat
  | .crypto => 628
  | .ping => 1161

def setupCryptoLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+628,9,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+637,3,[]⟩,
   ⟨b.entry+640,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+644,4,[]⟩,
   ⟨b.entry+648,3,[]⟩,
   ⟨b.entry+651,5,[]⟩,
   ⟨b.entry+656,5,[]⟩]

theorem setupCrypto (e : Loaded l a) (h : Active a s 628 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (setupCryptoLog os.profile a.b) s t ∧
      BeforeGate a t .crypto n m ∧ Scoped os.profile a.b (setupCryptoLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 112) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 628 := h.pc
  have f0 := h.frame
  let u1 := inst628 s
  have loc : s.regs.rsp+112 = cell os.profile a.b 112 := by
    change s.regs.rsp+112 = _
    rw [h.sp]; rfl
  have r0 := at_inst628 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+112,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 112) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 637 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst637 u1
  have r1 := at_inst637 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 640 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  have hit : (0,a.b.packet) ∈ (112,(1 : Address))::dataSlots a := by simp [dataSlots]
  have stack : u2.regs.rsp = cell os.profile a.b 0 := by
    change s.regs.rsp = _
    simp [cell,h.sp]
  have ptr : u2.mem.readSize .q u2.regs.rsp = a.b.packet := by
    rw [stack]
    exact (Quic.TPWrite.X86_64.read_word _ _ (pushed.cellValid g hit)).trans (pushed.value _ _ hit)
  let u3 := inst640 u2
  have r2 := at_inst640 (s := u2) e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.rsp,8)]⟩] u2 u3 at r2
  rw [p2,stack] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 644 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst644 u3
  have r3 := at_inst644 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,4,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 648 := by
    change u3.rip + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst648 u4
  have r4 := at_inst648 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 651 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst651 u5
  have r5 := at_inst651 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 656 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst656 u6
  have r6 := at_inst656 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨u6.rip,5,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.rip = a.b.entry + 661 := by
    change u6.rip + 5 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨⟨f7,p7,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) ptr,h.sprec,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 120 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 628)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 112,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 637)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 640)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 0,8)) (pushed.cellRead g hit))) ?_
  refine Scoped.cons (g.observed (d := 644)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 651)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupPingLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1161,9,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+1170,3,[]⟩,
   ⟨b.entry+1173,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+1177,4,[]⟩,
   ⟨b.entry+1181,3,[]⟩,
   ⟨b.entry+1184,5,[]⟩,
   ⟨b.entry+1189,5,[]⟩]

theorem setupPing (e : Loaded l a) (h : Active a s 1161 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (setupPingLog os.profile a.b) s t ∧
      BeforeGate a t .ping n m ∧ Scoped os.profile a.b (setupPingLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 112) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 1161 := h.pc
  have f0 := h.frame
  let u1 := inst1161 s
  have loc : s.regs.rsp+112 = cell os.profile a.b 112 := by
    change s.regs.rsp+112 = _
    rw [h.sp]; rfl
  have r0 := at_inst1161 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+112,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 0) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 112) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 1170 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst1170 u1
  have r1 := at_inst1170 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 1173 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  have hit : (0,a.b.packet) ∈ (112,(0 : Address))::dataSlots a := by simp [dataSlots]
  have stack : u2.regs.rsp = cell os.profile a.b 0 := by
    change s.regs.rsp = _
    simp [cell,h.sp]
  have ptr : u2.mem.readSize .q u2.regs.rsp = a.b.packet := by
    rw [stack]
    exact (Quic.TPWrite.X86_64.read_word _ _ (pushed.cellValid g hit)).trans (pushed.value _ _ hit)
  let u3 := inst1173 u2
  have r2 := at_inst1173 (s := u2) e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.rsp,8)]⟩] u2 u3 at r2
  rw [p2,stack] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 1177 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst1177 u3
  have r3 := at_inst1177 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,4,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 1181 := by
    change u3.rip + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst1181 u4
  have r4 := at_inst1181 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 1184 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst1184 u5
  have r5 := at_inst1184 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 1189 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst1189 u6
  have r6 := at_inst1189 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨u6.rip,5,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.rip = a.b.entry + 1194 := by
    change u6.rip + 5 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨⟨f7,p7,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) ptr,h.sprec,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 120 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 1161)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 112,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 1170)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1173)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 0,8)) (pushed.cellRead g hit))) ?_
  refine Scoped.cons (g.observed (d := 1177)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1181)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1184)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1189)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def gateSetupLog (p : Profile) (b : Buffers) : GateUse → List Event
  | .crypto => setupCryptoLog p b
  | .ping => setupPingLog p b

theorem gateSetup (e : Loaded l a) (c : GateUse)
    (h : Active a s (gateStart c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (gateSetupLog os.profile a.b c) s t ∧
      BeforeGate a t c n m ∧ Scoped os.profile a.b (gateSetupLog os.profile a.b c) := by
  cases c
  · exact setupCrypto e h bank
  · exact setupPing e h bank

end Quic.FramesOut.X86_64
