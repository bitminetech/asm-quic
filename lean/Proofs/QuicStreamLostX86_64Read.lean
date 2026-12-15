import Proofs.QuicStreamLostFields
import Proofs.QuicStreamLostX86_64Body
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

def loadOp (d b : GPR) (o : Val) (n : Nat) : Instr :=
  ⟨.mov .q (.reg d) (.mem { base := some b, disp := o }), n⟩

def storeOp (d b : GPR) (o : Val) (n : Nat) : Instr :=
  ⟨.mov .q (.mem { base := some b, disp := o }) (.reg d), n⟩

theorem loadWord (s : Cpu) (d b : GPR) (o : Val) (n : Nat)
    (running : s.ms = none) :
    step (loadOp d b o n) s =
      {s with regs := s.regs.set d (s.mem.readSize .q (s.regs.get b + o)), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [loadOp,step,Cpu.stopped,running,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setRip,Ea.addr,Ea.offset,Cpu.setReg,
    Value.writeView]

theorem storeWord (s : Cpu) (d b : GPR) (o : Val) (n : Nat)
    (running : s.ms = none) :
    step (storeOp d b o n) s =
      {s with mem := s.mem.writeSize .q (s.regs.get b + o) (s.regs.get d), rip := s.rip + BitVec.ofNat 64 n} := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [storeOp,step,Cpu.stopped,running,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setRip,
    Ea.addr,Ea.offset,Value.trunc,Size.mask,full]

variable {j : Nat} {data : Bytes} {x : Val}

theorem moveAt (r q : GPR) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.mov .q (.reg r) (.reg q),3⟩)
    (val : s.regs.get q = x) (keep : (s.regs.set r x).rsp = s.regs.rsp) :
    let t := {s with regs := s.regs.set r x, rip := Offset c.d.b.entry (j+3)}
    Route c s [cpu c.d.key j 3 none none] t ∧ At c data (j+3) t := by
  subst j
  have inc : s.rip + 3#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+3) := by rw [h.2];exact offPlus _ _ 3
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,3,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Value.trunc,Size.mask,
      val,mask,inc]
    try rfl

def clearedA (s : Cpu) : Cpu :=
  let (af, s) := s.undefBit
  { s with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 af s.flags, rip := s.rip + 2 }

theorem clearRax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ s = clearedA s := by
  simp [clearedA,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,
    Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask]

theorem WordAt.read {a x : Address} (h : WordAt c.d (bytes s.mem) a x) :
    s.mem.readSize .q a = x := by
  rw [read8View _ _ h.bound]
  exact h.value

theorem loadAt {a x : Address} (r b : GPR) (o : Val) (n : Nat)
    (h : At c data j s) (idx : Nat) (hj : idx < encodings.length)
    (offEq : off ⟨idx,hj⟩ = j) (dec : inst ⟨idx,hj⟩ = loadOp r b o n)
    (eq : s.regs.get b + o = a) (v : WordAt c.d (bytes s.mem) a x)
    (keep : (s.regs.set r x).rsp = s.regs.rsp) :
    let t := {s with regs := s.regs.set r x, rip := Offset c.d.b.entry (j+n)}
    Route c s [cpu c.d.key j n (some (a,8)) none] t ∧ At c data (j+n) t := by
  subst j
  have step := loadWord s r b o n h.1.live
  rw [eq,WordAt.read v,h.2,show ∀ k, Offset c.d.b.entry k + BitVec.ofNat 64 n =
      Offset c.d.b.entry (k+n) by intro k;exact offPlus _ _ _] at step
  refine ⟨tick hj h.2 h.1.live h.1.code.caller dec ?_ ?_ step,?_,rfl⟩
  · simp [observe,loadOp,Ea.addr,Ea.offset,eq,h.2]
    try rfl
  · exact ⟨fun _ z => by cases z;exact v.grant.imp_right Or.inl,fun _ z => by cases z⟩
  · exact ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩

end Quic.StreamLoss.X86_64
