import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Store

namespace Quic.HistoryReserve.X86_64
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


end Quic.HistoryReserve.X86_64
