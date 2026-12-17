import Proofs.QuicStreamNewX86Certificate

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

private theorem alloc_ambient (s : Cpu) (live : s.ms = none) (xs : List UInt8) (i : Instr)
    (ok : Quic.AllocSlot.X86_64.decode xs = some i) :
    ambient (step i s) = ambient s := by
  unfold Quic.AllocSlot.X86_64.decode at ok
  split at ok <;> cases ok
  all_goals simp only [ambient,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.setRipChecked,Cpu.setRip,Cpu.setReg,Cpu.readMem,Regs.get,Regs.set,Value.writeView]
  all_goals try rfl
  all_goals simp [ambient,step,Cpu.stopped,live,Op.lockIllegal,Cpu.setRipChecked,
    Cpu.setRip,Cpu.setReg,Cpu.readMem,Regs.get,Regs.set,Value.writeView]
  all_goals (repeat' split <;> try rfl)
  all_goals simp [Cpu.halt,live]

theorem allocation_ambient {es} {b}
    (run : Quic.AllocSlot.X86_64.Steps b es s t) : ambient t = ambient s := by
  induction run with
  | nil => rfl
  | @next s t off i es site pc live fetch rest ih =>
    exact ih.trans (alloc_ambient s live _ i fetch)

end Quic.StreamNew.X86_64
