import Proofs.QuicStreamTellX86Byte
import Proofs.QuicStreamTellShift

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

def moveByte : Instr := ⟨.repstrop .rep .movs .b, 2⟩

theorem repeatStep (s : Cpu) (live : s.ms = none) (df : s.flags.df = false)
    (nonzero : s.regs.rcx ≠ 0) :
    step moveByte s = { s with
      regs := { s.regs with rcx := s.regs.rcx - 1, rsi := s.regs.rsi + 1, rdi := s.regs.rdi + 1 }
      mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi) } := by
  have applies : repApplies .rep .movs = true := by decide
  have nz : s.regs.rcx ≠ 0#64 := nonzero
  simp [moveByte, step, Cpu.stopped, live, df, nz, beq_iff_eq, Op.lockIllegal,
    applies, RepPrefix.terminates, stringIter, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView, Size.bytes,
    Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN]

theorem emptyStep (s : Cpu) (live : s.ms = none) (zero : s.regs.rcx = 0) :
    step moveByte s = { s with rip := s.rip + 2 } := by
  apply step_repstrop_rcx_zero
  · exact live
  · rfl
  · exact zero


theorem runREP (e : Loaded l a) (h : Active a s 515)
    (exec : step moveByte s = t) : Path engine os.profile a.b [observe s moveByte] s t :=
  wrapperAt e.geometry (size os _) 515 moveByte (by decide +kernel)
    (Framed.text e h.frame).wrapper h.pc h.live (by decide +kernel) exec (.nil _)

end Quic.StreamTell.X86_64
