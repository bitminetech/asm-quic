import X86.Theorems
import Proofs.QuicTPWriteCopy
import Proofs.QuicTPWriteX86Return
import Proofs.QuicTPWriteX86Step

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
def moveBase (k : Fin 8) : Nat := ([106, 188, 270, 352, 434, 516, 552, 591] : List Nat)[k.val]

theorem fin8 (k : Fin 8) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}


theorem byteRead (m : Mem) (v q : Address) (value : BitVec 8) :
    (m.write v value).read q =
      if q = v then value else m.read q := by
  by_cases h : q = v
  · subst q; simp [Mem.write,Mem.read]
  · simp [Mem.write,Mem.read,h,Ne.symm h]

theorem byteWrite (m : Mem) (v : Address) (value : BitVec 8) :
    ByteWrite (bytes m) (bytes (m.write v value)) v (UInt8.ofBitVec (value)) := by
  intro q
  have addr (m : Mem) : bytes m q.toNat = UInt8.ofBitVec (m.read q) :=
    Quic.StreamAdvance.X86_64.bytes_address m q
  rw [addr,addr,byteRead]
  split <;> rfl

theorem byteFrame (m : Mem) {v : Address} (ok : a.b.arena.Contains v) (value : BitVec 8) :
    MemoryFrame (Writable os.profile a.b) m (m.write v value) := by
  intro q h
  rw [byteRead,if_neg (show q ≠ v from fun eq => h (.inr (.inl (eq.symm ▸ ok))))]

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


theorem runREP (e : Loaded l a) (h : At a s (moveBase k)) (exec : step moveByte s = t) :
    Runs a [observe s moveByte] s t :=
  wrapperAt e.geometry (size os (buffers a)) _ moveByte
    (show moveBase k ∈ x86Sites from by
      rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
    (Framed.text e h.frame).wrapper h.pc h.live
    (by rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel) exec (.nil _)

end Quic.TPWrite.X86_64
