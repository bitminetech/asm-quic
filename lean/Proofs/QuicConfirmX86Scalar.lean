import Proofs.QuicConfirmX86Evaluation
import Proofs.QuicConfirmX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.Confirm.Machine.X86_64

open X86 Quic.Baseline Quic.Confirm.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

set_option maxRecDepth 240000
set_option maxHeartbeats 95000000

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp)
  | 2 => atPC base 6 (write (cmp s .q s.regs.rsp 56) .rsp (s.regs.rsp - 56))
  | 6 => atPC base 9 (write s .rbp s.regs.rdi)
  | 9 => atPC base 12 (write s .rbx (s.mem.readSize .q s.regs.rsi))
  | 12 => atPC base 15 (write (sum s s.regs.rbx s.regs.rbp) .rbx (s.regs.rbx + s.regs.rbp))
  | 15 => atPC base 20 (store (logic s .q ((s.mem.readSize .q (s.regs.rbx + 72)) ||| 8)) .q (s.regs.rbx + 72) ((s.mem.readSize .q (s.regs.rbx + 72)) ||| 8))
  | 20 => atPC base 23 (write s .rax (s.mem.readSize .q s.regs.rsi))
  | 23 => atPC base 27 (store s .q s.regs.rsp s.regs.rax)
  | 27 => atPC base 36 (store s .q (s.regs.rsp + 8) 1)
  | 36 => atPC base 39 (write s .rsi s.regs.rsp)
  | 39 => step (listedInstr 39) s
  | 44 => atPC base 51 (write s .rdi (s.mem.readSize .q (s.regs.rbx + 2032)))
  | 51 => atPC base 56 (store s .q (s.regs.rsp + 32) s.regs.rdi)
  | 56 => atPC base 61 (write s .rsi (s.regs.rsp + 32))
  | 61 => atPC base 64 (write s .rdi s.regs.rbp)
  | 64 => step (listedInstr 64) s
  | 69 => atPC base 80 (store s .q (s.regs.rbx + 2032) 0)
  | 80 => atPC base 82 (write (logic s .d 0) .rax 0)
  | 82 => atPC base 86 (write (sum s s.regs.rsp 56) .rsp (s.regs.rsp + 56))
  | 86 => atPC base 87 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 87 => atPC base 88 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 88 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 95000000
set_option maxRecDepth 240000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (returning : off = 88 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      Flags.addResult, Flags.subResult, pc, addr, returning, allOnes, BitVec.and_assoc, BitVec.add_assoc,
      Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp [live])
  all_goals try simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, live]
  all_goals try rfl

theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (returning : off = 88 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code returning) tail

end Quic.Confirm.Machine.X86_64
