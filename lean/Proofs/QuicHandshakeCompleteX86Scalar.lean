import Proofs.QuicHandshakeCompleteX86Evaluation
import Proofs.QuicHandshakeCompleteX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.HandshakeComplete.Machine.X86_64

open X86 Quic.Baseline Quic.HandshakeComplete.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

set_option maxRecDepth 240000
set_option maxHeartbeats 95000000

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp)
  | 2 => atPC base 6 (write (cmp s .q s.regs.rsp 40) .rsp (s.regs.rsp - 40))
  | 6 => atPC base 9 (write s .rbx (s.mem.readSize .q s.regs.rsi))
  | 9 => atPC base 12 (write (sum s s.regs.rbx s.regs.rdi) .rbx (s.regs.rbx + s.regs.rdi))
  | 12 => atPC base 19 (write s .rbp (s.mem.readSize .q (s.regs.rbx + 2032)))
  | 19 => atPC base 22 (write (sum s s.regs.rbp s.regs.rdi) .rbp (s.regs.rbp + s.regs.rdi))
  | 22 => atPC base 30 (store s .q s.regs.rbp 9)
  | 30 => atPC base 35 (store (logic s .q ((s.mem.readSize .q (s.regs.rbx + 72)) ||| 18)) .q (s.regs.rbx + 72) ((s.mem.readSize .q (s.regs.rbx + 72)) ||| 18))
  | 35 => atPC base 43 (store s .q (s.regs.rbx + 8) 2)
  | 43 => atPC base 48 (cmp s .q (s.mem.readSize .q (s.regs.rbx + 16)) 0)
  | 48 => atPC base (if s.flags.zf then 79 else 50) s
  | 50 => atPC base 55 (store (logic s .q ((s.mem.readSize .q (s.regs.rbx + 72)) ||| 72)) .q (s.regs.rbx + 72) ((s.mem.readSize .q (s.regs.rbx + 72)) ||| 72))
  | 55 => atPC base 58 (write s .rax (s.mem.readSize .q s.regs.rsi))
  | 58 => atPC base 62 (store s .q s.regs.rsp s.regs.rax)
  | 62 => atPC base 71 (store s .q (s.regs.rsp + 8) 1)
  | 71 => atPC base 74 (write s .rsi s.regs.rsp)
  | 74 => step (listedInstr 74) s
  | 79 => atPC base 81 (write (logic s .d 0) .rax 0)
  | 81 => atPC base 85 (write (sum s s.regs.rsp 40) .rsp (s.regs.rsp + 40))
  | 85 => atPC base 86 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 86 => atPC base 87 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 87 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 95000000
set_option maxRecDepth 240000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (returning : off = 87 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have canonicalBranch : canonical (Quic.HeapFree.X86_64.addr base 79) = true := code 79 (by decide)
  have branch : Quic.HeapFree.X86_64.addr base 50 + 29#64 = Quic.HeapFree.X86_64.addr base 79 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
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
      Scale.toVal, Cc.eval, BitVec.and_self, branch, canonicalBranch]
  all_goals try (split <;> simp [live, branch, canonicalBranch])
  all_goals try simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, live]
  all_goals try rfl
  all_goals
    simp [Quic.HeapFree.X86_64.addr] at canonicalBranch
    cases hz : s.flags.zf <;> simp [canonicalBranch,live,hz]

theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (returning : off = 87 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code returning) tail

end Quic.HandshakeComplete.Machine.X86_64
