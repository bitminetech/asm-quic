import Proofs.QuicDiscardSpaceX86Evaluation
import Proofs.QuicDiscardSpaceX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.DiscardSpace.Machine.X86_64

open X86 Quic.Baseline Quic.DiscardSpace.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

set_option maxRecDepth 240000
set_option maxHeartbeats 95000000

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp)
  | 2 => atPC base 4 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r12)
  | 4 => atPC base 6 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r13)
  | 6 => atPC base 8 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r14)
  | 8 => atPC base 10 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r15)
  | 10 => atPC base 14 (write (cmp s .q s.regs.rsp 56) .rsp (s.regs.rsp - 56))
  | 14 => atPC base 17 (write s .r15 s.regs.rdi)
  | 17 => atPC base 20 (write s .rbx (s.mem.readSize .q s.regs.rsi))
  | 20 => atPC base 23 (write (sum s s.regs.rbx s.regs.r15) .rbx (s.regs.rbx + s.regs.r15))
  | 23 => atPC base 26 (write s .rbp s.regs.rsi)
  | 26 => atPC base 30 (write s .rdi (s.regs.rbp + 8))
  | 30 => atPC base 35 (write s .rsi (s.regs.rsp + 32))
  | 35 => step (listedInstr 35) s
  | 40 => atPC base 45 (write s .r12 (s.mem.readSize .q (s.regs.rsp + 32)))
  | 45 => atPC base 48 (write (sum s s.regs.r12 s.regs.rbx) .r12 (s.regs.r12 + s.regs.rbx))
  | 48 => atPC base 56 (logic s .q ((s.mem.readSize .q s.regs.r12) &&& 4))
  | 56 => atPC base (if !s.flags.zf then 243 else 62) s
  | 62 => atPC base 70 (store s .q s.regs.r12 4)
  | 70 => atPC base 73 (write s .rdi s.regs.r15)
  | 73 => atPC base 76 (write s .rsi s.regs.rbp)
  | 76 => step (listedInstr 76) s
  | 81 => atPC base 89 (write s .rdi (s.mem.readSize .q (s.regs.r12 + 368)))
  | 89 => atPC base 94 (store s .q (s.regs.rsp + 32) s.regs.rdi)
  | 94 => atPC base 99 (write s .rsi (s.regs.rsp + 32))
  | 99 => atPC base 102 (write s .rdi s.regs.r15)
  | 102 => step (listedInstr 102) s
  | 107 => atPC base 115 (write s .rdi (s.mem.readSize .q (s.regs.r12 + 392)))
  | 115 => atPC base 120 (store s .q (s.regs.rsp + 32) s.regs.rdi)
  | 120 => atPC base 125 (write s .rsi (s.regs.rsp + 32))
  | 125 => atPC base 128 (write s .rdi s.regs.r15)
  | 128 => step (listedInstr 128) s
  | 133 => atPC base 145 (store s .q (s.regs.r12 + 368) 0)
  | 145 => atPC base 157 (store s .q (s.regs.r12 + 392) 0)
  | 157 => atPC base 169 (store s .q (s.regs.r12 + 376) 0)
  | 169 => atPC base 181 (store s .q (s.regs.r12 + 384) 0)
  | 181 => atPC base 190 (store s .q (s.regs.r12 + 40) 0)
  | 190 => atPC base 199 (store s .q (s.regs.r12 + 48) (-1))
  | 199 => atPC base 208 (store s .q (s.regs.r12 + 56) (-1))
  | 208 => atPC base 217 (store s .q (s.regs.r12 + 64) (-1))
  | 217 => atPC base 228 (store s .q (s.regs.rbx + 2296) 0)
  | 228 => atPC base 231 (write s .rdi s.regs.rbx)
  | 231 => atPC base 238 (write s .rsi (s.regs.r15 + 208))
  | 238 => step (listedInstr 238) s
  | 243 => atPC base 247 (write (sum s s.regs.rsp 56) .rsp (s.regs.rsp + 56))
  | 247 => atPC base 249 (write (write s .rsp (s.regs.rsp + 8)) .r15 (s.mem.readSize .q s.regs.rsp))
  | 249 => atPC base 251 (write (write s .rsp (s.regs.rsp + 8)) .r14 (s.mem.readSize .q s.regs.rsp))
  | 251 => atPC base 253 (write (write s .rsp (s.regs.rsp + 8)) .r13 (s.mem.readSize .q s.regs.rsp))
  | 253 => atPC base 255 (write (write s .rsp (s.regs.rsp + 8)) .r12 (s.mem.readSize .q s.regs.rsp))
  | 255 => atPC base 256 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 256 => atPC base 257 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 257 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 95000000
set_option maxRecDepth 240000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (returning : off = 257 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have canonicalBranch : canonical (Quic.HeapFree.X86_64.addr base 243) = true := code 243 (by decide)
  have branch : Quic.HeapFree.X86_64.addr base 62 + 181#64 = Quic.HeapFree.X86_64.addr base 243 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    (returning : off = 257 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code returning) tail

end Quic.DiscardSpace.Machine.X86_64
