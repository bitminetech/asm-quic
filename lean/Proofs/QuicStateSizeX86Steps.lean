import Proofs.QuicStateSizeX86Fetch

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp-8)) .q (s.regs.rsp-8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp-8)) .q (s.regs.rsp-8) s.regs.rbp)
  | 2 => atPC base 4 (store (write s .rsp (s.regs.rsp-8)) .q (s.regs.rsp-8) s.regs.r12)
  | 4 => atPC base 6 (store (write s .rsp (s.regs.rsp-8)) .q (s.regs.rsp-8) s.regs.r13)
  | 6 => atPC base 8 (store (write s .rsp (s.regs.rsp-8)) .q (s.regs.rsp-8) s.regs.r14)
  | 8 => atPC base 10 (store (write s .rsp (s.regs.rsp-8)) .q (s.regs.rsp-8) s.regs.r15)

  | 10 => atPC base 14 (write (cmp s .q s.regs.rsp 88) .rsp (s.regs.rsp - 88))
  | 14 => atPC base 17 (write s .rbx s.regs.rsi)
  | 17 => atPC base 22 (write s .rsi (s.regs.rsp+32))
  | 22 => atPC base 27 (write s .rdx (s.regs.rsp+48))
  | 27 => atPC base 34 (store s .q s.regs.rsi 192)
  | 34 => atPC base 42 (store s .q (s.regs.rsi+8) 32)
  | 42 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 47 - 415
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 47) }
  | 47 => atPC base 50 (logic s .q s.regs.rax)
  | 50 => atPC base (if s.flags.zf then 52 else 60) s
  | 52 => atPC base 57 (write s .rcx (s.mem.readSize .q (s.regs.rsp+48)))
  | 57 => atPC base 60 (store s .q s.regs.rbx s.regs.rcx)
  | 60 => atPC base 64 (write (sum s s.regs.rsp 88) .rsp (s.regs.rsp + 88))
  | 64 => atPC base 66 (write (write s .rsp (s.regs.rsp+8)) .r15 (s.mem.readSize .q s.regs.rsp))
  | 66 => atPC base 68 (write (write s .rsp (s.regs.rsp+8)) .r14 (s.mem.readSize .q s.regs.rsp))
  | 68 => atPC base 70 (write (write s .rsp (s.regs.rsp+8)) .r13 (s.mem.readSize .q s.regs.rsp))
  | 70 => atPC base 72 (write (write s .rsp (s.regs.rsp+8)) .r12 (s.mem.readSize .q s.regs.rsp))
  | 72 => atPC base 73 (write (write s .rsp (s.regs.rsp+8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 73 => atPC base 74 (write (write s .rsp (s.regs.rsp+8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 74 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 3900000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 42 → canonical (base + 47 - 415) = true)
    (returning : off = 74 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by

  have c60 := code 60 (by decide)
  change canonical (base + 60#64) = true at c60
  have branchAddr : addr base 50 + 10#64 = addr base 60 := by unfold addr; bv_omega
  have callAddr : addr base 42 + 18446744073709551206#64 =
      base + 47#64 - 415#64 := by unfold addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue, Size.bytes, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      Flags.addResult, Flags.subResult, pc, addr, c60, call, returning,
      allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp_all [branchAddr, callAddr])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [branchAddr, callAddr, c60] at *)
  all_goals try (simp only [addr, BitVec.add_assoc] at *; bv_omega)

  all_goals try (congr 1 <;> unfold addr <;> bv_omega)
  all_goals try (exfalso; rename_i bad; rw [show base + 18446744073709551248#64 = base + 47#64 - 415#64 by bv_omega,call] at bad; contradiction)

theorem retire {b s} (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr b off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr b j) = true)
    (call : off = 42 → canonical (b + 47 - 415) = true)
    (returning : off = 74 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (image : readsImage s.mem.read b x86Image) :
    Fetched b s [observe s (listedInstr off)] (scalar b s off) := by
  have small : off < 2^64 := by
    have le : off + width off ≤ 75 := width_fits off member
    omega
  have eq : (s.rip-b).toNat = off := by
    rw [pc,addr,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rw [← retire_effect b s off member pc live code call returning]
  exact .next live (by rw [eq]; exact member) (by rw [eq]; exact fetchAt _ _ _ _ image member (decoded member)) (.done _)

end Quic.StateSize.X86_64
