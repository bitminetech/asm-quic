import Proofs.QuicHeapAllocX86Oversize
import Proofs.QuicHeapAllocX86OrderStep
import Proofs.QuicHeapAllocSimulation

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}
def atPC (base : Val) (n : Nat) (s : Cpu) : Cpu := {s with rip := addr base n}

def write (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}

def cmp (s : Cpu) (sz : Size) (a b : Val) : Cpu := {s with flags := Flags.sub sz a b s.flags}

def sum (s : Cpu) (a b : Val) : Cpu := {s with flags := Flags.add .q a b s.flags}

def logic (s : Cpu) (sz : Size) (v : Val) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic sz v s.undefBit.1 s.flags}

def store (s : Cpu) (sz : Size) (a v : Val) : Cpu := {s with mem := s.mem.writeSize sz a v}


def halve (s : Cpu) : Cpu :=
  let v := s.regs.r10 >>> (1 : Nat)
  let a := s.undefBit
  let b := a.2.undefBit
  let c := b.2.undefBit
  {c.2 with regs := {s.regs with r10 := v}, flags := Flags.shiftFlags .shr .q s.regs.r10 v 1 a.1 b.1 c.1 s.flags}

def retire (base : Val) (s : Cpu) : Nat → Cpu
  | 51 => atPC base 54 (write s .r9 s.regs.rcx)
  | 54 => atPC base 62 (write s .r11 (s.mem.readSize .q (s.regs.rdi+s.regs.rcx*8+968)))
  | 62 => atPC base 66 (cmp s .q s.regs.r11 (-1))
  | 66 => atPC base (if !s.flags.zf then 85 else 68) (s)
  | 68 => atPC base 71 (cmp s .q s.regs.r10 s.regs.r8)
  | 71 => atPC base (if s.flags.zf then 218 else 77) (s)
  | 77 => atPC base 80 (write (sum s s.regs.r10 s.regs.r10) .r10 (s.regs.r10+s.regs.r10))
  | 80 => atPC base 83 (write {s with flags := Flags.inc .q s.regs.rcx s.flags} .rcx (s.regs.rcx+1))
  | 83 => atPC base 54 (s)
  | 85 => atPC base 92 (write s .r8 (s.mem.readSize .q (s.regs.rdi+944)))
  | 92 => atPC base 95 (write (sum s s.regs.r8 s.regs.rdi) .r8 (s.regs.r8+s.regs.rdi))
  | 95 => atPC base 99 (write s .rsi (s.regs.r8+s.regs.r11))
  | 99 => atPC base 103 (write s .rax (s.mem.readSize .q (s.regs.rsi+8)))
  | 103 => atPC base 111 (store s .q (s.regs.rdi+s.regs.rcx*8+968) s.regs.rax)
  | 111 => atPC base 115 (cmp s .q s.regs.rax (-1))
  | 115 => atPC base (if s.flags.zf then 126 else 117) (s)
  | 117 => atPC base 126 (store s .q (s.regs.r8+s.regs.rax+16) (-1))
  | 126 => atPC base 129 (cmp s .q s.regs.rcx s.regs.r9)
  | 129 => atPC base (if s.flags.zf then 182 else 131) (s)
  | 131 => atPC base 134 (write {s with flags := Flags.dec .q s.regs.rcx s.flags} .rcx (s.regs.rcx-1))
  | 134 => atPC base 137 (halve s)
  | 137 => atPC base 141 (write s .rax (s.regs.r11+s.regs.r10))
  | 141 => atPC base 145 (store s .d (s.regs.r8+s.regs.rax) (Value.trunc .d s.regs.rcx))
  | 145 => atPC base 154 (store s .d (s.regs.r8+s.regs.rax+4) 1)
  | 154 => atPC base 163 (store s .q (s.regs.r8+s.regs.rax+8) (-1))
  | 163 => atPC base 172 (store s .q (s.regs.r8+s.regs.rax+16) (-1))
  | 172 => atPC base 180 (store s .q (s.regs.rdi+s.regs.rcx*8+968) s.regs.rax)
  | 180 => atPC base 126 (s)
  | 182 => atPC base 185 (store s .d s.regs.rsi (Value.trunc .d s.regs.r9))
  | 185 => atPC base 192 (store s .d (s.regs.rsi+4) 0)
  | 192 => atPC base 199 (write s .rax (s.mem.readSize .q (s.regs.rdi+960)))
  | 199 => atPC base 202 (write (sum s s.regs.rax s.regs.r10) .rax (s.regs.rax+s.regs.r10))
  | 202 => atPC base 209 (store s .q (s.regs.rdi+960) s.regs.rax)
  | 209 => atPC base 212 (write (cmp s .q s.regs.rsi s.regs.rdi) .rsi (s.regs.rsi-s.regs.rdi))
  | 212 => atPC base 216 (write (sum s s.regs.rsi 16) .rsi (s.regs.rsi+16))
  | 216 => atPC base 220 (s)
  | _ => s

def body : List Nat := [51, 54, 62, 66, 68, 71, 77, 80, 83, 85, 92, 95, 99, 103, 111, 115, 117, 126, 129, 131, 134, 137, 141, 145, 154, 163, 172, 180, 182, 185, 192, 199, 202, 209, 212, 216]

private def listedInstr : Nat → Instr
  | 51 => ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩
  | 54 => ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }), 8⟩
  | 62 => ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩
  | 66 => ⟨.jcc .ne (17), 2⟩
  | 68 => ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
  | 71 => ⟨.jcc .e (141), 6⟩
  | 77 => ⟨.bin .add .q (.reg .r10) (.reg .r10), 3⟩
  | 80 => ⟨.un .inc .q (.reg .rcx), 3⟩
  | 83 => ⟨.jmp (.rel (-31)), 2⟩
  | 85 => ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 944 }), 7⟩
  | 92 => ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
  | 95 => ⟨.lea .q .rsi { base := some .r8, index := some .r11 }, 4⟩
  | 99 => ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }), 4⟩
  | 103 => ⟨.mov .q (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }) (.reg .rax), 8⟩
  | 111 => ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 115 => ⟨.jcc .e (9), 2⟩
  | 117 => ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 16 }) (.imm (-1)), 9⟩
  | 126 => ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
  | 129 => ⟨.jcc .e (51), 2⟩
  | 131 => ⟨.un .dec .q (.reg .rcx), 3⟩
  | 134 => ⟨.shift .shr .q (.reg .r10) (.imm8 1), 3⟩
  | 137 => ⟨.lea .q .rax { base := some .r11, index := some .r10 }, 4⟩
  | 141 => ⟨.mov .d (.mem { base := some .r8, index := some .rax }) (.reg .rcx), 4⟩
  | 145 => ⟨.mov .d (.mem { base := some .r8, index := some .rax, disp := 4 }) (.imm (1)), 9⟩
  | 154 => ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 8 }) (.imm (-1)), 9⟩
  | 163 => ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 16 }) (.imm (-1)), 9⟩
  | 172 => ⟨.mov .q (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }) (.reg .rax), 8⟩
  | 180 => ⟨.jmp (.rel (-56)), 2⟩
  | 182 => ⟨.mov .d (.mem { base := some .rsi }) (.reg .r9), 3⟩
  | 185 => ⟨.mov .d (.mem { base := some .rsi, disp := 4 }) (.imm (0)), 7⟩
  | 192 => ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 960 }), 7⟩
  | 199 => ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩
  | 202 => ⟨.mov .q (.mem { base := some .rdi, disp := 960 }) (.reg .rax), 7⟩
  | 209 => ⟨.bin .sub .q (.reg .rsi) (.reg .rdi), 3⟩
  | 212 => ⟨.bin .add .q (.reg .rsi) (.imm (16)), 4⟩
  | 216 => ⟨.jmp (.rel (2)), 2⟩
  | _ => ⟨.ret,1⟩

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem listed {k : Nat} (h : k ∈ body) :
    k ∈ sites ∧ decode (image.drop k) = some (listedInstr k) := by
  have all : ∀ k ∈ body, k ∈ sites ∧ decode (image.drop k) = some (listedInstr k) := by decide +kernel
  exact all k h

set_option maxHeartbeats 5000000 in
private theorem retire_effect (base : Val) (s : Cpu) (off : Nat) (member : off ∈ body)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ sites, canonical (addr base j) = true) :
    step (listedInstr off) s = retire base s off := by
  have c54 := code 54 (by decide)
  have c85 := code 85 (by decide)
  have c126 := code 126 (by decide)
  have c182 := code 182 (by decide)
  have c218 := code 218 (by decide)
  have c220 := code 220 (by decide)
  simp only [addr] at c54 c85 c126 c182 c218 c220
  simp only [body,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, retire, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc,
      Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store, halve, Flags.shiftCount,
      Flags.addResult, Flags.subResult, pc, addr, c54, c85, c126, c182, c218, c220,
      allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval,  BitVec.and_self]

  all_goals try (split <;> simp_all)
  all_goals try rfl

theorem tick {base : Val} (site : off ∈ body) (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base off)
    (code : ∀ j ∈ sites, canonical (addr base j) = true) :
    Steps base [observe base off s] s (retire base s off) :=
  nextAt off (listedInstr off) (listed site).1 img live pc
    (Nat.lt_trans (site_bound (listed site).1) (by decide)) (listed site).2
    (retire_effect base s off site pc live code) (.nil _)

end Quic.HeapAlloc.X86_64
