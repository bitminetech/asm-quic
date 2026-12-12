import Proofs.QuicHeapFreeX86Fetch
import Std.Tactic.BVDecide

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered

def atPC (base : Val) (n : Nat) (s : Cpu) : Cpu := {s with rip := addr base n}

def write (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}

def cmp (s : Cpu) (sz : Size) (a b : Val) : Cpu := {s with flags := Flags.sub sz a b s.flags}

def sum (s : Cpu) (a b : Val) : Cpu := {s with flags := Flags.add .q a b s.flags}

def logic (s : Cpu) (sz : Size) (v : Val) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic sz v s.undefBit.1 s.flags}

def store (s : Cpu) (sz : Size) (a v : Val) : Cpu := {s with mem := s.mem.writeSize sz a v}

def shift (s : Cpu) : Cpu :=
  let n := Flags.shiftCount .q (BitVec.setWidth 8 s.regs.rcx)
  let v := s.regs.rax <<< n
  let u := if n = 0 then s else
    let (cf, s) := s.undefBit
    let (of, s) := s.undefBit
    let (af, s) := s.undefBit
    {s with flags := Flags.shiftFlags .shl .q s.regs.rax v n cf of af s.flags}
  write u .rax v

def retire (base : Val) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 3 (write s .rdx (s.mem.readSize .q s.regs.rsi))
  | 3 => atPC base 6 (logic s .q s.regs.rdx)
  | 6 => atPC base (if s.flags.zf then 205 else 12) s
  | 12 => atPC base 19 (write s .r8 (s.mem.readSize .q (s.regs.rdi+944)))
  | 19 => atPC base 22 (write (cmp s .q s.regs.rdx s.regs.r8) .rdx (s.regs.rdx-s.regs.r8))
  | 22 => atPC base 26 (write (cmp s .q s.regs.rdx 16) .rdx (s.regs.rdx-16))
  | 26 => atPC base 29 (write (sum s s.regs.r8 s.regs.rdi) .r8 (s.regs.r8+s.regs.rdi))
  | 29 => bitScanStep false .q .r10 (s.mem.readSize .q (s.regs.rdi+952)) (addr base 37) s
  | 37 => atPC base 44 (write s .rsi (s.regs.rdi+968))
  | 44 => atPC base 48 (write s .r9 (Value.trunc .d (s.mem.readSize .d (s.regs.r8+s.regs.rdx))))
  | 48 => atPC base 51 (write s .rcx s.regs.r9)
  | 51 => atPC base 56 (write s .rax 1)
  | 56 => atPC base 59 (shift s)
  | 59 =>
    let a := s.regs.rdi+960
    let used := s.mem.readSize .q a
    atPC base 66 (store (cmp s .q used s.regs.rax) .q a (used-s.regs.rax))
  | 66 => atPC base 69 (cmp s .q s.regs.r9 s.regs.r10)
  | 69 => atPC base (if !s.flags.cf then 160 else 71) s
  | 71 => atPC base 74 (write s .rcx s.regs.r9)
  | 74 => atPC base 79 (write s .rax 1)
  | 79 => atPC base 82 (shift s)
  | 82 => atPC base 85 (write (logic s .q (s.regs.rax ^^^ s.regs.rdx)) .rax (s.regs.rax ^^^ s.regs.rdx))
  | 85 => atPC base 89 (write s .r11 (s.regs.r8+s.regs.rax))
  | 89 => atPC base 94 (cmp s .d (s.mem.readSize .d (s.regs.r11+4)) 0)
  | 94 => atPC base (if s.flags.zf then 160 else 96) s
  | 96 => atPC base 99 (write s .rcx (Value.trunc .d (s.mem.readSize .d s.regs.r11)))
  | 99 => atPC base 102 (cmp s .q s.regs.rcx s.regs.r9)
  | 102 => atPC base (if !s.flags.zf then 160 else 104) s
  | 104 => atPC base 108 (write s .rcx (s.mem.readSize .q (s.regs.r11+8)))
  | 108 => atPC base 112 (write s .rdi (s.mem.readSize .q (s.regs.r11+16)))
  | 112 => atPC base 116 (cmp s .q s.regs.rdi (-1))
  | 116 => atPC base (if s.flags.zf then 125 else 118) s
  | 118 => atPC base 123 (store s .q (s.regs.r8+s.regs.rdi+8) s.regs.rcx)
  | 123 => atPC base 129 s
  | 125 => atPC base 129 (store s .q (s.regs.rsi+s.regs.r9*8) s.regs.rcx)
  | 129 => atPC base 133 (cmp s .q s.regs.rcx (-1))
  | 133 => atPC base (if s.flags.zf then 140 else 135) s
  | 135 => atPC base 140 (store s .q (s.regs.r8+s.regs.rcx+16) s.regs.rdi)
  | 140 => atPC base 148 (store s .d (s.regs.r11+4) 0)
  | 148 => atPC base 151 (cmp s .q s.regs.rax s.regs.rdx)
  | 151 => atPC base 155 (if s.flags.cf then write s .rdx s.regs.rax else s)
  | 155 => atPC base 158 (write {s with flags := Flags.inc .q s.regs.r9 s.flags} .r9 (s.regs.r9+1))
  | 158 => atPC base 66 s
  | 160 => atPC base 164 (write s .rdi (s.regs.r8+s.regs.rdx))
  | 164 => atPC base 167 (store s .d s.regs.rdi (Value.trunc .d s.regs.r9))
  | 167 => atPC base 174 (store s .d (s.regs.rdi+4) 1)
  | 174 => atPC base 178 (write s .rcx (s.mem.readSize .q (s.regs.rsi+s.regs.r9*8)))
  | 178 => atPC base 182 (store s .q (s.regs.rdi+8) s.regs.rcx)
  | 182 => atPC base 190 (store s .q (s.regs.rdi+16) (-1))
  | 190 => atPC base 194 (cmp s .q s.regs.rcx (-1))
  | 194 => atPC base (if s.flags.zf then 201 else 196) s
  | 196 => atPC base 201 (store s .q (s.regs.r8+s.regs.rcx+16) s.regs.rdx)
  | 201 => atPC base 205 (store s .q (s.regs.rsi+s.regs.r9*8) s.regs.rdx)
  | 205 => atPC base 207 (write (logic s .d 0) .rax 0)
  | 207 => {write s .rsp (s.regs.rsp+8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

def inst (off : Nat) : Instr := (decode (image.drop off)).getD ⟨.ret, 1⟩

set_option maxHeartbeats 1600000 in
theorem decoded {off : Nat} (member : off ∈ sites) : decode (image.drop off) = some (inst off) := by
  have checked : ∀ k ∈ sites, decode (image.drop k) = some (inst k) := by decide +kernel
  exact checked off member

private def listedInstr : Nat → Instr
  | 0 => ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi }), 3⟩
  | 3 => ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 6 => ⟨.jcc .e (193), 6⟩
  | 12 => ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 944 }), 7⟩
  | 19 => ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩
  | 22 => ⟨.bin .sub .q (.reg .rdx) (.imm (16)), 4⟩
  | 26 => ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
  | 29 => ⟨.bitcnt .bsf .q .r10 (.mem { base := some .rdi, disp := 952 }), 8⟩
  | 37 => ⟨.lea .q .rsi { base := some .rdi, disp := 968 }, 7⟩
  | 44 => ⟨.mov .d (.reg .r9) (.mem { base := some .r8, index := some .rdx }), 4⟩
  | 48 => ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩
  | 51 => ⟨.mov .d (.reg .rax) (.imm (1)), 5⟩
  | 56 => ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | 59 => ⟨.bin .sub .q (.mem { base := some .rdi, disp := 960 }) (.reg .rax), 7⟩
  | 66 => ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩
  | 69 => ⟨.jcc .ae (89), 2⟩
  | 71 => ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩
  | 74 => ⟨.mov .d (.reg .rax) (.imm (1)), 5⟩
  | 79 => ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | 82 => ⟨.bin .xor .q (.reg .rax) (.reg .rdx), 3⟩
  | 85 => ⟨.lea .q .r11 { base := some .r8, index := some .rax }, 4⟩
  | 89 => ⟨.bin .cmp .d (.mem { base := some .r11, disp := 4 }) (.imm (0)), 5⟩
  | 94 => ⟨.jcc .e (64), 2⟩
  | 96 => ⟨.mov .d (.reg .rcx) (.mem { base := some .r11 }), 3⟩
  | 99 => ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
  | 102 => ⟨.jcc .ne (56), 2⟩
  | 104 => ⟨.mov .q (.reg .rcx) (.mem { base := some .r11, disp := 8 }), 4⟩
  | 108 => ⟨.mov .q (.reg .rdi) (.mem { base := some .r11, disp := 16 }), 4⟩
  | 112 => ⟨.bin .cmp .q (.reg .rdi) (.imm (-1)), 4⟩
  | 116 => ⟨.jcc .e (7), 2⟩
  | 118 => ⟨.mov .q (.mem { base := some .r8, index := some .rdi, disp := 8 }) (.reg .rcx), 5⟩
  | 123 => ⟨.jmp (.rel (4)), 2⟩
  | 125 => ⟨.mov .q (.mem { base := some .rsi, index := some .r9, scale := .s8 }) (.reg .rcx), 4⟩
  | 129 => ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩
  | 133 => ⟨.jcc .e (5), 2⟩
  | 135 => ⟨.mov .q (.mem { base := some .r8, index := some .rcx, disp := 16 }) (.reg .rdi), 5⟩
  | 140 => ⟨.mov .d (.mem { base := some .r11, disp := 4 }) (.imm (0)), 8⟩
  | 148 => ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
  | 151 => ⟨.cmov .b .q .rdx (.reg .rax), 4⟩
  | 155 => ⟨.un .inc .q (.reg .r9), 3⟩
  | 158 => ⟨.jmp (.rel (-94)), 2⟩
  | 160 => ⟨.lea .q .rdi { base := some .r8, index := some .rdx }, 4⟩
  | 164 => ⟨.mov .d (.mem { base := some .rdi }) (.reg .r9), 3⟩
  | 167 => ⟨.mov .d (.mem { base := some .rdi, disp := 4 }) (.imm (1)), 7⟩
  | 174 => ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, index := some .r9, scale := .s8 }), 4⟩
  | 178 => ⟨.mov .q (.mem { base := some .rdi, disp := 8 }) (.reg .rcx), 4⟩
  | 182 => ⟨.mov .q (.mem { base := some .rdi, disp := 16 }) (.imm (-1)), 8⟩
  | 190 => ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩
  | 194 => ⟨.jcc .e (5), 2⟩
  | 196 => ⟨.mov .q (.mem { base := some .r8, index := some .rcx, disp := 16 }) (.reg .rdx), 5⟩
  | 201 => ⟨.mov .q (.mem { base := some .rsi, index := some .r9, scale := .s8 }) (.reg .rdx), 4⟩
  | 205 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 207 => ⟨.ret, 1⟩
  | _ => ⟨.ret, 1⟩

set_option maxHeartbeats 3500000 in
private theorem inst_table {off : Nat} (member : off ∈ sites) : inst off = listedInstr off := by
  have checked : ∀ k ∈ sites, inst k = listedInstr k := by decide +kernel
  exact checked off member

theorem addr_add (base : Val) (left right : Nat) :
    addr base left + BitVec.ofNat 64 right = addr base (left+right) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem scan_ok : (Size.q != Size.b) = true := by decide

private theorem cl_mask (v : BitVec 8) : v &&& 255#8 = v := BitVec.and_allOnes

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option linter.unusedSimpArgs false
theorem retire_effect (base : Val) (s : Cpu) (off : Nat) (member : off ∈ sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ sites, canonical (addr base j) = true)
    (ret : off = 207 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (inst off) s = retire base s off := by
  rw [inst_table member]
  have c125 := code 125 (by decide)
  have c129 := code 129 (by decide)
  have c140 := code 140 (by decide)
  have c160 := code 160 (by decide)
  have c201 := code 201 (by decide)
  have c205 := code 205 (by decide)
  have c66 := code 66 (by decide)
  simp only [addr] at c125 c129 c140 c160 c201 c205 c66
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, retire, step, Cpu.stopped, live, Op.lockIllegal, ret,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc,
      Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store, shift,
      Flags.addResult, Flags.subResult, pc, addr, c66, c125, c129, c140, c160, c201, c205,
      allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, bitcntEncodable, scan_ok, cl_mask, BitVec.and_self]
  all_goals try (split <;> simp_all)
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (cases h : s.flags.cf <;> simp [h, live])
  all_goals try rfl

theorem one {base : Val} {s t : Cpu} {off : Nat} (site : off ∈ sites)
    (im : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = addr base off)
    (eval : step (inst off) s = t) : Steps base [observe base off s] s t :=
  nextAt off (inst off) site im live pc (Nat.lt_trans (site_bound site) (by decide))
    (decoded site) eval (.nil t)

end Quic.HeapFree.X86_64
