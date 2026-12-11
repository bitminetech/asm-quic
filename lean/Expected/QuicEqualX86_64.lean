import Models.QuicEqualX86_64
import Expected.QuicEqualReference

namespace Quic.Equal.X86_64
open X86 Registered

def getAcc (s : Cpu) : Address := (s.regs.r8.setWidth 32).setWidth 64

def opAt : Nat → Instr
  | 0 => ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩
  | 3 => ⟨.mov .d (.reg .r8) (.imm 0), 6⟩
  | 9 => ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 12 => ⟨.jcc .e 24, 2⟩
  | 14 => ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩
  | 17 => ⟨.movx .zero .d .b .r9 (.mem {base := some .rsi}), 4⟩
  | 21 => ⟨.bin .xor .d (.reg .rax) (.reg .r9), 3⟩
  | 24 => ⟨.bin .or .d (.reg .r8) (.reg .rax), 3⟩
  | 27 => ⟨.un .inc .q (.reg .rdi), 3⟩
  | 30 => ⟨.un .inc .q (.reg .rsi), 3⟩
  | 33 => ⟨.un .dec .q (.reg .rdx), 3⟩
  | 36 => ⟨.jmp (.rel (-29)), 2⟩
  | 38 => ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
  | 43 => ⟨.bin .cmp .d (.reg .r8) (.imm 0), 4⟩
  | 47 => ⟨.setcc .e (.reg .rax), 3⟩
  | 50 => ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩
  | 53 => ⟨.mov .d (.reg .r8) (.imm 0), 6⟩
  | 59 => ⟨.mov .d (.reg .r9) (.imm 0), 6⟩
  | 65 => ⟨.bin .sub .d (.reg .rax) (.reg .rax), 2⟩
  | 67 => ⟨.ret, 1⟩
  | _ => ⟨.ret, 0⟩

def atOffset (base : Address) (off : Nat) (read write : Option (Address × Nat) := none) : Event :=
  ⟨address base off, widthAt off, read, write⟩

def entryTrace (base : Address) (s : Cpu) : List Event :=
  [atOffset base 0 (some (s.regs.rdx, 8)), atOffset base 3]

def iteration (base a b : Address) : List Event :=
  [atOffset base 9, atOffset base 12, atOffset base 14 (some (a, 1)),
   atOffset base 17 (some (b, 1)), atOffset base 21, atOffset base 24,
   atOffset base 27, atOffset base 30, atOffset base 33, atOffset base 36]

def conclusion (base output stack : Address) : List Event :=
  [atOffset base 9, atOffset base 12, atOffset base 38, atOffset base 43,
   atOffset base 47, atOffset base 50 none (some (output, 8)), atOffset base 53,
   atOffset base 59, atOffset base 65, atOffset base 67 (some (stack, 8))]

def loopTrace (base a b output stack : Address) : Nat → List Event
  | 0 => conclusion base output stack
  | n + 1 => iteration base a b ++ loopTrace base (address a 1) (address b 1) output stack n

def traceAt (base : Address) (s : Cpu) : List Event :=
  entryTrace base s ++ loopTrace base s.regs.rdi s.regs.rsi s.regs.rcx s.regs.rsp
    (s.mem.readSize .q s.regs.rdx).toNat

def stableRegs (r : Regs) : Regs :=
  {r with rax := 0, rdi := 0, rsi := 0, rdx := 0, r8 := 0, r9 := 0, rsp := 0}

def ambient (s : Cpu) : Cpu :=
  {s with regs := stableRegs s.regs, rip := 0, mem := default, flags := default, oracle := default}

def scrubFlags (flags : Flags) : Flags :=
  {flags with cf := false, pf := true, af := false, zf := true, sf := false, of := false}

structure Entry (base : Address) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  image : HasImage base s.mem
  loopTarget : canonical (address base 9) = true
  exitTarget : canonical (address base 38) = true
  target : canonical (s.mem.readSize .q s.regs.rsp) = true
  codeApart : ∀ i, i < 8 → ∀ j, j < 68 → address s.regs.rcx i ≠ address base j
  stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rcx i ≠ address s.regs.rsp j

def CallExpected : Prop :=
  ∀ base s, Entry base s → ∃ out, Executes base (traceAt base s) s out ∧
    (traceAt base s).length = 10 * (s.mem.readSize .q s.regs.rdx).toNat + 12 ∧
    out.rip = s.mem.readSize .q s.regs.rsp ∧ out.ms = none ∧
    out.regs.rax = 0 ∧ out.regs.rdx = 0 ∧ out.regs.r8 = 0 ∧ out.regs.r9 = 0 ∧
    out.regs.rdi = address s.regs.rdi (s.mem.readSize .q s.regs.rdx).toNat ∧
    out.regs.rsi = address s.regs.rsi (s.mem.readSize .q s.regs.rdx).toNat ∧
    out.regs.rsp = s.regs.rsp + 8 ∧ out.regs.rcx = s.regs.rcx ∧
    out.flags = scrubFlags s.flags ∧ ambient out = ambient s ∧
    out.oracle.bits = s.oracle.bits ∧
    out.oracle.cursor = s.oracle.cursor + 3 * (s.mem.readSize .q s.regs.rdx).toNat + 1 ∧
    out.mem = s.mem.writeSize .q s.regs.rcx
      (reference s.mem.read s.regs.rdi s.regs.rsi (s.mem.readSize .q s.regs.rdx).toNat).2

end Quic.Equal.X86_64
