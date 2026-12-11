import Expected.QuicSlotCall
import X86.Semantics

namespace Quic.Slot.X86_64

open X86 Quic.Put24.Contract

/-- Exact encodings admitted by this scoped frontend. The instruction
    effects and flags come from the pinned x86 semantics. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x09 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩
  | 0x89 :: 0xc8 :: _ => some ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩
  | 0x48 :: 0x3b :: 0x06 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x73 :: 0x1b :: _ => some ⟨.jcc .ae 27, 2⟩
  | 0x48 :: 0x0f :: 0xaf :: 0x02 :: _ => some ⟨.imulr .q .rax (.mem {base := some .rdx}) none, 4⟩
  | 0x48 :: 0x03 :: 0x07 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
  | 0x4d :: 0x8d :: 0x14 :: 0x00 :: _ => some ⟨.lea .q .r10 {base := some .r8, index := some .rax}, 4⟩
  | 0x48 :: 0xc1 :: 0xe9 :: 0x20 :: _ => some ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩
  | 0x41 :: 0x39 :: 0x0a :: _ => some ⟨.bin .cmp .d (.mem {base := some .r10}) (.reg .rcx), 3⟩
  | 0x75 :: 0x07 :: _ => some ⟨.jcc .ne 7, 2⟩
  | 0x41 :: 0x83 :: 0x7a :: 0x04 :: 0x00 :: _ =>
    some ⟨.bin .cmp .d (.mem {base := some .r10, disp := 4}) (.imm 0), 5⟩
  | 0x75 :: 0x02 :: _ => some ⟨.jcc .ne 2, 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x49 :: 0x89 :: 0x01 :: _ => some ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructionAt (off : Nat) : Option Instr := decode ((Registered.image .linuxX86).drop off)

def DecodeSitesExpected : Prop :=
  ∀ p, (p = .linuxX86 ∨ p = .windowsX86 ∨ p = .macosX86) →
    (Registered.retireSites p).all (fun (off, width) =>
      (decode ((Registered.image p).drop off)).any (·.len == width)) = true

def memoryImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range (Registered.image .linuxX86).length).map
    (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def stepAt (base : Val) (s : Cpu) : Option Cpu :=
  if s.ms = none then (fetch base s).map (fun instruction => step instruction s) else none

def prefixStep (s : Cpu) (off : Nat) : Cpu :=
  (instructionAt off).elim s (fun instruction => step instruction s)

def executePrefix (s : Cpu) : Cpu := [0, 3, 5, 8].foldl prefixStep s

def FirstBranchExpected : Prop :=
  ∀ s : Cpu, s.ms = none → canonical (s.rip + 37) = true →
    let handle := s.mem.readSize .q s.regs.rcx
    let count := s.mem.readSize .q s.regs.rsi
    let t := executePrefix s
    t.mem = s.mem ∧ t.ms = none ∧
    t.rip = s.rip + (if index handle < count.toNat then 10 else 37)

end Quic.Slot.X86_64
