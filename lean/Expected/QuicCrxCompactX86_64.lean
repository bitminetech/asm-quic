import X86.Semantics
import Expected.QuicCrxCompactLinked

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load Event)

def rows : List (Nat × List UInt8 × Instr) :=
  [(0, [0x4c, 0x8b, 0x87, 0xa0, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 416}), 7⟩),
   (7, [0x49, 0x83, 0xf8, 0x04], ⟨.bin .cmp .q (.reg .r8) (.imm 4), 4⟩),
   (11, [0x0f, 0x87, 0x33, 0x01, 0x00, 0x00], ⟨.jcc .a 307, 6⟩),
   (17, [0x48, 0x8b, 0x87, 0x90, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 400}), 7⟩),
   (24, [0x4c, 0x8b, 0x8f, 0x98, 0x01, 0x00, 0x00], ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 408}), 7⟩),
   (31, [0x31, 0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   (33, [0x4d, 0x85, 0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   (36, [0x74, 0x54], ⟨.jcc .e 84, 2⟩),
   (38, [0x4c, 0x8d, 0x97, 0xa8, 0x01, 0x00, 0x00], ⟨.lea .q .r10 {base := some .rdi, disp := 424}, 7⟩),
   (45, [0x4d, 0x8b, 0x1a], ⟨.mov .q (.reg .r11) (.mem {base := some .r10}), 3⟩),
   (48, [0x49, 0x8b, 0x52, 0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 8}), 4⟩),
   (52, [0x49, 0x39, 0xd3], ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩),
   (55, [0x0f, 0x83, 0x07, 0x01, 0x00, 0x00], ⟨.jcc .ae 263, 6⟩),
   (61, [0x4d, 0x85, 0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   (64, [0x74, 0x12], ⟨.jcc .e 18, 2⟩),
   (66, [0x4d, 0x85, 0xdb], ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩),
   (69, [0x0f, 0x85, 0xf9, 0x00, 0x00, 0x00], ⟨.jcc .ne 249, 6⟩),
   (75, [0x49, 0x39, 0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩),
   (78, [0x0f, 0x87, 0xf0, 0x00, 0x00, 0x00], ⟨.jcc .a 240, 6⟩),
   (84, [0x4c, 0x89, 0xc1], ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩),
   (87, [0x48, 0xff, 0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   (90, [0x74, 0x1e], ⟨.jcc .e 30, 2⟩),
   (92, [0x49, 0x83, 0xc2, 0x10], ⟨.bin .add .q (.reg .r10) (.imm 16), 4⟩),
   (96, [0x4d, 0x8b, 0x1a], ⟨.mov .q (.reg .r11) (.mem {base := some .r10}), 3⟩),
   (99, [0x4c, 0x39, 0xda], ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩),
   (102, [0x0f, 0x83, 0xd8, 0x00, 0x00, 0x00], ⟨.jcc .ae 216, 6⟩),
   (108, [0x49, 0x8b, 0x52, 0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 8}), 4⟩),
   (112, [0x49, 0x39, 0xd3], ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩),
   (115, [0x72, 0xe2], ⟨.jcc .b (-30), 2⟩),
   (117, [0xe9, 0xca, 0x00, 0x00, 0x00], ⟨.jmp (.rel 202), 5⟩),
   (122, [0x49, 0x39, 0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩),
   (125, [0x0f, 0x87, 0xc1, 0x00, 0x00, 0x00], ⟨.jcc .a 193, 6⟩),
   (131, [0x49, 0x89, 0xc3], ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩),
   (134, [0x49, 0x01, 0xd3], ⟨.bin .add .q (.reg .r11) (.reg .rdx), 3⟩),
   (137, [0x0f, 0x82, 0xb5, 0x00, 0x00, 0x00], ⟨.jcc .b 181, 6⟩),
   (143, [0x49, 0xc1, 0xeb, 0x3e], ⟨.shift .shr .q (.reg .r11) (.imm8 62), 4⟩),
   (147, [0x0f, 0x85, 0xab, 0x00, 0x00, 0x00], ⟨.jcc .ne 171, 6⟩),
   (153, [0x48, 0x81, 0xfa, 0xf0, 0x0f, 0x00, 0x00], ⟨.bin .cmp .q (.reg .rdx) (.imm 4080), 7⟩),
   (160, [0x0f, 0x87, 0x98, 0x00, 0x00, 0x00], ⟨.jcc .a 152, 6⟩),
   (166, [0x4d, 0x85, 0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   (169, [0x0f, 0x84, 0x9b, 0x00, 0x00, 0x00], ⟨.jcc .e 155, 6⟩),
   (175, [0x4c, 0x01, 0xc8], ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩),
   (178, [0x48, 0x89, 0x87, 0x90, 0x01, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 400}) (.reg .rax), 7⟩),
   (185, [0x48, 0xc7, 0x87, 0x98, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 408}) (.imm 0), 11⟩),
   (196, [0x4c, 0x29, 0xca], ⟨.bin .sub .q (.reg .rdx) (.reg .r9), 3⟩),
   (199, [0x31, 0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
   (201, [0x4e, 0x8d, 0x1c, 0x0e], ⟨.lea .q .r11 {base := some .rsi, index := some .r9}, 4⟩),
   (205, [0x48, 0x39, 0xd1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩),
   (208, [0x73, 0x0d], ⟨.jcc .ae 13, 2⟩),
   (210, [0x41, 0x0f, 0xb6, 0x04, 0x0b], ⟨.movx .zero .d .b .rax (.mem {base := some .r11, index := some .rcx}), 5⟩),
   (215, [0x88, 0x04, 0x0e], ⟨.mov .b (.mem {base := some .rsi, index := some .rcx}) (.reg .rax), 3⟩),
   (218, [0x48, 0xff, 0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   (221, [0xeb, 0xee], ⟨.jmp (.rel (-18)), 2⟩),
   (223, [0x4c, 0x8d, 0x97, 0xa8, 0x01, 0x00, 0x00], ⟨.lea .q .r10 {base := some .rdi, disp := 424}, 7⟩),
   (230, [0x4c, 0x89, 0xc1], ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩),
   (233, [0x49, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .r10}) (.imm 0), 7⟩),
   (240, [0x4d, 0x29, 0x4a, 0x08], ⟨.bin .sub .q (.mem {base := some .r10, disp := 8}) (.reg .r9), 4⟩),
   (244, [0x48, 0xff, 0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   (247, [0x74, 0x0d], ⟨.jcc .e 13, 2⟩),
   (249, [0x49, 0x83, 0xc2, 0x10], ⟨.bin .add .q (.reg .r10) (.imm 16), 4⟩),
   (253, [0x4d, 0x29, 0x0a], ⟨.bin .sub .q (.mem {base := some .r10}) (.reg .r9), 3⟩),
   (256, [0x4d, 0x29, 0x4a, 0x08], ⟨.bin .sub .q (.mem {base := some .r10, disp := 8}) (.reg .r9), 4⟩),
   (260, [0xeb, 0xee], ⟨.jmp (.rel (-18)), 2⟩),
   (262, [0x48, 0x83, 0xbf, 0xb0, 0x01, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 432}) (.imm 0), 8⟩),
   (270, [0x75, 0x3a], ⟨.jcc .ne 58, 2⟩),
   (272, [0x49, 0xff, 0xc8], ⟨.un .dec .q (.reg .r8), 3⟩),
   (275, [0x4c, 0x89, 0x87, 0xa0, 0x01, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdi, disp := 416}) (.reg .r8), 7⟩),
   (282, [0x4c, 0x8d, 0x97, 0xa8, 0x01, 0x00, 0x00], ⟨.lea .q .r10 {base := some .rdi, disp := 424}, 7⟩),
   (289, [0x4d, 0x85, 0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   (292, [0x74, 0x24], ⟨.jcc .e 36, 2⟩),
   (294, [0x49, 0x8b, 0x42, 0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .r10, disp := 16}), 4⟩),
   (298, [0x49, 0x8b, 0x4a, 0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 24}), 4⟩),
   (302, [0x49, 0x89, 0x02], ⟨.mov .q (.mem {base := some .r10}) (.reg .rax), 3⟩),
   (305, [0x49, 0x89, 0x4a, 0x08], ⟨.mov .q (.mem {base := some .r10, disp := 8}) (.reg .rcx), 4⟩),
   (309, [0x49, 0x83, 0xc2, 0x10], ⟨.bin .add .q (.reg .r10) (.imm 16), 4⟩),
   (313, [0x49, 0xff, 0xc8], ⟨.un .dec .q (.reg .r8), 3⟩),
   (316, [0xeb, 0xe3], ⟨.jmp (.rel (-29)), 2⟩),
   (318, [0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   (323, [0xc3], ⟨.ret, 1⟩),
   (324, [0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   (329, [0xc3], ⟨.ret, 1⟩),
   (330, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (332, [0xc3], ⟨.ret, 1⟩)]

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def width (off : Nat) : Nat :=
  ((rows.find? (fun row => row.1 == off)).map (fun row => row.2.1.length)).getD 0

def decode (b : List UInt8) : Option Instr :=
  (rows.find? (fun row => row.2.1 == b)).map (·.2.2)

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((List.range (width (s.rip - base).toNat)).map
    (fun i => UInt8.ofBitVec (s.mem.read (offset s.rip i))))

def observe (i : Instr) (s : Cpu) : Observation :=
  let next := offset s.rip i.len
  let data := match i.op with
    | .mov .q _ (.mem ea) => [Event.mk .read (ea.addr s next) 8]
    | .movx .zero .d .b _ (.mem ea) => [Event.mk .read (ea.addr s next) 1]
    | .mov .q (.mem ea) _ => [Event.mk .write (ea.addr s next) 8]
    | .mov .b (.mem ea) _ => [Event.mk .write (ea.addr s next) 1]
    | .bin .sub .q (.mem ea) _ =>
      [Event.mk .read (ea.addr s next) 8, Event.mk .write (ea.addr s next) 8]
    | .bin .cmp .q (.mem ea) _ => [Event.mk .read (ea.addr s next) 8]
    | .ret => [Event.mk .read s.regs.rsp 8]
    | _ => []
  ⟨⟨.fetch, s.rip, i.len⟩, data, []⟩

structure State where
  cpu : Cpu
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  outside : List (Region × Bool)

def step (base returnPC : Word) (s : State) (o : Observation) (t : State) : Prop :=
  s.cpu.rip ≠ returnPC ∧ s.cpu.ms = none ∧
    ∃ i, fetch base s.cpu = some i ∧ (∀ j < i.len, s.executable (offset s.cpu.rip j)) ∧
      o = observe i s.cpu ∧ t = {s with cpu := X86.step i s.cpu}

def key {p : Profile} (l : Load p) (s : State) : Public :=
  let r := s.cpu.regs
  ⟨r.rdi, r.rsi, r.rsp, l.actualEntry, resume l⟩

def Image (base : Val) (s : State) : Prop :=
  ∀ j : Fin x86Bytes.length, s.cpu.mem.read (offset base j) = x86Bytes[j].toBitVec ∧
    s.executable (offset base j)

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  pc : s.cpu.rip = l.actualEntry
  live : s.cpu.ms = none
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = resume l
  image : Image l.actualEntry s
  callerExec : ∀ j < os.profile.callLength + 3, s.executable (offset l.actualCall j)
  returnCanonical : canonical (resume l) = true
  canonicalStack : ∀ i ≤ 8, canonical (offset s.cpu.regs.rsp i) = true
  canonicalCode : ∀ i ≤ x86Bytes.length, canonical (offset l.actualEntry i) = true
  read : ∀ r ∈ [spaceLoan (key l s), blockLoan (key l s), stackLoan os.profile (key l s)],
    ∀ a, r.Contains a → s.readable a ∧ canonical a = true
  write : ∀ r ∈ [spaceLoan (key l s), blockLoan (key l s)],
    ∀ a, r.Contains a → s.writable a ∧ canonical a = true

def frame (s t : State) : Prop :=
  let r := t.cpu.regs
  let old := s.cpu.regs
  let saved := { r with
    rax := old.rax, rcx := old.rcx, rdx := old.rdx, r8 := old.r8,
    r9 := old.r9, r10 := old.r10, r11 := old.r11, rsp := old.rsp }
  {t.cpu with
    regs := saved, rip := s.cpu.rip, flags := s.cpu.flags, mem := s.cpu.mem
    oracle := s.cpu.oracle} = s.cpu ∧
  t.cpu.flags.df = s.cpu.flags.df ∧ {t with cpu := s.cpu} = s

def machine (os : OS) : Machine os.profile where
  State := State
  image := linkedImage os.profile
  key := key
  entry := Loaded os
  outside := State.outside
  step := fun l => step l.actualEntry (resume l)
  byte := (·.cpu.mem.read)
  complete := fun l s => s.cpu.rip = resume l
  abi := fun l s t => t.cpu.rip = resume l ∧ t.cpu.ms = none ∧
    t.cpu.regs.rsp = offset s.cpu.regs.rsp 8 ∧ frame s t
  status := (·.cpu.regs.rax)

def LinuxExpected : Prop := Baseline.Equal (requirements (machine .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (machine .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (machine .windows))

end Quic.CrxCompact.X86_64
