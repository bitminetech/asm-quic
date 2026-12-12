import Expected.QuicLayoutContract
import Expected.QuicLayoutImages
import X86.Semantics

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0x7e :: 0x08 :: 0x20 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 32), 5⟩
  | 0x0f :: 0x82 :: 0x59 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b 345, 6⟩
  | 0x48 :: 0x81 :: 0x3e :: 0xc0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 192), 7⟩
  | 0x0f :: 0x82 :: 0x52 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b 338, 6⟩
  | 0x48 :: 0x89 :: 0xd6 :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩
  | 0x48 :: 0x81 :: 0x3f :: 0xc0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi}) (.imm 192), 7⟩
  | 0x0f :: 0x82 :: 0x42 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b 322, 6⟩
  | 0x48 :: 0x83 :: 0x7f :: 0x08 :: 0x01 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 8}) (.imm 1), 5⟩
  | 0x0f :: 0x85 :: 0x37 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 311, 6⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x01 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩
  | 0x74 :: 0x0a :: _ => some ⟨.jcc .e 10, 2⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x02 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm 2), 4⟩
  | 0x0f :: 0x85 :: 0x23 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 291, 6⟩
  | 0x4c :: 0x8b :: 0x47 :: 0x38 :: _ => some ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 56}), 4⟩
  | 0x4d :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
  | 0x0f :: 0x84 :: 0x16 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 278, 6⟩
  | 0x49 :: 0x81 :: 0xf8 :: 0x00 :: 0x00 :: 0x01 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.imm 65536), 7⟩
  | 0x0f :: 0x83 :: 0x09 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 265, 6⟩
  | 0x4c :: 0x8b :: 0x4f :: 0x40 :: _ => some ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 64}), 4⟩
  | 0x4d :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
  | 0x0f :: 0x84 :: 0xfc :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 252, 6⟩
  | 0x49 :: 0x81 :: 0xf9 :: 0x00 :: 0x00 :: 0x10 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.imm 1048576), 7⟩
  | 0x0f :: 0x87 :: 0xef :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 239, 6⟩
  | 0x4c :: 0x8b :: 0x57 :: 0x48 :: _ => some ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 72}), 4⟩
  | 0x49 :: 0x81 :: 0xfa :: 0x00 :: 0x00 :: 0x01 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.imm 65536), 7⟩
  | 0x0f :: 0x82 :: 0xde :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b 222, 6⟩
  | 0x49 :: 0xbb :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .r11) (.imm 1099511627776), 10⟩
  | 0x4d :: 0x39 :: 0xda :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r11), 3⟩
  | 0x0f :: 0x87 :: 0xcb :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 203, 6⟩
  | 0x49 :: 0x8d :: 0x42 :: 0xff :: _ => some ⟨.lea .q .rax {base := some .r10, disp := (-1)}, 4⟩
  | 0x4c :: 0x85 :: 0xd0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .r10), 3⟩
  | 0x0f :: 0x85 :: 0xbe :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 190, 6⟩
  | 0x4c :: 0x39 :: 0x5f :: 0x50 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 80}) (.reg .r11), 4⟩
  | 0x0f :: 0x83 :: 0xb4 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 180, 6⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x58 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}), 4⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x0f :: 0x84 :: 0xa7 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 167, 6⟩
  | 0x4c :: 0x39 :: 0xd8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
  | 0x0f :: 0x83 :: 0x9e :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 158, 6⟩
  | 0x4c :: 0x39 :: 0x5f :: 0x60 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 96}) (.reg .r11), 4⟩
  | 0x0f :: 0x83 :: 0x94 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 148, 6⟩
  | 0x49 :: 0xbb :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x10 :: _ => some ⟨.mov .q (.reg .r11) (.imm 1152921504606846976), 10⟩
  | 0x4c :: 0x39 :: 0x5f :: 0x68 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 104}) (.reg .r11), 4⟩
  | 0x0f :: 0x83 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 128, 6⟩
  | 0x4c :: 0x39 :: 0x5f :: 0x70 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 112}) (.reg .r11), 4⟩
  | 0x73 :: 0x7a :: _ => some ⟨.jcc .ae 122, 2⟩
  | 0x4c :: 0x39 :: 0x5f :: 0x78 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 120}) (.reg .r11), 4⟩
  | 0x73 :: 0x74 :: _ => some ⟨.jcc .ae 116, 2⟩
  | 0x48 :: 0x83 :: 0xbf :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 128}) (.imm 0), 8⟩
  | 0x74 :: 0x6a :: _ => some ⟨.jcc .e 106, 2⟩
  | 0x48 :: 0x83 :: 0xbf :: 0x88 :: 0x00 :: 0x00 :: 0x00 :: 0x01 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 136}) (.imm 1), 8⟩
  | 0x77 :: 0x60 :: _ => some ⟨.jcc .a 96, 2⟩
  | 0x48 :: 0x81 :: 0xbf :: 0xb8 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x80 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 184}) (.imm 8388608), 11⟩
  | 0x73 :: 0x53 :: _ => some ⟨.jcc .ae 83, 2⟩
  | 0x48 :: 0x8b :: 0x87 :: 0x90 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 144}), 7⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x10 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm 16), 4⟩
  | 0x72 :: 0x46 :: _ => some ⟨.jcc .b 70, 2⟩
  | 0x48 :: 0x3d :: 0x00 :: 0x00 :: 0x01 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm 65536), 6⟩
  | 0x77 :: 0x3e :: _ => some ⟨.jcc .a 62, 2⟩
  | 0x49 :: 0x69 :: 0xd0 :: 0xd8 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.imulr .q .rdx (.reg .r8) (some 2520), 7⟩
  | 0x48 :: 0x81 :: 0xc2 :: 0xc8 :: 0x05 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rdx) (.imm 1480), 7⟩
  | 0x49 :: 0x69 :: 0xc9 :: 0x60 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.imulr .q .rcx (.reg .r9) (some 352), 7⟩
  | 0x48 :: 0x8d :: 0x4c :: 0x11 :: 0x3f :: _ => some ⟨.lea .q .rcx {base := some .rcx, index := some .rdx, disp := 63}, 5⟩
  | 0x48 :: 0x83 :: 0xe1 :: 0xc0 :: _ => some ⟨.bin .and .q (.reg .rcx) (.imm (-64)), 4⟩
  | 0x4a :: 0x8d :: 0x04 :: 0x11 :: _ => some ⟨.lea .q .rax {base := some .rcx, index := some .r10}, 4⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | 0x48 :: 0xc7 :: 0x46 :: 0x08 :: 0xc8 :: 0x05 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 1480), 8⟩
  | 0x48 :: 0x89 :: 0x56 :: 0x10 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rdx), 4⟩
  | 0x48 :: 0x89 :: 0x4e :: 0x18 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rcx), 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0xb8 :: 0x06 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 6), 5⟩
  | _ => none

def memoryImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range x86Image.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def byteAt (s : Cpu) (ptr : Address) : Bytes :=
  fun i => UInt8.ofBitVec (s.mem.read (ptr + BitVec.ofNat 64 i))

def key (os : OS) (load : Load os.profile) (s : Cpu) : Registered.Public :=
  publicView load.actualEntry s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
    (s.mem.readSize .q s.regs.rsp) (byteAt s s.regs.rsi) (byteAt s s.regs.rdi)

def observe (s : Cpu) (i : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  ⟨s.rip, [⟨.fetch, s.rip, i.len⟩],
    match i.op with
    | .mov width _ (.mem ea) | .bin .cmp width (.mem ea) _ =>
      [⟨.read, ea.addr s next, width.bytes⟩]
    | .ret => [⟨.read, s.regs.rsp, 8⟩]
    | _ => [],
    match i.op with
    | .mov width (.mem ea) _ => [⟨.write, ea.addr s next, width.bytes⟩]
    | _ => []⟩

inductive Fetched (base : Val) : Cpu → List Observation → Cpu → Prop where
  | ret {s : Cpu} {instruction : Instr}
      (running : s.ms = none) (loaded : fetch base s = some instruction)
      (returns : instruction.op = .ret) :
      Fetched base s [observe s instruction] (step instruction s)
  | next {s t : Cpu} {instruction : Instr} {trace : List Observation}
      (running : s.ms = none) (loaded : fetch base s = some instruction)
      (continues : instruction.op ≠ .ret)
      (tail : Fetched base (step instruction s) trace t) :
      Fetched base s (observe s instruction :: trace) t

structure Entry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  running : s.ms = none
  code : memoryImage load.actualEntry s.mem = x86Image
  pc : s.rip = load.actualEntry
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  configAligned : s.regs.rdi.toNat % 8 = 0
  extentAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  configExtent : (Region.mk s.regs.rdi (key os load s).configExtent).Valid
  extentExtent : (Region.mk s.regs.rsi 16).Valid
  outputExtent : (Region.mk s.regs.rdx (key os load s).outputExtent).Valid
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  codeExtent : (Region.mk load.actualEntry x86Image.length).Valid
  canonicalCode : ∀ i, i < x86Image.length → canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  canonicalConfig : ∀ i, i < (key os load s).configExtent → canonical (s.regs.rdi + BitVec.ofNat 64 i) = true
  canonicalExtent : ∀ i, i < 16 → canonical (s.regs.rsi + BitVec.ofNat 64 i) = true
  canonicalOutput : ∀ i, i < (key os load s).outputExtent → canonical (s.regs.rdx + BitVec.ofNat 64 i) = true
  canonicalStack : ∀ i, i < 8 → canonical (s.regs.rsp + BitVec.ofNat 64 i) = true
  configReadable : ∀ i, i < (key os load s).configExtent → readable (s.regs.rdi + BitVec.ofNat 64 i)
  extentReadable : ∀ i, i < 16 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < (key os load s).outputExtent → writable (s.regs.rdx + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < x86Image.length → executable (load.actualEntry + BitVec.ofNat 64 i)
  outputConfig : (Region.mk s.regs.rdx (key os load s).outputExtent).Disjoint
    ⟨s.regs.rdi, (key os load s).configExtent⟩
  outputExtents : (Region.mk s.regs.rdx (key os load s).outputExtent).Disjoint ⟨s.regs.rsi, 16⟩
  outputStack : (Region.mk s.regs.rdx (key os load s).outputExtent).Disjoint ⟨s.regs.rsp, 8⟩
  outputCode : (Region.mk s.regs.rdx (key os load s).outputExtent).Disjoint
    ⟨load.actualEntry, x86Image.length⟩
  linked : LinkedCall os.profile load s.mem.read
    (fun address n => ∀ i, i < n → executable (address + BitVec.ofNat 64 i))
    ⟨s.regs.rdx, (key os load s).outputExtent⟩

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def registered (os : OS) : Machine os.profile where
  State := Cpu
  image := x86Image
  steps := 76
  admitted := fun load s => Nonempty (Entry os load s)
  publicKey := key os
  configBytes := fun s => byteAt s s.regs.rdi
  fetched := fun load s trace t => Fetched load.actualEntry s trace t
  statusWord := fun s => some s.regs.rax
  read := fun s a => some (UInt8.ofBitVec (s.mem.read a))
  -- The imported X86 model represents no memory metadata beyond byte contents.
  memoryFrame := fun _ _ => True
  returned := fun load s t =>
    t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.Layout.X86_64
