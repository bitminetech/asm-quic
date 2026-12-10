import Expected.QuicSpaceContract
import X86.Semantics

namespace Quic.Space.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def input (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi

def memoryImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range 22).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

/-- Scoped decode of the externally checked encodings. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x07 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
  | 0x48 :: 0x69 :: 0xc0 :: 0xf0 :: 0x01 :: 0x00 :: 0x00 :: _ =>
      some ⟨.imulr .q .rax (.reg .rax) (some 496), 7⟩
  | 0x48 :: 0x05 :: 0x58 :: 0x01 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .add .q (.reg .rax) (.imm 344), 6⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)

inductive Fetched (base : Val) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {instruction : Instr} {events : List TraceEvent}
      (running : s.ms = none) (loaded : fetch base s = some instruction)
      (tail : Fetched base (step instruction s) events t) :
      Fetched base s (observe s instruction :: events) t

structure Entry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  running : s.ms = none
  code : memoryImage load.actualEntry s.mem = image os.profile
  pc : s.rip = load.actualEntry
  index : validIndex (input s)
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  inputExtent : (Region.mk s.regs.rdi 8).Valid
  outputExtent : (Region.mk s.regs.rsi 8).Valid
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  codeExtent : (Region.mk load.actualEntry 22).Valid
  inputReadable : ∀ i, i < 8 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.rsi + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 22 → executable (load.actualEntry + BitVec.ofNat 64 i)
  outputInput : (Region.mk s.regs.rsi 8).Disjoint ⟨s.regs.rdi, 8⟩
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 22 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  linked : LinkedCall os.profile load s.mem.read
  continuationExtent : (Region.mk load.actualCall (callExtent os.profile)).Valid
  executableCall : ∀ i, i < callExtent os.profile → executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Region.mk s.regs.rsi 8).Disjoint ⟨load.actualCall, callExtent os.profile⟩

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  admitted := fun load s => Nonempty (Entry os load s)
  publicKey := fun load s => ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rsp, load.actualCall + 5⟩
  fetched := fun load s events t => events.length = 6 ∧ Fetched load.actualEntry s events t
  input := input
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.rsi
  outputBytes := fun s t i => some (t.mem.read (s.regs.rsi + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.regs.rsi + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.Space.X86_64
