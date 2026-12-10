import Expected.QuicVput2Contract
import Requirements.QuicVput2X86_64Equal

namespace Quic.Vput2.X86_64

open X86 Quic.Put24.Contract Contract

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure State where
  cpu : Cpu
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  machine : ScopedEntry load.actualEntry s.cpu
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = load.actualCall + 5
  directionClear : s.cpu.flags.df = false
  alignment : s.cpu.regs.rsp.toNat % 16 = 8
  returnExtent : (Baseline.Region.mk s.cpu.regs.rsp 9).Valid
  readableInput : ∀ i, i < 8 → s.readable (s.cpu.regs.rdi + BitVec.ofNat 64 i)
  writableOutput : ∀ i, i < 8 → s.writable (s.cpu.regs.rsi + BitVec.ofNat 64 i)
  readableStack : ∀ i, i < 8 → s.readable (s.cpu.regs.rsp + BitVec.ofNat 64 i)
  executableCode : ∀ i, i < 19 → s.executable (load.actualEntry + BitVec.ofNat 64 i)
  codeBytes : ∀ i, i < bytes.length →
    s.cpu.mem.read (load.actualEntry + BitVec.ofNat 64 i) = bytes[i]!.toBitVec
  canonicalInput : ∀ i, i < 8 → canonical (s.cpu.regs.rdi + BitVec.ofNat 64 i) = true
  canonicalOutput : ∀ i, i < 8 → canonical (s.cpu.regs.rsi + BitVec.ofNat 64 i) = true
  canonicalStack : ∀ i, i < 9 → canonical (s.cpu.regs.rsp + BitVec.ofNat 64 i) = true
  canonicalCode : ∀ i, i < 19 → canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  executableContinuation : s.executable (load.actualCall + 5)
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid

def publicKey (os : OS) (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, s.cpu.regs.rdi, s.cpu.regs.rsi, s.cpu.regs.rsp, load.actualCall + 5⟩

def All (os : OS) (P : (load : Load os.profile) → State → Prop) : Prop :=
  ∀ load s, LoadedEntry os load s → P load s

def Projected {os : OS} (load : Load os.profile) (s : State) : Prop :=
  let k := publicKey os load s
  ((List.range 8).map fun i => (runP (program k.entry) i s.cpu).rip) =
    (Contract.fetches os.profile k.entry).map (·.address) ∧
  [(runP (program k.entry) 0 s.cpu).regs.rdi,
   (runP (program k.entry) 4 s.cpu).regs.rsi,
   (runP (program k.entry) 5 s.cpu).regs.rsi + 1,
   (runP (program k.entry) 7 s.cpu).regs.rsp] =
    (Contract.dataAccesses os.profile k).map (·.address)

def ordinary (i : Instr) : Bool :=
  match i.op with
  | .mov .q (.reg .rcx) (.mem _) | .mov .d (.reg .rax) (.reg .rcx)
  | .shift .shr .d (.reg .rax) (.imm8 8) | .bin .or .d (.reg .rax) (.imm 64)
  | .mov .b (.mem _) (.reg .rax) | .mov .b (.mem _) (.reg .rcx)
  | .bin .xor .d (.reg .rax) (.reg .rax) | .ret => true
  | _ => false

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def PriorIndependent : Prop := ∀ b₁ b₂ s₁ s₂, ScopedEntry b₁ s₁ → ScopedEntry b₂ s₂ →
  s₁.mem.readSize .q s₁.regs.rdi = s₂.mem.readSize .q s₂.regs.rdi →
  ∀ i, i < 2 →
    (final b₁ s₁).mem.read (s₁.regs.rsi + BitVec.ofNat 64 i) =
    (final b₂ s₂).mem.read (s₂.regs.rsi + BitVec.ofNat 64 i)

def requirementsFor (os : OS) : Baseline.Requirements := Quic.Put24.Contract.requirements
  { image := bytes
    loading := LoadPreserved os.profile
    status := CallGuarantee
    capacity := All os fun load s => (final load.actualEntry s.cpu).regs.rax ≠ 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All os fun load s => (final load.actualEntry s.cpu).regs.rax ≠ 0 →
      (final load.actualEntry s.cpu).mem = s.cpu.mem
    commits := ReferenceGuarantee ∧ CallGuarantee
    footprint := FrameGuarantee ∧ All os (fun load s => Contract.Footprint os.profile (publicKey os load s))
    abi := CallGuarantee ∧ All os (fun load s =>
      let out := final load.actualEntry s.cpu
      out.rip = load.actualCall + 5 ∧ ambient out = ambient s.cpu)
    execution := Execution
    trace := All os (@Projected os) ∧ PublicTrace
    disclosure := ReferenceGuarantee ∧ FrameGuarantee
    timing := All os fun load s => Projected load s ∧ ∀ timing env other,
      publicKey os load s = publicKey os load other →
      Contract.duration timing env os.profile (publicKey os load s) = Contract.duration timing env os.profile (publicKey os load other)
    interaction := instructions.all ordinary = true }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Vput2.X86_64
