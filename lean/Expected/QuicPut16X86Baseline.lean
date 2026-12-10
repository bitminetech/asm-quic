import Expected.QuicPut16Contract
import Requirements.QuicPut16X86_64Equal

namespace Quic.Put16.X86_64

open X86 Contract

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
  machine : Entry load.actualEntry s.cpu
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = load.actualCall + 5
  alignment : s.cpu.regs.rsp.toNat % 16 = 8
  returnExtent : (Baseline.Region.mk s.cpu.regs.rsp 9).Valid
  readableInput : ∀ i, i < 8 → s.readable (s.cpu.regs.rdi + BitVec.ofNat 64 i)
  writableOutput : ∀ i, i < 2 → s.writable (s.cpu.regs.rsi + BitVec.ofNat 64 i)
  readableStack : ∀ i, i < 8 → s.readable (s.cpu.regs.rsp + BitVec.ofNat 64 i)
  executableCode : ∀ i, i < 12 → s.executable (load.actualEntry + BitVec.ofNat 64 i)
  canonicalInput : ∀ i, i < 8 → canonical (s.cpu.regs.rdi + BitVec.ofNat 64 i) = true
  canonicalOutput : ∀ i, i < 2 → canonical (s.cpu.regs.rsi + BitVec.ofNat 64 i) = true
  canonicalStack : ∀ i, i < 9 → canonical (s.cpu.regs.rsp + BitVec.ofNat 64 i) = true
  canonicalCode : ∀ i, i < 12 → canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  executableContinuation : s.executable (load.actualCall + 5)
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid

def publicKey (os : OS) (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, s.cpu.regs.rdi, s.cpu.regs.rsi, s.cpu.regs.rsp, load.actualCall + 5⟩

def All (os : OS) (P : (load : Load os.profile) → State → Prop) : Prop :=
  ∀ load s, LoadedEntry os load s → P load s

def Projected {os : OS} (load : Load os.profile) (s : State) : Prop :=
  let k := publicKey os load s
  ((List.range 5).map fun i => (runFetched k.entry s.cpu i).map Cpu.rip) =
    (fetches os.profile k.entry).map (fun e => some e.address) ∧
  [(runFetched k.entry s.cpu 0).map (fun t => t.regs.rdi),
   (runFetched k.entry s.cpu 2).map (fun t => t.regs.rsi),
   (runFetched k.entry s.cpu 4).map (fun t => t.regs.rsp)] =
    (dataAccesses os.profile k).map (fun e => some e.address)

def ordinary (i : Instr) : Bool :=
  match i.op with
  | .mov .d (.reg .rcx) (.mem _) | .rot .rol .w (.reg .rcx) (.imm8 8)
  | .mov .w (.mem _) (.reg .rcx) | .bin .xor .d (.reg .rax) (.reg .rax)
  | .ret => true
  | _ => false

def ExactEffect : Prop := ∀ base s, Entry base s →
  (final base s).mem = (s.mem.write s.regs.rsi (s.mem.read (s.regs.rdi + 1))).write
    (s.regs.rsi + 1) (s.mem.read s.regs.rdi)

def stableRegs (s : Cpu) : Regs := { s.regs with rax := 0, rcx := 0, rsp := 0 }

def requirementsFor (os : OS) : Baseline.Requirements := Contract.requirements
  { image := bytes
    loading := LoadPreserved os.profile
    status := CallGuarantee
    capacity := All os fun load s => (final load.actualEntry s.cpu).regs.rax ≠ 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All os fun load s => (final load.actualEntry s.cpu).regs.rax ≠ 0 →
      (final load.actualEntry s.cpu).mem = s.cpu.mem
    commits := ExactEffect ∧ CallGuarantee
    footprint := FrameGuarantee ∧ All os (fun load s => Footprint os.profile (publicKey os load s))
    abi := CallGuarantee ∧ All os (fun load s =>
      let out := final load.actualEntry s.cpu
      out.rip = load.actualCall + 5 ∧ stableRegs out = stableRegs s.cpu)
    execution := Execution
    trace := All os (@Projected os) ∧ PublicTrace
    disclosure := ReferenceGuarantee ∧ ExactEffect
    timing := All os fun load s => Projected load s ∧ ∀ timing env other,
      publicKey os load s = publicKey os load other →
      duration timing env os.profile (publicKey os load s) = duration timing env os.profile (publicKey os load other)
    interaction := instructions.all ordinary = true }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Put16.X86_64
