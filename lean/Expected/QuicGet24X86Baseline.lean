import Expected.QuicGet24Contract
import Requirements.QuicGet24X86Equal

namespace Quic.Get24.X86_64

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
  machine : EqualEntry s.cpu load.actualEntry s.readable s.writable s.executable
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = load.actualCall + 5
  canonicalEntry : ∀ i, i < 27 → canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  canonicalRead : ∀ i, i < 3 → canonical (s.cpu.regs.rdi + BitVec.ofNat 64 i) = true
  canonicalWrite : ∀ i, i < 8 → canonical (s.cpu.regs.rsi + BitVec.ofNat 64 i) = true
  canonicalStack : ∀ i, i < 8 → canonical (s.cpu.regs.rsp + BitVec.ofNat 64 i) = true
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid

def publicKey (os : OS) (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, s.cpu.regs.rdi, s.cpu.regs.rsi, s.cpu.regs.rsp,
    s.cpu.mem.readSize .q s.cpu.regs.rsp⟩

def All (os : OS) (P : (load : Load os.profile) → State → Prop) : Prop :=
  ∀ load s, LoadedEntry os load s → P load s

def IsRunning (out : Cpu) : Prop := out.regs.rax = 0 ∧ out.ms = none

/-- Reuse the real projected reads and writes of the reached instruction
prefixes. Fetch addresses and widths are checked against those same PCs. -/
def Trace (os : OS) (load : Load os.profile) (s : State) : Prop :=
  let k := publicKey os load s
  let trace := modeledTrace s.cpu
  trace.map Prod.fst = (fetches os.profile k.entry).map Event.address ∧
  trace.filterMap (fun e => e.2.1.map (fun r => Event.mk .read r.1 r.2) <|>
    e.2.2.map (fun w => Event.mk .write w.1 w.2)) = dataAccesses os.profile k

def ordinary (i : Instr) : Bool :=
  match i.op with
  | .movx .zero .d .b _ (.mem _) => true
  | .shift .shl .d (.reg _) (.imm8 _) => true
  | .bin .or .d (.reg _) (.reg _) => true
  | .mov .q (.mem _) (.reg _) => true
  | .bin .xor .d (.reg .rax) (.reg .rax) => true
  | .ret => true
  | _ => false

/-- RAX and RCX are the only changed integer registers apart from RSP.
The core preserves the entire modeled SIMD, MMX and MXCSR state through
CallGuarantee; arithmetic flags and undefined-bit oracle consumption are
permitted by the core ABI. -/
def stableRegs (s : Cpu) : Regs := { s.regs with rax := 0, rcx := 0, rsp := 0 }

def RegisterFrame : Prop := ∀ s base r w x, EqualEntry s base r w x →
  stableRegs (call s) = stableRegs s

def requirementsFor (os : OS) : Baseline.Requirements := Contract.requirements
  { image := byteImage
    status := All os fun _ s => IsRunning (call s.cpu)
    capacity := All os fun _ s =>
      (call s.cpu).regs.rax ≠ 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All os fun _ s =>
      let out := call s.cpu
      out.regs.rax ≠ 0 → out.mem = s.cpu.mem
    commits := All os fun _ s => ExactEffectAt s.cpu
    footprint := All os fun load s => Footprint os.profile (publicKey os load s) ∧
      Trace os load s ∧ (∀ a, (∀ i, i < 8 → a ≠ s.cpu.regs.rsi + BitVec.ofNat 64 i) →
        (call s.cpu).mem.read a = s.cpu.mem.read a)
    abi := CallGuarantee ∧ RegisterFrame
    execution := All os fun load s =>
      runFetched load.actualEntry s.cpu os.profile.steps = some (call s.cpu)
    trace := All os (Trace os)
    disclosure := ReferenceGuarantee ∧ ExactEffect
    timing := All os fun load s => Trace os load s ∧ ∀ timing env other,
      publicKey os load s = publicKey os load other →
      duration timing env os.profile (publicKey os load s) = duration timing env os.profile (publicKey os load other)
    interaction := instructions.all ordinary = true }
where
  ExactEffectAt (s : Cpu) :=
    (call s).mem = s.mem.writeSize .q s.regs.rsi (referenceValue s) ∧
    IsRunning (call s)

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Get24.X86_64
