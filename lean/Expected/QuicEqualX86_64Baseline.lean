import Expected.QuicEqualX86_64

namespace Quic.Equal.X86_64
open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

/-- The x86 instruction model has byte storage without page permissions.
The platform supplies mapped, ordinary RAM and executable grants separately. -/
structure Permissions where
  read : Address → Nat → Prop
  write : Address → Nat → Prop
  exec : Address → Nat → Prop

structure PlatformState where
  cpu : Cpu
  access : Permissions

def key {os : OS} (load : Load os.profile) (s : PlatformState) : Registered.Public :=
  let cpu := s.cpu
  ⟨load.actualEntry, cpu.regs.rdi, cpu.regs.rsi, cpu.regs.rdx, cpu.regs.rcx, cpu.regs.rsp,
    continuation load, (cpu.mem.readSize .q cpu.regs.rdx).toNat⟩

structure Admitted (os : OS) (load : Load os.profile) (s : PlatformState) : Prop where
  pc : s.cpu.rip = load.actualEntry
  live : s.cpu.ms = none
  imageLoaded : HasImage load.actualEntry s.cpu.mem
  firstAligned : s.cpu.regs.rdi.toNat % 8 = 0
  secondAligned : s.cpu.regs.rsi.toNat % 8 = 0
  loopTarget : canonical (address load.actualEntry 9) = true
  exitTarget : canonical (address load.actualEntry 38) = true
  returnTarget : canonical (continuation load) = true
  stackAligned : s.cpu.regs.rsp.toNat % 16 = 8
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = continuation load
  resumedOutside : (continuation load - load.actualEntry).toNat ≥ 68
  linked : Linked os.profile load s.cpu.mem.read s.access.exec
    s.cpu.regs.rdx s.cpu.regs.rcx (s.cpu.regs.rsp + 8)
  leases : ∃ external, Leases os.profile (key (os := os) load s) external
  codeExec : ∀ p width, InsideAccess (code os.profile (key (os := os) load s)) p width →
    s.access.exec p width
  dataRead : ∀ r ∈ dataReads os.profile (key (os := os) load s), ∀ p width, InsideAccess r p width →
    s.access.read p width
  dataWrite : ∀ p width, InsideAccess (resultRegion (key (os := os) load s)) p width →
    s.access.write p width

def observedTrace (k : Registered.Public) : List Registered.Event :=
  [atOffset k.entry 0 (some (k.countPointer, 8)), atOffset k.entry 3] ++
    loopTrace k.entry k.a k.b k.output k.stack k.count

def Observes {os : OS} (load : Load os.profile) (s : PlatformState)
    (trace : List Registered.Event) (out : PlatformState) : Prop :=
  Executes load.actualEntry trace s.cpu out.cpu ∧
  out.cpu.rip = continuation load ∧ out.access = s.access ∧
  ∀ event ∈ trace, event.pc ≠ continuation load ∧ s.access.exec event.pc event.fetch ∧
    (∀ p w, event.read = some (p,w) → s.access.read p w) ∧
    (∀ p w, event.write = some (p,w) → s.access.write p w)

def memoryFrame (s t : PlatformState) : Prop :=
  ∀ a, (∀ i, i < 8 → a ≠ address s.cpu.regs.rcx i) → t.cpu.mem.read a = s.cpu.mem.read a

def outputOnly {os : OS} (load : Load os.profile) (before after : PlatformState) : Prop :=
  let k := key (os := os) load before
  after.cpu.regs.rax = 0 ∧ after.cpu.regs.rdx = 0 ∧ after.cpu.regs.r8 = 0 ∧ after.cpu.regs.r9 = 0 ∧
  after.cpu.regs.rdi = address k.a k.count ∧ after.cpu.regs.rsi = address k.b k.count ∧
  after.cpu.regs.rcx = k.output ∧ after.cpu.flags = scrubFlags before.cpu.flags ∧
  after.cpu.oracle.bits = before.cpu.oracle.bits ∧
  after.cpu.oracle.cursor = before.cpu.oracle.cursor + 3*k.count + 1 ∧
  after.cpu.mem = before.cpu.mem.writeSize .q k.output (reference before.cpu.mem.read k.a k.b k.count).2

def continued {os : OS} (load : Load os.profile) (s t : PlatformState) : Prop :=
  t.cpu.rip = continuation load ∧ t.cpu.ms = none ∧ t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧
  ambient t.cpu = ambient s.cpu ∧ t.access = s.access ∧
  ∃ call ∈ incoming os.profile, ∃ offset, offset ≥ 8 ∧
    load.actualCall + BitVec.ofInt 64 (-(Int.ofNat call.offset)) = load.actualEntry ∧
    continuation load = load.actualCall + BitVec.ofNat 64 call.call.length ∧
    decodeResume os.profile call.first call.second = some offset ∧
    t.cpu.mem.readSize .q (t.cpu.regs.rsp + BitVec.ofNat 64 offset) =
      t.cpu.mem.readSize .q s.cpu.regs.rcx

def registered (os : OS) : Machine os.profile where
  State := PlatformState
  image := image
  admitted := Admitted os
  publicKey := key (os := os)
  bytes := fun s => s.cpu.mem.read
  interaction := fun events =>
    events.filterMap fun e => if 0 < e.fetch then none else some .os
  observed := Observes (os := os)
  status := fun s => s.cpu.regs.rax
  frame := fun _ => memoryFrame
  returned := continued (os := os)
  disclosure := outputOnly (os := os)
  writtenWord := fun s => s.cpu.mem.readSize .q
  leases := fun load s external => Leases os.profile (key (os := os) load s) external
  bound := fun n => 10 * n + 12

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Equal.X86_64
