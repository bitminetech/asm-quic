import Expected.QuicBytesIsX86_64Call
import Expected.QuicBytesIsBaseline

namespace Quic.BytesIs.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract hiding Event
open Quic.Equal (Address)

def key {os : OS} (load : Load os.profile) (s : Cpu) : Registered.Public :=
  ⟨load.actualEntry, destination load, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rcx,
    s.regs.r8, s.regs.rsp, load.actualCall + 5, (count s).toNat, (extent s).toNat⟩

structure BaselineEntry (os : OS) (load : Load os.profile) (s : Cpu) : Prop extends
    Admitted os load s where
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  loans : ∃ external, Registered.Leases os.profile (key (os := os) load s) external

def observes {os : OS} (load : Load os.profile) (s : Cpu) (events : List Event) (t : Cpu) : Prop :=
  Invocation load.actualEntry (destination load) events s t ∧ t.rip = load.actualCall + 5 ∧
    ∀ e ∈ events, (e : Event).pc ≠ load.actualCall + 5

def visibleMemory (s t : Cpu) : Prop :=
  t.mem = s.mem.writeSize .q s.regs.r8
    (reference s.mem.read s.regs.rdi s.regs.rdx (count s).toNat (extent s).toNat).2

def memoryFrame (s t : Cpu) : Prop :=
  ∀ a, (∀ i, i < 8 → a ≠ Equal.address s.regs.r8 i) →
    t.mem.read a = s.mem.read a

def transfer {os : OS} (load : Load os.profile) (s : Cpu) (events : List Equal.Registered.Event) (t : Cpu) : Prop :=
  (count s ≠ extent s → ∃ trace, Executes load.actualEntry trace s t ∧ events = trace) ∧
  (count s = extent s → ∃ headTrace suffix mid,
    Executes load.actualEntry headTrace s mid ∧
    Equal.X86_64.Entry (destination load) mid ∧
    Equal.X86_64.Executes (destination load) suffix mid t ∧
    events = headTrace ++ suffix)

def registered (os : OS) : Registered.Machine os.profile where
  State := Cpu
  image := image
  admitted := BaselineEntry os
  publicKey := key (os := os)
  bytes := fun s => s.mem.read
  word := fun s => s.mem.readSize .q
  status := fun s => s.regs.rax
  frame := fun _ => memoryFrame
  abi := fun load s t => t.rip = load.actualCall + 5 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ ambient t = ambient s
  disclosure := fun _ => visibleMemory
  transferred := transfer (os := os)
  observed := observes (os := os)
  interactions := fun trace => trace.filterMap fun e => if 0 < e.fetch ∧ e.fetch ≤ 15 then none else some .os
  bound := fun n => 10*n + 21

def LinuxEqual : Prop := Equal (Registered.requirements (registered .linux))
def WindowsEqual : Prop := Equal (Registered.requirements (registered .windows))
def MacosEqual : Prop := Equal (Registered.requirements (registered .macos))

end Quic.BytesIs.X86_64
