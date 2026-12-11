import Expected.QuicBytesIsARM64Call
import Expected.QuicBytesIsBaseline

namespace Quic.BytesIs.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract hiding Event

def key {os : OS} (load : Load os.profile) (s : State) : Registered.Public :=
  ⟨load.actualEntry, destination load, s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2,
    s.readReg64 .x3, s.readReg64 .x4, s.sp, load.actualCall + 4, (count s).toNat, (extent s).toNat⟩

structure BaselineEntry (os : OS) (load : Load os.profile) (s : State) : Prop extends
    Admitted os load s where
  stackAlignment : s.sp.toNat % 16 = 0
  loans : ∃ external, Registered.Leases os.profile (key (os := os) load s) external

def liftEvent (e : Equal.ARM64.Event) : Equal.Registered.Event := ⟨e.1, 4, e.2.1, e.2.2⟩

def observes {os : OS} (load : Load os.profile) (s : State) (events : List Equal.Registered.Event) (t : State) : Prop :=
  ∃ trace, Invocation load.actualEntry (destination load) trace s t ∧
    events = trace.map liftEvent ∧ t.pc = load.actualCall + 4 ∧
    ∀ e ∈ events, (e : Equal.Registered.Event).pc ≠ load.actualCall + 4

def visibleMemory (s t : State) : Prop :=
  t.mem = s.mem.write64 (s.readReg64 .x4)
    (reference s.mem.read8 (s.readReg64 .x0) (s.readReg64 .x2) (count s).toNat (extent s).toNat).2

def memoryFrame (s t : State) : Prop :=
  ∀ a, (∀ i, i < 8 → a ≠ Equal.address (s.readReg64 .x4) i) →
    t.mem.read8 a = s.mem.read8 a

def transfer {os : OS} (load : Load os.profile) (s : State) (events : List Equal.Registered.Event) (t : State) : Prop :=
  (count s ≠ extent s → ∃ trace, Executes load.actualEntry jumpWord trace s t ∧ events = trace.map liftEvent) ∧
  (count s = extent s → ∃ headTrace suffix mid,
    Executes load.actualEntry jumpWord headTrace s mid ∧
    Equal.ARM64.Entry (destination load) mid ∧
    Equal.ARM64.Executes (destination load) suffix mid t ∧
    events = (headTrace ++ suffix).map liftEvent)

def registered (os : OS) : Registered.Machine os.profile where
  State := State
  image := (words jumpWord).flatMap fun w => (List.range 4).map fun i => UInt8.ofNat (w.toNat >>> (8*i))
  admitted := BaselineEntry os
  publicKey := key (os := os)
  bytes := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := fun s => s.readReg64 .x0
  frame := fun _ => memoryFrame
  abi := fun load s t => t.pc = load.actualCall + 4 ∧ t.status = .Running ∧ t.sp = s.sp ∧ Equal.ARM64.Frame s t
  disclosure := fun _ => visibleMemory
  transferred := transfer (os := os)
  observed := observes (os := os)
  interactions := fun trace => trace.filterMap fun e => if e.fetch = 4 then none else some .os
  bound := fun n => 7*n + 20

def LinuxEqual : Prop := Equal (Registered.requirements (registered .linux))
def WindowsEqual : Prop := Equal (Registered.requirements (registered .windows))
def MacosEqual : Prop := Equal (Registered.requirements (registered .macos))

end Quic.BytesIs.ARM64
