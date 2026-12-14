import Expected.QuicEqualARM64
import Expected.QuicEqualBaseline

namespace Quic.Equal.ARM64
open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def key {os : OS} (load : Load os.profile) (s : State) : Registered.Public :=
  ⟨load.actualEntry, getA s, getB s, getCount s, getOutput s, s.sp, continuation load,
    (s.mem.read64 (getCount s)).toNat⟩

structure Admitted (os : OS) (load : Load os.profile) (s : State) : Prop where
  pc : s.pc = load.actualEntry
  running : s.status = .Running
  image : HasImage load.actualEntry s.mem
  firstAligned : (getA s).toNat % 8 = 0
  secondAligned : (getB s).toNat % 8 = 0
  countRead : s.mem.canRead (getCount s) 8 = true
  firstRead : ∀ i, i < (key (os := os) load s).count →
    s.mem.canRead (address (getA s) i) 1 = true
  secondRead : ∀ i, i < (key (os := os) load s).count →
    s.mem.canRead (address (getB s) i) 1 = true
  outputWrite : s.mem.canWrite (getOutput s) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = continuation load
  resumedOutside : (continuation load - load.actualEntry).toNat ≥ 68
  linked : Linked os.profile load s.mem.read8 (fun p n => s.mem.canExec p n = true)
    (getCount s) (getOutput s) s.sp
  leases : ∃ external, Leases os.profile (key (os := os) load s) external

def observedEvent (event : Event) : Registered.Event := ⟨event.1, 4, event.2.1, event.2.2⟩

def observedTrace (k : Registered.Public) : List Registered.Event :=
  ([(k.entry, some (k.countPointer, 8), none), (site k.entry 1, none, none)] ++
    loopTrace k.entry k.a k.b k.output k.count).map observedEvent

def Observes {os : OS} (load : Load os.profile) (s : State)
    (trace : List Registered.Event) (out : State) : Prop :=
  ∃ events, Executes load.actualEntry events s out ∧ trace = events.map observedEvent ∧
    out.pc = continuation load ∧ ∀ event ∈ events, event.1 ≠ continuation load

def memoryFrame (s t : State) : Prop :=
  ∀ a, (∀ i, i < 8 → a ≠ address (getOutput s) i) → t.mem.read8 a = s.mem.read8 a

def outputOnly {os : OS} (load : Load os.profile) (before after : State) : Prop :=
  let k := key (os := os) load before
  Scrubbed after ∧ getA after = 0 ∧ getB after = address k.b k.count ∧
    getOutput after = k.output ∧ getCount after = 0 ∧
    after.mem = before.mem.write64 k.output (reference before.mem.read8 k.a k.b k.count).2

def continued {os : OS} (load : Load os.profile) (s t : State) : Prop :=
  t.pc = continuation load ∧ t.status = .Running ∧ t.sp = s.sp ∧ Frame s t ∧
  ∃ call ∈ incoming os.profile, ∃ offset, offset ≥ 8 ∧
    load.actualCall + BitVec.ofInt 64 (-(Int.ofNat call.offset)) = load.actualEntry ∧
    continuation load = load.actualCall + BitVec.ofNat 64 call.call.length ∧
    decodeResume os.profile call.first call.second = some offset ∧
    t.mem.read64 (s.sp + BitVec.ofNat 64 offset) = t.mem.read64 (getOutput s)

def registered (os : OS) : Machine os.profile where
  State := State
  image := words.flatMap fun w => (List.range 4).map fun i =>
    UInt8.ofNat (w.toNat >>> (8 * i))
  admitted := Admitted os
  publicKey := key (os := os)
  bytes := fun s => s.mem.read8
  interaction := fun events =>
    events.filterMap fun e => if e.fetch = 4 then none else some .os
  observed := Observes (os := os)
  status := getA
  frame := fun _ => memoryFrame
  returned := continued (os := os)
  disclosure := outputOnly (os := os)
  writtenWord := fun s => s.mem.read64
  leases := fun load s external => Leases os.profile (key (os := os) load s) external
  bound := fun n => 7 * n + 11

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Equal.ARM64
