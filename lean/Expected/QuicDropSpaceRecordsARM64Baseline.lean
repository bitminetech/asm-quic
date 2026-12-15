import Expected.QuicDropSpaceRecordsARM64Plan
import Expected.QuicRingTidyARM64Registered
import Expected.QuicSetLossTimerRFCARM64Return

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def stack (b : Buffers) : Region := ⟨fp b,112⟩
def caller (b : Buffers) : Region := ⟨b.base,252⟩
def lookupText (b : Buffers) : Region := ⟨b.base-720,48⟩
def spaceText (b : Buffers) : Region := ⟨b.base-2816,28⟩
def tidyText (b : Buffers) : Region := ⟨b.base-80,72⟩

structure Permits (b : Buffers) (m : Memory) : Prop where
  image : ImageAt b.base m body
  record : Quic.RecordAt.ARM64.HasImage (b.base-720) m
  space : Quic.Space.ARM64.HasImage (b.base-2816) m
  tidy : Quic.RingTidy.ARM64.HasImage (b.base-80) m
  stateRead : ∀ x, Fits b.ram x 8 → m.canRead x 8 = true
  requestRead : ∀ x, Fits b.input x 8 → m.canRead x 8 = true
  stackRead : ∀ x, Fits (stack b) x 8 → m.canRead x 8 = true
  stateWrite : ∀ x, Fits b.ram x 8 → m.canWrite x 8 = true
  stackWrite : ∀ x, Fits (stack b) x 8 → m.canWrite x 8 = true

structure Call (os : OS) where
  a : Input
  s : State
  loan : Loan
  l : Layout a.q a.r
  load : Load os.profile
  valid : Valid os.profile a l loan
  loaded : Loaded os.profile a.b load s.mem.read8 loan
  perms : Permits a.b s.mem
  data : Mirrors s.mem.read8 a.b.ram a.data
  request : Mirrors s.mem.read8 a.b.input a.raw
  state : reg s 0 = a.b.state
  source : reg s 1 = a.b.request
  link : reg s 30 = a.b.ret
  entry : s.pc = a.b.base
  running : s.status = .Running
  sp : s.sp = a.b.sp
  aligned : a.b.sp.toNat % 16 = 0
  protectedText : ∀ r ∈ [caller a.b,lookupText a.b,spaceText a.b,tidyText a.b],
    r.Valid ∧ r.Disjoint a.b.ram ∧ r.Disjoint (stack a.b) ∧ r.size ≤ (a.b.ret-r.base).toNat

def InBody (base : Word) (e : Event) : Prop := match e with
  | .fetch p => (p-base).toNat < 252
  | .nested _ => False
  | _ => True

/-- Scalar segments can only fetch inside the retirement routine. The
three typed call rules require the child precondition at the live boundary. -/
inductive Route (b : Buffers) : State → List Event → State → Prop where
  | scalar {s es t} : Fetched s es t → (∀ e ∈ es, InBody b.base e) → Route b s es t
  | record {s} : Quic.RecordAt.ARM64.EqualEntry (b.base-720) s →
      Quic.RecordAt.Registered.Position (Quic.RecordAt.ARM64.inputWords s) →
      reg s 30 = addr b.base 21 →
      Quic.RecordAt.ARM64.CountedSteps (Quic.RecordAt.ARM64.program (b.base-720)) 12 s
        (Quic.RecordAt.ARM64.executeDecoded (b.base-720) s) →
      Route b s ((Quic.RecordAt.ARM64.modeledTrace (b.base-720) s).map Event.nested)
        (Quic.RecordAt.ARM64.executeDecoded (b.base-720) s)
  | space {s t} : Quic.SetLossTimer.ARM64.SpaceCoreEntry (b.base-2816) s →
      reg s 0 = fp b+96 → reg s 1 = fp b+104 → s.sp = fp b → reg s 30 = addr b.base 46 →
      Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program (b.base-2816)) s
        (Quic.SetLossTimer.ARM64.spaceTrace (b.base-2816) s) t → t.pc = reg s 30 →
      Route b s ((Quic.SetLossTimer.ARM64.spaceTrace (b.base-2816) s).map Event.nested) t
  | tidy {s t} : Quic.RingTidy.ARM64.ExecutionEntry (b.base-80) s →
      reg s 30 = addr b.base 55 →
      Quic.RingTidy.ARM64.Fetched (Quic.RingTidy.ARM64.program (b.base-80))
        (Quic.RingTidy.ARM64.publicTrace (b.base-80) s) s t → t.pc = reg s 30 →
      Route b s ((Quic.RingTidy.ARM64.publicTrace (b.base-80) s).map Event.nested) t
  | append {s t u es fs} : Route b s es t → Route b t fs u → Route b s (es++fs) u

def ABI (s t : State) : Prop :=
  t.status = .Running ∧ Quic.RecordAt.ARM64.ambient t = Quic.RecordAt.ARM64.ambient s ∧
    ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 30 → reg t i = reg s i

def Unchanged (b : Buffers) (m n : Memory) : Prop :=
  ∀ x, ¬ b.ram.Contains x → ¬ (stack b).Contains x → n.cells x = m.cells x

def Children : OS → Prop
  | .linux => Quic.RecordAt.ARM64.LinuxExpected ∧ Quic.Space.ARM64.LinuxExpected ∧
      Quic.RingTidy.Registered.LinuxArm64Expected
  | .macos => Quic.RecordAt.ARM64.MacosExpected ∧ Quic.Space.ARM64.MacosExpected ∧
      Quic.RingTidy.Registered.MacosArm64Expected
  | .windows => Quic.RecordAt.ARM64.WindowsExpected ∧ Quic.Space.ARM64.WindowsExpected ∧
      Quic.RingTidy.Registered.WindowsArm64Expected

def model (os : OS) : Model os.profile where
  callees := Children os
  Call := Call os
  State := State
  Event := Event
  input := Call.a
  initial := Call.s
  step := fun _ => Quic.SetLossTimer.RFC9002.ARM64.advance
  stop := fun c t => t.pc = c.a.b.ret
  execution := fun c t es => Route c.a.b c.s es t
  status := fun t => some (reg t 0)
  abi := fun c t => ABI c.s t
  frame := fun c t => Unchanged c.a.b c.s.mem t.mem
  bytes := fun c t => view t.mem.read8 c.a.b.ram
  plan := schedule.events

def LinuxExpected := Quic.Baseline.Equal (Registered.requirements (model .linux))
def WindowsExpected := Quic.Baseline.Equal (Registered.requirements (model .windows))
def MacosExpected := Quic.Baseline.Equal (Registered.requirements (model .macos))

end Quic.DropSpaceRecords.ARM64
