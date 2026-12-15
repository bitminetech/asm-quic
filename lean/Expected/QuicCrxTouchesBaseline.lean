import Expected.QuicCrxTouches
import Expected.QuicPut24Contract

namespace Quic.CrxTouches.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved Access Event)
abbrev Word := BitVec 64

attribute [local instance] Classical.propDecidable

def linkedEntry : Profile → Address
  | .linuxArm => 0x257280
  | .linuxX86 => 0x248fc0
  | .linuxRV => 0x58bc0
  | .macosArm => 0x1000181a0
  | .macosX86 => 0x100018e40
  | .windowsArm => 0x140021780
  | .windowsX86 => 0x140023690

def edge : Profile → Nat × List UInt8 × List UInt8
  | .linuxArm | .macosArm | .windowsArm => (212, [0x35, 0x00, 0x00, 0x94], [0xe9, 0x3b, 0x40, 0xf9])
  | .linuxX86 | .macosX86 | .windowsX86 => (178, [0xe8, 0xad, 0x00, 0x00, 0x00], [0x48, 0x83, 0x7c, 0x24, 0x30, 0x00])
  | .linuxRV => (162, [0xef, 0x00, 0x20, 0x0a], [0x8a, 0x62])

def returnPC {p : Profile} (load : Load p) : Address :=
  load.actualCall + BitVec.ofNat 64 p.callLength

def Linked (p : Profile) (load : Load p) (mem : Bytes) : Prop :=
  let (off, call, continuation) := edge p
  let text := call ++ continuation
  load.linkedEntry = linkedEntry p ∧
  load.linkedCall = linkedEntry p - BitVec.ofNat 64 off ∧
  load.displacement = BitVec.ofNat 64 off ∧
  (Region.mk load.actualCall text.length).Valid ∧
  ∀ i (hi : i < text.length), mem (load.actualCall + BitVec.ofNat 64 i) = text[i].toBitVec

def textSize : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 56
  | .linuxX86 | .macosX86 | .windowsX86 => 48
  | .linuxRV => 40

structure Public where
  received : Address
  query : Address
  output : Address
  stack : Address
  entry : Address
  continuation : Address
  deriving DecidableEq

def Public.args (k : Public) : Inputs := ⟨k.received, k.query, k.output⟩

def Public.code (p : Profile) (k : Public) : Region := ⟨k.entry, textSize p⟩
def Public.receivedLoan (k : Public) : Region := ⟨k.received, 72⟩
def Public.queryLoan (k : Public) : Region := ⟨k.query, 16⟩
def Public.outputLoan (k : Public) : Region := ⟨k.output, 8⟩
def Public.stackLoan (p : Profile) (k : Public) : Region := ⟨k.stack, p.stack⟩

def Fits (r : Region) (e : Event) : Prop :=
  r.base.toNat ≤ e.address.toNat ∧ e.address.toNat + e.width ≤ r.base.toNat + r.size

def safe (p : Profile) (k : Public) (event : Event) : Prop :=
  0 < event.width ∧ match event.kind with
  | .fetch => Fits (k.code p) event
  | .read => Fits k.receivedLoan event ∨ Fits k.queryLoan event ∨
    (p.stack = 8 ∧ Fits (k.stackLoan p) event)
  | .write => Fits k.outputLoan event

structure Loans (p : Profile) (k : Public) : Prop where
  code : (k.code p).Valid
  received : k.receivedLoan.Valid
  query : k.queryLoan.Valid
  output : k.outputLoan.Valid
  stack : (k.stackLoan p).Valid
  alignedReceived : k.received.toNat % 8 = 0
  alignedQuery : k.query.toNat % 8 = 0
  alignedOutput : k.output.toNat % 8 = 0
  alignedStack : if p.stack = 8 then k.stack.toNat % 16 = 8 else k.stack.toNat % 16 = 0
  outputCode : k.outputLoan.Disjoint (k.code p)
  outputReceived : k.outputLoan.Disjoint k.receivedLoan
  outputQuery : k.outputLoan.Disjoint k.queryLoan
  outputStack : k.outputLoan.Disjoint (k.stackLoan p)
  continuation : ¬ (k.code p).Contains k.continuation

structure Obs where
  fetch : Event
  data : List Event := []
  effects : List Quic.Put24.Contract.ExternalAction := []
  deriving DecidableEq

inductive Chain {S : Type} (step : S → Obs → S → Prop) : S → List Obs → S → Prop where
  | nil (s : S) : Chain step s [] s
  | next {s t u : S} {o : Obs} {os : List Obs} :
      step s o t → Chain step t os u → Chain step s (o :: os) u

/-- Architectural cost at a fixed public machine history. No claim about
    microarchitectural timing outside this supplied cost model is included. -/
def duration (stepCost : Nat) (cost : Event → Nat) (trace : List Obs) : Nat :=
  trace.length * stepCost + ((trace.flatMap fun o => o.fetch :: o.data).map cost).sum

structure Model (p : Profile) where
  Invocation : Type
  State : Type
  image : List UInt8
  key : Load p → Invocation → Public
  initial : Invocation → State
  admitted : Load p → Invocation → Prop
  step : Load p → Invocation → State → Obs → State → Prop
  before : Invocation → Bytes
  after : Invocation → State → Bytes
  complete : Load p → Invocation → State → Prop
  abi : Load p → Invocation → State → Prop
  status : State → Word
  bound : Nat

def Entered {p : Profile} (m : Model p) (load : Load p) (c : m.Invocation) : Prop :=
  m.admitted load c ∧ Loans p (m.key load c) ∧ permitted (m.before c) (m.key load c).args

def Runs {p : Profile} (m : Model p) (load : Load p) (c : m.Invocation)
    (trace : List Obs) (t : m.State) : Prop := Chain (m.step load c) (m.initial c) trace t

def AllRuns {p : Profile} (m : Model p)
    (P : Load p → m.Invocation → List Obs → m.State → Prop) : Prop :=
  ∀ load c trace t, Entered m load c → Runs m load c trace t → P load c trace t

def Completed {p : Profile} (m : Model p)
    (P : Load p → m.Invocation → List Obs → m.State → Prop) : Prop :=
  AllRuns m fun load c trace t => m.complete load c t → P load c trace t

def MatchOutput {p : Profile} (m : Model p) : Prop :=
  Completed m fun load c _ t => m.after c t = resultBytes (m.before c) (m.key load c).args

def MemorySafe {p : Profile} (m : Model p) : Prop :=
  (AllRuns m fun load c trace _ =>
    ∀ o ∈ trace, safe p (m.key load c) o.fetch ∧ ∀ e ∈ o.data, safe p (m.key load c) e) ∧
  (Completed m fun load c _ t =>
    ∀ a, ¬ (m.key load c).outputLoan.Contains a → m.after c t a = m.before c a)

def NoEffects {p : Profile} (m : Model p) : Prop :=
  AllRuns m fun _ _ trace _ => trace.flatMap Obs.effects = []

def Terminates {p : Profile} (m : Model p) : Prop :=
  (∀ load c, Entered m load c → ∃ trace t, Runs m load c trace t ∧ m.complete load c t) ∧
  (AllRuns m fun _ _ trace _ => trace.length ≤ m.bound)

def Agreement {p : Profile} (m : Model p) (load other : Load p) (a b : m.Invocation) : Prop :=
  m.key load a = m.key other b ∧ PublicInputs (m.before a) (m.before b) (m.key load a).args

def Paired {p : Profile} (m : Model p)
    (P : Load p → m.Invocation → List Obs → m.State → List Obs → m.State → Prop) : Prop :=
  ∀ load other a b ta tb sa sb, Entered m load a → Entered m other b →
    Agreement m load other a b → Runs m load a ta sa → Runs m other b tb sb →
    m.complete load a sa → m.complete other b sb → P load a ta sa tb sb

def OutputIndependent {p : Profile} (m : Model p) : Prop :=
  ∀ load other a b ta tb sa sb, Entered m load a → Entered m other b →
    Agreement m load other a b → Runs m load a ta sa → Runs m other b tb sb →
    m.complete load a sa → m.complete other b sb →
    ∀ addr, (m.key load a).outputLoan.Contains addr → m.after a sa addr = m.after b sb addr

def requirements {p : Profile} (m : Model p) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Completed m fun _ _ _ t => m.status t = 0
    capacity := Completed m fun _ _ _ t => m.status t = 0
    output := MatchOutput m
    independence := OutputIndependent m
    rollback := Completed m fun _ c _ t => m.status t ≠ 0 → m.after c t = m.before c
    commits := Completed m fun _ _ _ t => m.status t = 0
    footprint := MemorySafe m
    abi := Completed m fun load c _ t => m.abi load c t
    execution := Terminates m
    trace := Paired m fun _ _ a _ b _ => a = b
    disclosure := MatchOutput m ∧ OutputIndependent m
    timing := Paired m fun _ _ a _ b _ => ∀ c f, duration c f a = duration c f b
    interaction := NoEffects m }

end Quic.CrxTouches.Registered
