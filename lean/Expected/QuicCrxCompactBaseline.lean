import Expected.QuicCrxCompactContract

namespace Quic.CrxCompact

open Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent Access Event Fits ExternalAction)

structure LinkedImage where
  entry : Address
  call : Address
  callBytes : List UInt8
  resumeBytes : List UInt8
  bytes : List UInt8

def resume {p : Profile} (l : Load p) : Address := offset l.actualCall p.callLength

def Linked (p : Profile) (i : LinkedImage) (l : Load p) (m : Bytes) : Prop :=
  l.linkedEntry = i.entry ∧ l.linkedCall = i.call ∧
  i.callBytes.length = p.callLength ∧
  let caller := i.callBytes ++ i.resumeBytes
  (Region.mk l.actualCall caller.length).Valid ∧
    ∀ j : Fin caller.length, m (offset l.actualCall j) = caller[j].toBitVec

structure Public where
  space : Address
  block : Address
  stack : Address
  entry : Address
  resume : Address
  deriving DecidableEq

def spaceLoan (k : Public) : Region := ⟨k.space, spaceSize⟩
def blockLoan (k : Public) : Region := ⟨k.block, capacity⟩
def stackLoan (p : Profile) (k : Public) : Region := ⟨k.stack, p.stack⟩
def codeLoan (i : LinkedImage) (k : Public) : Region := ⟨k.entry, i.bytes.length⟩
def callerLoan (p : Profile) (i : LinkedImage) (k : Public) : Region :=
  ⟨k.resume - BitVec.ofNat 64 p.callLength, i.callBytes.length + i.resumeBytes.length⟩

def reads (p : Profile) (i : LinkedImage) (k : Public) : List Region :=
  [stackLoan p k, codeLoan i k, callerLoan p i k]

structure Geometry (p : Profile) (i : LinkedImage) (k : Public) : Prop where
  spaceValid : (spaceLoan k).Valid
  blockValid : (blockLoan k).Valid
  readValid : ∀ r ∈ reads p i k, r.Valid
  spaceAligned : k.space.toNat % 8 = 0
  blockAligned : k.block.toNat % 8 = 0
  stackAligned : k.stack.toNat % 16 = if p.stack = 8 then 8 else 0
  separation : (spaceLoan k).Disjoint (blockLoan k)
  spaceReadSeparate : ∀ r ∈ reads p i k, (spaceLoan k).Disjoint r
  blockReadSeparate : ∀ r ∈ reads p i k, (blockLoan k).Disjoint r
  resumeSeparate : ¬ (codeLoan i k).Contains k.resume

structure Borrowed (p : Profile) (i : LinkedImage) (k : Public) (outside : List (Region × Bool)) : Prop where
  space : ∀ r ∈ outside, AllowsConcurrent (spaceLoan k) r.1 true r.2
  block : ∀ r ∈ outside, AllowsConcurrent (blockLoan k) r.1 true r.2
  read : ∀ r ∈ outside, ∀ a ∈ reads p i k, AllowsConcurrent a r.1 false r.2

def header (k : Public) : Region := ⟨offset k.space baseOffset, 24⟩
def activeCount (m : Bytes) (k : Public) : Nat :=
  let count := (word m (offset k.space countOffset)).toNat
  if count ≤ 4 then count else 0

def active (m : Bytes) (k : Public) : Region :=
  ⟨offset k.space rangesOffset, 16 * activeCount m k⟩

def moved (m : Bytes) (k : Public) : Nat :=
  let s := decode m k.space k.block
  if status s = 0 ∧ s.taken ≠ 0 then endOf s.ranges - s.taken else 0

def source (m : Bytes) (k : Public) : Region :=
  ⟨offset k.block (decode m k.space k.block).taken, moved m k⟩

def destination (m : Bytes) (k : Public) : Region := ⟨k.block, moved m k⟩

structure Observation where
  fetch : Event
  data : List Event
  effects : List ExternalAction := []
  deriving DecidableEq

def FitsLive (r : Region) (e : Event) : Prop := 0 < e.width ∧ Fits r e

def Safe (p : Profile) (i : LinkedImage) (m : Bytes) (k : Public) (o : Observation) : Prop :=
  o.fetch.kind = .fetch ∧ FitsLive (codeLoan i k) o.fetch ∧
  ∀ e ∈ o.data, match e.kind with
    | .fetch => False
    | .read => FitsLive (header k) e ∨ FitsLive (active m k) e ∨
        FitsLive (source m k) e ∨ FitsLive (stackLoan p k) e
    | .write => status (decode m k.space k.block) = 0 ∧
        (decode m k.space k.block).taken ≠ 0 ∧
        (FitsLive (header k) e ∨ FitsLive (active m k) e ∨ FitsLive (destination m k) e)

inductive Chain {S : Type} (step : S → Observation → S → Prop) :
    S → List Observation → S → Prop where
  | nil (s : S) : Chain step s [] s
  | next {s t u : S} {o : Observation} {os : List Observation} :
      step s o t → Chain step t os u → Chain step s (o :: os) u

def duration (retire : Nat) (cost : Event → Nat) (trace : List Observation) : Nat :=
  trace.length * retire + ((trace.flatMap fun o => o.fetch :: o.data).map cost).sum

structure Machine (p : Profile) where
  State : Type
  image : LinkedImage
  key : Load p → State → Public
  entry : Load p → State → Prop
  outside : State → List (Region × Bool)
  step : Load p → State → Observation → State → Prop
  byte : State → Bytes
  complete : Load p → State → Prop
  abi : Load p → State → State → Prop
  status : State → Word

def Entered {p : Profile} (m : Machine p) (l : Load p) (s : m.State) : Prop :=
  let k := m.key l s
  m.entry l s ∧ Geometry p m.image k ∧ Borrowed p m.image k (m.outside s) ∧
    Linked p m.image l (m.byte s)

def AllRuns {p : Profile} (m : Machine p)
    (Q : Load p → m.State → List Observation → m.State → Prop) : Prop :=
  ∀ l s trace t, Entered m l s → Chain (m.step l) s trace t → Q l s trace t

def Completed {p : Profile} (m : Machine p)
    (Q : Load p → m.State → List Observation → m.State → Prop) : Prop :=
  AllRuns m fun l s trace t => m.complete l t → Q l s trace t

def agreement {p : Profile} (m : Machine p) (l l' : Load p) (s s' : m.State) : Prop :=
  m.key l s = m.key l' s' ∧ PublicMetadata (m.byte s) (m.byte s') (m.key l s).space

def Paired {p : Profile} (m : Machine p)
    (Q : Load p → m.State → List Observation → m.State → List Observation → m.State → Prop) : Prop :=
  ∀ l l' s s' trace trace' t t', Entered m l s → Entered m l' s' → agreement m l l' s s' →
    Chain (m.step l) s trace t → Chain (m.step l') s' trace' t' →
    m.complete l t → m.complete l' t' → Q l s trace t trace' t'

def result {p : Profile} (m : Machine p) (l : Load p) (s : m.State) : Word × Bytes :=
  expected (m.byte s) (m.key l s).space (m.key l s).block

def MatchState {p : Profile} (m : Machine p) : Prop :=
  Completed m fun l s _ t => m.byte t = (result m l s).2

def PublicIndependent {p : Profile} (m : Machine p) : Prop :=
  ∀ l l' s s' trace trace' t t', Entered m l s → Entered m l' s' → agreement m l l' s s' →
    Chain (m.step l) s trace t → Chain (m.step l') s' trace' t' →
    m.complete l t → m.complete l' t' →
    m.status t = m.status t' ∧ PublicMetadata (m.byte t) (m.byte t') (m.key l s).space

def Frame {p : Profile} (m : Machine p) : Prop :=
  Completed m fun l s _ t => ∀ a, let k := m.key l s
    ¬ (header k).Contains a → ¬ (active (m.byte s) k).Contains a →
      ¬ (destination (m.byte s) k).Contains a → m.byte t a = m.byte s a

def Terminates {p : Profile} (m : Machine p) : Prop :=
  (∀ l s, Entered m l s → ∃ trace t, Chain (m.step l) s trace t ∧ m.complete l t) ∧
  AllRuns m fun l s trace _ => trace.length ≤ 128 + 7 * moved (m.byte s) (m.key l s)

def requirements {p : Profile} (m : Machine p) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image.bytes
    loading := LoadPreserved p
    status := Completed m fun l s _ t => m.status t = (result m l s).1
    capacity := Completed m fun l s _ t =>
      let k := m.key l s
      endOf (decode (m.byte s) k.space k.block).ranges ≤ capacity → m.status t ≠ 1
    output := MatchState m
    independence := PublicIndependent m
    rollback := Completed m fun _ s _ t => m.status t ≠ 0 → m.byte t = m.byte s
    commits := Completed m fun l s _ t => m.status t = 0 → m.byte t = (result m l s).2
    footprint := Frame m ∧ AllRuns m fun l s trace _ =>
      ∀ o ∈ trace, Safe p m.image (m.byte s) (m.key l s) o
    abi := Completed m fun l s _ t => m.abi l s t
    execution := Terminates m
    trace := Paired m fun _ _ a _ b _ => a = b
    disclosure := MatchState m ∧ PublicIndependent m
    timing := Paired m fun _ _ a _ b _ => ∀ c f, duration c f a = duration c f b
    interaction := AllRuns m fun _ _ trace _ => trace.flatMap Observation.effects = [] }

end Quic.CrxCompact
