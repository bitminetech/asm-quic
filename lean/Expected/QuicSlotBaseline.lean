import Expected.QuicSlotCall
import Expected.QuicSlotArithmetic

namespace Quic.Slot.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)

abbrev Obs := Word × Option (Word × Nat) × Option (Word × Nat)

structure Pointers where
  state : Word
  table : Word
  count : Word
  stride : Word
  handle : Word
  output : Word
  stack : Word

structure Inputs where
  table : Word
  count : Word
  stride : Word
  handle : Word
  header : Word → Header

def Inputs.offset (v : Inputs) := candidate v.table v.stride v.handle
def Inputs.answer (v : Inputs) := result v.table v.count v.stride v.handle v.header
def Inputs.valid (v : Inputs) := index v.handle < v.count.toNat
def Inputs.current (v : Inputs) := (v.header v.offset).generation = generation v.handle
def Inputs.empty (v : Inputs) := (v.header v.offset).inUse = 0

/-- Only the selected generation, and only a matching slot's occupancy,
are public. Other headers and all previous output bytes are unconstrained. -/
structure Agrees (v w : Inputs) : Prop where
  table : v.table = w.table
  count : v.count = w.count
  stride : v.stride = w.stride
  handle : v.handle = w.handle
  gen : v.valid → (v.header v.offset).generation = (w.header w.offset).generation
  flag : v.valid → v.current → (v.header v.offset).inUse = (w.header w.offset).inUse

structure Loans (p : Profile) (l : Load p) (kind : TableKind) (size : Nat)
    (a : Pointers) (v : Inputs) : Prop where
  state : Layout kind a.state v.table v.count v.stride size
  code : (Region.mk l.actualEntry (image p).length).Valid
  stack : (Region.mk a.stack (p.stack + (Frame.forProfile p).size)).Valid
  aligned : a.stack.toNat % 16 = p.stack
  callerFrame : (Region.mk a.stack (p.stack + (Frame.forProfile p).size)).Disjoint ⟨a.state,size⟩
  returnSlot : (Region.mk a.output 8).Disjoint ⟨a.stack,p.stack⟩
  words : ∀ x ∈ [a.table,a.count,a.stride,a.handle,a.output],
    (Region.mk x 8).Valid ∧ x.toNat % 8 = 0
  separate : ∀ x ∈ [a.table,a.count,a.stride,a.handle],
    (Region.mk a.output 8).Disjoint ⟨x,8⟩
  outputState : (Region.mk a.output 8).Disjoint ⟨a.state,size⟩
  outputCode : (Region.mk a.output 8).Disjoint ⟨l.actualEntry,(image p).length⟩

def SitesSafe (p : Profile) : Prop :=
  (retireSites p).all (fun (off,width) =>
    0 < width && off + width ≤ (image p).length &&
    (fetchGranules p off width).all fun (start,n) =>
      0 < n && start + n ≤ (image p).length) = true

def Bounded (p : Profile) (offsets : List Nat) : Prop :=
  offsets.length ≤ (retireSites p).length ∧
    offsets.all (fun i => ((retireSites p).map Prod.fst).contains i) = true

def FetchBounds (p : Profile) (base : Word) (trace : List Obs) : Prop :=
  ∃ offsets, Bounded p offsets ∧ trace.map Prod.fst = offsets.map (fun i => base + BitVec.ofNat 64 i)

structure Machine (p : Profile) where
  Input : Type
  State : Type
  ptr : Input → Pointers
  values : Input → Inputs
  ready : Load p → TableKind → Input → Prop
  runs : Load p → Input → List Obs → State → Prop
  status : State → Option Word
  bytes : Input → State → Prop
  returned : Input → State → Prop
  regions : Input → Nat → List Obs → Prop
  integration : Prop

variable {p : Profile} (m : Machine p)

def Entered (l : Load p) (k : TableKind) (n : Nat) (s : m.Input) : Prop :=
  m.ready l k s ∧ Loans p l k n (m.ptr s) (m.values s)

def All (P : Load p → m.Input → Nat → List Obs → m.State → Prop) : Prop :=
  ∀ l k n s tr t, Entered m l k n s → m.runs l s tr t → P l s n tr t

def Paired (P : m.Input → List Obs → m.Input → List Obs → Prop) : Prop :=
  ∀ l k n s a t r b u, Entered m l k n s → Entered m l k n r →
    m.ptr s = m.ptr r → Agrees (m.values s) (m.values r) →
    m.runs l s a t → m.runs l r b u → P s a r b

def Terminates : Prop :=
  (∀ l k n s, Entered m l k n s → ∃ a t, m.runs l s a t) ∧
  All m fun _ _ _ a _ => a.length ≤ (retireSites p).length

def Output : Prop := All m fun _ s _ _ t => m.bytes s t
def Status : Prop := All m fun _ _ _ _ t => m.status t = some 0
def PureReturn : Prop := All m fun _ s _ _ t => m.returned s t ∧ m.bytes s t
def Safety : Prop := SitesSafe p ∧ All m fun l s n a t =>
  FetchBounds p l.actualEntry a ∧ m.regions s n a ∧ m.bytes s t
def Traces : Prop := Paired m fun _ a _ b => a = b
def Independent : Prop := Paired m fun s _ r _ => (m.values s).answer = (m.values r).answer
def timed (cost : Obs → Nat) (trace : List Obs) := (trace.map cost).sum
def Timing : Prop := Paired m fun _ a _ b => ∀ cost, timed cost a = timed cost b

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := image p
    loading := LoadPreserved p ∧ RosterExpected ∧ ContinueExpected
    status := Status m
    capacity := Status m
    output := Output m ∧ AddressExpected
    independence := Independent m ∧ Output m
    rollback := Status m ∧ PureReturn m
    commits := Status m ∧ Output m
    footprint := Safety m
    abi := PureReturn m ∧ m.integration
    execution := Terminates m
    trace := Traces m
    disclosure := Independent m ∧ Output m ∧ Status m
    timing := Timing m
    interaction := PureReturn m ∧ Safety m }

end Quic.Slot.Registered
