import Expected.QuicOnClientHelloAddressing
import Expected.QuicOnClientHelloResult

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load LoadPreserved)
open Quic.TPRead (PublicContext)
open Quic.TPRead.Registered (Valid context state)

structure Machine (p : Profile) where
  Guest : Type
  CPU : Type
  buffers : Guest → Buffers
  plan : Guest → ReaderPlan p
  initial : Guest → CPU
  memory : Guest → CPU → Bytes
  loaded : Load p → Guest → Prop
  returned : Guest → CPU → Prop
  checked : Guest → List (Observation HandlerTrace) → CPU → Prop
  status : CPU → Option Address
  abi : Guest → CPU → Prop
  callees : Prop

variable {p : Profile} (m : Machine p)

def before (g : m.Guest) := m.memory g (m.initial g)
def record (g : m.Guest) := view (before m g) (m.buffers g).connection
def input (g : m.Guest) := incomingWire (m.buffers g) (before m g)
def Across (post : m.Guest → m.CPU → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def Progress := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧ Valid (record m g) ∧
    ∃ es, m.checked g es t ∧ cost steps es ≤ 376 * (input m g).length + 1412

def Results := Across m fun g t =>
  let prior := record m g
  let answer := reference (context prior) (sentRetry (m.buffers g) (before m g))
    ⟨state prior,none⟩ (input m g)
  m.status t = some (BitVec.ofNat 64 answer.1) ∧
    outcome (m.buffers g) (before m g) (m.memory g t) answer.1

def Preserved := Across m fun g t =>
  ∀ v : Address, untouched p (m.buffers g) v ∨ (m.buffers g).input.Contains v →
    m.memory g t v.toNat = before m g v.toNat

def Rollback := Across m fun g t => m.status t ≠ some 0 →
  ∀ v : Address, ¬ ((m.buffers g).scratch p).Contains v → ¬ (m.buffers g).staging.Contains v →
    m.memory g t v.toNat = before m g v.toNat

def Visible (g h : m.Guest) :=
  let a := context (record m g)
  let b := context (record m h)
  m.plan g = m.plan h ∧ m.buffers g = m.buffers h ∧
    sentRetry (m.buffers g) (before m g) = sentRetry (m.buffers h) (before m h) ∧
    PublicContext a b ∧ PublicMessage a b (input m g) (input m h) ∧
    (state (record m g)).txMax = (state (record m h)).txMax

def Agrees {α : Type} (project : List (Observation HandlerTrace) → α) :=
  ∀ l g t k h u, m.loaded l g → m.returned g t → m.loaded k h → m.returned h u →
    Visible m g h → ∃ es fs, m.checked g es t ∧ m.checked h fs u ∧
      m.status t = m.status u ∧ project es = project fs

def Examples (profile : Profile) :=
  ∀ good : Bool, ∃ (l : Load profile) (d : Calls profile) (b : Buffers)
    (mem : Bytes) (edge : Edge) (r : ReaderPlan profile),
    (linkMap profile).incoming[0]? = some edge ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap profile).entry ∧ Resolved l d ∧ Located l d b ∧
    Geometry profile b ∧ b.lengthRoom ∧ ReaderMap d r b ∧ Valid (view mem b.connection) ∧
    (context (view mem b.connection)).server = true ∧
    (reference (context (view mem b.connection)) (sentRetry b mem) ⟨state (view mem b.connection),none⟩
      (incomingWire b mem)).1 = (if good then 0 else 8)

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage p
      loading := LoadPreserved p
      status := Results m
      capacity := Results m
      output := Results m
      independence := Preserved m ∧ Results m
      rollback := Rollback m
      commits := Results m
      footprint := Preserved m ∧ Covered m
      abi := Across m m.abi
      execution := Progress m ∧ Covered m
      trace := Agrees m id
      disclosure := Results m ∧ Preserved m ∧ Agrees m id
      timing := ∀ charge : List (Observation HandlerTrace) → Nat, Agrees m charge
      interaction := Covered m
    } with
    calleePreconditions := m.callees ∧ Covered m ∧ Examples p
    resourceOwnership := Results m ∧ Preserved m
    noDoubleRelease := Results m }

end Quic.OnClientHello.Registered
