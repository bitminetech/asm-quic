import Expected.QuicTPWriteData
import Expected.QuicTPWriteExecution

namespace Quic.TPWrite.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load LoadPreserved)
/-- Counts the complete handler including six nested integer calls. -/
def budget : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 5059
  | .linuxRV => 4474
  | _ => 2155

structure Machine (p : Profile) where
  Guest : Type
  State : Type
  Log : Type
  buffers : Guest → Buffers
  initial : Guest → State
  memory : Guest → State → Bytes
  work : Guest → Input
  loaded : Load p → Guest → Prop
  returned : Guest → State → Prop
  checked : Guest → List (Observation Log) → State → Prop
  count : Log → Nat
  status : State → Option Address
  abi : Guest → State → Prop
  callees : Prop

variable {p : Profile} (m : Machine p)

def before (g : m.Guest) := m.memory g (m.initial g)
def Across (post : m.Guest → m.State → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def Progress := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧ Inputs (m.buffers g) (before m g) (m.work g) ∧
    ∃ es, m.checked g es t ∧ cost m.count es ≤ budget p

def Results := Across m fun g t =>
  outcome (m.buffers g) (before m g) (m.memory g t) (m.work g)

def Preserved := Across m fun g t =>
  ∀ v : Address, untouched p (m.buffers g) v ∨ (m.buffers g).input.Contains v ∨
    (m.buffers g).record.Contains v → m.memory g t v.toNat = before m g v.toNat

def Rollback := Across m fun g t => m.status t ≠ some 0 →
  ∀ v : Address, (m.buffers g).input.Contains v ∨ (m.buffers g).record.Contains v →
    m.memory g t v.toNat = before m g v.toNat

/-- Only the output fields and public layout are shared. The rest of the input
    records, output room and scratch memory may differ arbitrarily. -/
def Visible (g h : m.Guest) :=
  m.buffers g = m.buffers h ∧ m.work g = m.work h

def Agrees {α : Type} (project : List (Observation m.Log) → α) :=
  ∀ l g t k h u, m.loaded l g → m.returned g t → m.loaded k h → m.returned h u →
    Visible m g h → ∃ es fs, m.checked g es t ∧ m.checked h fs u ∧ project es = project fs

/-- Each caller edge has a concrete address layout and input for each role. -/
def Examples (profile : Profile) :=
  ∀ (i : Fin 2) (server : Bool), ∃ (l : Load profile) (d : Calls profile) (b : Buffers)
    (mem : Bytes) (x : Input) (edge : Edge),
    (linkMap profile).incoming[i.val]? = some edge ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap profile).entry ∧ Resolved l d ∧ Located l d b ∧
    Geometry profile b ∧ Inputs b mem x ∧ x.server = server

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage p
      loading := LoadPreserved p
      status := Across m fun _ t => m.status t = some 0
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
      timing := ∀ charge : List (Observation m.Log) → Nat, Agrees m charge
      interaction := Covered m
    } with
    calleePreconditions := m.callees ∧ Covered m ∧ Examples p
    resourceOwnership := Results m ∧ Preserved m
    noDoubleRelease := Results m }

end Quic.TPWrite.Registered
