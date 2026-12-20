import Expected.QuicAppFramesVarint
import Expected.QuicAppFramesMark
import Expected.QuicAppFramesWriter
import Expected.QuicAppFramesIndexCall
import Expected.QuicStreamOutMachine

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load LoadPreserved)

abbrev NestedLog (put add record remove : Type) := Sum MayElicit.Contract.Observations
  (Sum put (Sum (List add) (Sum MarkLog (Sum IndexLog (List (StreamOut.Registered.Observation
    (StreamOut.Registered.NestedLog put record remove add)))))))

def charge (p : Profile) {put add record remove : Type} : NestedLog put add record remove → Nat :=
  Sum.elim List.length (varintCharge (recordCharge (markCharge
    (indexCharge (StreamOut.Registered.cost (StreamOut.Registered.charge p))))))

def scanBudget (arena : Nat) : List Slot → Nat
  | [] => 3
  | .unassigned _ :: xs => 22 + scanBudget arena xs
  | .assigned src _ _ :: xs =>
    22 + (168*arena + 48*src.queue.written + 6412) + scanBudget arena xs

def budget (b : Buffers) := 1240 + scanBudget b.q.arena b.slots

def asWord (m : Bytes) : Word := fun v => BitVec.ofNat 64 (HeapAlloc.readLE m v.toNat 8)
def asByte (m : Bytes) : Byte := fun v => (m v.toNat).toBitVec
def answer (b : Buffers) (m : Bytes) := outcome b (asWord m) (asByte m)

structure Machine (p : Profile) where
  Guest : Type
  CPU : Type
  Put : Type
  Record : Type
  Remove : Type
  Add : Type
  buffers : Guest → Buffers
  calls : Guest → Calls p
  ring : Guest → Load p
  layout : Guest → WriterMap p
  publicHeader : Guest → Nat → Prop
  initial : Guest → CPU
  memory : Guest → CPU → Bytes
  loaded : Load p → Guest → Prop
  returned : Guest → CPU → Prop
  checked : Guest → List (Observation (NestedLog Put Add Record Remove)) → CPU → Prop
  status : CPU → Option Address
  abi : Guest → CPU → Prop
  callees : Prop

variable {p : Profile} (m : Machine p)

abbrev Events := List (Observation (NestedLog m.Put m.Add m.Record m.Remove))
def before (g : m.Guest) := m.memory g (m.initial g)
def result (g : m.Guest) := answer (m.buffers g) (before m g)
def Across (post : m.Guest → m.CPU → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def Progress := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧
    ∃ es, m.checked g es t ∧ cost (charge p) es ≤ budget (m.buffers g)

def Results := Across m fun g t =>
  m.status t = some 0 ∧ Delivery (m.buffers g) (asByte (before m g)) (result m g)
    0 (asWord (m.memory g t)) (asByte (m.memory g t))

def Limits := Across m fun g _ =>
  let b := m.buffers g
  let r := result m g
  r.wire.length ≤ b.q.room ∧ r.gate.referenceCount.toNat ≤ AddRef.capacity ∧
    b.sent ≤ r.connSent ∧ r.connSent ≤ max b.sent b.q.connMax

def Preserved := Across m fun g t =>
  ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

def Visible (g h : m.Guest) :=
  m.ring g = m.ring h ∧ m.layout g = m.layout h ∧ m.buffers g = m.buffers h ∧
    m.calls g = m.calls h ∧ m.publicHeader g = m.publicHeader h ∧
    (∀ i < 160, packetAt (m.buffers g) (asByte (before m g)) i =
      packetAt (m.buffers g) (asByte (before m h)) i) ∧
    ∀ i, m.publicHeader g i → StreamRead.headerFits (m.buffers g).q.arena i →
      StreamRead.metadata (asWord (before m g)) (m.buffers g).arena i =
      StreamRead.metadata (asWord (before m h)) (m.buffers g).arena i

def Agrees {α : Type} (project : Events m → α) :=
  ∀ l g t k h u, m.loaded l g → m.returned g t → m.loaded k h → m.returned h u →
    Visible m g h → ∃ es fs, m.checked g es t ∧ m.checked h fs u ∧
      m.status t = m.status u ∧ project es = project fs

def sample (r : State) :=
  (r.flags.toNat,r.pending,r.connSent,r.gate.referenceCount.toNat,r.wire)

def ExampleAt (profile : Profile) (target : Nat × Bool × Nat × Nat × List UInt8) :=
  ∃ (l : Load profile) (d : Calls profile) (b : Buffers) (mem : Bytes) (edge : Edge)
      (pub payload : Nat → Prop),
    edge ∈ (linkMap profile).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap profile).entry ∧ Resolved l d ∧ Located l d b ∧
    Geometry profile b ∧ Inputs b (asWord mem) ∧ Loans b (asWord mem) pub payload ∧
    sample (answer b mem) = target

def Examples (profile : Profile) :=
  (∀ v : UInt8, v = 0x5a ∨ v = 0xc3 →
    ExampleAt profile (0,false,1,5,[30,27,v,0,0,0,0,0,0,0,25,192,0,0,1,0,0,0,0,
      16,0,18,0,15,0,0,64,1,v])) ∧
  ExampleAt profile (448,true,0,6,[27,0x5a,0,0,0,0,0,0,0]) ∧
  ExampleAt profile (448,true,0,6,[27,0xc3,0,0,0,0,0,0,0])

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage p
      loading := LoadPreserved p
      status := Results m
      capacity := Limits m
      output := Results m
      independence := Preserved m ∧ Results m
      rollback := Results m
      commits := Results m ∧ Limits m
      footprint := Preserved m ∧ Covered m
      abi := Across m m.abi
      execution := Progress m ∧ Covered m
      trace := Agrees m id
      disclosure := Results m ∧ Preserved m ∧ Agrees m id
      timing := ∀ price : Events m → Nat, Agrees m price
      interaction := Covered m
    } with
    calleePreconditions := m.callees ∧ Covered m ∧ Examples p
    resourceOwnership := Results m ∧ Preserved m
    noDoubleRelease := Results m }

end Quic.AppFrames.Registered
