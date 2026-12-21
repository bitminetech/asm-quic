import Expected.QuicFramesOutData
import Expected.QuicFramesOutBudget
import Expected.QuicAppPendingBaseline

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load LoadPreserved)

def asWord (m : Bytes) : Word := fun v => BitVec.ofNat 64 (HeapAlloc.readLE m v.toNat 8)
def asByte (m : Bytes) : Byte := fun v => (m v.toNat).toBitVec
def answerAt (b : Buffers) (m : Bytes) := outcome b (asWord m) (asByte m)

structure Machine (p : Profile) where
  Guest : Type
  CPU : Type
  Log : Type
  charge : Log → Nat
  schedule : Guest → List Quic.Expected.AppPending.Baseline.PublicSlot
  buffers : Guest → Buffers
  calls : Guest → Calls p
  ring : Guest → Load p
  layout : Guest → AppMap p
  publicHeader : Guest → Nat → Prop
  initial : Guest → CPU
  memory : Guest → CPU → Bytes
  loaded : Load p → Guest → Prop
  returned : Guest → CPU → Prop
  checked : Guest → List (Observation Log) → CPU → Prop
  status : CPU → Option Address
  abi : Guest → CPU → Prop
  callees : Prop

variable {p : Profile} (m : Machine p)

abbrev Events := List (Observation m.Log)
def before (g : m.Guest) := m.memory g (m.initial g)
def result (g : m.Guest) := answerAt (m.buffers g) (before m g)
def Across (post : m.Guest → m.CPU → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def FirstReturn := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧
    ∃ es, m.checked g es t ∧ cost m.charge es ≤ budget (m.buffers g)

def Results := Across m fun g t =>
  m.status t = some 0 ∧ Delivery (m.buffers g) (asByte (before m g)) (result m g)
    0 (asWord (m.memory g t)) (asByte (m.memory g t))

def Limits := Across m fun g _ =>
  let b := m.buffers g
  let r := result m g
  b.start + r.app.wire.length ≤ 1184 ∧ r.app.gate.referenceCount.toNat ≤ AddRef.capacity ∧
    b.sent ≤ r.app.connSent ∧ r.app.connSent ≤ max b.sent b.q.connMax ∧
    b.cryptoSent.toNat ≤ r.sent.toNat ∧ r.sent.toNat ≤ b.cryptoSize

def Preserved := Across m fun g t =>
  ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

def Visible (g h : m.Guest) :=
  m.ring g = m.ring h ∧ m.layout g = m.layout h ∧ m.buffers g = m.buffers h ∧
    m.calls g = m.calls h ∧ m.publicHeader g = m.publicHeader h ∧ m.schedule g = m.schedule h ∧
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
  (r.app.flags.toNat,r.app.pending,r.app.connSent,r.app.gate.referenceCount.toNat,r.sent.toNat,r.app.wire)

def ExampleAt (profile : Profile) (target : Nat × Bool × Nat × Nat × Nat × List UInt8) :=
  ∃ (l : Load profile) (d : Calls profile) (b : Buffers) (mem : Bytes) (edge : Edge)
      (pub payload : Nat → Prop),
    edge ∈ (linkMap profile).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap profile).entry ∧ Resolved l d ∧ Located l d b ∧
    Geometry profile b ∧ Inputs b (asWord mem) ∧ Loans b (asWord mem) pub payload ∧
    sample (answerAt b mem) = target

def Examples (profile : Profile) :=
  (∀ v : UInt8, v = 0x5a ∨ v = 0xc3 →
    ExampleAt profile (0,false,1,6,1,[6,0,64,1,v,30,27,v,0,0,0,0,0,0,0,25,192,0,0,1,0,0,0,0,
      16,0,18,0,15,0,0,64,1,v])) ∧
  ExampleAt profile (448,true,0,6,0,[27,0x5a,0,0,0,0,0,0,0]) ∧
  ExampleAt profile (448,true,0,6,0,[27,0xc3,0,0,0,0,0,0,0])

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
      execution := FirstReturn m ∧ Covered m
      trace := Agrees m id
      disclosure := Results m ∧ Preserved m ∧ Agrees m id
      timing := ∀ price : Events m → Nat, Agrees m price
      interaction := Covered m
    } with
    calleePreconditions := m.callees ∧ Covered m ∧ Examples p
    resourceOwnership := Results m ∧ Preserved m
    noDoubleRelease := Results m }

end Quic.FramesOut.Registered
