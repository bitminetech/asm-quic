import Expected.QuicStreamFrameEffect
import Expected.QuicStreamFrameMark

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load Public LoadPreserved)

abbrev NestedLog (put add : Type) := Sum MayElicit.Contract.Observations
  (Sum put (Sum Public (Sum ReaderLog (Sum (List add) MarkLog))))

def charge (p : Profile) {put add : Type} : NestedLog put add → Nat :=
  Sum.elim List.length (varintCharge (lengthCharge p (readerCharge (addCharge List.length))))

def budget (q : Request) := 24*q.arena + 8*q.count + 600

structure Machine (p : Profile) where
  Guest : Type
  CPU : Type
  Put : Type
  Add : Type
  buffers : Guest → Buffers
  calls : Guest → Calls p
  ring : Guest → Load p
  publicHeader : Guest → Nat → Prop
  initial : Guest → CPU
  memory : Guest → CPU → Bytes
  loaded : Load p → Guest → Prop
  returned : Guest → CPU → Prop
  checked : Guest → List (Observation (NestedLog Put Add)) → CPU → Prop
  status : CPU → Option Address
  abi : Guest → CPU → Prop
  callees : Prop

variable {p : Profile} (m : Machine p)

abbrev Events := List (Observation (NestedLog m.Put m.Add))
def before (g : m.Guest) := m.memory g (m.initial g)
def result (g : m.Guest) := answer (m.buffers g) (before m g)
def Across (post : m.Guest → m.CPU → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def Progress := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧ ∃ es, m.checked g es t ∧ cost (charge p) es ≤ budget (m.buffers g).q

def Results := Across m fun g t =>
  m.status t = some (BitVec.ofNat 64 (result m g).status) ∧
    Delivery (m.buffers g) (byteView (before m g)) (result m g)
      (BitVec.ofNat 64 (result m g).status) (wordView (m.memory g t)) (byteView (m.memory g t))

def Enough := Across m fun g t => 20 ≤ (m.buffers g).q.room → m.status t ≠ some 1

def Preserved := Across m fun g t =>
  ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

def Rollback := Across m fun g t => m.status t ≠ some 0 →
  ∀ v : Address, ¬ ((m.buffers g).scratch p).Contains v → ¬ (m.buffers g).wire.Contains v →
    m.memory g t v.toNat = before m g v.toNat

def Visible (g h : m.Guest) :=
  m.ring g = m.ring h ∧ m.buffers g = m.buffers h ∧ m.calls g = m.calls h ∧
    ∀ i, visibleHeader (m.buffers g) (m.publicHeader g) i →
      StreamRead.metadata (wordView (before m g)) (m.buffers g).arena i =
      StreamRead.metadata (wordView (before m h)) (m.buffers g).arena i

def Agrees {α : Type} (project : Events m → α) :=
  ∀ l g t k h u, m.loaded l g → m.returned g t → m.loaded k h → m.returned h u →
    Visible m g h → ∃ es fs, m.checked g es t ∧ m.checked h fs u ∧
      m.status t = m.status u ∧ (result m g).report = (result m h).report ∧
      (result m g).packet (m.buffers g).q = (result m h).packet (m.buffers g).q ∧ project es = project fs

def sample (r : Result) :=
  (r.status,r.report,match r with | .sent _ bytes => bytes | _ => [])

def ExampleAt (profile : Profile) (target : Nat × (Nat × Nat) × List UInt8) :=
  ∃ (l : Load profile) (d : Calls profile) (b : Buffers) (mem : Bytes) (edge : Edge),
    edge ∈ (linkMap profile).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap profile).entry ∧ Resolved l d ∧ Located l d b ∧
    Geometry profile b ∧ Inputs b (wordView mem) ∧ sample (answer b mem) = target

def Examples (profile : Profile) :=
  ExampleAt profile (0,(1,6),[15,0,0,64,1,0x5a]) ∧
  ExampleAt profile (0,(1,6),[15,0,0,64,1,0xc3]) ∧
  ExampleAt profile (0,(0,0),[]) ∧ ExampleAt profile (1,(0,0),[]) ∧ ExampleAt profile (2,(0,0),[])

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage p
      loading := LoadPreserved p
      status := Results m
      capacity := Enough m
      output := Results m
      independence := Preserved m ∧ Results m
      rollback := Rollback m
      commits := Results m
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

end Quic.StreamFrame.Registered
