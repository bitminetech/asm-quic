import Expected.QuicStreamTellArena
import Expected.QuicStreamTellAllLog

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes Heap Block)
open Quic.Put24.Contract (Profile Load LoadPreserved)

def delivered : Notice → List UInt8
  | .data xs => xs
  | _ => []

structure Accounting (b : Buffers) (q : Request) (s out : State) (tx : List Nat) : Prop where
  count : out.count = s.count + (encoded q out).length
  aligned : out.count % 8 = 0
  capacity : 24 + out.count ≤ b.capacity
  reserve : out.count = s.count ∨ 24 + out.count + q.reserve ≤ q.extent
  limit : s.peerMax ≤ out.peerMax ∧ out.peerMax ≤ 2^60
  order : out.actions.flatMap delivered ++ out.queue.flatMap Segment.data = s.queue.flatMap Segment.data
  blocks : out.released ++ out.queue.map Segment.block = s.queue.map Segment.block
  distinct : (tx ++ (out.released ++ out.queue.map Segment.block)).Nodup

structure Delivery (p : Profile) (b : Buffers) (initial final : Bytes)
    (xs : List Segment) (tx : List Nat) : Prop where
  arena : ∃ dst, ArenaEffect b tx (readRequest b initial) (readState b initial xs)
    (localBytes b initial) dst ∧ Matches b.extent (localBytes b final) dst
  count : (read64At final (b.actions+16).toNat).toNat =
    (reference (readRequest b initial) (readState b initial xs)).count
  records : byteRun final (b.actions.toNat + (24 + (readState b initial xs).count))
    (encoded (readRequest b initial) (reference (readRequest b initial) (readState b initial xs)))
  flag : read64At final b.freed.toNat =
    if (reference (readRequest b initial) (readState b initial xs)).freed then 1 else 0
  frame : ∀ v : Address, ¬ b.state.Contains v → ¬ (b.scratch p).Contains v → ¬ b.output.Contains v →
    (v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat) →
    (v.toNat < b.actions.toNat+(24+(readState b initial xs).count) ∨
      b.actions.toNat+(24+(reference (readRequest b initial) (readState b initial xs)).count) ≤ v.toNat) →
    final v.toNat = initial v.toNat

structure Machine (p : Profile) where
  Guest : Type
  CPU : Type
  buffers : Guest → Buffers
  calls : Guest → Calls p
  inner : Guest → Load p
  deps : Guest → Dependencies p
  queue : Guest → List Segment
  tx : Guest → List Nat
  topology : Guest → Topology
  initial : Guest → CPU
  memory : Guest → CPU → Bytes
  loaded : Load p → Guest → Prop
  returned : Guest → CPU → Prop
  checked : Guest → Trace → CPU → Prop
  status : CPU → Option Address
  abi : Guest → CPU → Prop
  callees : Prop

variable {p : Profile} (m : Machine p)

def before (g : m.Guest) := m.memory g (m.initial g)
def request (g : m.Guest) := readRequest (m.buffers g) (before m g)
def source (g : m.Guest) := readState (m.buffers g) (before m g) (m.queue g)

def Across (post : m.Guest → m.CPU → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def FirstReturn := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧ ∃ es, m.checked g es t ∧
    cost weight es ≤ executionBudget (m.buffers g) (m.tx g) (m.queue g)

def Results := Across m fun g t =>
  m.status t = some 0 ∧ Delivery p (m.buffers g) (before m g) (m.memory g t) (m.queue g) (m.tx g)

def Limits := Across m fun g _ =>
  Accounting (m.buffers g) (request m g) (source m g) (reference (request m g) (source m g)) (m.tx g)

def Frame := Across m fun g t =>
  ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

def Visible (g h : m.Guest) :=
  m.buffers g = m.buffers h ∧ m.calls g = m.calls h ∧ m.inner g = m.inner h ∧
    m.deps g = m.deps h ∧ m.tx g = m.tx h ∧ m.topology g = m.topology h ∧
    (request m g).mask = (request m h).mask ∧ (source m g).mask = (source m h).mask

def Agrees {α : Type} (project : Trace → α) :=
  ∀ l g t k h u, m.loaded l g → m.returned g t → m.loaded k h → m.returned h u →
    Visible m g h → ∃ es fs, m.checked g es t ∧ m.checked h fs u ∧
      m.status t = m.status u ∧ project es = project fs

def ExampleAt (profile : Profile) (test : Request → State → Prop) :=
  ∃ (l : Load profile) (d : Calls profile) (b : Buffers) (mem : Bytes) (edge : Edge),
    edge ∈ (linkMap profile).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap profile).entry ∧ Resolved l d ∧ Located l d b ∧
    Geometry profile b ∧ Nonempty (Inputs b mem [] []) ∧
    test (readRequest b mem) (readState b mem [])

def Examples (profile : Profile) :=
  ∀ v : Bool,
    ExampleAt profile (fun q s => flags s &&& 2 ≠ 0 ∧ q.id = -1 ∧ flags s &&& 1 = 0 ∧
      q.tag = (if v then 24 else 47) ∧ reference q s = s) ∧
    ExampleAt profile (fun q s => flags s &&& 2 ≠ 0 ∧
      (if v then q.id = -1 ∧ flags s &&& 1 ≠ 0 else q.id ≠ -1) ∧
      room q s = 0 ∧ reference q s = s) ∧
    ExampleAt profile (fun q s => room q s = 64 ∧ (reference q s).actions = [.opened q.connection q.tag, .fin] ∧
      (reference q s).count = 64 ∧ (reference q s).freed = true ∧
      (reference q s).peerDone = (if v then 0 else 1))

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage p
      loading := LoadPreserved p
      status := Results m
      capacity := Limits m
      output := Results m
      independence := Frame m ∧ Results m
      rollback := Results m
      commits := Results m ∧ Limits m
      footprint := Frame m ∧ Covered m
      abi := Across m m.abi
      execution := FirstReturn m ∧ Covered m
      trace := Agrees m id
      disclosure := Results m ∧ Frame m ∧ Agrees m id
      timing := ∀ price : Trace → Nat, Agrees m price
      interaction := Covered m
    } with
    calleePreconditions := m.callees ∧ Covered m ∧ Examples p
    resourceOwnership := Results m ∧ Frame m
    noDoubleRelease := Limits m }

end Quic.StreamTell.Registered
