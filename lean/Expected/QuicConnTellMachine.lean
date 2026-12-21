import Expected.QuicConnTellEffects
import Expected.QuicConnTellAllLog

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes Heap Block)
open Quic.Put24.Contract (Profile Load LoadPreserved)
open Quic.StreamTell.Registered (Topology Matches byteRun)

def Inputs.topology {b mem xs tx} (a : Inputs b mem xs tx) : Topology :=
  ⟨a.heap.start,a.heap.top,(· ∈ a.heap.blocks),a.heap.freeList⟩

structure Accounting (b : Buffers) (q : Request) (c : Cursor) (xs : List Stream)
    (tx : Nat → List Nat) (r : Report) : Prop where
  count : r.cursor.count = c.count + r.bytes.length
  aligned : r.cursor.count % 8 = 0
  capacity : 24 + r.cursor.count ≤ b.capacity
  reserve : r.cursor.count = c.count ∨ 24 + r.cursor.count + q.reserve ≤ q.extent
  limit : c.peerMax ≤ r.cursor.peerMax ∧ r.cursor.peerMax ≤ 2^60
  order : r.visits.map Prod.fst = match plan q c with
    | .connect | .streams => xs.map Stream.index
    | _ => []
  once : (r.visits.map Prod.fst).Nodup
  blocks : (xs.flatMap (Registered.blocks tx)).Nodup
  disjoint : ∀ i, i ∈ (r.visits.filter fun v => !v.2.freed).map Prod.fst →
    i ∉ (r.visits.filter fun v => v.2.freed).map Prod.fst

structure Delivery (p : Profile) (b : Buffers) (calls : Calls p) (links : VisitLinks p)
    (initial final : Bytes) (xs : List Stream) (tx : Nat → List Nat) : Prop where
  arena : ∃ dst, ArenaEffect p b calls links initial dst (readRequest b initial) (readCursor b initial)
    xs tx (plan (readRequest b initial) (readCursor b initial)) ∧
    Matches b.extent (localBytes b final) (localBytes b dst)
  cursor : readCursor b final = (reference (readRequest b initial) (readCursor b initial) xs).cursor
  records : byteRun final (b.actions.toNat + (24 + (readCursor b initial).count))
    (reference (readRequest b initial) (readCursor b initial) xs).bytes
  frame : ∀ v : Address, ¬ b.state.Contains v → ¬ (b.scratch p).Contains v →
    (v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat) →
    (v.toNat < b.actions.toNat+(24+(readCursor b initial).count) ∨
      b.actions.toNat+(24+(reference (readRequest b initial) (readCursor b initial) xs).cursor.count) ≤ v.toNat) →
    final v.toNat = initial v.toNat

structure Machine (p : Profile) where
  Guest : Type
  CPU : Type
  buffers : Guest → Buffers
  calls : Guest → Calls p
  links : Guest → VisitLinks p
  slots : Guest → List Stream
  tx : Guest → Nat → List Nat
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
def source (g : m.Guest) := readCursor (m.buffers g) (before m g)

def Across (post : m.Guest → m.CPU → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def FirstReturn := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧ ∃ es, m.checked g es t ∧
    cost weight es ≤ executionBudget (m.tx g) (m.slots g)

def Results := Across m fun g t =>
  m.status t = some 0 ∧ Delivery p (m.buffers g) (m.calls g) (m.links g) (before m g) (m.memory g t) (m.slots g) (m.tx g)

def Limits := Across m fun g _ =>
  Accounting (m.buffers g) (request m g) (source m g) (m.slots g) (m.tx g)
    (reference (request m g) (source m g) (m.slots g))

def Frame := Across m fun g t =>
  ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

def Visible (g h : m.Guest) :=
  m.buffers g = m.buffers h ∧ m.calls g = m.calls h ∧ m.links g = m.links h ∧ m.tx g = m.tx h ∧ m.topology g = m.topology h ∧
    (request m g).mask = (request m h).mask ∧ source m g = source m h ∧
    (m.slots g).map Stream.mask = (m.slots h).map Stream.mask

def Agrees {α : Type} (project : Trace → α) :=
  ∀ l g t k h u, m.loaded l g → m.returned g t → m.loaded k h → m.returned h u →
    Visible m g h → ∃ es fs, m.checked g es t ∧ m.checked h fs u ∧
      m.status t = m.status u ∧ project es = project fs

def ExampleAt (profile : Profile) (tag : Word) (choice : Plan) (space : Nat) :=
  ∃ (l : Load profile) (d : Calls profile) (b : Buffers) (mem : Bytes) (edge : Edge) (x : Stream),
    edge ∈ (linkMap profile).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap profile).entry ∧ Resolved l d ∧ Located l d b ∧
    Geometry profile b ∧ Nonempty (Inputs b mem [x] (fun _ => [])) ∧
    (readRequest b mem).tag = tag ∧ x.tag = tag ∧ room (readRequest b mem) (readCursor b mem) = space ∧
    plan (readRequest b mem) (readCursor b mem) = choice

def Examples (profile : Profile) :=
  ∀ v : Bool, let tag : Word := if v then 24 else 47
    ExampleAt profile tag .connect 216 ∧ ExampleAt profile tag .idle 215 ∧
    ExampleAt profile tag .streams 216 ∧ ExampleAt profile tag .silent 216 ∧
    ExampleAt profile tag (.finish true) 48 ∧ ExampleAt profile tag (.finish false) 48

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

end Quic.ConnTell.Registered
