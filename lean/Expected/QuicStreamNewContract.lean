import Expected.QuicStreamFreeContract
import Expected.QuicStreamNewLinked
import Expected.QuicConnIndexImages

namespace Quic.StreamNew.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapAlloc
open Quic.Put24.Contract (LoadPreserved ExternalAction)
open Quic.HeapFree.Registered (Event inside)

structure Calls (profile : Profile) where
  alloc : Load profile
  conn : Load profile
  index : Load profile

structure Resolved {profile : Profile} (caller : Load profile) (calls : Calls profile) : Prop where
  alloc : StreamFree.Registered.Child caller calls.alloc (linkMap profile).allocEntry (linkMap profile).alloc
  conn : StreamFree.Registered.Child caller calls.conn (linkMap profile).connEntry (linkMap profile).conn
  index : StreamFree.Registered.Child caller calls.index (linkMap profile).indexEntry (linkMap profile).index

structure Buffers where
  entry : Address
  allocEntry : Address
  connEntry : Address
  indexEntry : Address
  state : Address
  offset : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def Buffers.stateRegion (p : Buffers) : Region := ⟨p.state, p.extent⟩
def Buffers.offsetRegion (p : Buffers) : Region := ⟨p.offset, 24⟩

/-- Reserve the whole frame and the nested return slot on x86-64.
    The enclosing return slot there is read-only. -/
def stackWritable : Profile → Nat
  | .linuxRV => 128
  | _ => 112

def Buffers.stackBase (p : Buffers) (profile : Profile) : Address :=
  p.sp - BitVec.ofNat 64 (stackWritable profile)

def Buffers.stackWrite (p : Buffers) (profile : Profile) : Region :=
  ⟨p.stackBase profile, stackWritable profile⟩

def Buffers.stackRead (p : Buffers) (profile : Profile) : Region :=
  ⟨p.stackBase profile, stackWritable profile + profile.stack⟩

def allocText : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 78
  | .linuxRV => 100
  | _ => 96

def Buffers.code (p : Buffers) (profile : Profile) : Region :=
  ⟨p.entry, (fetchImage profile).length⟩

def Buffers.alloc (p : Buffers) (profile : Profile) : Region :=
  ⟨p.allocEntry, allocText profile⟩

def Buffers.conn (p : Buffers) (profile : Profile) : Region :=
  ⟨p.connEntry, (ConnIndex.Registered.image profile ++ ConnIndex.Registered.fetchPadding profile).length⟩

def Buffers.index (p : Buffers) (profile : Profile) : Region :=
  ⟨p.indexEntry, (StreamIndex.Registered.image profile ++ StreamIndex.Registered.fetchPadding profile).length⟩

def Buffers.images (p : Buffers) (profile : Profile) : List Region :=
  [p.code profile, p.alloc profile, p.conn profile, p.index profile]

structure Geometry (profile : Profile) (p : Buffers) : Prop where
  aligned : p.state.toNat % 8 = 0 ∧ p.offset.toNat % 8 = 0
  stackNonWrapping : stackWritable profile ≤ p.sp.toNat
  stateValid : p.stateRegion.Valid
  offsetValid : p.offsetRegion.Valid
  stackValid : (p.stackRead profile).Valid
  codeValid : ∀ r ∈ p.images profile, r.Valid
  argumentsApart : p.stateRegion.Disjoint p.offsetRegion
  stateApart : ∀ r ∈ p.stackRead profile :: p.images profile, p.stateRegion.Disjoint r
  offsetApart : ∀ r ∈ p.stackRead profile :: p.images profile, p.offsetRegion.Disjoint r
  stackApart : ∀ r ∈ p.images profile, (p.stackRead profile).Disjoint r
  codeApart : (p.images profile).Pairwise Region.Disjoint
  returnSeparate : ∀ r ∈ p.stateRegion :: p.stackRead profile :: p.images profile, ¬ r.Contains p.ret

def callerBinding {profile : Profile} (load : Load profile) (p : Buffers)
    (read : Address → BitVec 8) (exec : Address → Nat → Prop) : Prop :=
  load.linkedEntry = (linkMap profile).entry ∧
  ∃ edge ∈ (linkMap profile).incoming,
    let text := edge.setup ++ edge.call ++ edge.resume
    let base := load.actualCall - BitVec.ofNat 64 edge.setup.length
    let r : Region := ⟨base, text.length⟩
    load.linkedCall = edge.site ∧ edge.setup.length ≤ load.actualCall.toNat ∧ r.Valid ∧
    p.stateRegion.Disjoint r ∧ (p.stackRead profile).Disjoint r ∧
    exec base text.length ∧ readsImage read base text

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun a => mem (p.state.toNat + a)

def requestBytes (mem : Bytes) (p : Buffers) : Bytes := fun a => mem (p.offset.toNat + a)

structure Resources (mem : Bytes) (p : Buffers) where
  layout : Layout
  members : List Nat
  /-- The valid state has a heap following the stream table even when the table is empty. -/
  tableBase : layout.base.table < p.extent
  input : Input layout p.extent (stateBytes mem p) (requestBytes mem p) members

structure Public where
  buffers : Buffers
  layout : Layout
  pending : Bool
  choice : Option Nat

def publicKey {mem : Bytes} {p : Buffers} (a : Resources mem p) : Public :=
  ⟨p, a.layout, (decode (requestBytes mem p)).pending, selected a.layout (stateBytes mem p)⟩

def untouched (profile : Profile) (p : Buffers) (v : Address) : Prop :=
  ¬ p.stateRegion.Contains v ∧ ¬ (p.stackWrite profile).Contains v

def inScope (profile : Profile) (p : Buffers) (e : Event) : Prop :=
  (∃ r ∈ p.images profile, inside r e.pc e.width) ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) =>
    inside p.stateRegion a n ∨ inside p.offsetRegion a n ∨ inside (p.stackRead profile) a n
  | (.write, a, n) => inside p.stateRegion a n ∨ inside (p.stackWrite profile) a n

def allActions (profile : Profile) (p : Buffers) (es : List Event) : List ExternalAction :=
  es.filterMap fun event =>
    if (p.images profile).any (fun r =>
        decide (r.base.toNat ≤ event.pc.toNat ∧ event.pc.toNat + event.width ≤ r.base.toNat + r.size))
    then none else some .os

structure Outcome {mem : Bytes} {p : Buffers} (a : Resources mem p) (actual : Bytes) : Prop where
  reference : ∀ i < p.extent, actual i = result a.layout (stateBytes mem p) (requestBytes mem p) i
  directory : enough a.layout (stateBytes mem p) →
    ∃ i, Created a.layout (stateBytes mem p) (result a.layout (stateBytes mem p) (requestBytes mem p)) a.members i

structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  entry : Load profile → Initial → Prop
  run : Load profile → Initial → List Event → Final → Prop
  buffers : Initial → Buffers
  before : Initial → Bytes
  after : Initial → Final → Bytes
  input : ∀ a, Resources (before a) (buffers a)
  status : Final → BitVec 64
  abi : Load profile → Initial → Final → Prop
  callsValid : Load profile → Initial → List Event → Final → Prop

def Executions {profile : Profile} (m : Model profile)
    (P : Load profile → m.Initial → List Event → m.Final → Prop) : Prop :=
  ∀ load a es r, m.entry load a → m.run load a es r → P load a es r

def referenceResult {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ a _ r =>
    let p := m.buffers a
    let input := m.input a
    Outcome input (stateBytes (m.after a r) p)

def stateUnchanged {profile : Profile} (m : Model profile) (a : m.Initial) (r : m.Final) : Prop :=
  let p := m.buffers a
  ∀ i < p.extent, stateBytes (m.after a r) p i = stateBytes (m.before a) p i

def protectedBytes {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ a _ r =>
    let p := m.buffers a
    ∀ i : Address, untouched profile p i →
      m.after a r i.toNat = m.before a i.toNat

def sameObservation {profile : Profile} (m : Model profile) {α : Type}
    (project : List Event → α) : Prop :=
  ∀ l a es r l' a' es' r', m.entry l a → m.run l a es r →
    m.entry l' a' → m.run l' a' es' r' →
    publicKey (m.input a) = publicKey (m.input a') → project es = project es'

/-- One full allocator scan, then at most two index calls. -/
def fuel (l : Layout) := 7 * l.count + 1800

def expected {profile : Profile} (m : Model profile) (a : m.Initial) :=
  StreamNew.status (m.input a).layout (stateBytes (m.before a) (m.buffers a))

def sufficient {profile : Profile} (m : Model profile) (a : m.Initial) :=
  enough (m.input a).layout (stateBytes (m.before a) (m.buffers a))

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage profile
      loading := LoadPreserved profile
      status := Executions m fun _ a _ r => m.status r = expected m a
      capacity := Executions m fun _ a _ r => (m.status r = 0 ↔ sufficient m a)
      output := referenceResult m
      independence := Executions m fun _ a _ r =>
        ∀ i < 24, m.after a r ((m.buffers a).offset.toNat + i) = m.before a ((m.buffers a).offset.toNat + i)
      rollback := Executions m fun _ a _ r => m.status r ≠ 0 →
        stateUnchanged m a r
      commits := referenceResult m
      footprint := protectedBytes m ∧ Executions m (fun _ a es _ =>
        Geometry profile (m.buffers a) ∧ ∀ e ∈ es, inScope profile (m.buffers a) e)
      abi := Executions m fun l a _ r => m.abi l a r
      execution := (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
        Executions m (fun _ a es _ =>
            es.length ≤ fuel (m.input a).layout)
      trace := sameObservation m id
      disclosure := referenceResult m ∧ protectedBytes m
      timing := ∀ (charge : Event → Nat) (retire : Nat),
          sameObservation m (fun es => es.length * retire + (es.map charge).sum)
      interaction := Executions m fun _ a es _ => allActions profile (m.buffers a) es = []
    } with
    calleePreconditions := Executions m m.callsValid
    resourceOwnership := referenceResult m ∧ protectedBytes m
    noDoubleRelease := Executions m fun _ a _ _ => (m.input a).members.Nodup }

end Quic.StreamNew.Registered
