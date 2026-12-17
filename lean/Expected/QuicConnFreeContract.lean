import Expected.QuicStreamFreeContract
import Expected.QuicConnFreeLinked

namespace Quic.ConnFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapAlloc
open Quic.Put24.Contract (LoadPreserved ExternalAction)
open Quic.HeapFree.Registered (Event inside)

structure Calls (profile : Profile) where
  heap : Site → Load profile
  slot : Load profile
  stream : Load profile
  nested : StreamFree.Registered.Calls profile

structure Resolved {profile : Profile} (caller : Load profile) (calls : Calls profile) : Prop where
  heap : ∀ i, StreamFree.Registered.Child caller (calls.heap i)
    (linkMap profile).heapEntry ((linkMap profile).heap i)
  slot : StreamFree.Registered.Child caller calls.slot (StreamAt.Registered.linkedEntry profile)
    (linkMap profile).slot
  stream : StreamFree.Registered.Child caller calls.stream
    (StreamFree.Registered.linkMap profile).entry (linkMap profile).stream
  nested : StreamFree.Registered.Resolved calls.stream calls.nested

structure Buffers where
  entry : Address
  streamEntry : Address
  heapEntry : Address
  connEntry : Address
  indexEntry : Address
  slotEntry : Address
  state : Address
  offset : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def Buffers.stateRegion (p : Buffers) : Region := ⟨p.state, p.extent⟩
def Buffers.offsetRegion (p : Buffers) : Region := ⟨p.offset, 8⟩

/-- Includes both live frames and the nested return slots on x86-64. The entry return slot, when
    present, remains readable and protected. -/
def stackWritable : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 256
  | .linuxRV => 288
  | _ => 256

def Buffers.stackBase (p : Buffers) (profile : Profile) : Address :=
  p.sp - BitVec.ofNat 64 (stackWritable profile)

def Buffers.stackWrite (p : Buffers) (profile : Profile) : Region :=
  ⟨p.stackBase profile, stackWritable profile⟩

def Buffers.stackRead (p : Buffers) (profile : Profile) : Region :=
  ⟨p.stackBase profile, stackWritable profile + profile.stack⟩

def heapText : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 208
  | .linuxRV => 196
  | _ => 240

def Buffers.code (p : Buffers) (profile : Profile) : Region :=
  ⟨p.entry, (fetchImage profile).length⟩

def Buffers.stream (p : Buffers) (profile : Profile) : Region :=
  ⟨p.streamEntry, (StreamFree.Registered.fetchImage profile).length⟩

def Buffers.callee (p : Buffers) (profile : Profile) : Region :=
  ⟨p.heapEntry, heapText profile⟩

def Buffers.conn (p : Buffers) (profile : Profile) : Region :=
  ⟨p.connEntry, (ConnAt.Registered.image profile ++ ConnAt.Registered.fetchPadding profile).length⟩

def Buffers.index (p : Buffers) (profile : Profile) : Region :=
  ⟨p.indexEntry, (StreamIndex.Registered.image profile ++ StreamIndex.Registered.fetchPadding profile).length⟩

def Buffers.slot (p : Buffers) (profile : Profile) : Region :=
  ⟨p.slotEntry, (StreamAt.Registered.image profile).length⟩

def Buffers.images (p : Buffers) (profile : Profile) : List Region :=
  [p.code profile, p.stream profile, p.callee profile, p.conn profile, p.index profile, p.slot profile]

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

def offsetWord (mem : Bytes) (p : Buffers) : Nat := readLE mem p.offset.toNat 8

structure Resources (mem : Bytes) (p : Buffers) where
  heap : Heap (stateBytes mem p) p.extent
  layout : Layout
  fields : Fields
  members : List Member
  position : offsetWord mem p = layout.conn
  input : Input layout heap fields members
  /-- Fix unused entries of the mathematical index function. This has no
      memory predicate and excludes hidden data from the public key. -/
  canonical : ∀ i, 3 ≤ i → fields.spaces i = ⟨0, 0⟩

structure Public where
  buffers : Buffers
  layout : Layout
  fields : Fields
  members : List Member
  heapStart : Nat
  heapTop : Nat
  topology : Block → Prop
  lists : Nat → List Nat

def publicKey {mem : Bytes} {p : Buffers} (a : Resources mem p) : Public :=
  ⟨p, a.layout, a.fields, a.members, a.heap.start, a.heap.top, (· ∈ a.heap.blocks), a.heap.freeList⟩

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

structure Outcome {original : Bytes} {n : Nat} (h : Heap original n)
    (l : Layout) (f : Fields) (ss : List Member) (actual : Bytes) : Prop where
  reference : ∃ final, Result l n f ss original final ∧ ∀ i < n, actual i = final i
  free : readLE actual l.used 4 = 0
  ownership : ∃ updated : Heap actual n,
    updated.start = h.start ∧ updated.top = h.top ∧
    ∀ off, (∃ b, HeapFree.allocatedBlock updated off = some b) ↔
      off ∉ owned l f ss ∧ ∃ b, HeapFree.allocatedBlock h off = some b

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
    Outcome input.heap input.layout input.fields input.members (stateBytes (m.after a r) p)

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

/-- At most ten direct heap calls, three space cleanups and a head
    removal per stream. No predecessor search is needed for head removal. -/
def fuel (ss : List Member) : Nat :=
  25000 + 224 * ss.length + 2424 * (ss.flatMap Member.blocks).length

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage profile
      loading := LoadPreserved profile
      status := Executions m fun _ _ _ r => m.status r = ConnFree.status
      capacity := referenceResult m
      output := referenceResult m
      independence := Executions m fun _ a _ r =>
        ∀ i < 8, m.after a r ((m.buffers a).offset.toNat + i) = m.before a ((m.buffers a).offset.toNat + i)
      rollback := Executions m fun _ a _ r => m.status r ≠ ConnFree.status →
        stateUnchanged m a r
      commits := referenceResult m
      footprint := protectedBytes m ∧ Executions m (fun _ a es _ =>
        Geometry profile (m.buffers a) ∧ ∀ e ∈ es, inScope profile (m.buffers a) e)
      abi := Executions m fun l a _ r => m.abi l a r
      execution := (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
        Executions m (fun _ a es _ =>
            es.length ≤ fuel (m.input a).members)
      trace := sameObservation m id
      disclosure := referenceResult m ∧ protectedBytes m
      timing := ∀ (charge : Event → Nat) (retire : Nat),
          sameObservation m (fun es => es.length * retire + (es.map charge).sum)
      interaction := Executions m fun _ a es _ => allActions profile (m.buffers a) es = []
    } with
    calleePreconditions := Executions m m.callsValid
    resourceOwnership := referenceResult m ∧ protectedBytes m
    noDoubleRelease := Executions m fun _ a _ _ => (owned (m.input a).layout (m.input a).fields (m.input a).members).Nodup }

end Quic.ConnFree.Registered
