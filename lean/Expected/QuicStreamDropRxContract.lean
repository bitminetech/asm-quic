import Expected.QuicStreamDropRxLinked

namespace Quic.StreamDropRx.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)
open Quic.HeapFree.Registered (Event inside)

structure Buffers where
  entry : Address
  heapEntry : Address
  state : Address
  offset : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def Buffers.stateRegion (p : Buffers) : Region := ⟨p.state, p.extent⟩
def Buffers.offsetRegion (p : Buffers) : Region := ⟨p.offset, 8⟩

/-- Includes the nested return slot on x86-64. The entry return slot, when
    present, remains readable and protected. -/
def stackWritable : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 32
  | .linuxRV => 32
  | _ => 48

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

def Buffers.callee (p : Buffers) (profile : Profile) : Region :=
  ⟨p.heapEntry, heapText profile⟩

structure Geometry (profile : Profile) (p : Buffers) : Prop where
  aligned : p.state.toNat % 8 = 0 ∧ p.offset.toNat % 8 = 0
  stackNonWrapping : stackWritable profile ≤ p.sp.toNat
  stateValid : p.stateRegion.Valid
  offsetValid : p.offsetRegion.Valid
  stackValid : (p.stackRead profile).Valid
  codeValid : (p.code profile).Valid
  heapCodeValid : (p.callee profile).Valid
  argumentsApart : p.stateRegion.Disjoint p.offsetRegion
  stateApart : ∀ r ∈ [p.stackRead profile, p.code profile, p.callee profile], p.stateRegion.Disjoint r
  offsetApart : ∀ r ∈ [p.stackRead profile, p.code profile, p.callee profile], p.offsetRegion.Disjoint r
  stackApart : ∀ r ∈ [p.code profile, p.callee profile], (p.stackRead profile).Disjoint r
  codeApart : (p.code profile).Disjoint (p.callee profile)
  returnSeparate : ∀ r ∈ [p.stateRegion, p.stackRead profile, p.code profile, p.callee profile],
    ¬ r.Contains p.ret

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun a => mem (p.state.toNat + a)

def offsetWord (mem : Bytes) (p : Buffers) : Nat := readLE mem p.offset.toNat 8

def callerBinding {profile : Profile} (l : Load profile) (p : Buffers)
    (read : Address → BitVec 8) : Prop :=
  l.linkedEntry = (linkMap profile).entry ∧
  ∃ edge ∈ (linkMap profile).incoming,
    let r : Region := ⟨l.actualCall, (edge.call ++ edge.next).length⟩
    l.linkedCall = edge.site ∧ r.Valid ∧
    p.stateRegion.Disjoint r ∧ (p.stackRead profile).Disjoint r ∧
    readsImage read l.actualCall (edge.call ++ edge.next)

noncomputable def actions (profile : Profile) (p : Buffers) (es : List Event) : List ExternalAction :=
  es.filterMap fun event =>
    let i := event.pc.toNat
    let fits := fun (r : Region) => decide (r.base.toNat ≤ i ∧ i < r.base.toNat + r.size)
    if fits (p.code profile) || fits (p.callee profile) then none else some .os

structure Input (mem : Bytes) (p : Buffers) where
  heap : Heap (stateBytes mem p) p.extent
  offsets : List Nat
  stream : StreamSlot heap (offsetWord mem p)
  chain : Chain heap (offsetWord mem p) offsets

/-- Byte contents of the payload, allocator accounting and other QUIC
    fields do not belong to the public key. -/
structure Public where
  buffers : Buffers
  stream : Nat
  offsets : List Nat
  heapStart : Nat
  heapTop : Nat
  topology : Block → Prop
  lists : Nat → List Nat

def publicKey {mem : Bytes} {p : Buffers} (a : Input mem p) : Public :=
  ⟨p, offsetWord mem p, a.offsets, a.heap.start, a.heap.top, (· ∈ a.heap.blocks), a.heap.freeList⟩

def eventAllowed (profile : Profile) (p : Buffers) (e : Event) : Prop :=
  (inside (p.code profile) e.pc e.width ∨ inside (p.callee profile) e.pc e.width) ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) =>
    inside p.stateRegion a n ∨ inside p.offsetRegion a n ∨ inside (p.stackRead profile) a n
  | (.write, a, n) => inside p.stateRegion a n ∨ inside (p.stackWrite profile) a n

structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  entry : Load profile → Initial → Prop
  run : Load profile → Initial → List Event → Final → Prop
  buffers : Initial → Buffers
  before : Initial → Bytes
  after : Final → Bytes
  input : ∀ a, Input (before a) (buffers a)
  status : Final → BitVec 64
  abi : Load profile → Initial → Final → Prop
  callsValid : Load profile → Initial → List Event → Final → Prop

def Executions {profile : Profile} (m : Model profile)
    (P : Load profile → m.Initial → List Event → m.Final → Prop) : Prop :=
  ∀ load a es r, m.entry load a → m.run load a es r → P load a es r

def referenceResult {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ a _ r =>
    let p := m.buffers a
    ∃ writes final, Releases p.extent (offsetWord (m.before a) p)
      (stateBytes (m.before a) p) (m.input a).offsets writes final ∧
      (∀ i < p.extent, stateBytes (m.after r) p i = final i) ∧
      ∀ w ∈ writes, w.offset + w.width ≤ p.extent

def stateUnchanged {profile : Profile} (m : Model profile) (a : m.Initial) (r : m.Final) : Prop :=
  let p := m.buffers a
  ∀ i < p.extent, stateBytes (m.after r) p i = stateBytes (m.before a) p i

def allocatorOwnership {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ a _ r =>
    let p := m.buffers a
    let input := m.input a
    ∃ heap : Heap (stateBytes (m.after r) p) p.extent,
      heap.start = input.heap.start ∧ heap.top = input.heap.top ∧
      (∀ off, (∃ b, Quic.HeapFree.allocatedBlock heap off = some b) ↔
        off ∉ input.offsets ∧ (∃ b, Quic.HeapFree.allocatedBlock input.heap off = some b)) ∧
      readLE (stateBytes (m.after r) p) (StreamDropRx.headField (offsetWord (m.before a) p)) 8 = 0

def protectedBytes {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ a _ r =>
    let p := m.buffers a
    ∀ i : Address, ¬ p.stateRegion.Contains i → ¬ (p.stackWrite profile).Contains i →
      m.after r i.toNat = m.before a i.toNat

def sameObservation {profile : Profile} (m : Model profile) {α : Type}
    (project : List Event → α) : Prop :=
  ∀ l a es r l' a' es' r', m.entry l a → m.run l a es r →
    m.entry l' a' → m.run l' a' es' r' →
    publicKey (m.input a) = publicKey (m.input a') → project es = project es'

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage profile
      loading := LoadPreserved profile
      status := Executions m fun _ _ _ r => m.status r = StreamDropRx.status
      capacity := referenceResult m
      output := referenceResult m
      independence := Executions m fun _ a _ r =>
        ∀ i < 8, m.after r ((m.buffers a).offset.toNat + i) = m.before a ((m.buffers a).offset.toNat + i)
      rollback := Executions m fun _ a _ r => m.status r ≠ StreamDropRx.status →
        stateUnchanged m a r
      commits := referenceResult m ∧ Executions m (fun _ a _ r => (m.input a).offsets = [] →
        stateUnchanged m a r)
      footprint := protectedBytes m ∧ Executions m (fun _ a es _ =>
        Geometry profile (m.buffers a) ∧ ∀ e ∈ es, eventAllowed profile (m.buffers a) e)
      abi := Executions m fun l a _ r => m.abi l a r
      execution := (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
        Executions m (fun _ a es _ =>
            es.length ≤ 32 + 2424 * (m.input a).offsets.length)
      trace := sameObservation m id
      disclosure := referenceResult m ∧ protectedBytes m
      timing := ∀ (charge : Event → Nat) (retire : Nat),
          sameObservation m (fun es => es.length * retire + (es.map charge).sum)
      interaction := Executions m fun _ a es _ => actions profile (m.buffers a) es = []
    } with
    calleePreconditions := Executions m m.callsValid
    resourceOwnership := allocatorOwnership m ∧ protectedBytes m
    noDoubleRelease := Executions m fun _ a _ _ => (m.input a).offsets.Nodup }

end Quic.StreamDropRx.Registered
