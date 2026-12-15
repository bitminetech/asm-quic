import Expected.QuicStreamResetLocalOutcome
import Expected.QuicStreamResetLocalContract

namespace Quic.StreamResetLocal.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)
open Quic.HeapFree.Registered (Event inside)

/-- The error code and payload bytes are private. The public fields are
    addresses, queue and allocator topology, and the two control bits. -/
structure Public where
  buffers : Buffers
  stream : Nat
  tx : List Nat
  rx : List Nat
  reset : Bool
  done : Bool
  heapStart : Nat
  heapTop : Nat
  topology : Block → Prop
  lists : Nat → List Nat

def publicKey {m : Bytes} {p : Buffers} (i : Input m p) : Public :=
  ⟨p,streamOf m p,i.tx,i.rx,already (arena m p) (streamOf m p),
    (flags (arena m p) (streamOf m p)).getLsbD 8,i.heap.start,i.heap.top,
    (· ∈ i.heap.blocks),i.heap.freeList⟩

def dropKey (profile : Profile) (k : Public) : D.Public :=
  ⟨k.buffers.drop profile,k.stream,k.tx,k.rx,true,k.heapStart,k.heapTop,k.topology,k.lists⟩

def inScope (profile : Profile) (p : Buffers) (e : Event) :=
  eventAllowed profile p e ∨ D.inScope profile (p.drop profile) e

noncomputable def allActions (profile : Profile) (p : Buffers) (es : List Event) : List ExternalAction :=
  es.filterMap fun event =>
    let i := event.pc.toNat
    let fits := fun (r : Region) => decide (r.base.toNat ≤ i ∧ i < r.base.toNat + r.size)
    if fits (p.code profile) || fits ((p.drop profile).code profile) ||
       fits ((p.drop profile).callee profile) || fits ((p.receiver profile).code profile)
    then none else some .os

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
    let input := m.input a
    Outcome input.heap (streamOf (m.before a) p) (errorOf (m.before a) p) input.tx input.rx (arena (m.after r) p)

def stateUnchanged {profile : Profile} (m : Model profile) (a : m.Initial) (r : m.Final) : Prop :=
  let p := m.buffers a
  ∀ i < p.extent, arena (m.after r) p i = arena (m.before a) p i

def protectedBytes {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun _ a _ r =>
    let p := m.buffers a
    ∀ i : Address, untouched profile p i →
      m.after r i.toNat = m.before a i.toNat

def sameObservation {profile : Profile} (m : Model profile) {α : Type}
    (project : List Event → α) : Prop :=
  ∀ l a es r l' a' es' r', m.entry l a → m.run l a es r →
    m.entry l' a' → m.run l' a' es' r' →
    publicKey (m.input a) = publicKey (m.input a') → project es = project es'

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := image profile
      loading := LoadPreserved profile
      status := Executions m fun _ _ _ r => m.status r = StreamResetLocal.status
      capacity := referenceResult m
      output := referenceResult m
      independence := Executions m fun _ a _ r =>
        ∀ v ∈ [(m.buffers a).offset,(m.buffers a).error], ∀ i < 8,
          m.after r (v.toNat + i) = m.before a (v.toNat + i)
      rollback := Executions m fun _ a _ r => m.status r ≠ StreamResetLocal.status →
        stateUnchanged m a r
      commits := referenceResult m
      footprint := protectedBytes m ∧ Executions m (fun _ a es _ =>
        Geometry profile (m.buffers a) ∧ ∀ e ∈ es, inScope profile (m.buffers a) e)
      abi := Executions m fun l a _ r => m.abi l a r
      execution := (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
        Executions m (fun _ a es _ =>
            es.length ≤ 128 + 2424 * ((m.input a).tx.length + (m.input a).rx.length))
      trace := sameObservation m id
      disclosure := referenceResult m ∧ protectedBytes m
      timing := ∀ (charge : Event → Nat) (retire : Nat),
          sameObservation m (fun es => es.length * retire + (es.map charge).sum)
      interaction := Executions m fun _ a es _ => allActions profile (m.buffers a) es = []
    } with
    calleePreconditions := Executions m m.callsValid
    resourceOwnership := referenceResult m ∧ protectedBytes m
    noDoubleRelease := Executions m fun _ a _ _ => ((m.input a).tx ++ (m.input a).rx).Nodup }

end Quic.StreamResetLocal.Registered
