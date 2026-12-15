import Expected.QuicStreamDropOutcome

namespace Quic.StreamDrop.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)
open Quic.HeapFree.Registered (Event inside)

def Setup {profile : Profile} (l : Load profile) (p : Buffers)
    (read : Address → BitVec 8) : Prop :=
  ∃ pair ∈ (linkMap profile).incoming, l.linkedCall = pair.2.site ∧
    ∀ op ∈ pair.1,
      let pc := op.1 + l.slide
      let r : Region := ⟨pc,op.2.length⟩
      r.Valid ∧ p.stateRegion.Disjoint r ∧ (p.stackRead profile).Disjoint r ∧
      ((receiveBuffers profile p).stackRead profile).Disjoint r ∧ readsImage read pc op.2

def inScope (profile : Profile) (p : Buffers) (e : Event) : Prop :=
  eventAllowed profile p e ∨ StreamDropRx.Registered.eventAllowed profile (receiveBuffers profile p) e

noncomputable def allActions (profile : Profile) (p : Buffers) (es : List Event) : List ExternalAction :=
  es.filterMap fun event =>
    let i := event.pc.toNat
    let fits := fun (r : Region) => decide (r.base.toNat ≤ i ∧ i < r.base.toNat + r.size)
    if fits (p.code profile) || fits (p.callee profile) ||
       fits ((receiveBuffers profile p).code profile) then none else some .os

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
    Outcome input.heap (offsetWord (m.before a) p) input.offsets input.receive (stateBytes (m.after r) p)

def stateUnchanged {profile : Profile} (m : Model profile) (a : m.Initial) (r : m.Final) : Prop :=
  let p := m.buffers a
  ∀ i < p.extent, stateBytes (m.after r) p i = stateBytes (m.before a) p i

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
      image := fetchImage profile
      loading := LoadPreserved profile
      status := Executions m fun _ _ _ r => m.status r = StreamDrop.status
      capacity := referenceResult m
      output := referenceResult m
      independence := Executions m fun _ a _ r =>
        ∀ i < 8, m.after r ((m.buffers a).offset.toNat + i) = m.before a ((m.buffers a).offset.toNat + i)
      rollback := Executions m fun _ a _ r => m.status r ≠ StreamDrop.status →
        stateUnchanged m a r
      commits := referenceResult m
      footprint := protectedBytes m ∧ Executions m (fun _ a es _ =>
        Geometry profile (m.buffers a) ∧ Room profile (m.buffers a) ∧ ∀ e ∈ es, inScope profile (m.buffers a) e)
      abi := Executions m fun l a _ r => m.abi l a r
      execution := (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
        Executions m (fun _ a es _ =>
            es.length ≤ 96 + 2424 * ((m.input a).offsets.length + (m.input a).receive.length))
      trace := sameObservation m id
      disclosure := referenceResult m ∧ protectedBytes m
      timing := ∀ (charge : Event → Nat) (retire : Nat),
          sameObservation m (fun es => es.length * retire + (es.map charge).sum)
      interaction := Executions m fun _ a es _ => allActions profile (m.buffers a) es = []
    } with
    calleePreconditions := Executions m m.callsValid
    resourceOwnership := referenceResult m ∧ protectedBytes m
    noDoubleRelease := Executions m fun _ a _ _ => ((m.input a).offsets ++ (m.input a).receive).Nodup }

end Quic.StreamDrop.Registered
