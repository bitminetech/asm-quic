import Expected.QuicHandshakeCompleteInput
import Expected.QuicDiscardSpacePublic
import Expected.QuicDiscardSpaceTransfer

namespace Quic.HandshakeComplete.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load LoadPreserved)
open Quic.DropSpaceRecords (readWord ring decode)
open Quic.DiscardSpace.Registered (Retained topology recordKey TimerAgrees timerState)

def budget (_ : Profile) (m raw : Bytes) :=
  let c := readWord raw 0
  if server m c then 5572 + 128 * (ring m ⟨c,1⟩).count else 40

def Outcome {m : Bytes} {n c : Nat} (a : Handshake m n c) (raw out : Bytes) : Prop :=
  Result n m raw out ∧ readWord out (c+2032) = readWord m (c+2032) ∧
    ∃ next : Heap out n, next.start = a.heap.start ∧ next.top = a.heap.top ∧
      ∀ off, (∃ b, HeapFree.allocatedBlock next off = some b) ↔
        (¬ server m c ∨ Retained m ⟨c,1⟩ off) ∧ (∃ b, HeapFree.allocatedBlock a.heap off = some b)

/-- The public recovery inputs are the retirement key and the exact clock
    and timer slots after reference retirement. Quantification over extensions
    of the two byte arrays leaves scratch and out-of-bounds bytes private. -/
structure RecoveryAgrees (n c : Nat) (m u : Bytes) : Prop where
  send : DiscardSpace.send m ⟨c,1⟩ = DiscardSpace.send u ⟨c,1⟩
  receive : DiscardSpace.receive m ⟨c,1⟩ = DiscardSpace.receive u ⟨c,1⟩
  inputs : ∀ x y arg raw,
    DiscardSpace.Same n x (activate m c) → DiscardSpace.Same n y (activate u c) →
    DiscardSpace.Same 16 arg (Confirm.handshake c) → DiscardSpace.Same 16 raw (Confirm.handshake c) →
    (∀ ptrs, recordKey ptrs x arg = recordKey ptrs y raw) ∧
    TimerAgrees ⟨c,1⟩ (timerState x arg) (timerState y raw)

structure Agrees {m u : Bytes} {p r : Buffers} (a : Input m p) (b : Input u r) : Prop where
  buffers : p = r
  conn : readWord (requestBytes m p) 0 = readWord (requestBytes u r) 0
  tls : readWord (stateBytes m p) (readWord (requestBytes m p) 0 + 2032) =
    readWord (stateBytes u r) (readWord (requestBytes u r) 0 + 2032)
  role : server (stateBytes m p) (readWord (requestBytes m p) 0) ↔
    server (stateBytes u r) (readWord (requestBytes u r) 0)
  discard : let c := readWord (requestBytes m p) 0
            let x := stateBytes m p
            let y := stateBytes u r
            server x c →
              DiscardSpace.discarded x ⟨c,1⟩ = DiscardSpace.discarded y ⟨c,1⟩ ∧
              (DiscardSpace.discarded x ⟨c,1⟩ = false →
                topology a.heap = topology b.heap ∧ RecoveryAgrees p.extent c x y)

/-- The raw return relation has no checked contracts in its premises.
    A separate history witnesses all instruction and callee obligations. -/
structure Model (pr : Profile) where
  Initial : Type
  State : Type
  Log : Type
  Deployment : Load pr → Initial → Type
  buffers : Initial → Buffers
  before : Initial → Bytes
  after : Initial → State → Bytes
  input : ∀ a, Input (before a) (buffers a)
  entry : ∀ l a, Deployment l a → Prop
  run : ∀ l a, Deployment l a → State → Prop
  checked : ∀ l a, Deployment l a → Log → State → Prop
  count : Log → Nat
  status : State → Option Address
  abi : Initial → State → Prop
  callees : Prop

variable {pr : Profile} (m : Model pr)

def Every (P : ∀ l a, m.Deployment l a → m.State → Prop) :=
  ∀ l a z t, m.entry l a z → m.run l a z t → P l a z t

def Results := Every m fun _ a _ t =>
  let p := m.buffers a
  Outcome (m.input a) (requestBytes (m.before a) p) (stateBytes (m.after a t) p)

def Protected := Every m fun _ a _ t =>
  ∀ v : Address, untouched pr (m.buffers a) v →
    m.after a t v.toNat = m.before a v.toNat

def Preserved := Every m fun _ a _ t =>
  ∀ i < 8, m.after a t ((m.buffers a).request.toNat+i) = m.before a ((m.buffers a).request.toNat+i)

def Rollback := Every m fun _ a _ t =>
  m.status t ≠ some 0 → ∀ i < (m.buffers a).extent,
    stateBytes (m.after a t) (m.buffers a) i = stateBytes (m.before a) (m.buffers a) i

/-- A checked history consists solely of scoped RAM instructions and registered
    core calls. The bound includes every instruction in the nested discard. -/
def InBounds := Every m fun l a z t =>
  Geometry pr (m.buffers a) ∧ ∃ log, m.checked l a z log t ∧
    m.count log ≤ budget pr (stateBytes (m.before a) (m.buffers a)) (requestBytes (m.before a) (m.buffers a))

def Terminates := ∀ l a z, m.entry l a z → ∃ t, m.run l a z t ∧ ∀ u, m.run l a z u → t = u

def Observation {α : Type} (project : m.Log → α) :=
  ∀ l a z t l' b z' u, m.entry l a z → m.run l a z t → m.entry l' b z' → m.run l' b z' u →
    Agrees (m.input a) (m.input b) →
    ∃ h j, m.checked l a z h t ∧ m.checked l' b z' j u ∧ project h = project j

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage pr
      loading := LoadPreserved pr
      status := Every m fun _ a _ t => m.status t = some HandshakeComplete.status
      capacity := Results m
      output := Results m
      independence := Preserved m ∧ Results m
      rollback := Rollback m
      commits := Results m
      footprint := Protected m ∧ InBounds m
      abi := Every m fun _ a _ t => m.abi a t
      execution := Terminates m ∧ InBounds m
      trace := Observation m id
      disclosure := Results m ∧ Protected m ∧ Observation m id
      timing := ∀ cost : m.Log → Nat, Observation m cost
      interaction := InBounds m
    } with
    calleePreconditions := m.callees ∧ InBounds m
    resourceOwnership := Results m ∧ Protected m
    noDoubleRelease := Results m }

end Quic.HandshakeComplete.Registered
