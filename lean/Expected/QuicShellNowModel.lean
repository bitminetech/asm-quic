import Expected.QuicShellNowPath

namespace Quic.ShellNow
open Quic.Baseline
open Quic.Winsock (Arch Engine)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load LoadPreserved)

structure History where
  before : List Event
  between : List Event
  after : List Event
  sample : Reading

structure Model (a : Arch) where
  CPU : Type
  engine : Key → Engine CPU
  loaded : Load a.profile → Key → CPU → Prop
  ready : Query → Key → CPU → Prop
  reply : Query → Key → CPU → Address → CPU → Prop
  abi : CPU → CPU → Prop
  status : CPU → Address
  output : Key → CPU → Address
  read : CPU → Address → BitVec 8
  lead : Key → List Event
  middle : Key → List Event
  tail : Key → List Event

namespace Model
variable {a : Arch} (m : Model a)

/-- Each segment stops at the first external call or the caller return.
    The environment supplies public readings and native ABI transitions. -/
def Run (p : Key) (s : m.CPU) (h : History) (t : m.CPU) :=
  Valid h.sample ∧ ∃ u v x y,
    Segment (m.engine p) p s h.before u ∧ (m.engine p).pc u = p.api .counter ∧
    m.reply .counter p u h.sample.ticks v ∧
    Segment (m.engine p) p v h.between x ∧ (m.engine p).pc x = p.api .frequency ∧
    m.reply .frequency p x h.sample.frequency y ∧
    Segment (m.engine p) p y h.after t ∧ (m.engine p).pc t = p.ret

def Every (P : Key → m.CPU → History → m.CPU → Prop) :=
  ∀ l p s h t, m.loaded l p s → m.Run p s h t → P p s h t

def Returns := m.Every fun p _ h t =>
  m.status t = 0 ∧ m.output p t = result h.sample

def Preserved := m.Every fun p s _ t =>
  ∀ v, ¬ p.changes a v → m.read t v = m.read s v

def Rollback := m.Every fun p s _ t =>
  m.status t ≠ 0 → ∀ v, ¬ (p.stack a).Contains v → m.read t v = m.read s v

def Within (p : Key) :=
  Geometry a p ∧
  (∀ e ∈ m.lead p ++ m.middle p ++ m.tail p, Safe a p e) ∧
  (m.lead p).length + 1 + (m.middle p).length + 1 + (m.tail p).length ≤ 32

def Total := ∀ l p s, m.loaded l p s →
  m.Within p ∧ ∃ u, Segment (m.engine p) p s (m.lead p) u ∧
    (m.engine p).pc u = p.api .counter ∧ m.ready .counter p u ∧
    ∀ r : Reading, Valid r →
      (∃ v, m.reply .counter p u r.ticks v) ∧
      ∀ v, m.reply .counter p u r.ticks v →
        ∃ x, Segment (m.engine p) p v (m.middle p) x ∧
          (m.engine p).pc x = p.api .frequency ∧ m.ready .frequency p x ∧
          (∃ y, m.reply .frequency p x r.frequency y) ∧
          ∀ y, m.reply .frequency p x r.frequency y →
            ∃ t, Segment (m.engine p) p y (m.tail p) t ∧ (m.engine p).pc t = p.ret

def Plane := m.Every fun p _ h _ =>
  h.before = m.lead p ∧ h.between = m.middle p ∧ h.after = m.tail p ∧ m.Within p

def Observation {α : Type} (cost : List Event → List Event → List Event → α) :=
  ∀ l l' p s h t x j z, m.loaded l p s → m.Run p s h t →
    m.loaded l' p x → m.Run p x j z →
      cost h.before h.between h.after = cost j.before j.between j.after

def Interaction := m.Total ∧ m.Returns ∧ m.Plane

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (image a).code
    loading := LoadPreserved a.profile
    status := m.Returns
    capacity := m.Total
    output := m.Returns
    independence := m.Returns ∧ m.Preserved
    rollback := m.Rollback
    commits := m.Interaction ∧ m.Rollback
    footprint := m.Preserved ∧ m.Plane
    abi := m.Every fun _ s _ t => m.abi s t
    execution := m.Total ∧ m.Plane
    trace := m.Observation (fun b c d => (b,c,d))
    disclosure := m.Interaction ∧ m.Plane ∧ m.Preserved
    timing := ∀ cost : List Event → List Event → List Event → Nat, m.Observation cost
    interaction := m.Interaction }

end Model
end Quic.ShellNow
