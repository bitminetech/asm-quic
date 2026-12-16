import Expected.QuicWinsockPath

namespace Quic.Winsock
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load LoadPreserved)

structure History where
  before : List Event
  operation : Request
  code : BitVec 32
  after : List Event

structure Model (a : Arch) (k : Service) where
  CPU : Type
  engine : Key → Engine CPU
  loaded : Load a.profile → Key → CPU → Prop
  descriptor : Key → CPU → Address
  arguments : CPU → Request
  ready : Key → CPU → Prop
  reply : Key → CPU → BitVec 32 → CPU → Prop
  abi : CPU → CPU → Prop
  status : CPU → Address
  output : Key → CPU → Option Address
  read : CPU → Address → BitVec 8
  lead : Key → List Event
  tail : Key → List Event

namespace Model
variable {a : Arch} {k : Service} (m : Model a k)

def Entry (l : Load a.profile) (p : Key) (s : m.CPU) (w : Resources) :=
  m.loaded l p s ∧ Permitted k w (m.descriptor p s)

/-- The environment only supplies its own return transition. No postcondition
    of the wrapper and no assumption about the computed arguments is used. -/
def Run (p : Key) (s : m.CPU) (w : Resources) (h : History) (t : m.CPU) (w' : Resources) :=
  ∃ u v, Segment (m.engine p) p s h.before u ∧ (m.engine p).pc u = p.api ∧
    h.operation = m.arguments u ∧ Allowed k h.code ∧ m.reply p u h.code v ∧
    w' = effect h.operation w h.code ∧
    Segment (m.engine p) p v h.after t ∧ (m.engine p).pc t = p.ret

def Every (P : Key → m.CPU → Resources → History → m.CPU → Resources → Prop) :=
  ∀ l p s w h t w', m.Entry l p s w → m.Run p s w h t w' → P p s w h t w'

def Returns := m.Every fun p _ w h t w' =>
  Result.mk (m.status t) (m.output p t) w' = result k w h.code

def Preserved := m.Every fun p s _ _ t _ =>
  ∀ v, ¬ p.changes a k v → m.read t v = m.read s v

def Rollback := m.Every fun p s w _ t w' =>
  m.status t ≠ 0 → w' = w ∧ ∀ v, ¬ (p.stack a k).Contains v → m.read t v = m.read s v

def Handoff := m.Every fun p s w h _ w' =>
  h.operation = request k (m.descriptor p s) ∧
  w'.socket = w.socket ∧
  w'.references = w.references + (if k = .startup ∧ h.code = 0 then 1 else 0)

def Within (p : Key) :=
  Geometry a k p ∧
  (∀ e ∈ m.lead p ++ m.tail p, Safe a k p e) ∧
  (m.lead p).length + 1 + (m.tail p).length ≤ 27

/-- Reach the resolved import after fetching the entire prefix, prove the
    native entry grants, and return for every conforming completion. -/
def Total := ∀ l p s w, m.Entry l p s w →
  m.Within p ∧ ∃ u, Segment (m.engine p) p s (m.lead p) u ∧
    (m.engine p).pc u = p.api ∧ m.ready p u ∧
    m.arguments u = request k (m.descriptor p s) ∧
    ∀ code, Allowed k code →
      (∃ v, m.reply p u code v) ∧
      ∀ v, m.reply p u code v →
        ∃ t, Segment (m.engine p) p v (m.tail p) t ∧ (m.engine p).pc t = p.ret

def Plane := m.Every fun p _ _ h _ _ =>
  h.before = m.lead p ∧ h.after = m.tail p ∧ m.Within p

def Observation {α : Type} (cost : List Event → List Event → α) :=
  ∀ l l' p s w h t u x y j z v, m.Entry l p s w → m.Run p s w h t u →
    m.Entry l' p x y → m.Run p x y j z v → cost h.before h.after = cost j.before j.after

def Interaction := m.Total ∧ m.Handoff ∧ m.Returns

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (image a k).code
    loading := LoadPreserved a.profile
    status := m.Returns
    capacity := m.Total
    output := m.Returns
    independence := m.Returns ∧ m.Preserved
    rollback := m.Rollback
    commits := m.Handoff ∧ m.Rollback
    footprint := m.Preserved ∧ m.Plane
    abi := m.Every fun _ s _ _ t _ => m.abi s t
    execution := m.Total ∧ m.Plane
    trace := m.Observation Prod.mk
    disclosure := m.Interaction ∧ m.Plane ∧ m.Preserved
    timing := ∀ cost : List Event → List Event → Nat, m.Observation cost
    interaction := m.Interaction }

end Model
end Quic.Winsock
