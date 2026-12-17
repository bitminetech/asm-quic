import Expected.QuicShellUDPPath

namespace Quic.ShellUDP.Send
open Quic.Baseline
open Quic.ShellSend (Input requests)
open Quic.Put24.Contract (Profile Load LoadPreserved)

structure Model (a : Profile) where
  CPU : Type
  engine : Key → Engine CPU
  loaded : Load a → Key → CPU → Prop
  abi : CPU → CPU → Prop
  status : CPU → Option Word
  reader : CPU → Reader
  frame : Key → CPU → CPU → Prop
  plan : Key → Nat → List (Nat × Choice) → List Action

namespace Model
variable {a : Profile} (m : Model a)

def Entry (l : Load a) (p : Key) (s : m.CPU) (w : Input) :=
  m.loaded l p s ∧ Inputs (platform a) (m.reader s) p w

def Output (w : Input) (t : m.CPU) : Prop :=
  m.status t = some (ShellSend.result w).1

structure Post (p : Key) (s : m.CPU) (w : Input) (t : m.CPU) : Prop where
  abi : m.abi s t
  frame : m.frame p s t
  output : m.Output w t

def actions (p : Key) (w : Input) :=
  m.plan p (view (platform a) w).1 (view (platform a) w).2

/-- The address adapter retires at most 24 instructions per issued request.
    The provider is synchronous and its own implementation is outside the ISA trace. -/
structure Within (p : Key) (w : Input) : Prop where
  geometry : Geometry .send a p
  safe : ∀ e ∈ m.actions p w, e.safe .send a p
  bound : (m.actions p w).length + 24 * (requests (platform a) w).length ≤ 48 + 72 * w.rows.length

def Every (P : Key → m.CPU → Input → List Action → m.CPU → Prop) :=
  ∀ l p s w xs t, m.Entry l p s w →
    Run (m.engine p) p.ret s (script (platform a) w.sockets w.offset w.rows) xs t → P p s w xs t

def Total := ∀ l p s w, m.Entry l p s w →
  m.Within p w ∧ Executes (m.engine p) p.ret s (script (platform a) w.sockets w.offset w.rows) (m.actions p w) (m.Post p s w)

def Plane := m.Every fun p _ w xs _ => xs = m.actions p w ∧ m.Within p w

def Returns := m.Every fun _ _ w _ t => m.Output w t

def Preserved := m.Every fun p s _ _ t => m.frame p s t

def Rollback := m.Every fun p s _ _ t =>
  m.status t ≠ some 0 → m.frame p s t

def Calls := m.Every fun _ _ w xs _ => (xs.filterMap Action.call).filterMap Query.effect = requests (platform a) w

def Observation {α : Type} (cost : List Action → α) :=
  ∀ l l' p s s' w w' x y t t', m.Entry l p s w → m.Entry l' p s' w' →
    view (platform a) w = view (platform a) w' →
    Run (m.engine p) p.ret s (script (platform a) w.sockets w.offset w.rows) x t →
    Run (m.engine p) p.ret s' (script (platform a) w'.sockets w'.offset w'.rows) y t' → cost x = cost y

def Progress := m.Total ∧ m.Plane ∧ ∀ l p s w, m.Entry l p s w →
  ∃ t, Run (m.engine p) p.ret s (script (platform a) w.sockets w.offset w.rows) (m.actions p w) t

def Interaction := m.Progress ∧ m.Calls ∧ m.Returns

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (image .send a).code
    loading := LoadPreserved a
    status := m.Returns
    capacity := m.Progress
    output := m.Returns
    independence := m.Returns ∧ m.Preserved
    rollback := m.Rollback
    commits := m.Calls ∧ m.Rollback
    footprint := m.Preserved ∧ m.Plane
    abi := m.Every fun _ s _ _ t => m.abi s t
    execution := m.Progress
    trace := m.Observation id
    disclosure := m.Interaction ∧ m.Plane ∧ m.Preserved
    timing := ∀ cost : List Action → Nat, m.Observation cost
    interaction := m.Interaction }

end Model
end Quic.ShellUDP.Send
