import Expected.QuicShellTimePath

namespace Quic.ShellTime
open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)

def Input.deadline {r os} : Input r os → Word
  | .clock _ => 0
  | .wait w _ _ => w.deadline

structure Model (r : Routine) (a : Profile) where
  CPU : Type
  engine : Key → Engine CPU
  loaded : Load a → Key → CPU → Prop
  abi : CPU → CPU → Prop
  status : CPU → Option Word
  wordAt : CPU → Address → Option Word
  byteAt : CPU → Address → Option (BitVec 8)
  frame : Key → CPU → CPU → Prop
  plan : Key → Word → List (Query × Public) → List Action

namespace Model
variable {r : Routine} {a : Profile} (m : Model r a)

def Entry (l : Load a) (p : Key) (s : m.CPU) (w : Input r (platform a)) :=
  m.loaded l p s ∧ match w with
    | .clock _ => True
    | .wait resources _ _ =>
      ShellWait.Permitted (platform a) resources ∧
      m.wordAt s p.deadline = some resources.deadline ∧
      m.wordAt s (p.arg+8) = some (BitVec.ofNat 64 resources.sockets.length) ∧
      ∀ i (hi : i < resources.sockets.length),
        m.wordAt s (plus p.arg (16 + 40*i)) = some resources.sockets[i]

def Stored (p : Key) (t : m.CPU) (tick : ShellClock.Tick) :=
  m.wordAt t p.arg = some tick.now ∧ m.wordAt t (p.arg+8) = some tick.unix ∧
  tick.entropy.length = 32 ∧
  ∀ i (hi : i < tick.entropy.length), m.byteAt t (plus p.arg (16+i)) = some tick.entropy[i]

structure Output (p : Key) (w : Input r (platform a)) (t : m.CPU) : Prop where
  status : m.status t = some w.status
  tick : ∀ v, w.published = some v → m.Stored p t v
  failure : w.status ≠ 0 → w.published = none

structure Post (p : Key) (s : m.CPU) (w : Input r (platform a)) (t : m.CPU) : Prop where
  abi : m.abi s t
  frame : m.frame p s t
  output : m.Output p w t

def actions (p : Key) (w : Input r (platform a)) := m.plan p w.deadline (w.script.map Command.expose)

structure Within (p : Key) (w : Input r (platform a)) : Prop where
  geometry : Geometry r a p
  safe : ∀ e ∈ m.actions p w, e.safe r a p
  bound : (m.actions p w).length ≤ 192 + 16 * w.requests.length

def Every (P : Key → m.CPU → Input r (platform a) → List Action → m.CPU → Prop) :=
  ∀ l p s w xs t, m.Entry l p s w →
    Run (m.engine p) p.ret s w.script xs t → P p s w xs t

def Total := ∀ l p s w, m.Entry l p s w →
  m.Within p w ∧ Executes (m.engine p) p.ret s w.script (m.actions p w) (m.Post p s w)

def Plane := m.Every fun p _ w xs _ => xs = m.actions p w ∧ m.Within p w

def Returns := m.Every fun p _ w _ t => m.Output p w t

def Preserved := m.Every fun p s _ _ t => m.frame p s t

def Rollback := m.Every fun p s w _ t =>
  m.status t ≠ some 0 → w.published = none ∧ m.frame p s t

def Calls := m.Every fun _ _ w xs _ => xs.filterMap Action.call = w.requests

def Observation {α : Type} (cost : List Action → α) :=
  ∀ l l' p s s' w w' x y t t', m.Entry l p s w → m.Entry l' p s' w' →
    w.deadline = w'.deadline → w.script.map Command.expose = w'.script.map Command.expose →
    Run (m.engine p) p.ret s w.script x t →
    Run (m.engine p) p.ret s' w'.script y t' → cost x = cost y

def Progress := m.Total ∧ m.Plane ∧ ∀ l p s w, m.Entry l p s w →
  ∃ t, Run (m.engine p) p.ret s w.script (m.actions p w) t

def Interaction := m.Progress ∧ m.Calls ∧ m.Returns

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (image r a).code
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
end Quic.ShellTime
