import Expected.QuicShellBindPath

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.ShellBind (Input Replies Allowed Attempt Outcome attempt result Obligations)
open Quic.Put24.Contract (Profile Load LoadPreserved)

structure Model (a : Profile) where
  CPU : Type
  engine : Key → Replies → Engine CPU
  loaded : Load a → Key → CPU → Prop
  abi : CPU → CPU → Prop
  status : CPU → Option Word
  reader : CPU → Reader
  frame : Key → CPU → CPU → Prop
  plan : Key → Nat → ShellSockaddr.Family → List Query → Outcome → List Action

def view (a : Profile) (w : Input) (env : Replies) :=
  let x := attempt (platform a) w env
  (w.sockets.length,w.address.family,script w x,x.outcome)

def Unmodified (p : Key) (s t : Reader) :=
  ∀ v, (p.buffer .bind).Contains v ∨ p.part.Contains v → t.byteAt v = s.byteAt v

def ContextSame (p : Key) (s t : Reader) :=
  ∀ v, (p.buffer .bind).Contains v → t.byteAt v = s.byteAt v

def Added (p : Key) (s t : Reader) (n : Nat) (fd : Word) (localByte : Nat → BitVec 8) :=
  let slot := plus p.arg (16+40*n)
  t.word (p.arg+8) = some (BitVec.ofNat 64 (n+1)) ∧ t.word slot = some fd ∧
  (∀ i : Fin 32, t.byteAt (plus (slot+8) i.val) = localByte i.val) ∧
  (∀ v, (p.buffer .bind).Contains v →
    ¬ ShellSockaddr.Within (p.arg+8) 8 v → ¬ ShellSockaddr.Within slot 40 v →
      t.byteAt v = s.byteAt v)

def Published (p : Key) (s t : Reader) (r : ShellBind.Result) :=
  match r.output with
  | .unchanged => Unmodified p s t
  | .error report =>
    ContextSame p s t ∧ t.word p.list = some (-1) ∧ t.word (p.list+8) = some report.handle ∧
    t.word (p.list+16) = some report.close ∧ t.word (p.list+24) = some report.cleanup ∧
    t.word (p.list+32) = some report.started
  | .success id localByte =>
    (∃ fd, r.active[id]? = some fd ∧ Added p s t id fd localByte) ∧
    t.word p.list = some (BitVec.ofNat 64 id) ∧
    ∀ i : Fin 32, t.byteAt (plus (p.list+8) i.val) = localByte i.val

namespace Model
variable {a : Profile} (m : Model a)

def Entry (l : Load a) (p : Key) (s : m.CPU) (w : Input) (env : Replies) :=
  m.loaded l p s ∧ Inputs (platform a) (m.reader s) p w ∧ Allowed (platform a) w env

structure Output (p : Key) (s : m.CPU) (w : Input) (env : Replies) (t : m.CPU) : Prop where
  status : m.status t = some (result (platform a) w env).status
  written : Published p (m.reader s) (m.reader t) (result (platform a) w env)

structure Post (p : Key) (s : m.CPU) (w : Input) (env : Replies) (t : m.CPU) : Prop where
  abi : m.abi s t
  frame : m.frame p s t
  output : m.Output p s w env t

def actions (p : Key) (w : Input) (env : Replies) :=
  let publicView := view a w env
  m.plan p publicView.1 publicView.2.1 publicView.2.2.1 publicView.2.2.2

structure Within (p : Key) (w : Input) (env : Replies) : Prop where
  geometry : Geometry .bind a p
  safe : ∀ e ∈ m.actions p w env, e.safe .bind a p
  bound : (m.actions p w env).length + 128 * (view a w env).2.2.1.length ≤ 4096
  resources : Obligations (platform a) w env

def Every (P : Key → m.CPU → Input → Replies → List Action → m.CPU → Prop) :=
  ∀ l p s w env xs t, m.Entry l p s w env →
    Run (m.engine p env) p.ret s (script w (attempt (platform a) w env)) xs t → P p s w env xs t

def Total := ∀ l p s w env, m.Entry l p s w env →
  m.Within p w env ∧ Executes (m.engine p env) p.ret s (script w (attempt (platform a) w env))
    (m.actions p w env) (m.Post p s w env)

def Plane := m.Every fun p _ w env xs _ => xs = m.actions p w env ∧ m.Within p w env

def Returns := m.Every fun p s w env _ t => m.Output p s w env t

def Preserved := m.Every fun p s _ _ _ t => m.frame p s t

def Rollback := m.Every fun p s w env xs t =>
  m.status t ≠ some 0 → Unmodified p (m.reader s) (m.reader t) ∧
    (xs.filterMap Action.call).filterMap Query.effect = [] ∧
    (result (platform a) w env).active = w.sockets

def Calls := m.Every fun _ _ w env xs _ => (xs.filterMap Action.call).filterMap Query.effect =
  (attempt (platform a) w env).calls

def Observation {α : Type} (cost : List Action → α) :=
  ∀ l l' p s s' w w' env env' x y t t', m.Entry l p s w env → m.Entry l' p s' w' env' →
    view a w env = view a w' env' →
    Run (m.engine p env) p.ret s (script w (attempt (platform a) w env)) x t →
    Run (m.engine p env') p.ret s' (script w' (attempt (platform a) w' env')) y t' → cost x = cost y

def Progress := m.Total ∧ m.Plane ∧ ∀ l p s w env, m.Entry l p s w env →
  ∃ t, Run (m.engine p env) p.ret s (script w (attempt (platform a) w env)) (m.actions p w env) t

def Interaction := m.Progress ∧ m.Calls ∧ m.Returns

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (image .bind a).code
    loading := LoadPreserved a
    status := m.Returns
    capacity := m.Progress
    output := m.Returns
    independence := m.Returns ∧ m.Preserved
    rollback := m.Rollback
    commits := m.Calls ∧ m.Rollback
    footprint := m.Preserved ∧ m.Plane
    abi := m.Every fun _ s _ _ _ t => m.abi s t
    execution := m.Progress
    trace := m.Observation id
    disclosure := m.Interaction ∧ m.Plane ∧ m.Preserved
    timing := ∀ cost : List Action → Nat, m.Observation cost
    interaction := m.Interaction }

end Model
end Quic.ShellUDP.Bind
