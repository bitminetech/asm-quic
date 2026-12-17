import Expected.QuicShellReceivePath

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.ShellReceive (Input Replies attempts request)
open Quic.Put24.Contract (Profile Load LoadPreserved)

structure Model (a : Profile) where
  CPU : Type
  engine : Key → Replies → Engine CPU
  loaded : Load a → Key → CPU → Prop
  abi : CPU → CPU → Prop
  status : CPU → Option Word
  reader : CPU → Reader
  frame : Key → CPU → CPU → Prop
  plan : Key → Nat → List Turn → List Action

def turns (p : Key) (w : Input) (env : Replies) :=
  (attempts p.extent w env).map turn

def view (p : Key) (w : Input) (env : Replies) :=
  (w.sockets.length,turns p w env)

namespace Model
variable {a : Profile} (m : Model a)

def Entry (l : Load a) (p : Key) (s : m.CPU) (w : Input) :=
  m.loaded l p s ∧ Inputs (platform a) (m.reader s) p w

structure Output (p : Key) (s : m.CPU) (w : Input) (env : Replies) (t : m.CPU) : Prop where
  status : m.status t = some (ShellReceive.result p.extent w env).1
  capacity : (m.reader t).word p.list = some (BitVec.ofNat 64 p.extent)
  offset : (m.reader t).word (p.list+8) = some (BitVec.ofNat 64 w.offset)
  used : (m.reader t).word (p.list+16) = some (BitVec.ofNat 64 (ShellReceive.result p.extent w env).2)
  prior : ∀ i, 24 ≤ i → i < w.offset+w.used →
    (m.reader t).byteAt (plus p.list i) = (m.reader s).byteAt (plus p.list i)
  events : Appended (m.reader t) p (attempts p.extent w env)

structure Post (p : Key) (s : m.CPU) (w : Input) (env : Replies) (t : m.CPU) : Prop where
  abi : m.abi s t
  frame : m.frame p s t
  output : m.Output p s w env t

def actions (p : Key) (w : Input) (env : Replies) :=
  m.plan p (view p w env).1 (view p w env).2

structure Within (p : Key) (w : Input) (env : Replies) : Prop where
  geometry : Geometry .receive a p
  safe : ∀ e ∈ m.actions p w env, e.safe .receive a p
  bound : (m.actions p w env).length + 24 * (attempts p.extent w env).length ≤
    64 + 96 * ((p.extent - (w.offset+w.used))/64 + w.sockets.length)
  fits : w.offset + (ShellReceive.result p.extent w env).2 ≤ p.extent
  aligned : (ShellReceive.result p.extent w env).2 % 8 = 0

def Every (P : Key → m.CPU → Input → Replies → List Action → m.CPU → Prop) :=
  ∀ l p s w env xs t, m.Entry l p s w →
    Run (m.engine p env) p.ret s (script (platform a) 0 (turns p w env)) xs t → P p s w env xs t

def Total := ∀ l p s w env, m.Entry l p s w →
  m.Within p w env ∧ Executes (m.engine p env) p.ret s (script (platform a) 0 (turns p w env))
    (m.actions p w env) (m.Post p s w env)

def Plane := m.Every fun p _ w env xs _ => xs = m.actions p w env ∧ m.Within p w env

def Returns := m.Every fun p s w env _ t => m.Output p s w env t

def Preserved := m.Every fun p s _ _ _ t => m.frame p s t

def Rollback := m.Every fun p s _ _ _ t =>
  m.status t ≠ some 0 → m.frame p s t

def Calls := m.Every fun p _ w env xs _ => (xs.filterMap Action.call).filterMap Query.effect =
  (attempts p.extent w env).map fun x => request (platform a) x.fd

def Observation {α : Type} (cost : List Action → α) :=
  ∀ l l' p s s' w w' env env' x y t t', m.Entry l p s w → m.Entry l' p s' w' →
    view p w env = view p w' env' →
    Run (m.engine p env) p.ret s (script (platform a) 0 (turns p w env)) x t →
    Run (m.engine p env') p.ret s' (script (platform a) 0 (turns p w' env')) y t' → cost x = cost y

def Progress := m.Total ∧ m.Plane ∧ ∀ l p s w env, m.Entry l p s w →
  ∃ t, Run (m.engine p env) p.ret s (script (platform a) 0 (turns p w env)) (m.actions p w env) t

def Interaction := m.Progress ∧ m.Calls ∧ m.Returns

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (image .receive a).code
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
end Quic.ShellUDP.Receive
