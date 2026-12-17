import Expected.QuicShellClosePath

namespace Quic.ShellClose
open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)

def responses (os : OS) (answers : List Answers) : List Word :=
  answers.flatMap fun a => if os = .windows then [a.close,a.cleanup] else [a.close]

structure Model (a : Profile) where
  CPU : Type
  engine : Key → Engine CPU
  loaded : Load a → Key → CPU → Prop
  abi : CPU → CPU → Prop
  status : CPU → Option Word
  wordAt : Key → CPU → Nat → Option Word
  frame : Key → Nat → CPU → CPU → Prop
  plan : Key → List Word → List Action

namespace Model
variable {a : Profile} (m : Model a)

structure Entry (l : Load a) (p : Key) (s : m.CPU) (w : Resources) : Prop where
  loaded : m.loaded l p s
  permitted : Permitted (platform a) w
  header : m.wordAt p s 0 = some (BitVec.ofNat 64 p.extent)
  count : m.wordAt p s 8 = some (BitVec.ofNat 64 w.sockets.length)
  handles : ∀ i (hi : i < w.sockets.length),
    m.wordAt p s (16 + 40*i) = some w.sockets[i]

def Stored (p : Key) (t : m.CPU) (i : Nat) (r : Handoff) :=
  m.wordAt p t (16 + 40*i) = some r.report.fd ∧
  ∃ v, m.wordAt p t (24 + 40*i) = some v ∧
    r = handoff (record (platform a) r.report.fd ⟨v,v >>> 32⟩)

structure Output (p : Key) (w : Resources) (vs : List Word) (t : m.CPU)
    (answers : List Answers) : Prop where
  size : answers.length = w.sockets.length
  valid : ∀ x ∈ answers, x.Valid (platform a)
  codes : vs = responses (platform a) answers
  status : m.status t = some (result (platform a) w answers).status
  header : m.wordAt p t 0 = some (BitVec.ofNat 64 p.extent)
  count : m.wordAt p t 8 = some 0
  reports : ∀ i (hi : i < (result (platform a) w answers).retired.length),
    m.Stored p t i (result (platform a) w answers).retired[i]

structure Post (p : Key) (s : m.CPU) (w : Resources) (vs : List Word) (t : m.CPU) : Prop where
  abi : m.abi s t
  frame : m.frame p w.sockets.length s t
  output : ∃ answers, m.Output p w vs t answers

structure Within (p : Key) (w : Resources) : Prop where
  geometry : Geometry a p
  safe : ∀ e ∈ m.plan p w.sockets, e.safe a p
  bound : (m.plan p w.sockets).length ≤ 48 + 20 * w.sockets.length
  calls : (m.plan p w.sockets).filterMap Action.call = requests (platform a) w.sockets

def Every (P : Key → m.CPU → Resources → List Action → List Word → m.CPU → Prop) :=
  ∀ l p s w xs vs t, m.Entry l p s w →
    Run (platform a) (m.engine p) p.ret s xs vs t → P p s w xs vs t

def Total := ∀ l p s w, m.Entry l p s w →
  m.Within p w ∧ Executes (platform a) (m.engine p) p.ret s (m.plan p w.sockets) (m.Post p s w)

def Plane := m.Every fun p _ w xs _ _ => xs = m.plan p w.sockets ∧ m.Within p w

def Returns := m.Every fun p _ w _ vs t => ∃ answers, m.Output p w vs t answers

def Preserved := m.Every fun p s w _ _ t => m.frame p w.sockets.length s t

def Rollback := m.Every fun _ s _ xs _ t =>
  m.status t ≠ some 0 → t = s ∧ xs.filterMap Action.call = []

def Ownership := m.Every fun p _ w xs vs t =>
  xs.filterMap Action.call = requests (platform a) w.sockets ∧
  w.sockets.Nodup ∧
  ∃ answers, m.Output p w vs t answers ∧
    ((result (platform a) w answers).retired.map (fun r => r.report.fd)) = w.sockets ∧
    (platform a = .windows → w.starts = w.sockets.length)

def Observation {α : Type} (cost : List Action → α) :=
  ∀ l l' p s s' w x y vs vs' t t', m.Entry l p s w → m.Entry l' p s' w →
    Run (platform a) (m.engine p) p.ret s x vs t →
    Run (platform a) (m.engine p) p.ret s' y vs' t' → cost x = cost y

def Progress := m.Total ∧ m.Plane ∧ ∀ l p s w, m.Entry l p s w →
  ∃ vs t, Run (platform a) (m.engine p) p.ret s (m.plan p w.sockets) vs t

def Interaction := m.Progress ∧ m.Ownership ∧ m.Returns

def requirements : Requirements :=
  Quic.Put24.Contract.requirements {
    image := (image a).code
    loading := LoadPreserved a
    status := m.Returns
    capacity := m.Progress
    output := m.Returns
    independence := m.Returns ∧ m.Preserved
    rollback := m.Rollback
    commits := m.Ownership ∧ m.Rollback
    footprint := m.Preserved ∧ m.Plane
    abi := m.Every fun _ s _ _ _ t => m.abi s t
    execution := m.Progress
    trace := m.Observation id
    disclosure := m.Interaction ∧ m.Plane ∧ m.Preserved
    timing := ∀ cost : List Action → Nat, m.Observation cost
    interaction := m.Interaction }

end Model
end Quic.ShellClose
