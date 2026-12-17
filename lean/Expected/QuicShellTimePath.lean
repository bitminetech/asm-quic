import Expected.QuicShellTimeScript
import Expected.QuicHeapFreeContract

namespace Quic.ShellTime
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)
open Quic.Put24.Contract (Profile)

def frameSize (r : Routine) (a : Profile) := (image r a).frame
def Key.frame (p : Key) (r : Routine) (a : Profile) := p.sp - BitVec.ofNat 64 (frameSize r a)
def Key.body (p : Key) (r : Routine) (a : Profile) : Region := ⟨p.entry,(image r a).code.length⟩
def Key.buffer (p : Key) (r : Routine) : Region := ⟨p.arg,if r = .clock then 48 else 176⟩
def Key.untilSlot (p : Key) : Region := ⟨p.deadline,8⟩
def Key.saved (p : Key) (a : Profile) : Region := ⟨p.sp,a.stack⟩
def Key.stack (p : Key) (r : Routine) (a : Profile) : Region :=
  ⟨p.frame r a - BitVec.ofNat 64 (p.reserve + a.stack),p.reserve + a.stack + frameSize r a⟩
def Stub.text (t : Stub) (p : Key) : Region := ⟨t.thunk+p.slide,t.code.length⟩
def Stub.cell (t : Stub) (p : Key) : Region := ⟨t.slot+p.slide,8⟩

def Key.localCode (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  (p.body r a).Contains v ∨ ∃ t ∈ (image r a).imports, (t.text p).Contains v
def Key.loader (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  ∃ t ∈ (image r a).imports, (t.cell p).Contains v
def Key.nativeArea (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  (p.stack r a).Contains v ∨ (platform a = .macos ∧ p.loader r a v)
def Key.changed (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  p.nativeArea r a v ∨ (r = .clock ∧ (p.buffer r).Contains v)

structure Geometry (r : Routine) (a : Profile) (p : Key) : Prop where
  low : frameSize r a + a.stack + p.reserve ≤ p.sp.toNat
  high : (p.saved a).Valid
  align : p.sp.toNat % 16 = a.stack
  code : (p.body r a).Valid
  imports : ∀ t ∈ (image r a).imports, (t.text p).Valid ∧ (t.cell p).Valid ∧
    (p.body r a).Disjoint (t.text p)
  buffer : (p.buffer r).Valid
  aligned : p.arg.toNat % 8 = 0
  deadline : r = .wait → p.untilSlot.Valid ∧ p.deadline.toNat % 8 = 0 ∧
    (∀ v, p.untilSlot.Contains v → ¬ p.nativeArea r a v)
  returns : ¬ p.localCode r a p.ret
  protectedCode : ∀ v, p.localCode r a v →
    ¬ (p.stack r a).Contains v ∧ ¬ (p.buffer r).Contains v ∧ ¬ p.loader r a v
  protectedSlot : ∀ v, p.loader r a v → ¬ (p.stack r a).Contains v ∧ ¬ (p.buffer r).Contains v
  protectedReturn : ∀ v, (p.saved a).Contains v →
    ¬ (p.stack r a).Contains v ∧ ¬ (p.buffer r).Contains v ∧ ¬ p.loader r a v
  apart : (p.buffer r).Disjoint (p.stack r a)
  external : platform a ≠ .linux → ∀ i < 2, ¬ p.localCode r a (p.api i) ∧ p.api i ≠ p.ret
  distinct : platform a ≠ .linux → p.api 0 ≠ p.api 1
  counter : platform a = .windows → ¬ p.localCode r a ((image r a).counter + p.slide) ∧
    (image r a).counter + p.slide ≠ p.ret ∧
    (∀ i < 2, (image r a).counter + p.slide ≠ p.api i)

def Safe (r : Routine) (a : Profile) (p : Key) (ev : Event) :=
  (inside (p.body r a) ev.pc ev.width ∨
    ∃ t ∈ (image r a).imports, inside (t.text p) ev.pc ev.width) ∧
  ∀ op ∈ ev.data, match op with
    | (.read,v,n) => inside (p.stack r a) v n ∨ inside (p.saved a) v n ∨
        inside (p.buffer r) v n ∨ (r = .wait ∧ inside p.untilSlot v n) ∨
        ∃ t ∈ (image r a).imports, inside (t.cell p) v n
    | (.write,v,n) => inside (p.stack r a) v n ∨ (r = .clock ∧ inside (p.buffer r) v n)

inductive Port where
  | kernel | counter | first | second
  deriving DecidableEq

inductive Action where
  | cpu (event : Event)
  | native (trap : Option Event) (port : Port) (request : Query)

def Action.safe (r : Routine) (a : Profile) (p : Key) : Action → Prop
  | .cpu e | .native (some e) _ _ => Safe r a p e
  | .native none _ _ => True

def Action.call : Action → Option Query
  | .cpu _ => none
  | .native _ _ q => some q

inductive Move (S : Type) where
  | cpu (event : Event) (state : S)
  | native (trap : Option Event) (port : Port)

structure Engine (S : Type) where
  pc : S → Option Address
  step : S → Option (Move S)
  ready : S → Port → Query → Prop
  reply : S → Port → Answer → S → Prop

variable {S : Type}

/-- Every interaction must be reachable with the actual arguments and
    permissions. All successors allowed by its ABI must reach the return. -/
inductive Executes (eng : Engine S) (ret : Address) :
    S → List Command → List Action → (S → Prop) → Prop where
  | done {s post} (back : eng.pc s = some ret) (out : post s) :
      Executes eng ret s [] [] post
  | step {s u e cs xs post} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.cpu e u))
      (tail : Executes eng ret u cs xs post) :
      Executes eng ret s cs (.cpu e :: xs) post
  | invoke {s ev port c cs xs post} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.native ev port))
      (grants : eng.ready s port (Command.query c))
      (possible : ∃ t, eng.reply s port c.answer t)
      (resume : ∀ t, eng.reply s port c.answer t → Executes eng ret t cs xs post) :
      Executes eng ret s (c :: cs) (.native ev port c.query :: xs) post

/-- Runs may return early. Neither the arguments nor the final state
    are assumed. The environment supplies the next response at a gate. -/
inductive Run (eng : Engine S) (ret : Address) :
    S → List Command → List Action → S → Prop where
  | done {s cs} (back : eng.pc s = some ret) : Run eng ret s cs [] s
  | step {s u e cs xs t} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.cpu e u)) (tail : Run eng ret u cs xs t) :
      Run eng ret s cs (.cpu e :: xs) t
  | invoke {s u ev port c cs xs t} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.native ev port))
      (reply : eng.reply s port (Command.answer c) u)
      (tail : Run eng ret u cs xs t) :
      Run eng ret s (c :: cs) (.native ev port c.query :: xs) t

end Quic.ShellTime
