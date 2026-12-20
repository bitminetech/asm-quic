import Expected.QuicOnClientHelloRegions
import Expected.QuicTPReadMachine

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def readerSite (p : Profile) : Site p := ⟨18, by cases p <;> decide⟩

def readerResume : Profile → Nat
  | .linuxRV => 1396
  | .linuxArm | .macosArm | .windowsArm => 1952
  | _ => 2434

structure ReaderPlan (p : Profile) where
  calls : TPRead.Registered.Calls p
  child : TPRead.Registered.Callee → Address

variable {p : Profile}

def ReaderPlan.buffers (r : ReaderPlan p) (b : Buffers) (lo hi : Address) :
    TPRead.Registered.Buffers :=
  ⟨b.child .params,b.fp p - BitVec.ofNat 64 p.stack,
    b.entry + BitVec.ofNat 64 (readerResume p),b.connection,lo,hi,r.child⟩

def readerCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .params,(TPRead.Registered.fetchImage p).length⟩

/-- Fixed linked image and data separation for the reader. The input slice,
    active frame and return address are supplied by the handler. -/
structure ReaderMap (calls : Calls p) (r : ReaderPlan p) (b : Buffers) : Prop where
  link : TPRead.Registered.Resolved (calls (readerSite p)) r.calls
  child : ∀ i, r.child (TPRead.Registered.callSite i).kind = (r.calls i).actualEntry
  valid : (readerCode p b).Valid
  record : b.record.Disjoint (readerCode p b)
  input : b.input.Disjoint (readerCode p b)
  stack : (b.stack p).Disjoint (readerCode p b)
  text : (b.code p).Disjoint (readerCode p b)
  apart : ∀ k, TPRead.Registered.used p k → ¬ (b.code p).Contains (r.child k)
  outside : ∀ k, TPRead.Registered.used p k → ¬ (readerCode p b).Contains (r.child k)
  distinct : ∀ i j, TPRead.Registered.used p i → TPRead.Registered.used p j →
    r.child i = r.child j → i = j

abbrev ReaderLog := List (TPRead.Registered.Observation TPRead.Registered.ReaderTrace)

def withReader {S : Type} (run : S → S → Prop) (witness : S → S → ReaderLog → Prop) :
    Children S where
  Log := ReaderLog
  run k s t := k = .params ∧ run s t
  witness k s t log := k = .params ∧ witness s t log

end Quic.OnClientHello.Registered
