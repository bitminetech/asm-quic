import Expected.QuicConnTellVisitCall
import Expected.QuicConnTellX86Platform
import Expected.QuicStreamTellX86Machine

noncomputable section
namespace Quic.ConnTell.X86_64
open Quic.ConnTell.Registered
open Quic.Baseline 
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open X86

variable {os : OS}

def visitInput (a : Invocation os) (z : VisitLinks os.profile) (s : Cpu)
    (prior : List Nat) (x : Stream) (xs : List Stream) (tx : List Nat) : StreamTell.X86_64.Invocation os :=
  ⟨s,a.calls (visitSite os.profile),z.calls,z.args a.b a.calls prior x xs,x.queue,tx,a.readable,a.writable,a.executable⟩

def visitRun (a : Invocation os) (z : VisitLinks os.profile) (s t : Cpu) : Prop :=
  ∃ prior x xs tx,
    let d := visitInput a z s prior x xs tx
    StreamTell.Registered.First StreamTell.X86_64.engine os.profile d.b (StreamTell.X86_64.allCalls d z.inner z.deps) s t

def visitWitness (a : Invocation os) (z : VisitLinks os.profile) (s t : Cpu) (es : VisitLog) : Prop :=
  ∃ prior x xs tx,
    let d := visitInput a z s prior x xs tx
    StreamTell.X86_64.Loaded (a.calls (visitSite os.profile)) d ∧
    StreamTell.X86_64.Images d z.inner z.deps ∧
    StreamTell.Registered.Route StreamTell.X86_64.engine os.profile d.b (StreamTell.X86_64.allCalls d z.inner z.deps) es s t

def visitChildren (a : Invocation os) (z : VisitLinks os.profile) (rest : Children Cpu) :=
  withVisit rest (visitRun a z) (visitWitness a z)

def visitFixed (a : Invocation os) (s : Cpu) : Prop :=
  (∀ v, untouched os.profile a.b v → s.mem.read v = a.initial.mem.read v)

structure VisitImage (a : Invocation os) (z : VisitLinks os.profile) : Prop where
  span : VisitSpan os.profile a.b a.calls z
  executable : ∀ v, (visitCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  text : ∀ prior x xs tx s, visitFixed a s → ∀ m : Mem,
    StreamTell.Registered.Immutable os.profile (z.args a.b a.calls prior x xs) m.read s.mem.read →
    StreamTell.X86_64.Text (visitInput a z s prior x xs tx) m
  images : ∀ prior x xs tx s, visitFixed a s →
    StreamTell.X86_64.Images (visitInput a z s prior x xs tx) z.inner z.deps

end Quic.ConnTell.X86_64
