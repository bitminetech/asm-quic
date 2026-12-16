import Expected.QuicRefAckedX86Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedX86Execution

namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

variable {os : OS} {l : Load os.profile}

def stableStack (a : Invocation os) (s : Cpu) :=
  ∀ v, ¬ ((buffers a).stackWrite os.profile).Contains v →
    s.mem.read v = a.initial.mem.read v

variable {root : Load os.profile} {d : StreamAcked.Registered.Children root}

structure InsertImages (a : Invocation os) (u : Cpu)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (d : StreamAcked.Registered.Children root) : Prop where
  valid : ∀ b, (StreamAcked.X86_64.insertCode (d.load (StreamAcked.Registered.addSite b))).Valid
  state : ∀ b, c.ram.Disjoint (StreamAcked.X86_64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  stack : ∀ b, (c.stackRead os.profile).Disjoint (StreamAcked.X86_64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  separate : ∀ b, (c.code os.profile).Disjoint (StreamAcked.X86_64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  child : ∀ b, RangesAdd.X86_64.HasImage (d.load (StreamAcked.Registered.addSite b)).actualEntry u.mem
  executable : ∀ b v, (StreamAcked.X86_64.insertCode (d.load (StreamAcked.Registered.addSite b))).Contains v →
    a.executable v ∧ canonical v = true

structure MoveImages (a : Invocation os) (u : Cpu)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (eng : StreamAcked.Registered.Engines d c) : Prop where
  body : ∀ b, readsImage u.mem.read (d.load (StreamAcked.Registered.moveSite b)).actualEntry
    StreamAdvance.Registered.x86Image
  heap : HeapFree.X86_64.HasImage eng.heap.actualEntry u.mem
  remove : RangesRemove.X86_64.HasImage eng.remove.actualEntry u.mem
  executable : ∀ b v, let c := StreamAcked.Registered.moveLayout c os.profile b
    (c.code os.profile).Contains v ∨ (c.callee os.profile).Contains v ∨
    (c.removal os.profile).Contains v → a.executable v ∧ canonical v = true

structure LossImages (a : Invocation os) (u : Cpu)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (d : StreamAcked.Registered.Children root) : Prop where
  image : StreamLoss.Registered.Holds (bytes u.mem) ((StreamAcked.Registered.lossLayout c os.profile off).code os.profile)
    (StreamLost.Linked.text os.profile)
  body : StreamLoss.X86_64.Image (StreamAcked.Registered.lossLayout c os.profile off).entry u.mem
  executable : ∀ v, ((StreamAcked.Registered.lossLayout c os.profile off).code os.profile).Contains v →
    a.executable v ∧ canonical v = true

structure StreamImages (a : Invocation os) (u : Cpu)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (eng : StreamAcked.Registered.Engines d c) : Prop where
  body : readsImage u.mem.read c.entry StreamAcked.Registered.x86Image
  executable : ∀ v, (c.code os.profile).Contains v → a.executable v ∧ canonical v = true
  insert : InsertImages a u c off d
  move : MoveImages a u c off eng
  loss : LossImages a u c off d

/-- The loader supplies fixed text, permissions, and mapping properties for
    arbitrary contents of the caller stack. No data-dependent execution,
    register arguments, or return behaviour is part of this grant. -/
structure StreamEnv (a : Invocation os) (calls : Children l)
    (links : StreamAcked.Registered.Children (calls.load .stream)) : Prop where
  code : StreamCode calls (buffers a)
  installed : ∀ u, stableStack a u → ∀ off, off+352 ≤ (buffers a).extent → off % 8 = 0 →
    let c := streamBuffers calls (buffers a)
    ∃ eng : StreamAcked.Registered.Engines links c,
      Nonempty (StreamAcked.Registered.Recovery links c off) ∧ StreamImages a u c off eng

end Quic.RefAcked.X86_64
