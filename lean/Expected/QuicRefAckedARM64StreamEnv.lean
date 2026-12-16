import Expected.QuicRefAckedARM64Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedARM64Execution

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

variable {os : OS} {l : Load os.profile}

def stableStack (a : Invocation os) (s : State) :=
  (∀ v, s.mem.perm v = a.initial.mem.perm v) ∧
  ∀ v, ¬ ((buffers a).stackWrite os.profile).Contains v →
    s.mem.read8 v = a.initial.mem.read8 v

variable {root : Load os.profile} {d : StreamAcked.Registered.Children root}

structure InsertImages (a : Invocation os) (u : State)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (d : StreamAcked.Registered.Children root) : Prop where
  valid : ∀ b, (StreamAcked.ARM64.insertCode (d.load (StreamAcked.Registered.addSite b))).Valid
  state : ∀ b, c.ram.Disjoint (StreamAcked.ARM64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  stack : ∀ b, (c.stackRead os.profile).Disjoint (StreamAcked.ARM64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  separate : ∀ b, (c.code os.profile).Disjoint (StreamAcked.ARM64.insertCode (d.load (StreamAcked.Registered.addSite b)))
  child : ∀ b, RangesAdd.ARM64.HasImage (d.load (StreamAcked.Registered.addSite b)).actualEntry u.mem
  wrapper : readsImage u.mem.read8 c.entry (StreamAcked.Registered.image os.profile)

structure MoveImages (a : Invocation os) (u : State)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (eng : StreamAcked.Registered.Engines d c) : Prop where
  body : ∀ b, StreamAdvance.ARM64.HasImage (d.load (StreamAcked.Registered.moveSite b)).actualEntry u.mem
  heap : HeapFree.ARM64.HasImage eng.heap.actualEntry u.mem
  remove : RangesRemove.ARM64.HasImage eng.remove.actualEntry u.mem

structure LossImages (a : Invocation os) (u : State)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (d : StreamAcked.Registered.Children root) : Prop where
  image : StreamLoss.Registered.Holds (bytes u.mem) ((StreamAcked.Registered.lossLayout c os.profile off).code os.profile)
    (StreamLost.Linked.text os.profile)
  body : StreamLoss.ARM64.HasImage (StreamAcked.Registered.lossLayout c os.profile off).entry u.mem

structure StreamImages (a : Invocation os) (u : State)
    (c : StreamAcked.Registered.Buffers) (off : Nat)
    (eng : StreamAcked.Registered.Engines d c) : Prop where
  body : StreamAcked.ARM64.HasImage c.entry u.mem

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

end Quic.RefAcked.ARM64
