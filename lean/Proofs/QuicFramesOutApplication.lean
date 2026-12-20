import Proofs.QuicFramesOutPaired
import Proofs.QuicAppFramesPairedVisit

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.AppFrames.Registered (Slot entry byteView)

variable {p : Profile} {b : Buffers} {m t : Bytes}
  {header payload : Nat → Prop} {s z : State}

def sharedOffset : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 0
  | .linuxRV => 112
  | _ => 32

def scratchAt (p : Profile) (b : Buffers) (i : Nat) := cell p b (sharedOffset p + i)

structure ApplicationLink where
  profile : Profile
  ret : Address
  child : AppFrames.Registered.Callee → Address

def appQuery (b : Buffers) (n : Nat) : AppFrames.Request :=
  {b.q with
    skip := (b.start + n) % 8
    room := 1184 - (b.start + n)
    roomBound := by omega}

def applicationBuffers (b : Buffers) (s : State) (d : ApplicationLink) :
    AppFrames.Registered.Buffers :=
  ⟨b.child .application,b.fp d.profile - BitVec.ofNat 64 d.profile.stack,d.ret,
    b.arena,scratchAt d.profile b 0,b.packet,
    b.output + BitVec.ofNat 64 ((b.start + s.app.wire.length) / 8 * 8),
    scratchAt d.profile b 32,b.connOffset,b.table,b.slots,appQuery b s.app.wire.length,
    s.app.flags,s.app.pending,s.app.connSent,s.app.gate,d.child⟩

def Headers (b : Buffers) (m t : Bytes) (pub : Nat → Prop) :=
  ∀ i, pub i → StreamRead.headerFits b.q.arena i →
    StreamRead.metadata (wordAt m) b.arena i = StreamRead.metadata (wordAt t) b.arena i

theorem applicationChanges (b : Buffers) (s : State) (d : ApplicationLink) :
    (applicationBuffers b s d).changed ⊆ b.changed := by
  intro r hr
  change r ∈ [⟨b.connection+72,8⟩,⟨b.connection+224,8⟩,⟨b.connection+2120,8⟩] ++
    b.slots.flatMap (fun x => match x with
      | .unassigned _ => []
      | .assigned q _ _ => b.fields q.slot) at hr
  simp only [Buffers.changed,List.mem_append,List.mem_cons,List.not_mem_nil] at hr ⊢
  rcases hr with (h|h|h|h)|h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · contradiction
  · exact .inr h

theorem Loans.application (loans : Loans b (wordAt m) header payload)
    (s : State) (d : ApplicationLink) :
    AppFrames.Registered.Loans (applicationBuffers b s d) (wordAt m) header payload :=
  ⟨loans.reader,fun l h i hi r hr => loans.headers l h i hi r (applicationChanges b s d hr),
    fun i hi r hr => loans.payload i hi r (applicationChanges b s d hr)⟩

theorem sameBuffers (same : Same s z) (b : Buffers) (d : ApplicationLink) :
    applicationBuffers b s d = applicationBuffers b z d := by
  simp only [applicationBuffers,same.app.length,same.app.flags,same.app.pending,
    same.app.conn,same.app.gate]

theorem applicationRequest (b : Buffers) (m : Bytes) (s : State) (d : ApplicationLink) :
    appInput (request b (wordAt m) (byteView m)) s =
    AppFrames.Registered.readRequest (applicationBuffers b s d) m := rfl

end Quic.FramesOut.Registered
