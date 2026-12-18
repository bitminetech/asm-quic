import Proofs.QuicOnStopSendingARM64Drop
import Proofs.QuicOnStopSendingRoom
import Expected.QuicOnStopSendingARM64Lease
import Proofs.QuicStreamDropARM64


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

open Quic.StreamDrop.Registered (publicKey offsetWord)

def dropArgs (a : Invocation os) (s : State) : StreamDrop.Registered.Buffers :=
  ⟨a.calls.drop.actualEntry,a.calls.release.actualEntry,
    reg s 0,reg s 1,s.sp,reg s 30,a.b.extent⟩

variable {os : OS}

def dropOS : OS → Quic.StreamDrop.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

abbrev InputAt (a : Invocation os) (s : State) :=
  StreamDrop.Registered.Input (bytes s.mem) (dropArgs a s)

def dropCall (a : Invocation os) (s : State) (q : InputAt a s) :
    Quic.StreamDrop.ARM64.Invocation (dropOS os) := by
  cases os <;> exact ⟨s,a.calls.drop,a.calls.release,a.b.extent,q⟩

variable {a : Invocation os} {load : Load os.profile} {s t : State}

theorem coordinates (e : Loaded load a) (k : Dropping a s) :
    dropArgs a s = a.b.drop os.profile := by
  unfold dropArgs
  rw [k.arg,k.req,k.link,k.sp,← e.located.drop,← e.located.heap]; rfl

theorem dropCoords (e : Loaded load a) (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDrop.ARM64.buffers (dropCall a s q) = a.b.drop os.profile := by
  cases os <;> exact coordinates e k

theorem dropGrant (e : Loaded load a) (k : Dropping a s) (o : Owned a.input)
    (active : process (resolved a.input)) :
    ∃ q : InputAt a s, publicKey q = dropKey os.profile o ∧ q.offsets = o.tx ∧ q.receive = o.rx ∧
      ∀ {last : Bytes}, StreamDrop.Outcome q.heap (offsetWord (bytes s.mem) (dropArgs a s))
        q.offsets q.receive last → Outcome a.input o last :=
  grant e.geometry o active (coordinates e k) k.after.arena k.after.offset

theorem Dropping.immutable (e : Loaded load a) (c : Dropping a s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v live
  have h := e.geometry.codeProtected live
  exact MemoryFrame.outside c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem dropFacts (e : Loaded load a) (lease : DropLease a) (k : Dropping a s) :
    DropPlatform a s ∧ StreamDrop.Registered.callerBinding a.calls.drop (a.b.drop os.profile)
      (s.mem.read8) ∧
    StreamDrop.Registered.Setup a.calls.drop (a.b.drop os.profile)
      (s.mem.read8) := by
  refine ⟨lease s (k.immutable e) (MemoryFrame.perm k.frame),?_⟩
  apply dropIncoming e.geometry e.located e.link e.incoming.1
  exact (k.frame.text e).linked

end Quic.OnStopSending.ARM64
