import Expected.QuicPeerStreamARM64LookupLease
import Proofs.QuicPeerStreamARM64Issue

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem Looking.immutable (e : Loaded load a) (c : Looking a s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v live
  have h := e.geometry.codeProtected live
  exact MemoryFrame.outside c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Looking.code (e : Loaded load a) (grant : LookupLease a) (c : Looking a s) :
    StreamFind.ARM64.HasImage a.calls.lookup.actualEntry s.mem := by
  rw [← e.located.lookup]
  exact grant.text _ (c.immutable e) (MemoryFrame.perm c.frame)

theorem Looking.linked (e : Loaded load a) (c : Looking a s) :
    StreamFind.Registered.LoadedCall os.profile a.calls.lookup (a.calls.lookup.actualCall + 4)
      s.mem.read8 (fun v n => s.mem.canExec v n = true) := by
  rw [← lookup_link e]
  apply lookupBinding e.geometry e.located e.link e.incoming.1
  · exact (c.frame.text e).linked
  · intro v n h _
    rw [MemoryFrame.executable c.frame]
    exact e.executable _ (by simp [Buffers.images]) v n h

end Quic.PeerStream.ARM64
