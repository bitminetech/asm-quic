import Expected.QuicPeerStreamX86LookupLease
import Proofs.QuicPeerStreamX86Issue

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem Looking.immutable (e : Loaded load a) (c : Looking a s) :
    Immutable os.profile a.b s.mem.read a.initial.mem.read := by
  intro v live
  have h := e.geometry.codeProtected live
  exact c.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem Looking.code (e : Loaded load a) (grant : LookupLease a) (c : Looking a s) :
    StreamFind.X86_64.imageInMemory a.calls.lookup.actualEntry s.mem = StreamFind.image os.profile := by
  rw [← e.located.lookup]
  exact grant.text _ (c.immutable e)

theorem Looking.linked (e : Loaded load a) (c : Looking a s) :
    StreamFind.Registered.LoadedCall os.profile a.calls.lookup (a.calls.lookup.actualCall + 5)
      s.mem.read (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  rw [← lookup_link e]
  apply lookupBinding e.geometry e.located e.link e.incoming.1
  · rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (c.frame.text e).wrapper
  · intro v n h _ i hi
    exact (e.executable _ ⟨_, List.mem_cons_self, Quic.HeapAlloc.Registered.offset_in e.geometry.code h hi⟩).1

end Quic.PeerStream.X86_64
