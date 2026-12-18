import Proofs.QuicPeerStreamARM64LookupLink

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

def searchKey (a : Invocation os) : StreamFind.Registered.Public :=
  lookupKey os.profile a.b a.input.layout a.input.id a.input.members (view (original a) a.b.state)

theorem outputCell (e : Loaded load a) :
    Cell os.profile a.b (a.b.lookupOut os.profile) := by
  apply e.geometry.cell (d := localAt os.profile + 8)
  · rw [Buffers.lookupOut,Geometry.local_eq,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  · cases os <;> decide
  · cases os <;> decide

theorem lookupAligned (e : Loaded load a) : (a.b.request+8).toNat % 8 = 0 := by
  rw [e.geometry.requestWords.2.2]
  have := e.geometry.requestAlign
  omega

theorem publicSpace (e : Loaded load a) :
    StreamFind.Registered.Extents os.profile (searchKey a) :=
  lookupSpace e.geometry a.input.input.bounds _ _ _

def asLookup (a : Invocation os) (s : State) : StreamFind.ARM64.Invocation :=
  ⟨s,lookupSlots a.input,a.input.layout.count,a.b.extent⟩

theorem Looking.tableValue (e : Loaded load a) (c : Looking a s) :
    s.mem.read64 (reg s 0 + 928) = lookupTable a.input := by
  have t := c.view.tableField a.input e.geometry
  rw [c.arg,read_word _ _ t.fit]
  exact t.read

theorem Looking.headValue (e : Loaded load a) (c : Looking a s) :
    s.mem.read64 (reg s 1) = StreamFind.head (lookupSlots a.input) := by
  have t := c.view.headField a.input e.geometry
  rw [c.head,read_word _ _ t.fit]
  exact t.read

theorem Looking.queryValue (e : Loaded load a) (c : Looking a s) :
    s.mem.read64 (reg s 2) = BitVec.ofNat 64 a.input.id.val := by
  rw [c.query,read_word _ _ (subvalid e.geometry.event e.geometry.requestWords.2.1)]
  exact c.view.query e.geometry a.input

theorem Looking.valid (e : Loaded load a) (c : Looking a s) :
    StreamFind.Valid (StreamFind.ARM64.logicalTable (asLookup a s))
      a.input.layout.count (lookupSlots a.input) := by
  apply logicalValid a.input
  intro i hi
  obtain ⟨id,next⟩ := c.view.slot a.input e.geometry i hi
  let slot := reg s 0 + StreamAt.result (s.mem.read64 (reg s 0 + 928)) i
  change s.mem.read64 (slot + 32) = _ ∧ s.mem.read64 (slot + 24) = _
  have eq : slot = slotPtr a.input i := by
    unfold slot
    rw [c.tableValue e,c.arg]; rfl
  rw [eq,read_word _ _ id.fit,read_word _ _ next.fit]
  exact ⟨id.read,next.read⟩

theorem Looking.key (e : Loaded load a) (c : Looking a s) :
    StreamFind.Registered.Public.mk a.calls.lookup.actualEntry (a.calls.lookup.actualCall + 4)
      ⟨reg s 0,reg s 1,reg s 2,reg s 3,s.sp⟩
      (s.mem.read64 (reg s 0 + 928)) (s.mem.read64 (reg s 2)) (lookupSlots a.input) a.b.extent = searchKey a := by
  rw [c.tableValue e,c.queryValue e,← e.located.lookup,← lookup_link e,c.arg,c.head,c.query,c.dest,c.sp]
  rfl


end Quic.PeerStream.ARM64
