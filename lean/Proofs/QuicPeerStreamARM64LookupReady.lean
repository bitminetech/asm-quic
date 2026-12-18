import Proofs.QuicPeerStreamARM64LookupData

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

theorem Looking.layout (e : Loaded load a) (c : Looking a s) (i : Address)
    (hi : i.toNat < a.input.layout.count) :
    ∃ l : StreamAt.Layout (s.mem.read64 (reg s 0 + 928)) i,
      l.stateBase = reg s 0 ∧ l.stateSize = a.b.extent := by
  rw [c.tableValue e,c.arg]
  exact tableLayout a.input e.geometry i hi

theorem Looking.stack (e : Loaded load a) (c : Looking a s) :
    s.sp.toNat % 16 = 0 := by
  rw [c.sp,e.geometry.child_aligned]
  cases os <;> rfl

theorem Looking.slotRead (e : Loaded load a) (c : Looking a s) (i : Address)
    (hi : i.toNat < a.input.layout.count) :
    let v := StreamFind.ARM64.slotAddress (asLookup a s) i
    s.mem.canRead (v + 32) 8 = true ∧ s.mem.canRead (v + 24) 8 = true := by
  obtain ⟨id,next⟩ := c.view.slot a.input e.geometry i hi
  have pos : StreamFind.ARM64.slotAddress (asLookup a s) i = slotPtr a.input i := by
    change reg s 0 + StreamAt.result (s.mem.read64 (reg s 0 + 928)) i = _
    rw [c.tableValue e,c.arg]; rfl
  rw [pos]
  exact ⟨c.frame.read e _ _ (.inr (.inl id.insideState)),c.frame.read e _ _ (.inr (.inl next.insideState))⟩

def lookupReady : (o : OS) → Load o.profile → StreamFind.ARM64.Invocation → Prop
  | .linux, l, u => StreamFind.ARM64.Entry .linux l u
  | .macos, l, u => StreamFind.ARM64.Entry .macos l u
  | .windows, l, u => StreamFind.ARM64.Entry .windows l u

theorem Looking.ready (e : Loaded load a) (lease : LookupLease a) (c : Looking a s) :
    lookupReady os a.calls.lookup (asLookup a s) := by
  have pc := c.pc.trans e.located.lookup
  have ext := publicSpace e
  rw [← c.key e] at ext
  have link := c.link.trans (lookup_link e)
  have aligned := (c.view.headField a.input e.geometry).aligned
  have out := outputCell e
  have head : s.mem.canRead (reg s 1) 8 = true := by
    rw [c.head]; exact c.frame.read e _ _ (.inr (.inl (headInside e.geometry a.input.input.bounds)))
  have state : s.mem.canRead (reg s 0 + 928) 8 = true := by
    rw [c.arg]; exact c.frame.read e _ _ (.inr (.inl (c.view.tableField a.input e.geometry).insideState))
  have query : s.mem.canRead (reg s 2) 8 = true := by
    rw [c.query]; exact c.frame.read e _ _ (.inl e.geometry.requestWords.2.1)
  have dest : s.mem.canWrite (reg s 3) 8 = true := by
    rw [c.dest]; exact c.frame.write e _ _ (.inr (.inr out.write))
  have sa : (reg s 0).toNat % 8 = 0 := by rw [c.arg]; exact e.geometry.stateAlign
  have ha : (reg s 1).toNat % 8 = 0 := by rw [c.head]; exact aligned
  have qa : (reg s 2).toNat % 8 = 0 := by rw [c.query]; exact lookupAligned e
  have da : (reg s 3).toNat % 8 = 0 := by rw [c.dest]; exact out.aligned
  cases os <;>
    exact ⟨c.code e lease,pc,c.live,c.valid e,c.headValue e,c.layout e,ext,link,
      sa,ha,qa,da,c.stack e,state,head,query,dest,c.slotRead e,c.linked e⟩

end Quic.PeerStream.ARM64
