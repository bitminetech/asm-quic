import Proofs.QuicStreamNewARM64Entry

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem alloc_continuation (e : Loaded load a) :
    Quic.AllocSlot.Registered.returnPC a.calls.alloc = resume os.profile (buffers a) (allocOff os.profile) := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [Quic.AllocSlot.Registered.returnPC,e.link.allocPC e.incoming.1,← entry,BitVec.add_assoc,
    ← BitVec.ofNat_add]
  rfl

theorem alloc_permit (e : Loaded load a) :
    Quic.AllocSlot.Registered.Leases
      (key os.profile (buffers a) a.input.layout (selected a.input.layout (original a)))
      Quic.AllocSlot.ARM64.image.length 0 := by
  have h := e.geometry.allocLease (Resources.room (p := buffers a) a.input)
    (stackMod e) (selected a.input.layout (original a))
  cases os <;> exact h

theorem alloc_image (e : Loaded load a) (f : Framed a s) :
    Quic.AllocSlot.ARM64.HasImage a.calls.alloc.actualEntry s.mem := by
  have len := (sizes os (buffers a)).alloc
  intro i
  obtain ⟨aligned, executable, fetched⟩ := e.calleeImage i
  refine ⟨aligned, (MemoryFrame.executable f _ _).trans executable, ?_⟩
  rw [MemoryFrame.read32 f]
  · exact fetched
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply e.geometry.text .alloc
  have bound : i.val < 24 := i.isLt
  omega

theorem alloc_entry (e : Loaded load a) (k : AllocCall a s) :
    Quic.AllocSlot.ARM64.LoadedEntry a.calls.alloc s := by
  have g := e.geometry
  have room := Resources.room (p := buffers a) a.input
  have matchKey := k.key_eq e
  have link := (lookup_code e k.frame).alloc_link room (output_address a) (selected a.input.layout (original a))
  have leases := alloc_permit e
  rw [← matchKey] at link leases
  refine ⟨k.pc,k.live,alloc_image e k.frame,link,leases,by rw [k.sp]; exact alloc_stack e,?_ ,?_,?_,?_,?_⟩

  · rw [show Quic.AllocSlot.ARM64.reg s 1 = _ from k.a1]
    exact k.frame.read e _ _ (.inl (g.state (off := 936) room.metadata (by decide)))
  · rw [show Quic.AllocSlot.ARM64.reg s 2 = _ from k.a2]
    exact k.frame.read e _ _ (.inr (.inr (inputCell_fit e).read))
  · rw [matchKey]
    exact fun v w ok => k.frame.read e v w (.inl (Quic.StreamFree.Registered.subinside (g.tableInside room) ok))
  · rw [matchKey]
    exact fun v w ok => k.frame.write e v w (.inl (Quic.StreamFree.Registered.subinside (g.tableInside room) ok))
  · rw [show Quic.AllocSlot.ARM64.reg s 3 = _ from k.a3]
    exact k.frame.write e _ _ (.inr (outputCell_fit e).write)

end Quic.StreamNew.ARM64
