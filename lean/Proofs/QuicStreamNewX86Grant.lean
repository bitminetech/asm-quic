import Proofs.QuicStreamNewX86Entry

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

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
      Quic.AllocSlot.X86_64.image.length 8 := by
  have h := e.geometry.allocLease (Resources.room (p := buffers a) a.input)
    (stackMod e) (selected a.input.layout (original a))
  cases os <;> exact h

theorem alloc_image (e : Loaded load a) (f : Framed a s) :
    Quic.AllocSlot.X86_64.HasImage a.calls.alloc.actualEntry s.mem := by
  have len := (sizes os (buffers a)).alloc
  intro i hi
  have bound : i < 78 := hi
  exact (f _ (e.geometry.text .alloc (n := i) (by omega))).trans (e.calleeImage i hi)

theorem alloc_entry (e : Loaded load a) (k : AllocCall a s) :
    Quic.AllocSlot.X86_64.LoadedEntry a.calls.alloc s := by
  have g := e.geometry
  have room := Resources.room (p := buffers a) a.input
  have matchKey := k.key_eq e
  have link := (lookup_code e k.frame).alloc_link room (output_address a) (selected a.input.layout (original a))
  have leases := alloc_permit e
  rw [← matchKey] at link leases
  refine ⟨k.pc,k.live,alloc_image e k.frame,link,leases,by rw [k.sp]; exact alloc_stack e,?_,?_⟩

  · intro i hi
    have bound : i < 78 := by
      have small : ∀ j ∈ Quic.AllocSlot.X86_64.sites, j < 78 := by decide +kernel
      exact small i hi
    exact (e.codeExecutable _ (Part.member .alloc _ _) _
      (g.site .alloc (d := i) (by rw [(sizes os (buffers a)).alloc]; exact bound))).2
  · rw [alloc_continuation e]
    exact code_canonical e _ (by cases os <;> decide)

end Quic.StreamNew.X86_64
