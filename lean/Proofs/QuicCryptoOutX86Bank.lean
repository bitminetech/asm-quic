import Proofs.QuicCryptoOutX86Call
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem requestAddr (os : OS) (b : Buffers) :
    b.allocRequest os.profile = frameBase b + 16 := by cases os <;> rfl

theorem outputAddr (os : OS) (b : Buffers) :
    b.allocRequest os.profile + 8 = frameBase b + 24 := by
  rw [requestAddr,BitVec.add_assoc];rfl

def SavedSlot (a : Invocation os) (v : Address) :=
  inside (a.b.stack os.profile) v 8 ∧
  ((frameBase a.b).toNat+40 ≤ v.toNat ∨ v = frameBase a.b)

theorem Bank.keep {m u : Bytes} (e : Loaded load a) (b : Bank a m)
    (same : ∀ v, SavedSlot a v → wordAt u v = wordAt m v) :
    Bank a u := by
  refine ⟨b.spill.keep ?_,?_⟩
  · intro i hi
    apply same
    refine ⟨(save_cell e i hi).read,?_⟩
    exact .inl (save_low e i hi)
  · rw [same _ ⟨?_,.inr rfl⟩]
    · exact b.savedCount
    · have h := Geometry.inStack (frameStore e 0 8 (by decide) (by decide))
      simpa using h

def LocalSlot (a : Invocation os) (v : Address) :=
  (v.toNat+8 ≤ (frameBase a.b).toNat ∨ ((frameBase a.b).toNat+8 ≤ v.toNat ∧ v.toNat+8 ≤ (frameBase a.b).toNat+40))

theorem requestLocal (e : Loaded load a) :
    LocalSlot a (a.b.allocRequest os.profile) ∧ LocalSlot a (a.b.allocRequest os.profile+8) := by
  unfold LocalSlot
  rw [e.geometry.request.2.1,e.geometry.output.2.1,frame_eq _ os]
  rw [show Geometry.requestAt os.profile = 16 by cases os <;> rfl,
    show Geometry.outputAt os.profile = 24 by cases os <;> rfl]
  omega

theorem Bank.store {m : Bytes} (e : Loaded load a) (b : Bank a m)
    {v : Address} (localSlot : LocalSlot a v) (w : Address) :
    Bank a (written m v w) := by
  apply b.keep e
  intro z slot
  apply wordPreserved
  unfold SavedSlot at slot
  unfold LocalSlot at localSlot
  rcases slot.2 with h|rfl <;> omega

theorem staging (e : Loaded load a) {m : Bytes} (h : View a.b m (original a)) :
    Staged os.profile a.b (written m (a.b.allocRequest os.profile) 4080) a.x.arena := by
  obtain ⟨v⟩ := e.input.valid
  refine ⟨?_,?_,wordWritten _ _ _⟩
  · rw [e.input.extent];exact ⟨v.heap⟩
  · exact ((h.stack e.geometry (Geometry.inStack e.geometry.request.1) 4080).inputs e.geometry e.input).1

end Quic.CryptoOut.X86_64
