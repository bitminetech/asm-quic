import Proofs.QuicOnAckGrowthEffect
import Proofs.QuicOnAckARM64GrowthExecute

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}



open Quic.StreamFree.Registered (written)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
variable {f : Address}

theorem flagSlot (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) (n : Address) :
    (underusedSlot os.profile,snapshot a.b m) ∈ scanSlots a q k m z n := by
  rw [show underusedSlot os.profile = 32 by cases os <;> rfl]
  unfold scanSlots localSlots
  split <;> simp [stageSlots,frozen]

def growthValuesAt (s : Arm64.State) : GrowthInput :=
  ⟨CCAcked.ARM64.before s,CCAcked.ARM64.sent s,
    CCAcked.ARM64.ackedSize s,CCAckedRFC.ARM64.underused s⟩

theorem AtGrowth.values (h : AtGrowth a m slots row s) (e : Loaded l a)
    (flag : (underusedSlot os.profile,f) ∈ slots) :
    growthValuesAt s = growthInput a.b m row f := by
  have cc : CCAcked.ARM64.cc s = growthPtr a.b := h.args.conn
  have ptr : CCAcked.ARM64.sentPtr s = sentPtr os.profile a.b := h.args.sent
  have sz : CCAcked.ARM64.sizePtr s = sizePtr os.profile a.b := h.args.size
  have mark : CCAckedRFC.ARM64.underusedPtr s = underusedPtr os.profile a.b := h.args.flag
  unfold growthValuesAt CCAcked.ARM64.before CCAcked.ARM64.sent CCAcked.ARM64.ackedSize CCAckedRFC.ARM64.underused
  rw [cc,ptr,sz,mark]
  exact growthReads e.geometry h.bank flag s.mem.read64
    (fun x ok => Quic.TPWrite.ARM64.read_word _ _ ok)

def GrowthMemory (a : Invocation os) (slots : List (Nat × Address)) (t : Arm64.Memory) (u : Bytes) :=
  MemoryFrame (Writable os.profile a.b) a.initial.mem t ∧
    Installed os.profile a.b u (bytes t) slots

theorem AtGrowth.writes (h : AtGrowth a m slots row s) (e : Loaded l a)
    (flag : (underusedSlot os.profile,f) ∈ slots) :
    GrowthMemory a slots (CCAckedRFC.ARM64.referenceMemory s) (growthEffect a.b m row f) := by
  have g := e.geometry
  have hit := g.windowHit
  have fit := subvalid g.state hit
  have init : GrowthMemory a slots s.mem m := ⟨h.frame,h.bank.drop.drop⟩
  have store (w : Address) : GrowthMemory a slots
      ((fun (m : Arm64.Memory) w => m.write64 (growthPtr a.b) w) s.mem w) (written m (growthPtr a.b) w) := by
    have scope : Quic.OnAck.Registered.writes os.profile a.b (growthPtr a.b) 8 := .inl hit
    exact ⟨MemoryFrame.trans init.1 (MemoryFrame.word _ _ _ (fun _ hi => g.writeByte scope hi)),
      init.2.update g hit (Quic.TPWrite.ARM64.store8_bytes _ _ _ fit)⟩
  have effect := growthLift (fun (m : Arm64.Memory) w => m.write64 (growthPtr a.b) w) (GrowthMemory a slots) (growthValuesAt s) init store
  unfold growthEffect
  rw [← h.values e flag]
  have cc : CCAcked.ARM64.cc s = growthPtr a.b := h.args.conn
  unfold CCAckedRFC.ARM64.referenceMemory CCAcked.ARM64.referenceMemory
  rw [cc,CCAcked.windowOffset,show growthPtr a.b + (0 : Address) = growthPtr a.b by bv_omega]
  exact effect

end Quic.OnAck.ARM64
