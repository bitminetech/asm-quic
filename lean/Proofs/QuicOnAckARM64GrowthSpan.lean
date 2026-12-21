import Proofs.QuicOnAckARM64AtGrowth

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


theorem growthTarget (e : Loaded l a) :
    (growthLoad (a.calls (Call.grow.index os.profile))).actualEntry = a.b.child .growth := by
  have h := Call.grow.target e.located
  cases os <;> exact h.symm

open Quic.Baseline (Region)

theorem GrowthImage.gateSpan (z : GrowthImage a) :
    inside (growthText a.b) (a.b.child .growth) 16 :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (by change 16 ≤ 148;decide) _⟩

theorem GrowthImage.bodySpan (z : GrowthImage a) :
    inside (growthText a.b) (CCAckedRFC.ARM64.bodyBase (a.b.child .growth)) 132 :=
  inside_offset z.valid (d := 16) (by change 16+132 ≤ 148;decide) (by decide)

theorem AtGrowth.gate (h : AtGrowth a m slots row s) (z : GrowthImage a) :
    ∀ i : Fin CCAckedRFC.ARM64.gate.length,
      let v := CCAcked.relativeAddress (a.b.child .growth) (4*i.val)
      v.toNat % 4 = 0 ∧ s.mem.canExec v 4 = true ∧ s.mem.read32 v = CCAckedRFC.ARM64.gate[i.val] := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.gate i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans executable,?_⟩
  rw [← fetched,Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame]
  intro j hj
  unfold CCAcked.relativeAddress
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 4 := i.isLt
  exact (z.fixed _ (offset_in z.valid z.gateSpan (show 4*i.val+j < 16 by omega))).notWritable

theorem AtGrowth.body (h : AtGrowth a m slots row s) (z : GrowthImage a) :
    CCAcked.ARM64.HasImage (CCAckedRFC.ARM64.bodyBase (a.b.child .growth)) s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.body i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans executable,?_⟩
  rw [← fetched,Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame]
  intro j hj
  unfold CCAcked.relativeAddress
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 33 := i.isLt
  exact (z.fixed _ (offset_in z.valid z.bodySpan (show 4*i.val+j < 132 by omega))).notWritable

end Quic.OnAck.ARM64
