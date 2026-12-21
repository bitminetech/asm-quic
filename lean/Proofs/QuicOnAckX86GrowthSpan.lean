import Proofs.QuicOnAckX86AtGrowth

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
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
    inside (growthText a.b) (a.b.child .growth) 11 :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (by change 11 ≤ 108;decide) _⟩

theorem GrowthImage.bodySpan (z : GrowthImage a) :
    inside (growthText a.b) (CCAckedRFC.X86_64.bodyBase (a.b.child .growth)) 97 :=
  inside_offset z.valid (d := 11) (by change 11+97 ≤ 108;decide) (by decide)

theorem AtGrowth.gate (h : AtGrowth a m slots row s) (z : GrowthImage a) :
    CCAckedRFC.X86_64.gateImage (a.b.child .growth) s.mem = CCAckedRFC.X86_64.gate := by
  apply List.ext_getElem
  · simp [CCAckedRFC.X86_64.gateImage]
  intro i hi hj
  have hit := offset_in z.valid z.gateSpan (show i < 11 from hj)
  simp only [CCAckedRFC.X86_64.gateImage,List.getElem_map,List.getElem_range]
  unfold CCAcked.relativeAddress
  rw [h.frame _ (z.fixed _ hit).notWritable,z.gate i hj]

theorem AtGrowth.body (h : AtGrowth a m slots row s) (z : GrowthImage a) :
    CCAcked.X86_64.memoryImage (CCAckedRFC.X86_64.bodyBase (a.b.child .growth)) s.mem = CCAcked.X86_64.bytes := by
  apply List.ext_getElem
  · simp [CCAcked.X86_64.memoryImage]
  intro i hi hj
  have hit := offset_in z.valid z.bodySpan (show i < 97 from hj)
  simp only [CCAcked.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  unfold CCAcked.relativeAddress
  rw [h.frame _ (z.fixed _ hit).notWritable,z.body i hj]

end Quic.OnAck.X86_64
