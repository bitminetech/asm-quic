import Proofs.QuicOnAckARM64AtRecord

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

variable {slots : List (Nat × Address)} {k : Pass} {i : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtRecord.linked (h : AtRecord a m slots k i s) (e : Loaded l a) :
    let d := a.calls (k.call.index os.profile)
    RecordAt.Registered.LinkedCall os.profile d s.mem.read8 ∧
    inside (a.b.code os.profile) d.actualCall (RecordAt.Registered.callExtent os.profile) ∧
    (Quic.Baseline.Region.mk (recordOut os.profile a.b) 8).Disjoint ⟨d.actualCall, RecordAt.Registered.callExtent os.profile⟩ := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  exact k.linked e.geometry e.incoming.1 e.located e.link im

theorem AtRecord.pcEq (h : AtRecord a m slots k i s) : s.pc = a.b.child .recordAt := by
  rw [h.pc]
  cases k <;> rfl

theorem record_entry (d : Load os.profile) : (recordLoad d).actualEntry = d.actualEntry := by
  cases os <;> rfl

theorem record_link (d : Load os.profile) :
    (recordLoad d).actualCall + 4 = continuation d := by
  cases os <;> rfl

theorem AtRecord.child (h : AtRecord a m slots k i s) (z : RecordImage a) :
    RecordAt.ARM64.HasImage (a.b.child .recordAt) s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans executable,?_⟩
  rw [← fetched,Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 12 := i.isLt
  exact (z.fixed _ (offset_in z.valid
    (show inside (recordText a.b) (a.b.child .recordAt) 48 from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (show 4*i.val+j < 48 by omega))).notWritable

end Quic.OnAck.ARM64
