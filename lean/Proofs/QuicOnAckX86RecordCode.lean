import Proofs.QuicOnAckX86AtRecord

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

variable {slots : List (Nat × Address)} {k : Pass} {i : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtRecord.linked (h : AtRecord a m slots k i s) (e : Loaded l a) :
    let d := a.calls (k.call.index os.profile)
    RecordAt.Registered.LinkedCall os.profile d s.mem.read ∧
    inside (a.b.code os.profile) d.actualCall (RecordAt.Registered.callExtent os.profile) ∧
    (Quic.Baseline.Region.mk (recordOut os.profile a.b) 8).Disjoint ⟨d.actualCall, RecordAt.Registered.callExtent os.profile⟩ := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  exact k.linked e.geometry e.incoming.1 e.located e.link im

theorem AtRecord.pcEq (h : AtRecord a m slots k i s) : s.rip = a.b.child .recordAt := by
  rw [h.pc]
  cases k <;> rfl

theorem record_entry (d : Load os.profile) : (recordLoad d).actualEntry = d.actualEntry := by
  cases os <;> rfl

theorem record_link (d : Load os.profile) :
    (recordLoad d).actualCall + 5 = continuation d := by
  cases os <;> rfl

theorem AtRecord.child (h : AtRecord a m slots k i s) (z : RecordImage a) :
    RecordAt.X86_64.memoryImage (a.b.child .recordAt) s.mem = RecordAt.X86_64.byteImage := by
  have len : RecordAt.X86_64.byteImage.length = 41 := by cases os <;> rfl
  apply List.ext_getElem
  · simp [RecordAt.X86_64.memoryImage,len]
  intro i hi hj
  have hit : (recordText a.b).Contains (a.b.child .recordAt + BitVec.ofNat 64 i) :=
    offset_in z.valid (show inside (recordText a.b) (a.b.child .recordAt) 41 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (len ▸ hj)
  simp only [RecordAt.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  rw [h.frame _ (z.fixed _ hit).notWritable,z.child i hj]

end Quic.OnAck.X86_64
