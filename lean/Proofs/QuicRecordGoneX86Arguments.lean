import Proofs.QuicRecordGoneAdmission
import Proofs.QuicRecordGoneX86Dispatch
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


open Quic.RangesAdd (readWord)

theorem local_read (g : Geometry os.profile p) (m : Mem) {j : Nat}
    (fit : j+8 ≤ 32) :
    readWord (bytes m) ((p.arg os.profile).toNat+j) = getLocal p m j := by
  have valid : (Region.mk (p.arg os.profile) 32).Valid := Nat.le_trans g.arg_area.2 g.write_valid
  have eq : p.arg os.profile + BitVec.ofNat 64 j = localWord p j := by
    rw [local_arg];unfold localWord slot
    rw [Nat.add_zero,BitVec.add_assoc,BitVec.ofNat_add]
  have pos : (localWord p j).toNat = (p.arg os.profile).toNat+j := by
    rw [← eq]
    exact offset_nat valid fit (by decide : 0 < 8)
  rw [← pos]
  have lim : (localWord p j).toNat+8 ≤ 2^64 := by
    change (p.arg os.profile).toNat + 32 ≤ 2^64 at valid
    rw [pos];omega
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat]
  exact Quic.HeapFree.X86_64.le64 m (localWord p j) lim

variable {i : Nat} {f : FrameCall} {d : Children l}

theorem FrameStart.reference {k : Site} (h : FrameStart a k s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) :
    readWord (bytes s.mem) ((buffers a).arg os.profile).toNat = BitVec.ofNat 64 f.reference := by
  have first := local_read e.geometry s.mem (j := 0) (by decide)
  rw [Nat.add_zero] at first
  rw [first,h.first,(get_frame _ _ atIndex).2.2.1]
  rfl

theorem FrameStart.requestLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) :
    RefLost.requestAt (bytes s.mem) ((buffers a).arg os.profile).toNat = f.lost := by
  have facts := get_frame _ _ atIndex
  have link : (conn a).toNat = f.connection := (conn_nat _ _).trans facts.1.symm
  have index : (pn a).toNat = f.space := (index_eq _ _).trans facts.2.1.symm
  obtain ⟨second,third⟩ := h.extra rfl
  unfold RefLost.requestAt FrameCall.lost
  rw [h.reference e atIndex,local_read e.geometry _ (j := 8) (by decide),
    local_read e.geometry _ (j := 16) (by decide),second,third,
    ← link,← index,BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq]

end Quic.RecordGone.X86_64