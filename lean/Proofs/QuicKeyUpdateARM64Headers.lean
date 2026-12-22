import Proofs.QuicKeyUpdateARM64Transfer
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}



open Quic.TPWrite.ARM64.Access (store64)
variable {i : Nat}

theorem cursorPtr (s : State) : inner s+136 = offset (stack s) (8*13) := by
  unfold inner stack offset
  bv_omega

theorem Resident.readCursor (r : Resident base s t) (e : Entry base s) :
    t.mem.canRead (t.sp+136) 8 = true := by
  rw [r.sp,cursorPtr]
  exact r.keep.readable _ _ (e.readStack 13 (by decide))

theorem Resident.writeLength (r : Resident base s t) (e : Entry base s) :
    t.mem.canWrite (t.sp+128) 8 = true := by
  rw [r.sp,lengthPtr,Quic.MessageHash.ARM64.writable r.keep]
  exact e.writeStack 12 (by decide)

theorem Resident.writeCursor (r : Resident base s t) (e : Entry base s) :
    t.mem.canWrite (t.sp+136) 8 = true := by
  rw [r.sp,cursorPtr,Quic.MessageHash.ARM64.writable r.keep]
  exact e.writeStack 13 (by decide)

theorem headerAway (e : Entry base s) (m : Memory) (a z : Address)
    (w : a = inner s+128 ∨ a = inner s+136)
    (far : ¬within (bottom s) 1824 p ∨ ∃ i < 96, p = offset (stack s) i) :
    (m.write64 a z).cells p = m.cells p := by
  apply write64_outside
  intro j hj eq
  have loc : ∃ k, 96 ≤ k ∧ k < 112 ∧ p = offset (stack s) k := by
    rcases w with rfl | rfl
    · exact ⟨8*12+j,by omega,by omega,by rw [eq,lengthPtr,addOffset]⟩
    · exact ⟨8*13+j,by omega,by omega,by rw [eq,cursorPtr,addOffset]⟩
  obtain ⟨k,lo,hi,rfl⟩ := loc
  rcases far with f | ⟨i,h,g⟩
  · exact slotBusy e hi ((off e).mpr f)
  · have := Quic.MessageHash.offsetInj (by omega) (by omega) g
    omega

theorem Resident.store (r : Resident base s t) (e : Entry base s) {a z : Address}
    (w : a = inner s+128 ∨ a = inner s+136)
    (mem : u.mem = t.mem.write64 a z) (sp : u.sp = t.sp)
    (live : u.status = t.status) (owner : reg u 19 = reg t 19) :
    Resident base s u ∧ Outside (bottom s) 1824 t.mem.read8 u.mem.read8 := by
  refine ⟨⟨sp.trans r.sp,live.trans r.live,owner.trans r.owner,?_,?_,?_⟩,?_⟩
  · rw [mem];exact store64 r.keep
  · intro i hi
    rw [mem,headerAway e _ _ _ w (.inr ⟨i,hi,rfl⟩)]
    exact r.slots i hi
  · intro p h
    rw [mem,headerAway e _ _ _ w (.inl ((off e).mp h.1))]
    exact r.cells p h
  · intro p h
    simp only [mem,Memory.read8,headerAway e _ _ _ w (.inl h)]

theorem amount (s : State) (m : Memory) (a b : Address) :
    ((m.write64 (inner s+128) a).write64 (inner s+136) b).read64 (inner s+128) = a := by
  refine Eq.trans ?_ (word_roundtrip m (inner s+128) a)
  apply read64_agrees
  intro i hi
  apply write64_outside
  intro j hj eq
  change offset (offset (inner s) 128) i = offset (offset (inner s) 136) j at eq
  unfold offset at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have := Quic.MessageHash.offsetInj (by omega) (by omega) eq
  omega

end Quic.KeyUpdate.ARM64
