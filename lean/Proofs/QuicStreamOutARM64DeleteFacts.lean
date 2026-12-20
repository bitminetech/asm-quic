import Proofs.QuicStreamOutRemoveArea
import Proofs.QuicStreamOutARM64DeleteLive

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


theorem AtDelete.args (h : AtDelete a m s) (e : Loaded l a) :
    RangesRemove.ARM64.index s = 0 ∧ RangesRemove.ARM64.capacity s = 4 := by
  have g := e.geometry
  have lo : (cell os.profile a.b 0).toNat+8 ≤ 2^64 :=
    h.bank.cellValid g (w := 0) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hi : (cell os.profile a.b 0+8).toNat+8 ≤ 2^64 := by
    rw [show cell os.profile a.b 0+8 = cell os.profile a.b 8 by unfold cell; rw [BitVec.add_assoc]; rfl]
    exact h.bank.cellValid g (w := 4) List.mem_cons_self
  rw [RangesRemove.ARM64.index,RangesRemove.ARM64.capacity,show s.readReg64 (.gpr 1) = cell os.profile a.b 0 from h.arg]
  exact ⟨(Quic.TPWrite.ARM64.read_word _ _ lo).trans h.inputs.1,(Quic.TPWrite.ARM64.read_word _ _ hi).trans h.inputs.2⟩

theorem AtDelete.count (h : AtDelete a m s) (e : Loaded l a) {q : Quic.StreamOut.State}
    (data : LossImage a.b (wordAt m) q.losses) :
    (RangesRemove.ARM64.count s).toNat = q.losses.count := by
  have low := h.bank.lossCount (q := q) e.geometry data
  have small := (listBase a.b).isLt
  rw [RangesRemove.ARM64.count,show s.readReg64 (.gpr 0) = listBase a.b from h.list]
  simp only [bytes,Quic.HeapFree.ARM64.bytes,if_pos small,BitVec.ofNat_toNat] at low
  simp [BitVec.zeroExtend]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  exact low

theorem removeExtent (os : OS) (b : Buffers) :
    removeCode os.profile b = ⟨b.child .remove,84⟩ := by cases os <;> rfl

theorem RemoveImage.protected (z : RemoveImage a) {v : Address}
    (code : (removeCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  exact (z.text.protectedData _ code).notWritable

theorem AtDelete.text (h : AtDelete a m s) (z : RemoveImage a) :
    RangesRemove.ARM64.HasImage (a.b.child .remove) s.mem := by
  intro i
  obtain ⟨aligned,exec,eq⟩ := z.image i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,
    (Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame _ ?_).trans eq⟩
  intro j hj
  apply z.protected
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have len : i.val < 21 := i.isLt
  exact offset_in z.text.valid (by rw [removeExtent];exact includes (Nat.le_refl 84))
    (d := 4*i.val+j) (by omega)

end Quic.StreamOut.ARM64
