import Proofs.QuicStreamOutRemoveArea
import Proofs.QuicStreamOutX86DeleteLive

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


theorem AtDelete.args (h : AtDelete a m s) (e : Loaded l a) :
    RangesRemove.X86_64.index s = 0 ∧ RangesRemove.X86_64.capacity s = 4 := by
  have g := e.geometry
  have lo : (cell os.profile a.b 32).toNat+8 ≤ 2^64 :=
    h.bank.cellValid g (w := 0) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hi : (cell os.profile a.b 32+8).toNat+8 ≤ 2^64 := by
    rw [show cell os.profile a.b 32+8 = cell os.profile a.b 40 by unfold cell; rw [BitVec.add_assoc]; rfl]
    exact h.bank.cellValid g (w := 4) List.mem_cons_self
  rw [RangesRemove.X86_64.index,RangesRemove.X86_64.capacity,show s.regs.rsi = cell os.profile a.b 32 from h.arg]
  exact ⟨(Quic.TPWrite.X86_64.read_word _ _ lo).trans h.inputs.1,(Quic.TPWrite.X86_64.read_word _ _ hi).trans h.inputs.2⟩

theorem AtDelete.count (h : AtDelete a m s) (e : Loaded l a) {q : Quic.StreamOut.State}
    (data : LossImage a.b (wordAt m) q.losses) :
    (RangesRemove.X86_64.count s).toNat = q.losses.count := by
  have low := h.bank.lossCount (q := q) e.geometry data
  have small := (listBase a.b).isLt
  rw [RangesRemove.X86_64.count,show s.regs.rdi = listBase a.b from h.list]
  simp only [bytes,Quic.HeapFree.X86_64.bytes,if_pos small,BitVec.ofNat_toNat] at low
  simp [BitVec.zeroExtend]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  exact low

theorem removeExtent (os : OS) (b : Buffers) :
    removeCode os.profile b = ⟨b.child .remove,73⟩ := by cases os <;> rfl

theorem RemoveImage.protected (z : RemoveImage a) {v : Address}
    (code : (removeCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  exact (z.text.protectedData _ code).notWritable

theorem RemoveImage.target (z : RemoveImage a) : canonical (a.b.child .remove) = true := by
  apply (z.executable _ _).2
  rw [removeExtent]
  simp [Region.Contains]

theorem AtDelete.text (h : AtDelete a m s) (z : RemoveImage a) :
    RangesRemove.X86_64.HasImage (a.b.child .remove) s.mem := by
  intro i off
  have hit : (removeCode os.profile a.b).Contains (a.b.child .remove + BitVec.ofNat 64 i) :=
    offset_in z.text.valid (by rw [removeExtent];exact includes (Nat.le_refl 73)) off
  exact (h.frame _ (z.protected hit)).trans (z.image i off)

end Quic.StreamOut.X86_64
