import Proofs.QuicStreamOutRemoveFrame
import Proofs.QuicStreamOutARM64DeleteTrace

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


variable {t : Arm64.State} {q : Quic.StreamOut.State}

open Quic.StreamAdvance.ARM64 (MemoryFrame perm_write8)
open Quic.RangesRemove.ARM64 (copyRange copyRanges rangeAddr)

private theorem copyFrame (g : Geometry os.profile a.b) (mem : Arm64.Memory) (cursor fuel : Nat)
    (fit : cursor+fuel ≤ 4) :
    MemoryFrame (Writable os.profile a.b) mem (copyRanges (listBase a.b) cursor mem fuel) := by
  induction fuel generalizing cursor mem with
  | zero => exact .refl _ _
  | succ fuel ih =>
    rw [copyRanges]
    refine MemoryFrame.trans ?_ (ih _ _ (by omega))
    have lo := (g.lossEndpoint cursor 0 (by omega) (.inl rfl)).1
    have hi := (g.lossEndpoint cursor 8 (by omega) (.inr rfl)).1
    simp at lo
    unfold copyRange
    exact (MemoryFrame.word _ _ _ (fun _ hj => g.writeByte (lossWrite _ lo) hj)).trans
      (MemoryFrame.word _ _ _ (fun _ hj => g.writeByte (lossWrite _ hi) hj))

private theorem countFrame (g : Geometry os.profile a.b) (mem : Arm64.Memory) (w : BitVec 8) :
    MemoryFrame (Writable os.profile a.b) mem (mem.write8 (listBase a.b) w) := by
  refine ⟨?_,fun v => perm_write8 _ _ _ _,fun _ _ hr => RangesRemove.ARM64.readable_write8 _ _ _ _ _ hr⟩
  intro v out
  have miss : v ≠ listBase a.b := by
    intro eq
    apply out
    rw [eq]
    simpa using g.writeByte (Geometry.countWrite os.profile a.b) (i := 0) (by decide)
  simp [Arm64.Memory.read8,Arm64.Memory.write8,miss]

theorem AtDelete.effect (h : AtDelete a m s) (e : Loaded l a)
    (data : LossImage a.b (wordAt m) q.losses)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4)
    (mem : t.mem = RangesRemove.ARM64.callMemory s) :
    Removed a.b (bytes s.mem) (bytes t.mem) ∧ Framed a t := by
  have g := e.geometry
  have cap : (RangesRemove.ARM64.capacity s).toNat = 4 := by rw [(h.args e).2];rfl
  have idx : (RangesRemove.ARM64.index s).toNat = 0 := by rw [(h.args e).1];rfl
  have list : s.readReg64 (.gpr 0) = listBase a.b := h.list
  have exactMem := RangesRemove.ARM64.byte_bridge s (by rw [list,cap];exact g.lossValid)
  rw [idx,cap,list,← mem] at exactMem
  have effect : Removed a.b (bytes s.mem) (bytes t.mem) :=
    fun v => congrFun exactMem v.toNat
  refine ⟨effect,h.frame.extend ?_⟩
  have cnt := h.count (q := q) e data
  rw [mem,RangesRemove.ARM64.callMemory]
  simp only [cnt,idx,cap,list,if_pos (And.intro fit pos)]
  exact (copyFrame g _ _ _ (by omega)).trans (countFrame g _ _)

end Quic.StreamOut.ARM64
