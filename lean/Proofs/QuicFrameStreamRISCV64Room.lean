import Proofs.QuicFrameStreamRISCV64Width

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def roomLog (p : Buffers) : List Event :=
  [⟨p.entry + 86, 4, []⟩]

theorem room (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop) (q : Selected a xs k i s) (p32 : At (a := a) load s 86) :
    ∃ t, Runs a (roomLog (buffers a)) s t ∧ Selected a xs k i t ∧
      At (a := a) load t (if a.input.q.stop < i + widthAt a i then 196 else 90) := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  have cap := a.input.cap
  have width : widthAt a i ≤ 8 := (V3.size _ _ _).2
  have count : (BitVec.ofNat 64 (widthAt a i)).toNat = widthAt a i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have enough : (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i).toNat = a.input.q.stop - i := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have path := one_bltu e p32 (by decide) (lhs := 15) (rhs := 14) (target := 196)
    110 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) q.available q.width rfl (pc_relative _ _ rfl) (by decide)
  have lt : a.input.q.stop - i < widthAt a i ↔ a.input.q.stop < i + widthAt a i := by omega
  simp only [count,enough,decide_eq_true_eq,lt] at path
  by_cases b : a.input.q.stop < i + widthAt a i
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨run,next⟩ := path
    refine ⟨_,?_,⟨⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,
    h.words,
    (h.state).jump,
    (h.packet).jump,
    (h.output).jump,
    (h.kind).jump,
    (h.stop).jump,
    (h.src).jump,
    (h.ptr).jump,
    (h.mask).jump,
    h.init.jump⟩,z.cursor.jump⟩,
      q.first.jump,q.width.jump,q.available.jump⟩,next⟩
    simpa only [observe,roomLog,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨run,next⟩ := path
    refine ⟨_,?_,⟨⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,
    h.words,
    (h.state).skip,
    (h.packet).skip,
    (h.output).skip,
    (h.kind).skip,
    (h.stop).skip,
    (h.src).skip,
    (h.ptr).skip,
    (h.mask).skip,
    h.init.skip⟩,z.cursor.skip⟩,
      q.first.skip,q.width.skip,q.available.skip⟩,next⟩
    simpa only [observe,roomLog,e.entry,e.width] using run

end Quic.FrameStream.RISCV64
