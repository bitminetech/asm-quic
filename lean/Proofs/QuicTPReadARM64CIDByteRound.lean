import Proofs.QuicTPReadARM64CIDByteState

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem cidByteRound {k : Identity} {origin : Arm64.State} (e : Loaded l a)
    (c : Children Arm64.State) (seg : Segment a.b (bytes origin.mem) cur last wire)
    (hi : i < wire.length) (h : CIDByteAt a k origin s cur wire i) :
    ∃ t, Route engine os.profile a.b c ((cidByteLog k os.profile a.b cur i).map Observation.step) s t ∧
      CIDByteAt a k origin t cur wire (i+1) := by
  let u := cidByte0 s
  let v := cidByte1 u
  let w := cidByte2 v
  let x := cidByte3 w
  have g := e.geometry
  have here := seg.transfer g h.filled.change
  have src : reg s 21 + reg s 9 = relativeAddress cur i := by rw [h.src,h.index];rfl
  have dst : reg u 0 + reg u 9 = relativeAddress (a.b.slot os.profile) i := by
    change reg s 0 + reg s 9 = _
    rw [h.slot,h.index];rfl
  have p0 := h.pc
  rw [cidBytePC,if_pos hi] at p0
  have r0 := cidBytePath0 k e h.frame h.live p0
    (h.frame.read e _ _ (by rw [src];exact here.cidAccess hi))
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 4) := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have r1 := cidBytePath1 k (s := u) e h.frame h.live p1
    (Framed.write e h.frame _ _ (by rw [dst];exact g.cidAccess h.filled.limit hi))
  have data : (reg u 10).setWidth 8 = wire[i].toBitVec := by
    change ((s.mem.read8 (reg s 21 + reg s 9)).setWidth 64).setWidth 8 = _
    rw [src,← (here.atIndex hi).2,show bytes s.mem (relativeAddress cur i).toNat = UInt8.ofBitVec (s.mem.read8 (relativeAddress cur i)) from Quic.StreamAdvance.ARM64.bytes_address _ _]
    simp
  have store : v.mem = s.mem.write8 (relativeAddress (a.b.slot os.profile) i) wire[i].toBitVec := by
    rw [← data,← dst];rfl
  obtain ⟨f,done⟩ := fillCIDByte (origin := origin) (t := v) g h.frame h.filled hi store
  have p2 : v.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 8) := by
    change u.pc + 4 = _
    rw [p1,BitVec.add_assoc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := cidBytePath2 k e f h.live p2
  have p3 : w.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 12) := by
    change v.pc + 4 = _
    rw [p2,BitVec.add_assoc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := cidBytePath3 k (s := w) e f h.live p3
  have p4 : x.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 16) := by
    change w.pc + 4 = _
    rw [p3,BitVec.add_assoc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r4 := cidBytePath4 k (s := x) e f h.live p4
  have route : Path engine os.profile a.b (cidByteLog k os.profile a.b cur i) s (cidByte4 x) := by
    unfold cidByteLog
    rw [← src,← dst]
    have steps := r0.append (r1.append (r2.append (r3.append r4)))
    cases k <;> exact steps
  have inc : reg x 9 = BitVec.ofNat 64 (i+1) := by
    change reg s 9 + 1 = _
    rw [h.index,(nextCIDIndex h.filled.limit hi).1]
  have taken : ConditionHolds .CC x.pstate = decide (i+1 < wire.length) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 9+1) (~~~reg s 25) true).2 = _
    rw [unsignedBelow,h.index,h.len]
    simp only [(nextCIDIndex h.filled.limit hi).2]
  have same : ∀ j : BitVec 5, j ≠ 9 → j ≠ 10 → x.regs.read j = origin.regs.read j := by
    intro j a b
    simp only [x,w,v,u,cidByte3,cidByte2,cidByte1,cidByte0,RegFile.read,RegFile.write,if_neg a,if_neg b]
    exact h.kept j a b
  have finish (ip : Address) (pc : ip = a.b.entry + BitVec.ofNat 64 (cidBytePC k wire (i+1))) :
      CIDByteAt a k origin {x with pc := ip} cur wire (i+1) := by
    have index : ∀ s : Arm64.State, reg {s with pc := ip} 9 = reg s 9 := fun _ => rfl
    refine ⟨f,h.live,pc,h.sp,h.src,h.slot,h.len,?_,same,h.ambient,done⟩
    rw [index,inc]
  refine ⟨_,.block route (cidByteScope k e seg h.filled.limit hi),?_⟩
  unfold cidByte4
  rw [taken]
  by_cases again : i+1 < wire.length <;>
    simp only [again,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  · apply finish
    change x.pc + (-16) = _
    rw [cidBytePC,if_pos again,p4];simp only [BitVec.ofNat_add,BitVec.add_assoc]
    rw [show BitVec.ofNat 64 16 + (-16) = 0 by decide]
    simp
  · apply finish
    change x.pc + 4 = _
    rw [cidBytePC,if_neg again,p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl

end Quic.TPRead.ARM64
