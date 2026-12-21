import Proofs.QuicFrameAckARM64ByteState

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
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
variable {m : Bytes} {xs ys : Slots} {k : ReadKind} {cur last : Address} {wire : Wire} {i : Nat}

theorem unsignedBelow (x y : Address) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2) = _
  rw [unsignedCarry]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,show ¬ y.toNat ≤ x.toNat by omega]
  · simp [lt,show y.toNat ≤ x.toNat by omega]

theorem byteRound {k : ReadKind} {origin : Arm64.State} (e : Loaded l a)
    (c : Children Arm64.State) (seg : Segment a.b m cur last wire)
    (hi : i < (window k wire).length) (h : ByteAt a k m xs ys origin s cur wire i) :
    ∃ t, Route engine os.profile a.b c ((byteLog k os.profile a.b cur i).map Observation.step) s t ∧
      ByteAt a k m xs ys origin t cur wire (i+1) := by
  let u := byte0 s
  let v := byte1 u
  let w := byte2 v
  let x := byte3 w
  have g := e.geometry
  have here := seg.transfer g h.filled.bank
  have src : reg s 0 + reg s 5 = relativeAddress cur i := by rw [h.src,h.index];rfl
  have dst : reg u 4 + reg u 5 = relativeAddress (a.b.slot os.profile) i := by
    change reg s 4 + reg s 5 = _
    rw [h.slot,h.index];rfl
  have p0 := h.pc
  rw [bytePC,if_pos hi] at p0
  have r0 := bytePath0 k e h.frame h.live p0
    (h.frame.read e _ _ (by rw [src];exact here.byteAccess hi))
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 4) := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have r1 := bytePath1 k (s := u) e h.frame h.live p1
    (Framed.write e h.frame _ _ (by rw [dst];exact g.byteAccess hi))
  have data : (reg u 6).setWidth 8 = (window k wire)[i].toBitVec := by
    change ((s.mem.read8 (reg s 0 + reg s 5)).setWidth 64).setWidth 8 = _
    rw [src,← (here.address hi).2,show bytes s.mem (relativeAddress cur i).toNat = UInt8.ofBitVec (s.mem.read8 (relativeAddress cur i)) from Quic.StreamAdvance.ARM64.bytes_address _ _]
    simp
  have store : v.mem = s.mem.write8 (relativeAddress (a.b.slot os.profile) i) (window k wire)[i].toBitVec := by
    rw [← data,← dst];rfl
  obtain ⟨f,done⟩ := fillByte (t := v) g h.frame h.filled hi store
  have p2 : v.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 8) := by
    change u.pc + 4 = _
    rw [p1,BitVec.add_assoc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := bytePath2 k e f h.live p2
  have p3 : w.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 12) := by
    change v.pc + 4 = _
    rw [p2,BitVec.add_assoc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := bytePath3 k (s := w) e f h.live p3
  have p4 : x.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 16) := by
    change w.pc + 4 = _
    rw [p3,BitVec.add_assoc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r4 := bytePath4 k (s := x) e f h.live p4
  have route : Path engine os.profile a.b (byteLog k os.profile a.b cur i) s (byte4 x) := by
    unfold byteLog
    rw [← src,← dst]
    have steps := r0.append (r1.append (r2.append (r3.append r4)))
    cases k <;> exact steps
  have inc : reg x 5 = BitVec.ofNat 64 (i+1) := by
    change reg s 5 + 1 = _
    rw [h.index,(nextIndex hi).1]
  have taken : ConditionHolds .CC x.pstate = decide (i+1 < (window k wire).length) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 5+1) (~~~reg s 3) true).2 = _
    rw [unsignedBelow,h.index,h.len]
    simp only [(nextIndex hi).2]
  have same : ∀ j : BitVec 5, j ≠ 5 → j ≠ 6 → x.regs.read j = origin.regs.read j := by
    intro j a b
    simp only [x,w,v,u,byte3,byte2,byte1,byte0,RegFile.read,RegFile.write,if_neg a,if_neg b]
    exact h.kept j a b
  have finish (ip : Address) (pc : ip = a.b.entry + BitVec.ofNat 64 (bytePC k wire (i+1))) :
      ByteAt a k m xs ys origin {x with pc := ip} cur wire (i+1) := by
    have index : ∀ s : Arm64.State, reg {s with pc := ip} 5 = reg s 5 := fun _ => rfl
    refine ⟨f,h.live,pc,h.sp,h.src,h.slot,h.len,?_,same,h.ambient,done⟩
    rw [index,inc]
  refine ⟨_,.block route (byteScope k e seg hi),?_⟩
  unfold byte4
  rw [taken]
  by_cases again : i+1 < (window k wire).length <;>
    simp only [again,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  · apply finish
    change x.pc + (-16) = _
    rw [bytePC,if_pos again,p4];simp only [BitVec.ofNat_add,BitVec.add_assoc]
    rw [show BitVec.ofNat 64 16 + (-16) = 0 by decide]
    simp
  · apply finish
    change x.pc + 4 = _
    rw [bytePC,if_neg again,p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl

end Quic.FrameAck.ARM64
