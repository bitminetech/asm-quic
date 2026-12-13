import Proofs.QuicAlpnLibp2pRISCV64Setup

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

structure Header {l : Load .linuxRV} {s : State} (c : Cursor l s 18) (ok : Bool) where
  cursor : Cursor l s (if ok then 38 else 140)
  path : Prefix c cursor
    (readAt (key l s) 7 0 :: readAt (key l s) 8 1 :: sites (key l s) [9,10,11,12] ++
      if ok then [event (key l s) 13] else [])
  input : Input cursor (if ok then 2 else 0) ((key l s).extent - 2) false

theorem header {l : Load .linuxRV} {s : State} (h : Loaded l s) (c : Cursor l s 18)
    (cur : Input c 0 (key l s).extent false) (len : 4 ≤ (key l s).extent) :
    let p := key l s
    let r := (view s s.cpu).byteAt
    Nonempty (Header c (decide (uint16 (UInt8.ofBitVec (r p.span))
      (UInt8.ofBitVec (r (address p.span 1))) = p.extent - 2))) := by
  let p := key l s
  have lenP : 4 ≤ p.extent := len
  let r := (view s s.cpu).byteAt
  let hi := r p.span
  let lo := r (address p.span 1)
  have span : G.a0.get c.cpu = p.span := by simpa using cur.span
  have ptr0 : loadAddress c.cpu .a0 0 = address p.span 0 := by
    change G.a0.get c.cpu + 0 = _
    simp [span]
  let c22 := c.writeStage 4 .a4 (hi.setWidth 64)
  have p18 : Prefix c c22 [readAt p 7 0] := by
    have st := loadByte c h (by decide +kernel) 0 .a4 0 (by omega) ptr0 cur.mem rfl
    simpa [c22, hi, r, readAt, event, observe, site, offsets, widths,
      show reg c.cpu .x10 = G.a0.get c.cpu from regG .a0 _, span] using st
  have ptr1 : loadAddress c22.cpu .a0 1 = address p.span 1 := by
    change G.a0.get c22.cpu + 1 = _
    simp [c22, span, address]
  let c26 := c22.writeStage 4 .a5 (lo.setWidth 64)
  have p22 : Prefix c22 c26 [readAt p 8 1] := by
    have st := loadByte c22 h (by decide +kernel) 1 .a5 1 (by omega) ptr1 (by simpa [c22] using cur.mem) rfl
    simpa [c26, lo, r, readAt, event, observe, site, offsets, widths,
      show reg c22.cpu .x10 = G.a0.get c22.cpu from regG .a0 _, c22, span] using st
  let c28 := c26.writeStage 2 .a4 (hi.setWidth 64 <<< 8)
  have p26 : Prefix c26 c28 [event p 9] := by
    have st := Cursor.shift c26 h (by decide +kernel) 2 .a4 .a4 rfl
    simpa [c28, c26, c22] using st
  let c30 := c28.writeStage 2 .a4 ((hi.setWidth 64 <<< 8) ||| lo.setWidth 64)
  have p28 : Prefix c28 c30 [event p 10] := by
    have st := Cursor.binary c28 h (by decide +kernel) 2 .a4 .a5 .a4 .or rfl
    simpa [c30, c28, c26, Binary.eval] using st
  have dec : BitVec.ofNat 64 p.extent + (-2#64) = BitVec.ofNat 64 (p.extent-2) := by
    rw [show p.extent = (p.extent-2)+2 by omega, BitVec.ofNat_add]
    bv_omega
  let c32 := c30.writeStage 2 .a3 (BitVec.ofNat 64 (p.extent-2))
  have p30 : Prefix c30 c32 [event p 11] := by
    have st := Cursor.imm c30 h (by decide +kernel) 2 .add (-2) (some .a3) .a3 rfl
    change Prefix c30 (c30.writeStage 2 .a3 (G.a3.get c30.cpu + (-2#64))) _ at st
    have old : G.a3.get c30.cpu = BitVec.ofNat 64 p.extent := by
      simpa [c30,c28,c26,c22] using cur.remaining
    rw [old, dec] at st
    exact st
  have small : p.extent < 2^64 := BitVec.isLt (read s p.countPointer)
  have cr : G.a3.get c32.cpu = BitVec.ofNat 64 (p.extent-2) := Cursor.getWriteSelf _ _ _ _
  have ch : G.a4.get c32.cpu = ((hi.setWidth 64 <<< 8) ||| lo.setWidth 64) := by simp [c32, c30]
  have bytes : (G.a3.get c32.cpu = G.a4.get c32.cpu) ↔
      (uint16 (UInt8.ofBitVec hi) (UInt8.ofBitVec lo) = p.extent - 2) := by
    rw [← BitVec.toNat_inj, cr, ch, packed, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : p.extent - 2 < 2^64)]
    exact eq_comm
  have cur' : Input c32 0 (p.extent-2) false :=
    ⟨by simpa [c32,c30,c28,c26,c22] using cur.span, cr,
     by simpa [c32,c30,c28,c26,c22] using cur.found, by simpa [c32,c30,c28,c26,c22] using cur.out,
     by simpa [c32,c30,c28,c26,c22] using cur.mem⟩
  let a := p18.trans (p22.trans (p26.trans (p28.trans p30)))
  by_cases yes : uint16 (UInt8.ofBitVec hi) (UInt8.ofBitVec lo) = p.extent-2
  · let c36 := c32.branchStage 4 140 false
    have p32 : Prefix c32 c36 [event p 12] := by
      apply Cursor.branch c32 h (by decide +kernel) 4 140 (by decide +kernel) true false 108
        (some .a3) (some .a4) (displace _ _ _ _ rfl) _ rfl
      simp [srcValue, bytes.mpr yes]
    let c38 := c36.writeStage 2 .a0 (address p.span 2)
    have p36 : Prefix c36 c38 [event p 13] := by
      have st := Cursor.imm c36 h (by decide +kernel) 2 .add 2 (some .a0) .a0 rfl
      have inp : G.a0.get c36.cpu = p.span := by simpa [c36] using cur'.span
      simpa [srcValue, Imm.value, c38, inp, address] using st
    change Nonempty (Header c (decide (uint16 (UInt8.ofBitVec hi) (UInt8.ofBitVec lo) = p.extent-2)))
    rw [decide_eq_true yes]
    refine ⟨⟨c38, a.trans (p32.trans p36), ?_⟩⟩
    exact ⟨Cursor.getWriteSelf _ _ _ _, by simpa [c38,c36] using cur'.remaining,
      by simpa [c38,c36] using cur'.found, by simpa [c38,c36] using cur'.out,
      by simpa [c38,c36] using cur'.mem⟩
  · let c140 := c32.branchStage 4 140 true
    have p32 : Prefix c32 c140 [event p 12] := by
      apply Cursor.branch c32 h (by decide +kernel) 4 140 (by decide +kernel) true true 108
        (some .a3) (some .a4) (displace _ _ _ _ rfl) _ rfl
      simp [srcValue, mt bytes.mp yes]
    change Nonempty (Header c (decide (uint16 (UInt8.ofBitVec hi) (UInt8.ofBitVec lo) = p.extent-2)))
    rw [decide_eq_false yes]
    refine ⟨⟨c140, a.trans p32, ?_⟩⟩
    exact ⟨by simpa [c140] using cur'.span, by simpa [c140] using cur'.remaining,
      by simpa [c140] using cur'.found, by simpa [c140] using cur'.out, by simpa [c140] using cur'.mem⟩

end Quic.AlpnLibp2p.RISCV64
