import Proofs.QuicAlpnLibp2pRISCV64Setup

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def lengthEvents (p : Public) (off n : Nat) (size : UInt8) : List Access :=
  readAt p 14 off :: event p 15 :: if size == 0 then []
  else sites p [16,17,18] ++ if n < size.toNat then [] else sites p [19,20]

def scanDestination (n : Nat) (size : UInt8) : Nat :=
  if 1 ≤ size.toNat ∧ size.toNat ≤ n then (if size == 6 then 58 else 132) else 140

structure Length {l : Load .linuxRV} {s : State} (c : Cursor l s 38) (off n : Nat) (found : Bool)
    (size : UInt8) where
  cursor : Cursor l s (scanDestination n size)
  path : Prefix c cursor (lengthEvents (key l s) off n size)
  out : G.a2.get cursor.cpu = (key l s).output
  memory : cursor.cpu.mem = s.cpu.mem
  accepted : 1 ≤ size.toNat ∧ size.toNat ≤ n →
    Input cursor (off+1) n found ∧ G.a4.get cursor.cpu = BitVec.ofNat 64 size.toNat

theorem lengthChecked {l : Load .linuxRV} {s : State} (h : Loaded l s) (c : Cursor l s 38)
    (off n : Nat) (found : Bool) (cur : Input c off (n+1) found)
    (fits : off < (key l s).extent) (small : n+1 < 2^64) :
    Nonempty (Length c off n found (UInt8.ofBitVec ((view s s.cpu).byteAt (address (key l s).span off)))) := by
  let p := key l s
  let a := (view s s.cpu).byteAt (address p.span off)
  let b := UInt8.ofBitVec a
  let w := a.setWidth 64
  have wn : w.toNat = b.toNat := byteNat a
  have wq : w = BitVec.ofNat 64 b.toNat := by
    rw [← wn]
    simpa using (BitVec.ofNat_toNat 64 w).symm
  have wz : w = 0 ↔ b = 0 := by
    rw [← BitVec.toNat_inj, wn, ← UInt8.toNat_inj]
    rfl
  have wi : w = 6 ↔ b = 6 := by
    rw [← BitVec.toNat_inj, wn, ← UInt8.toNat_inj]
    rfl
  have ptr : loadAddress c.cpu .a0 0 = address p.span off := by
    change G.a0.get c.cpu + 0 = _
    simpa using cur.span
  let c42 := c.writeStage 4 .a4 w
  have p38 : Prefix c c42 [readAt p 14 off] := by
    have step := loadByte c h (by decide +kernel) 0 .a4 off fits ptr cur.mem rfl
    simpa [c42, w, a, readAt, observe, event, site, offsets, widths,
      show reg c.cpu .x10 = G.a0.get c.cpu from regG .a0 _, cur.span] using step
  have word42 : G.a4.get c42.cpu = w := Cursor.getWriteSelf _ _ _ _
  by_cases zero : b = 0
  · let c140 := c42.branchStage 2 140 true
    have p42 : Prefix c42 c140 [event p 15] := by
      apply Cursor.branch c42 h (by decide +kernel) 2 140 (by decide +kernel) false true 98
        (some .a4) none (displace _ _ _ _ rfl) _ rfl
      simp [srcValue, word42, wz.mpr zero]
    have bad : ¬(1 ≤ b.toNat ∧ b.toNat ≤ n) := by simp [zero]
    change Nonempty (Length c off n found b)
    have eq : scanDestination n b = 140 := by simp [scanDestination, bad]
    refine ⟨⟨eq ▸ c140, ?_, ?_, ?_, fun h => (bad h).elim⟩⟩
    · simpa [lengthEvents, zero] using (p38.trans p42).castTarget eq.symm
    · simpa [eq,c140,c42] using cur.out
    · simpa [eq,c140,c42] using cur.mem
  · let c44 := c42.branchStage 2 140 false
    have p42 : Prefix c42 c44 [event p 15] := by
      apply Cursor.branch c42 h (by decide +kernel) 2 140 (by decide +kernel) false false 98
        (some .a4) none (displace _ _ _ _ rfl) _ rfl
      simp only [srcValue, word42, Bool.bne_false, beq_eq_false_iff_ne]
      exact mt wz.mp zero
    let c46 := c44.writeStage 2 .a0 (address p.span (off+1))
    have p44 : Prefix c44 c46 [event p 16] := by
      have step := Cursor.imm c44 h (by decide +kernel) 2 .add 1 (some .a0) .a0 rfl
      change Prefix c44 (c44.writeStage 2 .a0 (G.a0.get c44.cpu + 1)) _ at step
      have src : G.a0.get c44.cpu = address p.span off := by simpa [c44,c42] using cur.span
      rw [src] at step
      simp only [show (1 : Word) = 1#64 from rfl] at step
      rw [show address p.span off + 1#64 = address p.span (off+1) from addOffset p.span off 1] at step
      exact step
    let c48 := c46.writeStage 2 .a3 (BitVec.ofNat 64 n)
    have p46 : Prefix c46 c48 [event p 17] := by
      have step := Cursor.imm c46 h (by decide +kernel) 2 .add (-1) (some .a3) .a3 rfl
      change Prefix c46 (c46.writeStage 2 .a3 (G.a3.get c46.cpu + (-1#64))) _ at step
      have rem : G.a3.get c46.cpu = BitVec.ofNat 64 (n+1) := by simpa [c46,c44,c42] using cur.remaining
      rw [rem, BitVec.ofNat_add] at step
      simpa [c48, BitVec.add_assoc] using step
    have rem48 : (srcValue c48.cpu (some .a3)).toNat = n := by
      simp [srcValue, c48, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    have byte48 : (srcValue c48.cpu (some .a4)).toNat = b.toNat := by
      simpa [srcValue,c48,c46,c44,c42] using wn
    have acc48 : Input c48 (off+1) n found :=
      ⟨by simp [c48,c46,p], Cursor.getWriteSelf _ _ _ _,
       by simpa [c48,c46,c44,c42] using cur.found, by simpa [c48,c46,c44,c42] using cur.out,
       by simpa [c48,c46,c44,c42] using cur.mem⟩
    let front := p38.trans (p42.trans (p44.trans p46))
    by_cases over : n < b.toNat
    · let c140 := c48.branchStage 4 140 true
      have p48 : Prefix c48 c140 [event p 18] := by
        apply Cursor.ltBranch c48 h (by decide +kernel) 4 140 (by decide +kernel) true 92
          (some .a3) (some .a4) (displace _ _ _ _ rfl) _ rfl
        simp [rem48, byte48, over]
      have bad : ¬(1 ≤ b.toNat ∧ b.toNat ≤ n) := by omega
      have eq : scanDestination n b = 140 := by simp [scanDestination, bad]
      change Nonempty (Length c off n found b)
      refine ⟨⟨eq ▸ c140, ?_, ?_, ?_, fun h => (bad h).elim⟩⟩
      · simpa [lengthEvents, zero, over, sites] using (front.trans p48).castTarget eq.symm
      · simpa [eq,c140] using acc48.out
      · simpa [eq,c140] using acc48.mem
    · let c52 := c48.branchStage 4 140 false
      have p48 : Prefix c48 c52 [event p 18] := by
        apply Cursor.ltBranch c48 h (by decide +kernel) 4 140 (by decide +kernel) false 92
          (some .a3) (some .a4) (displace _ _ _ _ rfl) _ rfl
        simp [rem48, byte48, over]
      let c54 := c52.writeStage 2 .a5 6
      have p52 : Prefix c52 c54 [event p 19] := Cursor.imm c52 h (by decide +kernel) 2 .add 6 none .a5 rfl
      have selected : G.a4.get c54.cpu = w := by simp [c54,c52,c48,c46,c44,c42]
      have good : 1 ≤ b.toNat ∧ b.toNat ≤ n := by
        have nz : b.toNat ≠ 0 := by simpa [← UInt8.toNat_inj] using zero
        omega
      have acc54 : Input c54 (off+1) n found :=
        ⟨by simpa [c54,c52] using acc48.span, by simpa [c54,c52] using acc48.remaining,
         by simpa [c54,c52] using acc48.found, by simpa [c54,c52] using acc48.out,
         by simpa [c54,c52] using acc48.mem⟩
      have sixValue : G.a5.get c54.cpu = 6 := Cursor.getWriteSelf _ _ _ _
      by_cases six : b = 6
      · let c58 := c54.branchStage 4 132 false
        have p54 : Prefix c54 c58 [event p 20] := by
          apply Cursor.branch c54 h (by decide +kernel) 4 132 (by decide +kernel) true false 78
            (some .a4) (some .a5) (displace _ _ _ _ rfl) _ rfl
          simp [srcValue, selected, sixValue, wi.mpr six]
        have eq : scanDestination n b = 58 := by simp [scanDestination, good, show (b == 6) = true from beq_iff_eq.mpr six]
        change Nonempty (Length c off n found b)
        refine ⟨⟨eq ▸ c58, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩⟩
        · simpa [lengthEvents, zero, over, sites] using (front.trans (p48.trans (p52.trans p54))).castTarget eq.symm
        · simpa [eq,c58] using acc54.out
        · simpa [eq,c58] using acc54.mem
        · exact ⟨by simpa [eq,c58] using acc54.span, by simpa [eq,c58] using acc54.remaining,
            by simpa [eq,c58] using acc54.found, by simpa [eq,c58] using acc54.out,
            by simpa [eq,c58] using acc54.mem⟩
        · simpa [eq,c58,wq] using selected
      · let c132 := c54.branchStage 4 132 true
        have p54 : Prefix c54 c132 [event p 20] := by
          apply Cursor.branch c54 h (by decide +kernel) 4 132 (by decide +kernel) true true 78
            (some .a4) (some .a5) (displace _ _ _ _ rfl) _ rfl
          simp [srcValue, selected, sixValue, show ¬ w = 6#64 from mt wi.mp six]
        have eq : scanDestination n b = 132 := by simp [scanDestination, good, show (b == 6) = false from beq_eq_false_iff_ne.mpr six]
        change Nonempty (Length c off n found b)
        refine ⟨⟨eq ▸ c132, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩⟩
        · simpa [lengthEvents, zero, over, sites] using (front.trans (p48.trans (p52.trans p54))).castTarget eq.symm
        · simpa [eq,c132] using acc54.out
        · simpa [eq,c132] using acc54.mem
        · exact ⟨by simpa [eq,c132] using acc54.span, by simpa [eq,c132] using acc54.remaining,
            by simpa [eq,c132] using acc54.found, by simpa [eq,c132] using acc54.out,
            by simpa [eq,c132] using acc54.mem⟩
        · simpa [eq,c132,wq] using selected

end Quic.AlpnLibp2p.RISCV64
