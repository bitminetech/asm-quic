import Proofs.QuicAlpnLibp2pRISCV64Finish

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem advance {l : Load .linuxRV} {s : State} (h : Loaded l s) (c : Cursor l s 132)
    {off n size : Nat} {found : Bool} (cur : Input c off n found)
    (selected : G.a4.get c.cpu = BitVec.ofNat 64 size) (fit : size ≤ n) (small : n < 2^64) :
    ∃ t : Cursor l s (if size = n then 138 else 38),
      Prefix c t (sites (key l s) [40,41,42]) ∧ Input t (off+size) (n-size) found := by
  let p := key l s
  let c134 := c.writeStage 2 .a0 (address p.span (off+size))
  have p132 : Prefix c c134 [event p 40] := by
    have step := Cursor.binary c h (by decide +kernel) 2 .a0 .a4 .a0 .add rfl
    change Prefix c (c.writeStage 2 .a0 (G.a0.get c.cpu + G.a4.get c.cpu)) _ at step
    rw [cur.span, selected, show address p.span off + BitVec.ofNat 64 size =
      address p.span (off+size) from addOffset p.span off size] at step
    exact step
  let c136 := c134.writeStage 2 .a3 (BitVec.ofNat 64 (n-size))
  have down : BitVec.ofNat 64 n - BitVec.ofNat 64 size = BitVec.ofNat 64 (n-size) := by
    rw [show n = (n-size)+size by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    congr 1
    omega
  have p134 : Prefix c134 c136 [event p 41] := by
    have step := Cursor.binary c134 h (by decide +kernel) 2 .a3 .a4 .a3 .sub rfl
    change Prefix c134 (c134.writeStage 2 .a3 (G.a3.get c134.cpu - G.a4.get c134.cpu)) _ at step
    have remain : G.a3.get c134.cpu = BitVec.ofNat 64 n := by simpa [c134] using cur.remaining
    have sizeWord : G.a4.get c134.cpu = BitVec.ofNat 64 size := by simpa [c134] using selected
    rw [remain, sizeWord, down] at step
    exact step
  have zeroWord : G.a3.get c136.cpu = 0 ↔ size = n := by
    rw [show G.a3.get c136.cpu = BitVec.ofNat 64 (n-size) from Cursor.getWriteSelf _ _ _ _,
      ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change n-size = 0 ↔ size = n
    omega
  have data : Input c136 (off+size) (n-size) found :=
    ⟨by simp [c136, c134, p], Cursor.getWriteSelf _ _ _ _,
      by simpa [c136,c134] using cur.found, by simpa [c136,c134] using cur.out,
      by simpa [c136,c134] using cur.mem⟩
  by_cases last : size = n
  · rw [if_pos last]
    let c138 := c136.branchStage 2 38 false
    have p136 : Prefix c136 c138 [event p 42] := by
      apply Cursor.branch c136 h (by decide +kernel) 2 38 (by decide +kernel) true false (-98)
        (some .a3) none (displace _ _ _ _ rfl) _ rfl
      simp [srcValue, zeroWord.mpr last]
    exact ⟨c138, p132.trans (p134.trans p136),
      ⟨by simpa [c138] using data.span, by simpa [c138] using data.remaining,
        by simpa [c138] using data.found, by simpa [c138] using data.out, by simpa [c138] using data.mem⟩⟩
  · rw [if_neg last]
    let c38 := c136.branchStage 2 38 true
    have p136 : Prefix c136 c38 [event p 42] := by
      apply Cursor.branch c136 h (by decide +kernel) 2 38 (by decide +kernel) true true (-98)
        (some .a3) none (displace _ _ _ _ rfl) _ rfl
      simp [srcValue, show ¬ G.a3.get c136.cpu = 0#64 from mt zeroWord.mp last]
    exact ⟨c38, p132.trans (p134.trans p136),
      ⟨by simpa [c38] using data.span, by simpa [c38] using data.remaining,
        by simpa [c38] using data.found, by simpa [c38] using data.out, by simpa [c38] using data.mem⟩⟩

end Quic.AlpnLibp2p.RISCV64
