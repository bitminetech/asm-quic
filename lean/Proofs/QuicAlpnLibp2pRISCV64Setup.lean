import Proofs.QuicAlpnLibp2pRISCV64Steps
import Proofs.QuicAlpnLibp2pRISCV64Safety

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

@[simp] theorem regG (g : G) (m : RAMMachine) : cast g.width (@reg m g.reg ⟨cast g.width.symm (0 : Word)⟩) = g.get m := by
  unfold G.get reg
  cases g <;> cases m.regs.get? _ <;> rfl

theorem keyIn (l : Load .linuxRV) (s : State) : G.a0.get s.cpu = (key l s).span := by
  exact (regG .a0 _).symm

theorem keyCount (l : Load .linuxRV) (s : State) : G.a1.get s.cpu = (key l s).countPointer := by
  exact (regG .a1 _).symm

theorem keyOut (l : Load .linuxRV) (s : State) : G.a2.get s.cpu = (key l s).output := by
  exact (regG .a2 _).symm

theorem addOffset (p : Word) (i j : Nat) :
    address (address p i) j = address p (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem displace (p : Word) (i j : Nat) (k : Word)
    (h : BitVec.ofNat 64 i + k = BitVec.ofNat 64 j) :
    address p i + k = address p j := by
  simp only [address, BitVec.add_assoc, h]

@[simp] theorem addressZero (p : Word) : address p 0 = p := by simp [address]

theorem loadByteValue (s : State) (m : RAMMachine) (a : Word) (h : m.mem = s.cpu.mem) :
    loadResult s m a true = ((view s s.cpu).byteAt a).setWidth 64 := by
  unfold loadResult view
  rw [if_pos rfl, h]
  rfl

theorem loadWordValue (s : State) (m : RAMMachine) (a : Word) (h : m.mem = s.cpu.mem) :
    loadResult s m a false = read s a := by
  unfold loadResult read view
  rw [if_neg Bool.false_ne_true, h]

theorem loadByte {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (h : Loaded l s) (hi : i ∈ offsets) (a : BitVec 12) (dest : G) (off : Nat)
    (fits : off < (key l s).extent) (ptr : loadAddress c.cpu .a0 a = address (key l s).span off)
    (memory : c.cpu.mem = s.cpu.mem)
    (op : expandedAt i = some (4, .LOAD (a, .Regidx 10, .Regidx dest.index, true, 1))) :
    Prefix c (c.writeStage 4 dest (((view s s.cpu).byteAt (address (key l s).span off)).setWidth 64))
      [observe c.cpu (address l.actualEntry i) i 4] := by
  have step :=  Cursor.load c h hi 4 a .a0 dest true
    (by rw [ptr]; exact Or.inr ⟨rfl, addressInside _ _ _ h.geometry.spanValid fits⟩)
    (by exact Nat.mod_one _) op
  rw [ptr, loadByteValue s c.cpu _ memory] at step
  exact step

@[simp] theorem Cursor.castCPU {l : Load .linuxRV} {s : State} {i j : Nat}
    (e : i = j) (c : Cursor l s i) : (e ▸ c).cpu = c.cpu := by subst j; rfl

theorem Prefix.castTarget {l : Load .linuxRV} {s : State} {i j k : Nat}
    {c : Cursor l s i} {d : Cursor l s j} {e : List Access}
    (h : Prefix c d e) (eq : j = k) : Prefix c (eq ▸ d) e := by subst k; exact h

theorem Prefix.castSource {l : Load .linuxRV} {s : State} {i j k : Nat}
    {c : Cursor l s i} {d : Cursor l s j} {e : List Access}
    (h : Prefix c d e) (eq : i = k) : Prefix (eq ▸ c) d e := by subst k; exact h

structure Input {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (off remaining : Nat) (found : Bool) : Prop where
  span : G.a0.get c.cpu = address (key l s).span off
  remaining : G.a3.get c.cpu = BitVec.ofNat 64 remaining
  found : G.a7.get c.cpu = (if found then 1 else 0)
  out : G.a2.get c.cpu = (key l s).output
  mem : c.cpu.mem = s.cpu.mem

@[simp] theorem Input.castCursor {l : Load .linuxRV} {s : State} {i j off n : Nat}
    (eq : i = j) (c : Cursor l s i) (found : Bool) :
    Input (eq ▸ c) off n found ↔ Input c off n found := by subst j; rfl

structure Initial {l : Load .linuxRV} {s : State} (h : Loaded l s) (ok : Bool) where
  cursor : Cursor l s (if ok then 18 else 140)
  path : Prefix (Cursor.entry h) cursor
    (event (key l s) 0 (some ((key l s).countPointer, 8)) :: sites (key l s) [1, 2, 3] ++
      if (key l s).extent < 4 then [] else sites (key l s) [4, 5, 6])
  input : Input cursor 0 (key l s).extent false

theorem initial {l : Load .linuxRV} {s : State} (h : Loaded l s) :
    Nonempty (Initial h (decide (4 ≤ (key l s).extent ∧ (key l s).extent ≤ 65535))) := by
  let p := key l s
  let c0 := Cursor.entry h
  have in0 : G.a0.get c0.cpu = p.span := keyIn l s
  have cnt0 : G.a1.get c0.cpu = p.countPointer := keyCount l s
  have out0 : G.a2.get c0.cpu = p.output := keyOut l s
  have ptr : loadAddress c0.cpu .a1 0 = p.countPointer := by
    change G.a1.get c0.cpu + 0 = p.countPointer
    simpa using cnt0
  let c2 := c0.writeStage 2 .a3 (read s p.countPointer)
  have p0 : Prefix c0 c2 [event p 0 (some (p.countPointer,8))] := by
    have ht := Cursor.load c0 h (by decide +kernel) 2 0 .a1 .a3 false
      (by rw [ptr]; exact Or.inl ⟨rfl, rfl⟩)
      (by rw [ptr]; exact h.geometry.countAligned) rfl
    rw [ptr, loadWordValue s c0.cpu _ rfl] at ht
    simpa [event, observe, site, offsets, widths, show reg c0.cpu .x11 = G.a1.get c0.cpu from regG .a1 _, cnt0] using ht
  let c4 := c2.writeStage 2 .a7 0
  let c6 := c4.writeStage 2 .a4 4
  have p2 : Prefix c2 c4 [event p 1] := Cursor.imm c2 h (by decide +kernel) 2 .add 0 none .a7 rfl
  have p4 : Prefix c4 c6 [event p 2] := Cursor.imm c4 h (by decide +kernel) 2 .add 4 none .a4 rfl
  have initialPath : Prefix c0 c6 (event p 0 (some (p.countPointer, 8)) :: sites p [1, 2]) :=
    (p0.trans p2).trans p4
  have wNat : (read s p.countPointer).toNat = p.extent := rfl
  have word : read s p.countPointer = BitVec.ofNat 64 p.extent := by
    rw [← wNat]
    simpa using (BitVec.ofNat_toNat 64 (read s p.countPointer)).symm
  have at6 : Input c6 0 p.extent false := by
    refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;>
      simp [c6, c4, c2, in0, out0, word] <;> rfl
  have h6 : (srcValue c6.cpu (some .a3)).toNat = p.extent := by
    change (G.a3.get c6.cpu).toNat = p.extent
    rw [← wNat]
    simp [c6, c4, c2]
  have h4 : (srcValue c6.cpu (some .a4)).toNat = 4 := by simp [srcValue, c6]
  by_cases small : p.extent < 4
  · have taken : Prefix c6 (c6.branchStage 4 140 true) [event p 3] := by
      apply Cursor.ltBranch c6 h (by decide +kernel) 4 140 (by decide +kernel) true 134 (some .a3) (some .a4)
        (displace _ _ _ _ rfl) _ rfl
      simp [h6, h4, small]
    have failed : ¬(4 ≤ p.extent ∧ p.extent ≤ 65535) := by omega
    change Nonempty (Initial h (decide (4 ≤ p.extent ∧ p.extent ≤ 65535)))
    rw [decide_eq_false failed]
    refine ⟨⟨c6.branchStage 4 140 true, ?_, ?_⟩⟩
    · simpa [sites, show (key l s).extent < 4 from small] using initialPath.trans taken
    · exact ⟨by simpa using at6.span, by simpa using at6.remaining,
      by simpa using at6.found, by simpa using at6.out, by simpa using at6.mem⟩
  · let c10 := c6.branchStage 4 140 false
    have p6 : Prefix c6 c10 [event p 3] := by
      apply Cursor.ltBranch c6 h (by decide +kernel) 4 140 (by decide +kernel) false 134 (some .a3) (some .a4)
        (displace _ _ _ _ rfl) _ rfl
      simp [h6, h4, small]
    let c12 := c10.writeStage 2 .a4 65536
    have p10 : Prefix c10 c12 [event p 4] := Cursor.lui c10 h
    let c14 := c12.writeStage 2 .a4 65535
    have p12 : Prefix c12 c14 [event p 5] := by
      have ph := Cursor.imm c12 h (by decide +kernel) 2 .add (-1) (some .a4) .a4 rfl
      have val : Imm.value .add (srcValue c12.cpu (some .a4)) (sign_extend (-1 : BitVec 12)) = 65535 := by
        change G.a4.get c12.cpu + 18446744073709551615#64 = 65535
        rw [show G.a4.get c12.cpu = 65536 from Cursor.getWriteSelf _ _ _ _]
        rfl
      rw [val] at ph
      exact ph
    have path := (((initialPath.trans p6).trans p10).trans p12)
    have left : (srcValue c14.cpu (some .a4)).toNat = 65535 := by simp [srcValue, c14]
    have right : (srcValue c14.cpu (some .a3)).toNat = p.extent := by
      change (G.a3.get c14.cpu).toNat = _
      simpa [c14, c12, c10] using h6
    have here : Input c14 0 p.extent false :=
      ⟨by simpa [c14, c12, c10] using at6.span, by simpa [c14, c12, c10] using at6.remaining,
       by simpa [c14, c12, c10] using at6.found, by simpa [c14, c12, c10] using at6.out,
       by simpa [c14, c12, c10] using at6.mem⟩
    by_cases large : 65535 < p.extent
    · have p14 : Prefix c14 (c14.branchStage 4 140 true) [event p 6] := by
        apply Cursor.ltBranch c14 h (by decide +kernel) 4 140 (by decide +kernel) true 126 (some .a4) (some .a3)
          (displace _ _ _ _ rfl) _ rfl
        simp [left, right, large]
      have failed : ¬(4 ≤ p.extent ∧ p.extent ≤ 65535) := by omega
      change Nonempty (Initial h (decide (4 ≤ p.extent ∧ p.extent ≤ 65535)))
      rw [decide_eq_false failed]
      refine ⟨⟨c14.branchStage 4 140 true, ?_, ?_⟩⟩
      · simpa [sites, show ¬(key l s).extent < 4 from small] using path.trans p14
      · exact ⟨by simpa using here.span, by simpa using here.remaining, by simpa using here.found,
        by simpa using here.out, by simpa using here.mem⟩
    · have p14 : Prefix c14 (c14.branchStage 4 140 false) [event p 6] := by
        apply Cursor.ltBranch c14 h (by decide +kernel) 4 140 (by decide +kernel) false 126 (some .a4) (some .a3)
          (displace _ _ _ _ rfl) _ rfl
        simp [left, right, large]
      have good : 4 ≤ p.extent ∧ p.extent ≤ 65535 := by omega
      change Nonempty (Initial h (decide (4 ≤ p.extent ∧ p.extent ≤ 65535)))
      rw [decide_eq_true good]
      refine ⟨⟨c14.branchStage 4 140 false, ?_, ?_⟩⟩
      · simpa [sites, show ¬(key l s).extent < 4 from small] using path.trans p14
      · exact ⟨by simpa using here.span, by simpa using here.remaining, by simpa using here.found,
        by simpa using here.out, by simpa using here.mem⟩

@[simp] theorem byteNat (a : BitVec 8) : (a.setWidth 64).toNat = a.toNat := by
  have h := a.isLt
  simp [BitVec.toNat_setWidth]
  omega

@[simp] theorem packed (a b : BitVec 8) :
    ((a.setWidth 64 <<< 8) ||| b.setWidth 64).toNat = uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) := by
  have ha := a.isLt
  have hb := b.isLt
  have hshift : a.toNat <<< 8 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, byteNat, byteNat, Nat.mod_eq_of_lt hshift,
    ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  rfl

@[simp] theorem sliceLength (r : Word → BitVec 8) (p : Word) (n : Nat) :
    (slice r p n).length = n := by
  induction n generalizing p <;> simp [slice, *]

theorem sliceFirst (r : Word → BitVec 8) (p : Word) (n : Nat) :
    slice r p (n+2) =
      UInt8.ofBitVec (r p) :: UInt8.ofBitVec (r (p+1)) :: slice r (p+2) n := by
  simp only [slice]
  have hbyte (i : BitVec 8) : UInt8.ofNat i.toNat = UInt8.ofBitVec i := by
    apply UInt8.toBitVec_inj.mp
    change BitVec.ofNat 8 i.toNat = i
    exact BitVec.ofNat_toNat 8 i
  simp only [hbyte, BitVec.add_assoc]
  rfl

end Quic.AlpnLibp2p.RISCV64
