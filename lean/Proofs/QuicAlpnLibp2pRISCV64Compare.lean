import Proofs.QuicAlpnLibp2pRISCV64Setup

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def compareOffset (i : Nat) : Nat := 58 + 12 * i

private theorem smallCompare (i : Nat) (hi : i < 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

structure CompareStep {l : Load .linuxRV} {s : State} {i : Nat}
    (c : Cursor l s (compareOffset i)) (off n : Nat) (found same : Bool) where
  cursor : Cursor l s (if same then compareOffset (i + 1) else 132)
  path : Prefix c cursor (readAt (key l s) (21 + 3 * i) (off + i) :: sites (key l s) [22 + 3 * i,23 + 3 * i])
  input : Input cursor off n found
  size : G.a4.get cursor.cpu = G.a4.get c.cpu

theorem compareStep {l : Load .linuxRV} {s : State} (h : Loaded l s)
    (i : Nat) (hi : i < 6) (c : Cursor l s (compareOffset i))
    (off n : Nat) (found : Bool) (cur : Input c off n found)
    (within : off + i < (key l s).extent) :
    let byte := (view s s.cpu).byteAt (address (key l s).span (off + i))
    Nonempty (CompareStep c off n found (UInt8.ofBitVec byte == protocol[i]'hi)) := by
  let p := key l s
  let byte := (view s s.cpu).byteAt (address p.span (off + i))
  let expected := protocol[i]'hi
  let off12 := BitVec.ofNat 12 i
  let const := BitVec.ofNat 12 expected.toNat
  let delta := BitVec.ofNat 13 (132 - (compareOffset i + 8))
  have ptr : loadAddress c.cpu .a0 off12 = address p.span (off + i) := by
    unfold loadAddress
    rw [cur.span]
    have eq : sign_extend (m := 64) off12 = BitVec.ofNat 64 i := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [eq]
    exact addOffset _ _ _
  let a := c.writeStage 4 .a5 (byte.setWidth 64)
  have pa : Prefix c a [readAt p (21 + 3 * i) (off + i)] := by
    have site : compareOffset i ∈ offsets := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have dec : expandedAt (compareOffset i) =
        some (4, .LOAD (off12,.Regidx 10,.Regidx 15,true,1)) := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have st := loadByte c h site off12 .a5 (off + i) within ptr cur.mem dec
    have obs : observe c.cpu (address l.actualEntry (compareOffset i)) (compareOffset i) 4 =
        readAt p (21 + 3 * i) (off + i) := by
      have src : reg c.cpu .x10 = address p.span off := (regG .a0 _).trans cur.span
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [readAt, event, observe, site, RISCV64.site, offsets, widths, compareOffset, src, addOffset, p, key]
    rw [obs] at st
    exact st
  let b := a.writeStage 4 .a6 (BitVec.ofNat 64 expected.toNat)
  have pb : Prefix a b [event p (22 + 3 * i)] := by
    have site : compareOffset i + 4 ∈ offsets := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have dec : expandedAt (compareOffset i + 4) =
        some (4, .ITYPE (const,.Regidx 0,.Regidx 16,.ADDI)) := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have st := Cursor.imm a h site 4 .add const none .a6 dec
    have v : Imm.value .add (srcValue a.cpu none) (sign_extend const) =
        BitVec.ofNat 64 expected.toNat := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [v] at st
    have obs : observe a.cpu (address l.actualEntry (compareOffset i + 4)) (compareOffset i + 4) 4 =
        event p (22 + 3 * i) := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [obs] at st
    exact st
  have srcB : (srcValue b.cpu (some .a5) = srcValue b.cpu (some .a6)) ↔
      UInt8.ofBitVec byte = expected := by
    have size := expected.toBitVec.isLt
    simp only [srcValue, b, a, Cursor.getWriteSelf, Cursor.getWriteOther _ _ _ _ (by decide : G.a5 ≠ G.a6)]
    rw [← BitVec.toNat_inj, byteNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show expected.toNat < 2^64 from by change expected.toBitVec.toNat < _; omega),
      ← UInt8.toNat_inj]
    rfl
  have step (taken : Bool)
      (cmp : (((srcValue b.cpu (some .a5) == srcValue b.cpu (some .a6)) != true) : Bool) = taken) :
      Prefix b (b.branchStage 4 132 taken) [event p (23 + 3 * i)] := by
    have site : compareOffset i + 4 + 4 ∈ offsets := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have dd : BitVec.ofNat 64 (compareOffset i + 4 + 4) + sign_extend delta = BitVec.ofNat 64 132 := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have dec : expandedAt (compareOffset i + 4 + 4) =
        some (4,.BTYPE (delta,.Regidx 16,.Regidx 15,.BNE)) := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have result := Cursor.branch b h site 4 132 (by decide +kernel) true taken delta
      (some .a5) (some .a6) (displace _ _ _ _ dd) cmp dec
    have obs : observe b.cpu (address l.actualEntry (compareOffset i + 4 + 4)) (compareOffset i + 4 + 4) 4 =
        event p (23 + 3 * i) := by
      rcases smallCompare i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [obs] at result
    exact result
  have transfer (taken : Bool) :
      Input (b.branchStage 4 132 taken) off n found ∧
        G.a4.get (b.branchStage 4 132 taken).cpu = G.a4.get c.cpu :=
    ⟨⟨by simpa [b,a] using cur.span, by simpa [b,a] using cur.remaining,
      by simpa [b,a] using cur.found, by simpa [b,a] using cur.out,
      by simpa [b,a] using cur.mem⟩, by simp [b,a]⟩
  change Nonempty (CompareStep c off n found (UInt8.ofBitVec byte == expected))
  by_cases eq : UInt8.ofBitVec byte = expected
  · rw [beq_iff_eq.mpr eq]
    have st := step false (by simp [srcB.mpr eq])
    have eqIndex : compareOffset (i + 1) = compareOffset i + 4 + 4 + 4 := by simp [compareOffset]; omega
    let cp : Cursor l s (compareOffset (i + 1)) := eqIndex ▸ b.branchStage 4 132 false
    refine ⟨⟨cp, ?_, ?_, ?_⟩⟩
    · simpa [sites, cp] using (pa.trans (pb.trans st)).castTarget eqIndex.symm
    · exact (Input.castCursor eqIndex.symm _ _).mpr (transfer false).1
    · simpa [cp] using (transfer false).2
  · rw [beq_eq_false_iff_ne.mpr eq]
    have st := step true (by simp [mt srcB.mp eq])
    exact ⟨⟨_, pa.trans (pb.trans st), (transfer true).1, (transfer true).2⟩⟩

theorem compareRun {l : Load .linuxRV} {s : State} (h : Loaded l s)
    (i : Nat) (hi : i ≤ 6) (c : Cursor l s (compareOffset i))
    (off n : Nat) (found : Bool) (cur : Input c off n found) (fit : off + 6 ≤ (key l s).extent) :
    let name := slice (view s s.cpu).byteAt (address (key l s).span (off + i)) (6 - i)
    let expected := protocol.drop i
    ∃ t : Cursor l s 132, Prefix c t (compareName (key l s) off i name expected) ∧
      Input t off n (found || (name == expected)) ∧ G.a4.get t.cpu = G.a4.get c.cpu := by
  intro name expected
  by_cases last : i = 6
  · subst i
    let t := c.writeStage 2 .a7 1
    have st : Prefix c t [event (key l s) 39] := Cursor.imm c h (by decide +kernel) 2 .add 1 none .a7 rfl
    refine ⟨t, st, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp [t]⟩
    · simpa [t] using cur.span
    · simpa [t] using cur.remaining
    · simp [t, name, expected, protocol, slice]
    · simpa [t] using cur.out
    · simpa [t] using cur.mem
  · have lt : i < 6 := by omega
    let p := key l s
    let byte := UInt8.ofBitVec ((view s s.cpu).byteAt (address p.span (off + i)))
    let b := protocol[i]'lt
    let tail := slice (view s s.cpu).byteAt (address p.span (off + (i + 1))) (6 - (i + 1))
    have aName : name = byte :: tail := by
      dsimp only [name, tail]
      rw [show 6 - i = (6 - (i + 1)) + 1 by omega, slice]
      have eq : UInt8.ofNat ((view s s.cpu).byteAt (address p.span (off + i))).toNat = byte := by
        apply UInt8.toBitVec_inj.mp
        exact BitVec.ofNat_toNat _ _
      rw [eq]
      congr 2
      simpa [address, Nat.add_assoc] using addOffset p.span (off + i) 1
    have eName : expected = b :: protocol.drop (i + 1) :=
      List.drop_eq_getElem_cons (show i < protocol.length from lt)
    obtain ⟨part⟩ := compareStep h i lt c off n found cur (by omega)
    change CompareStep c off n found (byte == b) at part
    by_cases same : (byte == b) = true
    · rw [same] at part
      obtain ⟨t, endPath, inp, sz⟩ := compareRun h (i + 1) (by omega) part.cursor off n found part.input fit
      refine ⟨t, ?_, ?_, sz.trans part.size⟩
      · simpa [aName, eName, compareName, same, tail] using part.path.trans endPath
      · simpa [aName, eName, same, tail] using inp
    · have different : (byte == b) = false := Bool.eq_false_iff.mpr same
      rw [different] at part
      refine ⟨part.cursor, ?_, ?_, part.size⟩
      · simpa [aName, eName, compareName, different] using part.path
      · simpa [aName, eName, different] using part.input
termination_by 6 - i

end Quic.AlpnLibp2p.RISCV64
