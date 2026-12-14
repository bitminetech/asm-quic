import Expected.QuicTPIntARM64Pipeline
import Proofs.QuicTPIntARM64StageFrame
import Proofs.QuicTPIntARM64StageBridge
import Proofs.QuicCloseTimerARM64Prefix
import Proofs.QuicTPIntReference

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)
open Quic.CloseTimer.ARM64 (subApart separateOffset apartSymm)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem atPlus (a : Word) (i j : Nat) :
    copyAt (copyAt a i) j = copyAt a (i+j) := by
  simp [copyAt, BitVec.ofNat_add, BitVec.add_assoc]

theorem stackAligned (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  have mask : s.sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change s.sp.toNat &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp [State.spAligned, mask]

private theorem writerStageEntry {base : Word} {stage : Fin 3} {s : State}
    (f : ScratchFrame base s.sp s.mem) (pc : s.pc = addr base (writerSetup stage))
    (live : s.status = .Running) (bound : (ptr s 1).toNat < 2^62) :
    WriterEntry base stage s := by
  have slice (a : Word) (n : Nat) (h : apart a n s.sp 176) : apart a n s.sp 80 := by
    simpa only [BitVec.add_zero] using subApart h
      (i := 0) (j := 0) (m := n) (n := 80) (by omega) (by decide)
  exact ⟨f.image, f.writerImage, pc, live, f.aligned, by have := f.extent; omega,
    slice _ _ f.wrapperStack, slice _ _ f.writerStack,
    f.read 32 8 (by decide), f.read 40 8 (by decide), f.write 32 8 (by decide),
    f.write 40 8 (by decide), f.write 64 8 (by decide), f.write 48 16 (by decide), bound, f.writerExtent⟩

def imageOf (ws : List (BitVec 32)) (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin ws.length, let a := addr base i.val
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = ws[i.val]

theorem outsideImage {m t : Memory} (ws : List (BitVec 32)) (base : Word)
    (cells : ∀ j, j < 4 * ws.length → t.cells (copyAt base j) = m.cells (copyAt base j))
    (image : imageOf ws base m) : imageOf ws base t := by
  intro i
  obtain ⟨aligned, perm, bytes⟩ := image i
  have atByte (j : Nat) (hj : j < 4) :
      t.cells (addr base i.val + BitVec.ofNat 64 j) =
        m.cells (addr base i.val + BitVec.ofNat 64 j) := by
    change t.cells (copyAt (copyAt base (4*i.val)) j) = m.cells (copyAt (copyAt base (4*i.val)) j)
    rw [atPlus]
    apply cells
    have := i.isLt
    omega
  refine ⟨aligned, ?_, ?_⟩
  · dsimp only at perm ⊢
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc] at perm ⊢
    have a0 : t.cells (addr base i.val) = m.cells (addr base i.val) := by simpa using atByte 0 (by decide)
    rw [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [a0, atByte 1 (by decide), atByte 2 (by decide), atByte 3 (by decide)]
    exact perm
  · dsimp only at bytes ⊢
    simp only [Memory.read32, Memory.read8, atByte 0 (by decide), atByte 1 (by decide),
      atByte 2 (by decide), atByte 3 (by decide)] at bytes ⊢
    exact bytes

private theorem wireWidth (s : State) (bound : (ptr s 1).toNat < 2^62) :
    (Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) bound).length ≤ 8 := by
  rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]
  exact widthRange s

theorem staging_call_equal : StagingCallExpected := by
  intro base stage s cursor bound f pc live dst room
  let wire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) bound
  have small : wire.length ≤ 8 := wireWidth s bound
  let entry := writerStageEntry f pc live bound
  have stageEntry : StageEntry base stage s := by
    refine ⟨entry, stackAligned s f.aligned, f.read 64 8 (by decide), f.read 48 8 (by decide),
      ?_, ?_, ?_, ?_⟩
    · intro i hi
      change s.mem.canRead (copyAt (copyAt s.sp 56) i) 1 = true
      rw [atPlus]
      exact f.read (56+i) 1 (by omega)
    · intro i hi
      rw [dst, atPlus]
      exact f.write (cursor+i) 1 (by omega)
    · rw [dst]
      simpa only [BitVec.add_zero] using subApart f.wrapperStack
        (i := 0) (j := cursor) (m := 400) (n := 8) (by decide) (by omega)
    · rw [dst]
      exact apartSymm (separateOffset (i := cursor) (j := 56) (m := 8) (n := 8) s.sp (by omega) (by decide))
  obtain ⟨a, r, t, tr, started, called, copied, exit, running, sp, memory, endPtr, kept, pre, ix0, ix1, ix2, lr, avail, width, rsp⟩ :=
    stage_equal base stage s stageEntry
  obtain ⟨write, read, unchanged⟩ := stage_frame_equal s wire
  have mem : t.mem = stageMem s wire := memory
  have same {code : Word} {n : Nat} (sep : apart code n s.sp 176) (i : Nat) (hi : i < n) :
      (stageMem s wire).cells (copyAt code i) = s.mem.cells (copyAt code i) := by
    apply unchanged
    · intro ⟨j, hj, e⟩
      change copyAt code i = copyAt (copyAt s.sp 32) j at e
      rw [atPlus] at e
      exact sep i hi (32+j) (by omega) e
    · intro ⟨j, hj, e⟩
      rw [dst, atPlus] at e
      exact sep i hi (cursor+j) (by omega) e
  have frame : ScratchFrame base t.sp t.mem := by
    rw [sp, mem]
    exact ⟨outsideImage words base (same f.wrapperStack) f.image,
      outsideImage Quic.Vput.ARM64.words (writerBase base) (same f.writerStack) f.writerImage,
      f.wrapperStack, f.writerStack, fun i n h => read _ _ (f.read i n h),
      fun i n h => (write _ _).trans (f.write i n h), f.aligned, f.extent, f.writerExtent⟩
  refine ⟨t, ⟨a, r, tr, started, called, copied, pre, ix0, ix1, ix2, lr, avail, width, rsp⟩, exit, running, sp, ?_, frame, mem, kept⟩
  rw [endPtr, dst, atPlus]

private theorem encodeCongr {x y : Word} (h : x = y) (bx : x.toNat < 2^62) (by' : y.toNat < 2^62) :
    Quic.Vput.encode (UInt64.ofBitVec x) bx = Quic.Vput.encode (UInt64.ofBitVec y) by' := by
  subst y
  rfl

private theorem fit64 {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (a : Word)
    (eq : copyAt a i = copyAt a j) : i = j := by
  unfold copyAt at eq
  have b : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have e := congrArg BitVec.toNat b
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e

private theorem noSpan {sp : Word} {i atIdx count : Nat} (hi : i < 176) (hr : atIdx+count ≤ 176)
    (apart : i < atIdx ∨ atIdx+count ≤ i) :
    ¬ InSpan (copyAt sp i) (copyAt sp atIdx) count := by
  intro ⟨j, hj, eq⟩
  rw [atPlus] at eq
  have sizes := fit64 (by omega) (by omega) _ eq
  omega

private theorem read64Stable {m n : Memory} (a : Word)
    (same : ∀ i, i < 8 → m.cells (copyAt a i) = n.cells (copyAt a i)) :
    m.read64 a = n.read64 a := by
  simp only [Memory.read64, Memory.read8]
  rw [show m.cells (a + 0#64) = n.cells (a + 0#64) from same 0 (by decide),
    show m.cells (a + 1#64) = n.cells (a + 1#64) from same 1 (by decide),
    show m.cells (a + 2#64) = n.cells (a + 2#64) from same 2 (by decide),
    show m.cells (a + 3#64) = n.cells (a + 3#64) from same 3 (by decide),
    show m.cells (a + 4#64) = n.cells (a + 4#64) from same 4 (by decide),
    show m.cells (a + 5#64) = n.cells (a + 5#64) from same 5 (by decide),
    show m.cells (a + 6#64) = n.cells (a + 6#64) from same 6 (by decide),
    show m.cells (a + 7#64) = n.cells (a + 7#64) from same 7 (by decide)]

private theorem keepStage {s t : State} (wire : List UInt8) (cursor : Nat)
    (mem : t.mem = stageMem s wire) (dst : ptr s 0 = copyAt s.sp cursor)
    (endBound : cursor+wire.length ≤ 24) (i : Nat) (hi : i < 176)
    (outside : i < cursor ∨ cursor+wire.length ≤ i) (scratch : i < 32 ∨ 72 ≤ i) :
    t.mem.cells (copyAt s.sp i) = s.mem.cells (copyAt s.sp i) := by
  rw [mem]
  refine (stage_frame_equal s wire).2.2 _ ?_ ?_
  · exact noSpan hi (by decide) (by omega)
  · rw [dst]
    exact noSpan hi (by omega) outside

private theorem writtenStage {s t : State} (wire : List UInt8) (cursor : Nat)
    (mem : t.mem = stageMem s wire) (dst : ptr s 0 = copyAt s.sp cursor)
    (bound : wire.length ≤ 24) (j : Nat) (hj : j < wire.length) :
    t.mem.read8 (copyAt s.sp (cursor+j)) = wire[j].toBitVec := by
  rw [mem, ← atPlus, ← dst]
  exact stage_bytes_equal _ _ _ bound j hj

private theorem savedOutside {s t : State} (wire : List UInt8) (cursor : Nat)
    (mem : t.mem = stageMem s wire) (dst : ptr s 0 = copyAt s.sp cursor)
    (endBound : cursor+wire.length ≤ 24) (addr : Word)
    (outside : ¬ InSpan addr s.sp 24) (scratch : ¬ InSpan addr (s.sp+32) 40) :
    t.mem.cells addr = s.mem.cells addr := by
  rw [mem]
  refine (stage_frame_equal s wire).2.2 _ scratch ?_
  intro ⟨j, hj, eq⟩
  rw [dst, atPlus] at eq
  exact outside ⟨cursor+j, by omega, eq⟩

theorem staging_equal : StagingExpected := by
  intro base s hi hv frame pc live widthStored
  let id := UInt64.ofBitVec (ptr s 20)
  let value := UInt64.ofBitVec (ptr s 19)
  let len := Quic.TPInt.widthWord value hv
  let w0 := Quic.Vput.encode id hi
  let w1 := Quic.Vput.encode len (Quic.TPInt.widthWord_valid value hv)
  let w2 := Quic.Vput.encode value hv
  let wire := (w0 ++ w1) ++ w2
  have spec := Quic.TPInt.reference_equal id value (UInt64.ofBitVec (ptr s 21)) hi hv
  have n0 : w0.length ≤ 8 := by
    unfold w0
    rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]
    rcases Quic.Vput.ARM64.width_range id.toBitVec with h | h | h | h <;> omega
  have w1short : w1 = [UInt8.ofNat w2.length] := spec.2.1
  have n1 : w1.length = 1 := by rw [w1short]; rfl
  have n2 : w2.length ≤ 8 := by
    unfold w2
    rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]
    rcases Quic.Vput.ARM64.width_range value.toBitVec with h | h | h | h <;> omega
  obtain ⟨a, bridge0, apc, alive, am, asp, ax0, ax1, ar⟩ :=
    stage_bridge_equal base 0 s frame.image pc live (fun h => False.elim (by contradiction))
  have ax : ptr a 1 = ptr s 20 := ax1
  have ab : (ptr a 1).toNat < 2^62 := by rw [ax]; exact hi
  have af : ScratchFrame base a.sp a.mem := by rw [asp, am]; exact frame
  have dst0 : ptr a 0 = copyAt a.sp 0 := by simpa [copyAt, asp] using ax0
  obtain ⟨b, call0, bpc, bl, bsp, bx0, bf, bm, br⟩ :=
    staging_call_equal base 0 a 0 ab af apc alive dst0 (by decide)
  have w0a := encodeCongr ax ab hi
  rw [w0a] at call0 bx0 bm
  change StagedCall base 0 a b w0 at call0
  change b.mem = stageMem a w0 at bm
  have bwidth : b.mem.read64 (b.sp + 24) = len.toBitVec := by
    rw [bsp, asp, ← widthStored]
    apply read64Stable
    intro i hz
    rw [← am, ← asp]
    change b.mem.cells (copyAt (copyAt a.sp 24) i) = a.mem.cells (copyAt (copyAt a.sp 24) i)
    rw [atPlus]
    exact keepStage w0 0 bm dst0 (by omega) (24+i) (by omega) (by omega) (by omega)
  obtain ⟨c, bridge1, cpc, cl, cm, csp, cx0, cx1, cr⟩ :=
    stage_bridge_equal base 1 b bf.image bpc bl (fun _ =>
      ⟨stackAligned b bf.aligned, bf.read 24 8 (by decide)⟩)
  have cx : ptr c 1 = len.toBitVec := cx1.trans bwidth
  have cb : (ptr c 1).toNat < 2^62 := by rw [cx]; exact Quic.TPInt.widthWord_valid value hv
  have cf : ScratchFrame base c.sp c.mem := by rw [csp, cm]; exact bf
  have ccursor : ptr c 0 = copyAt c.sp w0.length := by
    change ptr c 0 = ptr b 0 at cx0
    rw [cx0, bx0, csp, bsp, Nat.zero_add]
  obtain ⟨d, call1, dpc, dl, dsp, dx0, df, dm, dr⟩ :=
    staging_call_equal base 1 c w0.length cb cf cpc cl ccursor (by omega)
  have w1c : Quic.Vput.encode (UInt64.ofBitVec (ptr c 1)) cb = w1 :=
    encodeCongr cx cb (Quic.TPInt.widthWord_valid value hv)
  rw [w1c] at call1 dx0 dm
  obtain ⟨e, bridge2, epc, el, em, esp, ex0, ex1, er⟩ :=
    stage_bridge_equal base 2 d df.image dpc dl (fun h => False.elim (by contradiction))
  have dval : ptr d 19 = ptr s 19 := by
    exact (dr 19 (by decide) (by decide)).trans ((cr 19 (by decide)).trans
      ((br 19 (by decide) (by decide)).trans (ar 19 (by decide))))
  have ex : ptr e 1 = ptr s 19 := ex1.trans dval
  have eb : (ptr e 1).toNat < 2^62 := by rw [ex]; exact hv
  have ef : ScratchFrame base e.sp e.mem := by rw [esp, em]; exact df
  have ecursor : ptr e 0 = copyAt e.sp (w0.length+w1.length) := by
    change ptr e 0 = ptr d 0 at ex0
    rw [ex0, dx0, esp, dsp]
  obtain ⟨f, call2, fpc, fl, fsp, fx0, ff, fm, fr⟩ :=
    staging_call_equal base 2 e (w0.length+w1.length) eb ef epc el ecursor (by omega)
  have w2e := encodeCongr ex eb hv
  rw [w2e] at call2 fx0 fm
  obtain ⟨t, bridge3, tpc, tl, tm, tsp, tx0, tx1, tr⟩ :=
    stage_bridge_equal base 3 f ff.image fpc fl (fun h => False.elim (by contradiction))
  have sc := csp.trans (bsp.trans asp)
  have se := esp.trans (dsp.trans sc)
  have sf := fsp.trans se
  have tf : ScratchFrame base t.sp t.mem := by rw [tsp, tm]; exact ff
  have nonvolatile (i : BitVec 5) (lo : 18 ≤ i.toNat) (hi' : i.toNat < 30) :
      ptr t i = ptr s i := by
    have two : 2 ≤ i.toNat := by omega
    rw [tr i two, fr i lo hi', er i two, dr i lo hi', cr i two, br i lo hi', ar i two]
  change ptr t 1 = f.sp at tx1
  refine ⟨t, a, b, c, d, e, f, bridge0, call0, bridge1, call1, bridge2, call2, bridge3,
    tpc, tl, tsp.trans sf, tf, nonvolatile 18 (by decide) (by decide), nonvolatile 21 (by decide) (by decide),
    nonvolatile 22 (by decide) (by decide), tx1.trans sf, ?_, ?_, ?_, asp, sc, se, bsp.trans asp, ?_, ?_, ?_⟩
  · change ptr t 0 = ptr f 0 at tx0
    rw [tx0, tx1, fx0, fsp]
    change copyAt e.sp (w0.length + w1.length + w2.length) - e.sp = BitVec.ofNat 64 wire.length
    simp [List.length_append, copyAt, wire]
    bv_omega
  · change ∀ i (h : i < wire.length), t.mem.read8 (copyAt s.sp i) = wire[i].toBitVec
    intro i ib
    have total : i < w0.length+w1.length+w2.length := by simpa only [wire, List.length_append] using ib
    have same2 (h : i < w0.length+w1.length) :
        f.mem.cells (copyAt s.sp i) = e.mem.cells (copyAt s.sp i) := by
      rw [← se]
      exact keepStage w2 _ fm ecursor (by omega) i (by omega) (Or.inl h) (Or.inl (by omega))
    by_cases inFirst : i < w0.length
    · have same1 : d.mem.cells (copyAt s.sp i) = c.mem.cells (copyAt s.sp i) := by
        rw [← sc]
        exact keepStage w1 _ dm ccursor (by omega) i (by omega) (Or.inl inFirst) (Or.inl (by omega))
      have firstByte := writtenStage w0 0 bm dst0 (by omega) i inFirst
      rw [Nat.zero_add, asp] at firstByte
      have bytes : t.mem.read8 (copyAt s.sp i) = b.mem.read8 (copyAt s.sp i) := by
        simp only [tm, Memory.read8, same2 (by omega), em, same1, cm]
      rw [bytes, firstByte]
      simp [wire, List.getElem_append_left, inFirst, show i < (w0 ++ w1).length by simp; omega]
    · by_cases inSecond : i < w0.length+w1.length
      · let j := i-w0.length
        have jBound : j < w1.length := by unfold j; omega
        have loc : w0.length+j = i := by unfold j; omega
        have secondByte := writtenStage w1 w0.length dm ccursor (by omega) j jBound
        rw [loc, sc] at secondByte
        have bytes : t.mem.read8 (copyAt s.sp i) = d.mem.read8 (copyAt s.sp i) := by
          simp only [tm, Memory.read8, same2 inSecond, em]
        rw [bytes, secondByte]
        change w1[j].toBitVec = ((w0 ++ w1) ++ w2)[i].toBitVec
        rw [List.getElem_append_left (by simpa only [List.length_append] using inSecond),
          List.getElem_append_right (by omega : w0.length ≤ i)]
      · let j := i-(w0.length+w1.length)
        have jBound : j < w2.length := by unfold j; omega
        have loc : (w0.length+w1.length)+j = i := by unfold j; omega
        have thirdByte := writtenStage w2 (w0.length+w1.length) fm ecursor (by omega) j jBound
        rw [loc, se] at thirdByte
        rw [tm, thirdByte]
        change w2[j].toBitVec = ((w0 ++ w1) ++ w2)[i].toBitVec
        rw [List.getElem_append_right (by simp only [List.length_append]; omega : (w0 ++ w1).length ≤ i)]
        simp only [j, List.length_append]
  · intro addr outside scratch
    rw [tm, savedOutside w2 _ fm ecursor (by omega) addr (by rwa [se]) (by rwa [se]), em,
      savedOutside w1 _ dm ccursor (by omega) addr (by rwa [sc]) (by rwa [sc]), cm,
      savedOutside w0 0 bm dst0 (by omega) addr (by rwa [asp]) (by rwa [asp]), am]
  · simpa [copyAt, asp] using dst0
  · simpa only [sc] using ccursor
  · simpa only [se] using ecursor

end Quic.TPInt.ARM64
