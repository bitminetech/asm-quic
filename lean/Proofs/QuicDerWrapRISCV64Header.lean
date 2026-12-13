import Proofs.QuicDerWrapRISCV64Prefix

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerWrap.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def patchSpan (s : Guest) (m : RAMMachine) (d : Address) : List UInt8 → RAMMachine
  | [] => m
  | v :: vs => patchSpan s (patchRAM m (s.physicalAt d) v.toBitVec) (d+1) vs

def leading (tag : UInt8) (n : Nat) : List UInt8 :=
  tag :: if n < 128 then [] else if n < 256 then [129] else [130, UInt8.ofNat (n / 256)]

def headerSetupTrace (k : Public) : List Access :=
  writeAt k.entry 16 (output k) 1 :: events k.entry [20,22,26] ++
  (if k.count < 128 then [] else events k.entry [30,34] ++
    if k.count < 256 then
      [event k.entry 58, writeAt k.entry 62 (address (output k) 1) 1, event k.entry 66]
    else
      [event k.entry 38, writeAt k.entry 42 (address (output k) 1) 1,
       event k.entry 46, writeAt k.entry 50 (address (output k) 2) 1,
       event k.entry 54, event k.entry 56])

structure Prepared (l : Load .linuxRV) (s : Guest) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry 68)
  source : t.regs.get? .x10 = some (input (key l s))
  destination : t.regs.get? .x12 = some (address (output (key l s)) (headerSize (key l s).count - 1))
  written : t.regs.get? .x13 = some (key l s).written
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 (key l s).count)
  initialDestination : t.regs.get? .x16 = some (output (key l s))
  mem : t.mem = (patchSpan s s.machine (output (key l s))
    (leading (UInt8.ofBitVec (liveByte s s.machine (key l s).args)) (key l s).count)).mem
  frame : MachineFrame s t

theorem outputWritable {l s} (h : Loaded l s) (i : Nat) (hi : i < size (key l s)) :
    Writable (key l s) (address (output (key l s)) i) :=
  Or.inl (output_contains h.geometry (inside_offset (output_valid h.geometry) hi))

theorem lowOfNat (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = (UInt8.ofNat n).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^64)]

theorem highOfNat (n : Nat) (bound : n < 65536) :
    ((BitVec.ofNat 64 n) >>> (8 : Nat)).truncate 8 = (UInt8.ofNat (n/256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show n < 2^64 by omega)]

theorem prepareHeader {l s} (h : Loaded l s) {t : RAMMachine} (st : PrefixState l s t) :
    ∃ u, Executes (headerSetupTrace (key l s)) t u ∧ Prepared l s u := by
  let k := key l s
  let b := l.actualEntry
  let d := output k
  let n := k.count
  let cnt := BitVec.ofNat 64 n
  let tag := liveByte s s.machine k.args
  have countBound : n < 65536 := h.geometry.countBound
  have countNat : cnt.toNat = n := by simp [cnt, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  have pos : 0 < size k := by have := headerSize_pos n; change 0 < headerSize n + n; omega
  have zero : sign_extend (m := 64) (0#12) = 0#64 := by decide
  have zeroTag : (tag.setWidth 64).truncate 8 = tag := by simp [BitVec.truncate]
  let a := byteStore s t d tag (address b 20)
  have e16 : Executes [writeAt b 16 d 1] t a := by
    have exe := stepStoreByte h StoreAt.tag pos st.frame.1 st.pc d (tag.setWidth 64)
      st.destination (runX15 st.tag) (j := 0) (by simp [zero, addrZero, d, k])
    simpa only [zeroTag, addrZero] using exe
  have fa := st.frame.storeByte h d (by simpa only [addrZero] using outputWritable h 0 pos) tag (address b 20)
  have ad : a.regs.get? .x12 = some d := by simp [a, byteStore_regs, setPCs, read_put_other, st.destination,d,k]
  let c := advance a .x12 (address d 1) (address b 22)
  have e20 : Executes [event b 20] a c := stepAdd h AddAt.stepDst rfl fa.1 (atSetPCs _ _) d (runX12 ad _)
  have fc := fa.advance .x12 (address d 1) (address b 22) (by simp [ScratchRegister])
  let m := advance c .x17 128 (address b 26)
  have e22 : Executes [event b 22] c m := stepAdd h AddAt.shortLimit rfl fc.1 (atAdvance _ _ _ _) 0 (runZero _ _)
  have fm := fc.advance .x17 128 (address b 26) (by simp [ScratchRegister])
  have mn : m.regs.get? .x14 = some cnt := by
    simp [m,c,a,advance,byteStore_regs,setPCs,read_put_other,st.count,cnt,n,k]
  have ml : m.regs.get? .x17 = some 128 := by simp [m,advance,read_put,read_put_other]
  have decision := stepBranch h BranchAt.short fm.1 (atAdvance _ _ _ _) cnt 128 (runX14 mn) (runX17 ml)
  have pre := (e16.append e20).append e22
  by_cases sh : n < 128
  · change (key l s).count < 128 at sh
    let u := setPCs m (address b 68)
    have e26 : Executes [event b 26] m u := by
      simpa [branchTest, countNat, n,k, sh, u] using decision
    refine ⟨u, ?_, ⟨atSetPCs _ _, ?_, ?_, ?_, ?_, ?_, ?_, fm.pcs _⟩⟩
    · simpa [headerSetupTrace, events, k, sh] using pre.append e26
    · simp [u,m,c,a,setPCs,advance,byteStore_regs,read_put_other,st.source]
    · simp [u,m,c,setPCs,advance,read_put_other,read_put,headerSize,sh,n,k,d]
    · simp [u,m,c,a,setPCs,advance,byteStore_regs,read_put_other,st.written]
    · simp [u,setPCs,read_put_other,mn,cnt,n,k]
    · simp [u,m,c,a,setPCs,advance,byteStore_regs,read_put_other,st.initialDestination]
    · simp [u,m,c,a,setPCs,advance,put,byteStore_mem,patchSpan,leading,sh,patchRAM,st.mem,n,k,d,tag]
  · change ¬ (key l s).count < 128 at sh
    let x := setPCs m (address b 30)
    have e26 : Executes [event b 26] m x := by
      simpa [branchTest, countNat, n,k, sh, x] using decision
    have fx := fm.pcs (address b 30)
    let y := advance x .x17 256 (address b 34)
    have e30 : Executes [event b 30] x y := stepAdd h AddAt.mediumLimit rfl fx.1 (atSetPCs _ _) 0 (runZero _ _)
    have fy := fx.advance .x17 256 (address b 34) (by simp [ScratchRegister])
    have yn : y.regs.get? .x14 = some cnt := by simp [y,x,advance,setPCs,read_put_other,mn,cnt,n,k]
    have yl : y.regs.get? .x17 = some 256 := by simp [y,advance,read_put,read_put_other]
    have decision₂ := stepBranch h BranchAt.medium fy.1 (atAdvance _ _ _ _) cnt 256 (runX14 yn) (runX17 yl)
    have pre₂ := (pre.append e26).append e30
    by_cases md : n < 256
    · change (key l s).count < 256 at md
      let z := setPCs y (address b 58)
      have e34 : Executes [event b 34] y z := by simpa [branchTest,countNat,n,k,md,z] using decision₂
      have fz := fy.pcs (address b 58)
      let f := advance z .x15 129 (address b 62)
      have e58 : Executes [event b 58] z f := stepAdd h AddAt.mediumMarker rfl fz.1 (atSetPCs _ _) 0 (runZero _ _)
      have ff := fz.advance .x15 129 (address b 62) (by simp [ScratchRegister])
      have fd : f.regs.get? .x12 = some (address d 1) := by
        simp [f,z,y,x,m,c,advance,setPCs,read_put,read_put_other]
      have fdata : f.regs.get? .x15 = some 129 := by simp [f,advance,read_put,read_put_other]
      have fit : 1 < size k := by change 1 < headerSize n + n; simp [headerSize,n,k,sh,md] <;> omega
      let g := byteStore s f (address d 1) 129 (address b 66)
      have e62 : Executes [writeAt b 62 (address d 1) 1] f g := by
        exact stepStoreByte h StoreAt.mediumMarker fit ff.1 (atAdvance _ _ _ _)
          (address d 1) 129 fd (runX15 fdata) (by change address d 1 + 0#64 = _; simp [d,k])
      have fg := ff.storeByte h _ (outputWritable h 1 fit) 129 (address b 66)
      have gd : g.regs.get? .x12 = some (address d 1) := by
        simp [g,byteStore_regs,setPCs,read_put_other,fd]
      let u := advance g .x12 (address d 2) (address b 68)
      have e66 : Executes [event b 66] g u := by
        have exe := stepAdd h AddAt.stepMedium rfl fg.1 (atSetPCs _ _) (address d 1) (runX12 gd _)
        change Executes [event b 66] g (advance g .x12 (address d 1 + 1#64) (address b 68)) at exe
        rw [addOne] at exe
        exact exe
      refine ⟨u, ?_, ⟨atAdvance _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_,
        fg.advance _ _ _ (by simp [ScratchRegister])⟩⟩
      · simpa [headerSetupTrace, events, k, d, n, sh, md] using (((pre₂.append e34).append e58).append e62).append e66
      · simp [u,g,f,z,y,x,m,c,a,advance,setPCs,byteStore_regs,read_put_other,st.source]
      · simp [u,advance,read_put,read_put_other,headerSize,n,k,d,sh,md]
      · simp [u,g,f,z,y,x,m,c,a,advance,setPCs,byteStore_regs,read_put_other,st.written]
      · simp [u,g,f,z,advance,setPCs,byteStore_regs,read_put_other,yn,cnt,n,k]
      · simp [u,g,f,z,y,x,m,c,a,advance,setPCs,byteStore_regs,read_put_other,st.initialDestination]
      · simp [u,g,f,z,y,x,m,c,a,advance,setPCs,put,byteStore_mem,patchSpan,leading,n,k,d,tag,sh,md,patchRAM,st.mem,address,atOffset]
    · change ¬ (key l s).count < 256 at md
      let z := setPCs y (address b 38)
      have e34 : Executes [event b 34] y z := by simpa [branchTest,countNat,n,k,md,z] using decision₂
      have fz := fy.pcs (address b 38)
      let f := advance z .x15 130 (address b 42)
      have e38 : Executes [event b 38] z f := stepAdd h AddAt.longMarker rfl fz.1 (atSetPCs _ _) 0 (runZero _ _)
      have ff := fz.advance .x15 130 (address b 42) (by simp [ScratchRegister])
      have fd : f.regs.get? .x12 = some (address d 1) := by
        simp [f,z,y,x,m,c,advance,setPCs,read_put,read_put_other]
      have fdata : f.regs.get? .x15 = some 130 := by simp [f,advance,read_put,read_put_other]
      have fit₁ : 1 < size k := by change 1 < headerSize n + n; simp [headerSize,n,k,sh,md] <;> omega
      have fit₂ : 2 < size k := by change 2 < headerSize n + n; simp [headerSize,n,k,sh,md] <;> omega
      let g := byteStore s f (address d 1) 130 (address b 46)
      have e42 : Executes [writeAt b 42 (address d 1) 1] f g :=
        stepStoreByte h StoreAt.longMarker fit₁ ff.1 (atAdvance _ _ _ _)
          (address d 1) 130 fd (runX15 fdata) (by change address d 1 + 0#64 = _; simp [d,k])
      have fg := ff.storeByte h _ (outputWritable h 1 fit₁) 130 (address b 46)
      have gc : g.regs.get? .x14 = some cnt := by simp [g,f,z,advance,byteStore_regs,setPCs,read_put_other,yn]
      let j := advance g .x15 (cnt >>> (8 : Nat)) (address b 50)
      have e46 : Executes [event b 46] g j := stepShift h fg.1 (atSetPCs _ _) cnt (runX14 gc)
      have fj := fg.advance .x15 (cnt >>> (8 : Nat)) (address b 50) (by simp [ScratchRegister])
      have jd : j.regs.get? .x12 = some (address d 1) := by simp [j,g,advance,byteStore_regs,setPCs,read_put_other,fd]
      have jdata : j.regs.get? .x15 = some (cnt >>> (8 : Nat)) := by simp [j,advance,read_put,read_put_other]
      let o := byteStore s j (address d 2) (UInt8.ofNat (n/256)).toBitVec (address b 54)
      have e50 : Executes [writeAt b 50 (address d 2) 1] j o := by
        have high : (cnt >>> (8 : Nat)).truncate 8 = (UInt8.ofNat (n/256)).toBitVec := highOfNat n countBound
        simpa only [high] using stepStoreByte h StoreAt.longHigh fit₂ fj.1 (atAdvance _ _ _ _)
          (address d 1) (cnt >>> (8 : Nat)) jd (runX15 jdata) (show address d 1 + sign_extend (m := 64) (1#12) = address d 2 from addOne d 1)
      have fo := fj.storeByte h _ (outputWritable h 2 fit₂) (UInt8.ofNat (n/256)).toBitVec (address b 54)
      have od : o.regs.get? .x12 = some (address d 1) := by simp [o,byteStore_regs,setPCs,read_put_other,jd]
      let a56 := advance o .x12 (address d 3) (address b 56)
      have e54 : Executes [event b 54] o a56 := by
        have exe := stepAdd h AddAt.skipLong rfl fo.1 (atSetPCs _ _) (address d 1) (runX12 od _)
        have dst : address d 1 + 2#64 = address d 3 := by
          simp [address,atOffset,BitVec.add_assoc]
        change Executes [event b 54] o (advance o .x12 (address d 1 + 2#64) (address b 56)) at exe
        rw [dst] at exe
        exact exe
      have f56 := fo.advance .x12 (address d 3) (address b 56) (by simp [ScratchRegister])
      let u := setPCs a56 (address b 68)
      have e56 := stepJumpHeader h f56.1 (atAdvance _ _ _ _)
      refine ⟨u, ?_, ⟨atSetPCs _ _, ?_, ?_, ?_, ?_, ?_, ?_, f56.pcs _⟩⟩
      · simpa [headerSetupTrace,events,k,d,n,sh,md] using ((((((pre₂.append e34).append e38).append e42).append e46).append e50).append e54).append e56
      · simp [u,a56,o,j,g,f,z,y,x,m,c,a,advance,setPCs,byteStore_regs,read_put_other,st.source]
      · simp [u,a56,advance,setPCs,read_put,read_put_other,headerSize,n,k,d,sh,md]
      · simp [u,a56,o,j,g,f,z,y,x,m,c,a,advance,setPCs,byteStore_regs,read_put_other,st.written]
      · simp [u,a56,o,j,advance,setPCs,byteStore_regs,read_put_other,gc,cnt,n,k]
      · simp [u,a56,o,j,g,f,z,y,x,m,c,a,advance,setPCs,byteStore_regs,read_put_other,st.initialDestination]
      · simp [u,a56,o,j,g,f,z,y,x,m,c,a,advance,setPCs,put,byteStore_mem,patchSpan,leading,n,k,d,tag,sh,md,patchRAM,st.mem,address,atOffset,BitVec.add_assoc]

end Quic.DerWrap.RISCV64
