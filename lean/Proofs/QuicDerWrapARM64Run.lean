import Proofs.QuicDerWrapARM64Finish

namespace Quic.DerWrap.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def trace (k : Public) : List Access :=
  argumentsTrace k.entry k.args ++ headerTrace k.entry (output k) k.count ++
    countTrace k.entry k.written ++
    loopTrace k.entry (input k) (atOffset (output k) (headerSize k.count)) k.count ++
    [plain k.entry 28, plain k.entry 29]

structure Execution (os : OS) (l : Load os.profile) (s : State) where
  terminal : State
  run : (machine os).run l s (trace (key l s)) terminal
  status : (machine os).status terminal = 0
  abi : (machine os).abi l s terminal
  result : OutputAgrees (machine os) (key l s) s terminal
  frame : Frame (machine os) (key l s) s terminal

private theorem noOverlap {a b : Region} {p q : Word} (apart : a.Disjoint b)
    (hp : a.Contains p) (hq : b.Contains q) : p ≠ q :=
  fun e => apart q (e ▸ hp) hq

private theorem read64Ext (m m' : Memory) (p : Word)
    (h : ∀ i < 8, m.read8 (atOffset p i) = m'.read8 (atOffset p i)) :
    m.read64 p = m'.read64 p := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  have h₆ := h 6 (by decide)
  have h₇ := h 7 (by decide)
  simp only [atOffset, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [Memory.read64, BitVec.add_zero, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem execute (entry : Loaded os l s) : Nonempty (Execution os l s) := by
  let k := key l s
  let b := l.actualEntry
  let r := continuation l
  let n := k.count
  let d := output k
  let src := input k
  let w := k.written
  let len := headerSize n
  let encoded := header (UInt8.ofBitVec (s.cpu.mem.read8 k.args)) n
  let g := entry.geometry
  have codeValid : (codeRegion 120 k).Valid := g.validReads _ (by simp [reads, k])
  have srcValid : (inputRegion k).Valid := input_valid g
  have dstValid : (outputRegion k).Valid := output_valid g
  have lenbound : 0 < len := headerSize_pos n
  have away (i : Nat) (hi : i < 30) : site b i ≠ r := by
    intro eq
    apply g.resumeOutside
    change (codeRegion 120 k).Contains r
    rw [← eq]
    exact inside_offset codeValid (by change 4 * i < 120; omega)
  have dstCode (i : Nat) (hi : i < size k) (j : Nat) (hj : j < 120) :
      atOffset d i ≠ atOffset b j :=
    noOverlap (g.destinationSeparate (codeRegion 120 k) (by simp [reads, k]))
      (output_contains g (inside_offset dstValid hi)) (inside_offset codeValid hj)
  have writtenCode (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 120) :
      atOffset w i ≠ atOffset b j :=
    noOverlap (g.writtenSeparate (codeRegion 120 k) (by simp [reads, k]))
      (inside_offset g.validWritten hi) (inside_offset codeValid hj)
  have dstWritten (i : Nat) (hi : i < size k) (j : Nat) (hj : j < 8) :
      atOffset d i ≠ atOffset w j :=
    noOverlap g.outputsSeparate (output_contains g (inside_offset dstValid hi))
      (inside_offset g.validWritten hj)
  have dstSrc (i : Nat) (hi : i < size k) (j : Nat) (hj : j < n) :
      atOffset d i ≠ atOffset src j :=
    noOverlap (g.destinationSeparate (srcRegion k) (by simp [reads, k]))
      (output_contains g (inside_offset dstValid hi)) (input_contains g (inside_offset srcValid hj))
  have writtenSrc (i : Nat) (hi : i < 8) (j : Nat) (hj : j < n) :
      atOffset w i ≠ atOffset src j :=
    noOverlap (g.writtenSeparate (srcRegion k) (by simp [reads, k]))
      (inside_offset g.validWritten hi) (input_contains g (inside_offset srcValid hj))
  let a := afterArguments b s.cpu
  have aSrc : reg a 0 = src := by
    change reg s.cpu 0 + sourceWord s.cpu = _
    simp [src, input, k, key, atOffset, sourceWord]
  have aDst : reg a 2 = d := by
    change reg s.cpu 2 + destinationWord s.cpu = _
    simp [d, output, k, key, atOffset, destinationWord]
  have aCount : (reg a 4).toNat = n := rfl
  have aInit : reg a 6 = d := aDst
  have aTag : reg a 5 = (UInt8.ofBitVec (s.cpu.mem.read8 k.args)).toBitVec.zeroExtend 64 := rfl
  have aWritten : reg a 3 = w := rfl
  have aMem : a.mem = s.cpu.mem := rfl
  have args : Segment b r s.cpu (argumentsTrace b k.args) a :=
    readArguments (by simpa [site, atOffset, b] using entry.pc) away entry.image entry.live
      (entry.argsRead 16 (by decide)) (entry.argsRead 24 (by decide))
      (entry.argsRead 8 (by decide)) entry.tagRead
  obtain ⟨h, headerSteps, hFacts⟩ := emitHeader (UInt8.ofBitVec (s.cpu.mem.read8 k.args)) rfl away
      (show Image b a.mem from entry.image) (show a.status = .Running from entry.live)
      aCount aTag
      (fun i hi => by
        rw [aMem, aDst]
        exact entry.destinationWrite i (by change i < len + n; omega))
      (fun i hi => by
        rw [aDst]
        exact dstCode i (by change i < len + n; omega))
  rw [aDst] at headerSteps
  have hSrc : reg h 0 = src := hFacts.src.trans aSrc
  have hDst : reg h 2 = atOffset d len := by rw [hFacts.dst, aDst]
  have hCount : (reg h 4).toNat = n := by rw [hFacts.bytes, aCount]
  have hInit : reg h 6 = d := hFacts.initialDst.trans aInit
  have hWritten : reg h 3 = w := hFacts.lengthOut.trans aWritten
  have hMem : h.mem = writeSpan s.cpu.mem d encoded := by rw [hFacts.memory, aMem, aDst]
  have hPerm : h.mem.perm = s.cpu.mem.perm := by rw [hMem, spanPerm]
  have hCan : h.mem.canWrite (reg h 3) 8 = true := by rw [hWritten, writePermUnchanged hPerm]; exact entry.writtenWrite
  have hApart : ∀ i < 8, ∀ j < 120, atOffset (reg h 3) i ≠ atOffset b j := by
    rw [hWritten]; exact writtenCode
  have countSteps := publishCount (resume := r) hFacts.finished away hFacts.image hFacts.live hCan hApart
  rw [hWritten] at countSteps
  let c := afterCount b h
  have total : reg h 2 - reg h 6 + reg h 4 = BitVec.ofNat 64 (size k) := by
    have countBits : reg h 4 = BitVec.ofNat 64 n := by
      have bound := (reg h 4).isLt
      rw [hCount] at bound
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, hCount]
    rw [hDst, hInit, countBits]
    simp only [size, atOffset, len, show n = k.count from rfl, BitVec.ofNat_add]
    bv_omega
  have cMem : c.mem = h.mem.write64 w (BitVec.ofNat 64 (size k)) := by
    change h.mem.write64 (reg h 3) _ = _
    rw [hWritten, total]
  have cPerm : c.mem.perm = s.cpu.mem.perm := by rw [cMem, wordPerm, hPerm]
  have cSrc : reg c 0 = src := hSrc
  have cDst : reg c 2 = atOffset d len := hDst
  have cCount : (reg c 4).toNat = n := hCount
  have cImg : Image b c.mem := by rw [cMem]; exact preserveImage64 hFacts.image writtenCode _
  have cLive : c.status = .Running := hFacts.live
  have cPC : c.pc = site b (if n = 0 then 28 else 24) := by
    change site b (if reg h 4 = 0 then 28 else 24) = _
    have eq : reg h 4 = 0 ↔ n = 0 := by
      constructor
      · intro heq
        rw [← hCount, heq]
        rfl
      · intro heq
        apply BitVec.eq_of_toNat_eq
        rw [hCount, heq]
        rfl
    simp only [eq]
  have loan : CopyLoan b n c := by
    refine ⟨cCount, cPC, cImg, cLive, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [cSrc, cMem, hMem]
      exact wordReadPerm _ _ _ _ _ (spanReadPerm _ _ _ _ _ (entry.sourceRead i hi))
    · intro i hi
      rw [cDst, offset_add, writePermUnchanged cPerm]
      exact entry.destinationWrite (len + i) (by change len + i < len + n; omega)
    · intro i hi j hj
      rw [cDst, cSrc, offset_add]
      exact (dstSrc (len + j) (by change len + j < len + n; omega) i hi).symm
    · intro i hi j hj
      rw [cDst, offset_add]
      exact dstCode (len + i) (by change len + i < len + n; omega) j hj
    · intro i hi j hj same
      rw [cDst, offset_add, offset_add] at same
      have equiv := offset_unique dstValid (show len + i < len + n by omega)
        (show len + j < len + n by omega) same
      omega
  obtain ⟨v, body, copied⟩ := copyLoop (resume := r) away loan
  rw [cDst, cSrc] at body
  have frameA := argumentsFrame b s.cpu
  have frameV := frameA.trans <| hFacts.frame.trans <| (countFrame b h).trans copied.core
  have link : reg v 30 = r := (frameV.1 30 (by decide)).trans entry.link
  have ending := finish copied.pc away copied.image copied.live link
  let t := returned r v
  have frameT : CoreFrame s.cpu t := frameV.trans <| (frameReg v 0 0 (by decide)).trans (framePC _ _)
  have tPerm : t.mem.perm = s.cpu.mem.perm := copied.permissions.trans cPerm
  have cpuFrame : frame s { s with cpu := t } := ⟨frameT.1, frameT.2, tPerm, rfl, rfl, rfl⟩
  have sp : t.sp = s.cpu.sp := by
    have same := congrArg Arm64.State.sp frameT.2
    exact same
  have runs : Steps b r s.cpu (trace k) t := by
    simpa only [trace, List.append_assoc] using
      (((args.join headerSteps).join countSteps).join body).appendTo ending
  have word : t.mem.read64 w = BitVec.ofNat 64 (size k) := by
    change v.mem.read64 w = _
    rw [read64Ext v.mem c.mem w ?_, cMem, wordRoundtrip]
    intro i hi
    apply copied.unchanged
    intro j hj
    rw [cDst, offset_add]
    exact (dstWritten (len + j) (by change len + j < len + n; omega) i hi).symm
  have bytes : ∀ i < n, t.mem.read8 (atOffset d (len + i)) =
      s.cpu.mem.read8 (atOffset src i) := by
    intro i hi
    have agree := copied.copied i hi
    rw [cSrc, cDst, offset_add, cMem, wordOther, hMem, spanOutside] at agree
    · exact agree
    · intro j hj
      exact (dstSrc j (by rw [show encoded.length = len from header_length ..] at hj; change j < len + n; omega) i hi).symm
    · intro j hj
      exact (writtenSrc j hj i hi).symm
  have headBytes : snapshot t.mem.read8 d len = encoded := by
    apply List.ext_getElem
    · simp [snapshot_length, encoded, len]
    · intro i hi hi'
      have il : i < len := by simpa only [snapshot_length] using hi
      rw [snapshot_item]
      change UInt8.ofBitVec (v.mem.read8 (atOffset d i)) = encoded[i]
      have distinct : ∀ j < encoded.length, ∀ m < encoded.length,
          atOffset d j = atOffset d m → j = m := by
        intro j hj m hm eq
        have el : encoded.length = len := header_length ..
        rw [el] at hj hm
        exact offset_unique dstValid (show j < len + n by omega) (show m < len + n by omega) eq
      have apartWritten (j : Nat) (hj : j < 8) : atOffset d i ≠ atOffset w j :=
        dstWritten i (show i < len + n by omega) j hj
      have apartCopy (j : Nat) (hj : j < n) : atOffset d i ≠ atOffset (reg c 2) j := by
        rw [cDst, offset_add]
        intro same
        have := offset_unique dstValid (show i < len + n by omega)
          (show len + j < len + n by omega) same
        omega
      rw [copied.unchanged _ apartCopy, cMem, wordOther _ _ _ _ apartWritten, hMem,
        spanRead _ _ _ distinct i hi']
  have outputFrame : ∀ addr, ¬ (writtenRegion k).Contains addr → ¬ (outputRegion k).Contains addr →
      t.mem.read8 addr = s.cpu.mem.read8 addr := by
    intro addr outW outDst
    change v.mem.read8 addr = _
    rw [copied.unchanged, cMem, wordOther, hMem, spanOutside]
    · intro i hi eq
      apply outDst
      rw [eq]
      have el : encoded.length = len := header_length ..
      exact inside_offset dstValid (show i < len + n by omega)
    · intro i hi eq
      apply outW
      rw [eq]
      exact inside_offset g.validWritten hi
    · intro i hi eq
      apply outDst
      rw [eq, cDst, offset_add]
      exact inside_offset dstValid (show len + i < len + n by omega)
  let target : State := { s with cpu := t }
  exact ⟨⟨target, ⟨runs, rfl, rfl, rfl⟩, rfl, ⟨rfl, copied.live, sp, cpuFrame⟩,
    output_of_bytes (m := machine os) k s target word headBytes bytes, ⟨cpuFrame, outputFrame⟩⟩⟩

end Quic.DerWrap.ARM64
