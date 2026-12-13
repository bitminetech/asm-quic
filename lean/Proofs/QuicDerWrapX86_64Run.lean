import Proofs.QuicDerWrapX86_64Emit

namespace Quic.DerWrap.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def trace (k : Public) : List Access :=
  argumentsTrace k.entry k.args ++ headerTrace k.entry (output k) k.count ++
    publicationTrace k.entry k.written ++
    loopTrace k.entry (input k) (atOffset (output k) (headerSize k.count)) k.count ++
    [plain k.entry 108 2, readAt k.entry 110 1 k.sp 8]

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

private theorem writeOther (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i < n, q ≠ atOffset p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [atOffset] using apart 0 (by omega)
    · intro i hi
      have addr : atOffset (p + 1) i = atOffset p (i+1) := by
        simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [addr]
      exact apart (i+1) (by omega)

private theorem wordOther (m : Mem) (p q v : Val)
    (apart : ∀ i < 8, q ≠ atOffset p i) : (m.writeSize .q p v).read q = m.read q :=
  writeOther m p q v 8 apart

private theorem joinByte (n : Nat) (small : n < 8) (v : BitVec 64) :
    (((v >>> (8 : Nat)) <<< (64 - 8*n)) >>> (64 - 8*n)) <<< (8 : Nat) |||
      (v.setWidth 8).setWidth 64 = (v <<< (64 - 8*(n+1))) >>> (64 - 8*(n+1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi, Bool.true_and]
  by_cases low : i < 8
  · simp [low, show 64 - 8*(n+1) + i < 64 by omega]
  · have cut : 64 - 8*n + (i - 8) = 64 - 8*(n+1) + i := by omega
    have left : ¬ 64 - 8*n + (i-8) < 64 - 8*n := by omega
    have right : ¬ 64 - 8*(n+1) + i < 64 - 8*(n+1) := by omega
    have idx : 8 + (64 - 8*n + (i-8) - (64 - 8*n)) = i := by omega
    rw [cut] at left idx
    simp only [low, left, right, idx, Nat.add_sub_cancel_left, cut, decide_false, decide_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_false]

private theorem writeReadShift (n : Nat) (m : Mem) (a : Val) (v : BitVec 64)
    (count : n ≤ 8) :
    (m.writeN a v n).readN a n = (v <<< (64 - 8*n)) >>> (64 - 8*n) := by
  induction n generalizing m a v with
  | zero =>
    simp only [Mem.readN, Nat.mul_zero, Nat.sub_zero]
    simp
  | succ n ih =>
    have apart (i : Nat) (hi : i < n) : a ≠ atOffset (a + 1) i := by
      intro same
      unfold atOffset at same
      have zero : 1#64 + BitVec.ofNat 64 i = 0 := by bv_omega
      have nat := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reducePow, Nat.reduceMod] at nat
      rw [Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show 1+i < 18446744073709551616 by omega)] at nat
      change 1 + i = 0 at nat
      omega
    have byte : ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a = v.setWidth 8 := by
      rw [writeOther _ _ _ _ _ apart]
      simp [Mem.read, Mem.write]
    change ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).readN (a+1) n <<< (8 : Nat) |||
      (((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a).setWidth 64 = _
    rw [ih _ _ _ (by omega), byte]
    exact joinByte n (by omega) v

private theorem wordRoundtrip (m : Mem) (a v : Val) : (m.writeSize .q a v).readSize .q a = v := by
  simpa [Mem.writeSize, Mem.readSize, Size.bytes] using writeReadShift 8 m a v (by decide)

theorem addrStep (a : Word) (i : Nat) : atOffset (a + 1) i = atOffset a (i + 1) := by
  change atOffset (atOffset a 1) i = atOffset a (i + 1)
  rw [offset_add, Nat.add_comm 1 i]

theorem spanOutside (m : Mem) (dst : Word) (xs : List UInt8) (p : Word)
    (outside : ∀ i < xs.length, p ≠ atOffset dst i) :
    (writeSpan m dst xs).read p = m.read p := by
  induction xs generalizing m dst with
  | nil => rfl
  | cons x xs ih =>
    rw [writeSpan, ih, Mem.read_write_ne]
    · simpa only [atOffset, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using outside 0 (by simp)
    · intro i hi
      rw [addrStep]
      exact outside (i + 1) (by simp; omega)

theorem spanRead (m : Mem) (dst : Word) (xs : List UInt8)
    (unique : ∀ i < xs.length, ∀ j < xs.length, atOffset dst i = atOffset dst j → i = j)
    (i : Nat) (inside : i < xs.length) :
    (writeSpan m dst xs).read (atOffset dst i) = xs[i].toBitVec := by
  induction xs generalizing m dst i with
  | nil => simp at inside
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [writeSpan, spanOutside]
      · simp [atOffset, Mem.read_write_same]
      · intro j hj eq
        have same : atOffset dst 0 = atOffset dst (j + 1) := by
          rw [← addrStep]
          simpa only [atOffset, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using eq
        have := unique 0 (by simp) (j + 1) (by simp; omega) same
        omega
    | succ i =>
      have shifted : atOffset dst (i + 1) = atOffset (dst + 1) i := by
        exact (addrStep dst i).symm
      simp only [writeSpan, List.getElem_cons_succ, shifted]
      apply ih
      · intro j hj k hk e
        have e' : atOffset dst (j + 1) = atOffset dst (k + 1) := by
          rw [← addrStep, ← addrStep]
          exact e
        have h := unique (j + 1) (by simp; omega) (k + 1) (by simp; omega) e'
        omega

private theorem readWordExt (m m' : Mem) (p : Val)
    (fixed : ∀ i < 8, m.read (atOffset p i) = m'.read (atOffset p i)) :
    m.readSize .q p = m'.readSize .q p := by
  have aux (n : Nat) (h : ∀ i < n, m.read (atOffset p i) = m'.read (atOffset p i)) :
      m.readN p n = m'.readN p n := by
    clear fixed
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      simp only [Mem.readN]
      rw [ih]
      · have same := h 0 (by omega)
        simp only [atOffset, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at same
        rw [same]
      · intro i hi
        rw [addrStep]
        exact h (i+1) (by omega)
  exact aux 8 fixed

private theorem publicationFrame (base : Val) (s : Cpu) : CoreFrame s (loopEntry base s) := by
  cases s
  exact ⟨rfl,rfl⟩

private theorem tailFrame (base resume : Val) (s : Cpu) :
    CoreFrame s (retired resume (cleared base s)) := by
  cases s
  exact ⟨rfl,rfl⟩

theorem execute (entry : Loaded os l s) : Nonempty (Execution os l s) := by
  let k := key l s
  let b := l.actualEntry
  let r := continuation l
  let n := k.count
  let d := output k
  let src := input k
  let w := k.written
  let len := headerSize n
  let encoded := header (UInt8.ofBitVec (s.cpu.mem.read k.args)) n
  let g : Geometry os.profile 111 k := entry.geometry
  have codeValid : (codeRegion 111 k).Valid := g.validReads _ (by simp [reads, k])
  have srcValid : (inputRegion k).Valid := input_valid g
  have dstValid : (outputRegion k).Valid := output_valid g
  have lenbound : 0 < len := headerSize_pos n
  have away (i : Nat) (hi : i < 111) : atOffset b i ≠ r := by
    intro eq
    apply g.resumeOutside
    change (codeRegion 111 k).Contains r
    rw [← eq]
    exact inside_offset codeValid hi
  have dstCode (i : Nat) (hi : i < size k) (j : Nat) (hj : j < 111) :
      atOffset d i ≠ atOffset b j :=
    noOverlap (g.destinationSeparate (codeRegion 111 k) (by simp [reads, k]))
      (output_contains g (inside_offset dstValid hi)) (inside_offset codeValid hj)
  have writtenCode (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 111) :
      atOffset w i ≠ atOffset b j :=
    noOverlap (g.writtenSeparate (codeRegion 111 k) (by simp [reads, k]))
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
  have canon (i : Nat) (hi : i < 111) : canonical (atOffset b i) = true := entry.canonicalCode i hi
  let a : State := {s with cpu := afterArguments b s.cpu}
  have aSrc : a.cpu.regs.rdi = src := by
    change s.cpu.regs.rdi + sourceWord s.cpu = _
    simp [src, input, k, key, atOffset, sourceWord]
  have aDst : a.cpu.regs.rdx = d := by
    change s.cpu.regs.rdx + destinationWord s.cpu = _
    simp [d, output, k, key, atOffset, destinationWord]
  have aCount : a.cpu.regs.r8.toNat = n := rfl
  have aTag : a.cpu.regs.r9.setWidth 8 = s.cpu.mem.read k.args := by
    change (Value.writeView .b s.cpu.regs.r9 (tagWord s.cpu)).setWidth 8 = _
    have byteView (v : Val) (x : Byte) :
        (Value.writeView .b v (x.zeroExtend 64)).setWidth 8 = x := by
      simp [Value.writeView, Value.trunc, Size.mask]
      bv_decide
    exact byteView _ _
  have aWritten : a.cpu.regs.rcx = w := rfl
  have aMem : a.cpu.mem = s.cpu.mem := rfl
  have args : Segment b r s (argumentsTrace b k.args) a :=
    readArguments (by simpa [atOffset, b] using entry.pc) away entry.image entry.live
  obtain ⟨hv, headerSteps, hFacts⟩ := emitHeader (s := a) (resume := r) (base := b)
    (show Image b a from entry.image) rfl away entry.live (canon 68 (by decide)) (canon 62 (by decide))
    (show a.cpu.regs.r9.setWidth 8 = (UInt8.ofBitVec (s.cpu.mem.read k.args)).toBitVec from aTag) aCount
    (fun i hi => by rw [aDst]; exact dstCode i (by change i < len + n; omega))
  rw [aDst] at headerSteps
  let h : State := {s with cpu := hv}
  have hSrc : h.cpu.regs.rdi = src := hFacts.src.trans aSrc
  have hDst : h.cpu.regs.rdx = atOffset d len := by change hv.regs.rdx = _; rw [hFacts.dst, aDst]
  have hCount : h.cpu.regs.r8.toNat = n := hFacts.count
  have hWritten : h.cpu.regs.rcx = w := hFacts.written.trans aWritten
  have hMem : h.cpu.mem = writeSpan s.cpu.mem d encoded := by
    change hv.mem = _
    rw [hFacts.memory, aMem, aDst]
  have hImg : Image b h := by
    intro i hi
    refine ⟨?_, (entry.image i hi).2⟩
    rw [hMem, spanOutside, (entry.image i hi).1]
    intro j hj
    exact (dstCode j (by rw [show encoded.length = len from header_length ..] at hj; change j < len + n; omega)
      i hi).symm
  have hApart : ∀ i < 8, ∀ j < 111, atOffset h.cpu.regs.rcx i ≠ atOffset b j := by
    rw [hWritten]; exact writtenCode
  have pubImg : Image b {h with cpu := published b h.cpu} := by
    intro i hi
    refine ⟨?_, (hImg i hi).2⟩
    change (h.cpu.mem.writeSize .q h.cpu.regs.rcx h.cpu.regs.rax).read (atOffset b i) = _
    rw [wordOther, (hImg i hi).1]
    exact fun j hj => (hApart j hj i hi).symm
  have countSteps := publish (resume := r) hImg pubImg hFacts.pc away
    (hFacts.live.trans entry.live) (canon 108 (by decide))
  rw [hWritten] at countSteps
  let c : State := {h with cpu := loopEntry b h.cpu}
  have cMem : c.cpu.mem = h.cpu.mem.writeSize .q w (BitVec.ofNat 64 (size k)) := by
    change h.cpu.mem.writeSize .q h.cpu.regs.rcx h.cpu.regs.rax = _
    rw [hWritten]
    congr 1
    exact hFacts.total
  have cSrc : c.cpu.regs.rdi = src := hSrc
  have cDst : c.cpu.regs.rdx = atOffset d len := hDst
  have cCount : c.cpu.regs.r8.toNat = n := hCount
  have cImg : Image b c := pubImg
  have cLive : c.cpu.ms = none := hFacts.live.trans entry.live
  have cPC : c.cpu.rip = atOffset b (if n = 0 then 108 else 91) := by
    change atOffset b (if h.cpu.regs.r8 = 0 then 108 else 91) = _
    have eq : h.cpu.regs.r8 = 0 ↔ n = 0 := by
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
    refine ⟨cCount, cPC, cImg, cLive, ?_, ?_, ?_⟩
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
  obtain ⟨v, body, copied⟩ := copyLoop (resume := r) (canon 91 (by decide)) away loan
  rw [cDst, cSrc] at body
  have beforeTail : CoreFrame s.cpu v.cpu :=
    (argumentsFrame b s.cpu).trans <| hFacts.core.trans <|
      (publicationFrame b h.cpu).trans copied.core
  have stackV : v.cpu.regs.rsp = k.sp := copied.stack.trans hFacts.sp
  have preservesStack (i : Nat) (hi : i < 8) :
      v.cpu.mem.read (atOffset k.sp i) = s.cpu.mem.read (atOffset k.sp i) := by
    have loc : (stackRegion os.profile k).Contains (atOffset k.sp i) :=
      inside_offset (g.validReads _ (by simp [reads])) (by cases os <;> exact hi)
    have apartD (j : Nat) (hj : j < size k) : atOffset k.sp i ≠ atOffset d j :=
      (noOverlap (g.destinationSeparate _ (by simp [reads]))
        (output_contains g (inside_offset dstValid hj)) loc).symm
    have apartW (j : Nat) (hj : j < 8) : atOffset k.sp i ≠ atOffset w j :=
      (noOverlap (g.writtenSeparate _ (by simp [reads])) (inside_offset g.validWritten hj) loc).symm
    rw [copied.unchanged, cMem, wordOther _ _ _ _ apartW, hMem, spanOutside]
    · intro j hj
      exact apartD j (by rw [show encoded.length = len from header_length ..] at hj; change j < len + n; omega)
    · intro j hj
      rw [cDst, offset_add]
      exact apartD (len + j) (by change len + j < len + n; omega)
  have link : v.cpu.mem.readSize .q v.cpu.regs.rsp = r := by
    rw [stackV, readWordExt _ _ _ preservesStack]
    exact entry.link
  have ending := successTail v copied.pc away copied.image copied.live entry.returnCanonical link
  rw [stackV] at ending
  let t : State := {v with cpu := retired r (cleared b v.cpu)}
  have core : CoreFrame s.cpu t.cpu := beforeTail.trans (tailFrame b r v.cpu)
  have sameState : {t with cpu := s.cpu} = s :=
    congrArg (fun state : State => {state with cpu := s.cpu}) copied.metadata
  have cpuFrame : frame s t := ⟨core.1, core.2, sameState⟩
  have runs : Steps b r s (trace k) t := by
    simpa only [trace, List.append_assoc] using
      (((args.join headerSteps).join countSteps).join body).appendTo ending
  have word : t.cpu.mem.readSize .q w = BitVec.ofNat 64 (size k) := by
    change v.cpu.mem.readSize .q w = _
    rw [readWordExt v.cpu.mem c.cpu.mem w ?_, cMem, wordRoundtrip]
    intro i hi
    apply copied.unchanged
    intro j hj
    rw [cDst, offset_add]
    exact (dstWritten (len + j) (by change len + j < len + n; omega) i hi).symm
  have bytes : ∀ i < n, t.cpu.mem.read (atOffset d (len + i)) =
      s.cpu.mem.read (atOffset src i) := by
    intro i hi
    have agree := copied.copied i hi
    rw [cSrc, cDst, offset_add, cMem, wordOther, hMem, spanOutside] at agree
    · exact agree
    · intro j hj
      exact (dstSrc j (by rw [show encoded.length = len from header_length ..] at hj; change j < len + n; omega) i hi).symm
    · intro j hj
      exact (writtenSrc j hj i hi).symm
  have headBytes : snapshot t.cpu.mem.read d len = encoded := by
    apply List.ext_getElem
    · simp [snapshot_length, encoded, len]
    · intro i hi hi'
      have il : i < len := by simpa only [snapshot_length] using hi
      rw [snapshot_item]
      change UInt8.ofBitVec (v.cpu.mem.read (atOffset d i)) = encoded[i]
      have distinct : ∀ j < encoded.length, ∀ m < encoded.length,
          atOffset d j = atOffset d m → j = m := by
        intro j hj m hm eq
        have el : encoded.length = len := header_length ..
        rw [el] at hj hm
        exact offset_unique dstValid (show j < len + n by omega) (show m < len + n by omega) eq
      have apartWritten (j : Nat) (hj : j < 8) : atOffset d i ≠ atOffset w j :=
        dstWritten i (show i < len + n by omega) j hj
      have apartCopy (j : Nat) (hj : j < n) : atOffset d i ≠ atOffset c.cpu.regs.rdx j := by
        rw [cDst, offset_add]
        intro same
        have := offset_unique dstValid (show i < len + n by omega)
          (show len + j < len + n by omega) same
        omega
      rw [copied.unchanged _ apartCopy, cMem, wordOther _ _ _ _ apartWritten, hMem,
        spanRead _ _ _ distinct i hi']
  have outputFrame : ∀ addr, ¬ (writtenRegion k).Contains addr → ¬ (outputRegion k).Contains addr →
      t.cpu.mem.read addr = s.cpu.mem.read addr := by
    intro addr outW outDst
    change v.cpu.mem.read addr = _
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
  have sp : t.cpu.regs.rsp = atOffset s.cpu.regs.rsp 8 := by
    change atOffset v.cpu.regs.rsp 8 = _
    rw [stackV]
    rfl
  exact ⟨⟨t, runs, rfl, ⟨rfl, copied.live, sp, cpuFrame⟩,
    output_of_bytes (m := machine os) k s t word headBytes bytes, ⟨cpuFrame, outputFrame⟩⟩⟩

end Quic.DerWrap.X86_64
