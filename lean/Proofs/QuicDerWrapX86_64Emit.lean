import Proofs.QuicDerWrapX86_64Finish

namespace Quic.DerWrap.X86_64

open X86 Quic.Baseline

set_option maxHeartbeats 2000000

def writeSpan (m : Mem) (d : Val) : List UInt8 → Mem
  | [] => m
  | b :: bs => writeSpan (m.write d b.toBitVec) (d+1) bs

def headerTrace (base dest : Val) (n : Nat) : List Access :=
  [writeAt base 15 3 dest 1, plain base 18 3, plain base 21 3,
    plain base 24 7, plain base 31 2] ++
  (if n < 128 then [] else
    [plain base 33 7, plain base 40 2] ++
    (if n < 256 then mediumTrace base (dest+1) else longTrace base (dest+1))) ++
  lengthTrace base (atOffset dest (headerSize n - 1))

structure HeaderResult (base : Val) (s t : Cpu) (tag : UInt8) (n : Nat) : Prop where
  pc : t.rip = atOffset base 83
  src : t.regs.rdi = s.regs.rdi
  dst : t.regs.rdx = atOffset s.regs.rdx (headerSize n)
  count : t.regs.r8.toNat = n
  written : t.regs.rcx = s.regs.rcx
  sp : t.regs.rsp = s.regs.rsp
  total : t.regs.rax = BitVec.ofNat 64 (headerSize n + n)
  memory : t.mem = writeSpan s.mem s.regs.rdx (header tag n)
  live : t.ms = s.ms
  core : CoreFrame s t

theorem emitHeader (img : Image base s) (pc : s.cpu.rip = atOffset base 15)
    (away : ∀ i < 111, atOffset base i ≠ resume) (live : s.cpu.ms = none)
    (canon68 : canonical (atOffset base 68) = true)
    (canon62 : canonical (atOffset base 62) = true)
    (tag : s.cpu.regs.r9.setWidth 8 = t.toBitVec) (count : s.cpu.regs.r8.toNat = n)
    (apart : ∀ j < headerSize n, ∀ i < image.length,
      atOffset s.cpu.regs.rdx j ≠ atOffset base i) :
    ∃ v : Cpu, Segment base resume s (headerTrace base s.cpu.regs.rdx n) {s with cpu := v} ∧
      HeaderResult base s.cpu v t n := by
  let a : State := {s with cpu := tagStored base s.cpu}
  let b : State := {s with cpu := selected128 base a.cpu}
  have apart0 : ∀ i < image.length, s.cpu.regs.rdx ≠ atOffset base i := by
    intro i hi
    simpa [atOffset] using apart 0 (headerSize_pos n) i hi
  have first := storeTag pc away img live apart0
  have afterTag : Image base a := preserveImage img apart0 _
  have cmp := select128 (s := a) afterTag rfl away live canon68
  have afterSmall : Image base b := afterTag
  have low : s.cpu.regs.r8.setWidth 8 = (UInt8.ofNat n).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [count]
  have high : (s.cpu.regs.r8 >>> (8 : Nat)).setWidth 8 = (UInt8.ofNat (n/256)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, count]
  have bits : s.cpu.regs.r8 = BitVec.ofNat 64 n := by
    rw [← count]
    simp
  have hlength (x : Nat) (hx : x < headerSize n) :
      ∀ i < image.length, atOffset s.cpu.regs.rdx x ≠ atOffset base i := apart x hx
  by_cases sh : n < 128
  · have bpc : b.cpu.rip = atOffset base 68 := by simp [b, a, selected128, compare128, tagStored, count, sh]
    have bApart : ∀ i < image.length, b.cpu.regs.rdx ≠ atOffset base i :=
      hlength 1 (by simp [headerSize, sh])
    have last := emitLength afterSmall bpc away live bApart
    refine ⟨afterLength base b.cpu, ?_, ?_⟩
    · simpa [headerTrace, headerSize, sh, b, a, tagStored, atOffset, List.append_assoc] using
        (first.join cmp).join last
    · refine ⟨rfl, rfl, ?_, count, rfl, rfl, ?_, ?_, rfl, ⟨rfl, rfl⟩⟩
      · simp [afterLength, addCount, subtractStart, grabEnd, incrementDestination, lowStore,
          b, a, selected128, compare128, tagStored, headerSize, sh, atOffset, BitVec.add_assoc]
      · simp only [afterLength, addCount, subtractStart, grabEnd, incrementDestination, lowStore,
          b, a, selected128, compare128, tagStored, headerSize, if_pos sh, BitVec.ofNat_add]
        rw [bits]
        bv_omega
      · simp [afterLength, addCount, subtractStart, grabEnd, incrementDestination, lowStore,
          b, a, selected128, compare128, tagStored, header, lengthOctets, sh, writeSpan, tag, low]
  · let c : State := {s with cpu := selected256 base b.cpu}
    have bpc : b.cpu.rip = atOffset base 33 := by simp [b, a, selected128, compare128, tagStored, count, sh]
    have cmp₂ := select256 (s := b) afterSmall bpc away live canon62
    have cImg : Image base c := afterSmall
    by_cases md : n < 256
    · let d : State := {s with cpu := incrementDestination base 68 (marker128 base c.cpu)}
      have cpc : c.cpu.rip = atOffset base 62 := by
        simp [c, b, a, selected256, compare256, selected128, compare128, tagStored, count, md]
      have cApart : ∀ i < image.length, c.cpu.regs.rdx ≠ atOffset base i :=
        hlength 1 (by simp [headerSize, sh, md])
      have marker := emitMedium cImg cpc away live cApart
      have dImg : Image base d := preserveImage cImg cApart 129
      have dDst : d.cpu.regs.rdx = atOffset s.cpu.regs.rdx 2 := by
        change (s.cpu.regs.rdx + 1) + 1 = _
        rw [atOffset, BitVec.add_assoc]
        rfl
      have last := emitLength dImg rfl away live (dDst ▸ hlength 2 (by simp [headerSize, sh, md]))
      refine ⟨afterLength base d.cpu, ?_, ?_⟩
      · simpa [headerTrace, headerSize, sh, md, dDst, List.append_assoc] using
          (((first.join cmp).join cmp₂).join marker).join last
      · refine ⟨rfl, rfl, ?_, count, rfl, rfl, ?_, ?_, rfl, ⟨rfl, rfl⟩⟩
        · change d.cpu.regs.rdx + 1 = _
          rw [dDst]
          change atOffset s.cpu.regs.rdx _ + BitVec.ofNat 64 1 = _
          rw [offsetAdvance]
          simp [headerSize, sh, md]
        · simp only [afterLength, addCount, subtractStart, grabEnd, incrementDestination, lowStore,
            d, c, b, a, marker128, selected256, compare256, selected128, compare128, tagStored,
            headerSize, sh, md, BitVec.ofNat_add, if_false, if_true]
          rw [bits]
          bv_omega
        · simp [afterLength, addCount, subtractStart, grabEnd, incrementDestination, lowStore,
            d, c, b, a, marker128, selected256, compare256, selected128, compare128, tagStored,
            header, lengthOctets, sh, md, writeSpan, tag, low]
    · let d : State := {s with cpu := longHeader base c.cpu}
      have cpc : c.cpu.rip = atOffset base 42 := by
        simp [c, b, a, selected256, compare256, selected128, compare128, tagStored, count, md]
      have cApart : ∀ j < 2, ∀ i < image.length, atOffset c.cpu.regs.rdx j ≠ atOffset base i := by
        intro j hj i hi
        change atOffset (s.cpu.regs.rdx + 1) j ≠ _
        rw [show s.cpu.regs.rdx + 1 = atOffset s.cpu.regs.rdx 1 from rfl, offset_add]
        exact hlength (1+j) (by simp [headerSize, sh, md]; omega) i hi
      have marker := emitLong cImg cpc away live canon68 cApart
      have dImg : Image base d := by
        have m : Image base {c with cpu := marker256 base c.cpu} :=
          preserveImage cImg (hlength 1 (by simp [headerSize, sh, md])) 130
        have near : ∀ i < image.length, c.cpu.regs.rdx + 1 ≠ atOffset base i := by
          intro i hi
          exact cApart 1 (by decide) i hi
        exact preserveImage m near ((c.cpu.regs.r8 >>> (8 : Nat)).setWidth 8)
      have dDst : d.cpu.regs.rdx = atOffset s.cpu.regs.rdx 3 := by
        change (s.cpu.regs.rdx + 1) + 2 = _
        rw [atOffset, BitVec.add_assoc]
        rfl
      have last := emitLength dImg rfl away live (dDst ▸ hlength 3 (by simp [headerSize, sh, md]))
      refine ⟨afterLength base d.cpu, ?_, ?_⟩
      · simpa [headerTrace, headerSize, sh, md, dDst, List.append_assoc] using
          (((first.join cmp).join cmp₂).join marker).join last
      · refine ⟨rfl, rfl, ?_, count, rfl, rfl, ?_, ?_, rfl, ⟨rfl, rfl⟩⟩
        · change d.cpu.regs.rdx + 1 = _
          rw [dDst]
          change atOffset s.cpu.regs.rdx _ + BitVec.ofNat 64 1 = _
          rw [offsetAdvance]
          simp [headerSize, sh, md]
        · simp only [afterLength, addCount, subtractStart, grabEnd, incrementDestination, lowStore,
            d, c, b, a, longHeader, skipHigh, highStore, highShift, highSource, marker256,
            selected256, compare256, selected128, compare128, tagStored, Cpu.undefBit,
            headerSize, sh, md, BitVec.ofNat_add, if_false, if_true]
          rw [bits]
          bv_omega
        · simp [afterLength, addCount, subtractStart, grabEnd, incrementDestination, lowStore,
            d, c, b, a, longHeader, skipHigh, highStore, highShift, highSource, marker256,
            selected256, compare256, selected128, compare128, tagStored, Cpu.undefBit,
            header, lengthOctets, sh, md, writeSpan, tag, low, high, BitVec.add_assoc]

end Quic.DerWrap.X86_64
