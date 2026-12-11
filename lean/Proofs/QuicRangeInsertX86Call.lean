import Expected.QuicRangeInsertX86Call
import Proofs.QuicRangeInsertX86Exit

namespace Quic.RangeInsert.X86_64
open X86

private theorem scaled (idx : Val) :
    idx <<< (4 : Nat) = BitVec.ofNat 64 (16 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem cursorDec (a : Val) (positive : 0 < a.toNat) :
    (a - 1).toNat = a.toNat - 1 := by
  apply BitVec.toNat_sub_of_le
  simpa [BitVec.le_def] using (show 1 ≤ a.toNat by omega)

private theorem pairAddr (space idx : Val) :
    (idx <<< (4 : Nat)) + space = rangeAddr space idx.toNat - 80 := by
  rw [scaled]
  unfold rangeAddr
  bv_omega

private structure Head (base space idx pn count stack retAddr : Val) (cursor : Nat) (s : Cpu) : Prop where
  image : HasImage base s.mem
  live : s.ms = none
  pc : s.rip = addr base 39
  spaceReg : s.regs.rdi = space
  indexReg : s.regs.rsi = idx
  pnReg : s.regs.rdx = pn
  countReg : s.regs.r8 = count
  cursorReg : s.regs.r9.toNat = cursor
  stackReg : s.regs.rsp = stack
  returnWord : returnAddress s = retAddr

private theorem copyStep {base space idx pn count stack retAddr : Val} {cursor : Nat} {s : Cpu}
    (head : Head base space idx pn count stack retAddr cursor s) (cap : cursor < 12)
    (more : idx.toNat < cursor) (canon : canonical (addr base 39) = true)
    (ends : EndpointApart base s) :
    ∃ t, Traced base (iterationTrace base (rangeAddr space cursor - 80)) s t ∧
      Head base space idx pn count stack retAddr (cursor - 1) t ∧
      t.mem = copyRange s.mem space cursor ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  have address : pairBase s = rangeAddr space cursor - 80 := by
    unfold pairBase
    rw [pairAddr, head.spaceReg, head.cursorReg]
  have loAddr : pairBase s + 80 = rangeAddr space cursor := by rw [address]; bv_omega
  have hiAddr : pairBase s + 88 = rangeAddr space cursor + 8 := by rw [address]; bv_omega
  obtain ⟨loImage, loStack⟩ := ends cursor cap 0 (.inl rfl)
  obtain ⟨hiImage, hiStack⟩ := ends cursor cap 8 (.inr rfl)
  rw [head.spaceReg] at loImage loStack
  change Apart base (rangeAddr space cursor + 0#64) at loImage
  change StackApart s (rangeAddr space cursor + 0#64) at loStack
  rw [BitVec.add_zero] at loImage loStack
  rw [head.spaceReg] at hiImage hiStack
  have gt : s.regs.rsi.toNat < s.regs.r9.toNat := by rw [head.indexReg, head.cursorReg]; exact more
  obtain ⟨t, run, pc, live, mem, dec, regs⟩ :=
    iteration_traced base s head.image head.live head.pc canon gt (loAddr.symm ▸ loImage) (hiAddr.symm ▸ hiImage)
  have memEq : t.mem = copyRange s.mem space cursor := by
    rw [mem]
    unfold copied copyRange
    dsimp only
    rw [loAddr, hiAddr]
    rw [show pairBase s + 64 = rangeAddr space cursor - 16 by rw [address]; bv_omega,
      show pairBase s + 72 = rangeAddr space cursor - 8 by rw [address]; bv_omega]
  have img : HasImage base t.mem := by
    rw [memEq]
    unfold copyRange
    exact keepImage _ _ _ _ (keepImage _ _ _ _ head.image loImage) hiImage
  have spEq : t.regs.rsp = s.regs.rsp := regs .rsp (by decide) (by decide) (by decide) (by decide)
  let lo := {s with mem := s.mem.writeSize .q (rangeAddr space cursor) (s.mem.readSize .q (rangeAddr space cursor - 16))}
  have hiRet : t.mem.readSize .q s.regs.rsp = returnAddress lo := by
    rw [memEq]
    exact retStore lo (rangeAddr space cursor + 8) (s.mem.readSize .q (rangeAddr space cursor - 8)) hiStack
  have retEq : returnAddress t = returnAddress s := by
    unfold returnAddress
    rw [spEq, hiRet]
    exact retStore s _ _ loStack
  rw [address] at run
  refine ⟨t, run, ⟨img, live, pc, ?_, ?_, ?_, ?_, ?_, spEq.trans head.stackReg,
    retEq.trans head.returnWord⟩, memEq, ?_⟩
  · exact (regs .rdi (by decide) (by decide) (by decide) (by decide)).trans head.spaceReg
  · exact (regs .rsi (by decide) (by decide) (by decide) (by decide)).trans head.indexReg
  · exact (regs .rdx (by decide) (by decide) (by decide) (by decide)).trans head.pnReg
  · exact (regs .r8 (by decide) (by decide) (by decide) (by decide)).trans head.countReg
  · have pos : 0 < s.regs.r9.toNat := by rw [head.cursorReg]; omega
    rw [dec, cursorDec _ pos, head.cursorReg]
  · intro r h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact regs _ (by decide) (by decide) (by decide) (by decide)

private theorem endpointsAt {base space idx pn count stack retAddr : Val} {cursor cursor' : Nat} {s t : Cpu}
    (head : Head base space idx pn count stack retAddr cursor s)
    (next : Head base space idx pn count stack retAddr cursor' t)
    (ends : EndpointApart base s) : EndpointApart base t := by
  intro j bound half which
  obtain ⟨a, b⟩ := ends j bound half which
  exact ⟨by simpa only [head.spaceReg, next.spaceReg] using a,
    by simpa only [StackApart, head.spaceReg, next.spaceReg, head.stackReg, next.stackReg] using b⟩

private theorem allCopies {base space idx pn count stack retAddr : Val} (fuel cursor : Nat) (s : Cpu)
    (head : Head base space idx pn count stack retAddr cursor s) (cap : cursor < 12)
    (enough : idx.toNat + fuel ≤ cursor) (canon : canonical (addr base 39) = true)
    (ends : EndpointApart base s) :
    ∃ t, Traced base (loopTrace base space cursor fuel) s t ∧
      Head base space idx pn count stack retAddr (cursor - fuel) t ∧
      t.mem = copyRanges space cursor s.mem fuel ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  induction fuel generalizing cursor s with
  | zero => exact ⟨s, .nil s, head, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨mid, run, next, mem, regs⟩ := copyStep head cap (by omega) canon ends
    obtain ⟨t, tail, final, mem', regs'⟩ :=
      ih (cursor - 1) mid next (by omega) (by omega) (endpointsAt head next ends)
    refine ⟨t, appendTrace run tail, ?_, ?_, fun r h => (regs' r h).trans (regs r h)⟩
    · simpa only [show cursor - (fuel + 1) = cursor - 1 - fuel by omega] using final
    · simpa only [copyRanges, ← mem] using mem'

private theorem entryLength (base : Val) (s : Cpu) : (entryTrace base s).length ≤ 13 := by
  unfold entryTrace
  by_cases a : 12 < (count s).toNat
  · simp [a, preloadTrace, rejectTrace]
  · by_cases b : (count s).toNat < (index s).toNat
    · simp [a, b, preloadTrace, rejectTrace]
    · by_cases c : (index s).toNat = 12
      · have no : ¬ (count s).toNat < 12 := by omega
        simp [a, c, no, preloadTrace, discardTrace]
      · by_cases d : (count s).toNat = 12
        · have no : ¬ 12 < (index s).toNat := by omega
          simp [c, d, no, preloadTrace]
        · simp [a, b, c, d, preloadTrace]

private theorem copyLength (base space : Val) (cursor fuel : Nat) :
    (loopTrace base space cursor fuel).length = 11 * fuel := by
  induction fuel generalizing cursor with
  | zero => rfl
  | succ fuel ih =>
    simp [loopTrace, iterationTrace, ih]
    omega

set_option maxHeartbeats 3000000 in
theorem call : CallExpected := by
  intro base s start
  obtain ⟨entry, entryRun, mem, live, regs, waiting, discard, reject⟩ :=
    entry_traced base s start.image start.live start.pc start.rejectCanonical
      start.discardCanonical start.loadCanonical start.returnCanonical
  let n := (count s).toNat
  let i := (index s).toNat
  let cursor := (insertionCursor s).toNat
  have preservedEntry : ∀ r, preserved r → entry.regs.get r = s.regs.get r := by
    intro r h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases active : (n ≤ 12 ∧ i ≤ n) ∧ i < 12
  · obtain ⟨atLoop, spaceReg, stackReg, indexReg, pnReg, countReg, curReg⟩ := waiting active
    have retEntry : returnAddress entry = returnAddress s := by unfold returnAddress; rw [mem, stackReg]
    have ready : Head base s.regs.rdi (index s) (packet s) (insertionCursor s) s.regs.rsp (returnAddress s) cursor entry :=
      ⟨mem ▸ start.image, live, atLoop, spaceReg, indexReg, pnReg, countReg,
        congrArg BitVec.toNat curReg, stackReg, retEntry⟩
    have ends : EndpointApart base entry := by
      intro j cap half which
      obtain ⟨a, b⟩ := start.endpoints j cap half which
      exact ⟨by simpa only [spaceReg] using a, by simpa only [StackApart, spaceReg, stackReg] using b⟩
    have last : cursor = min n 11 := by
      change (if n = 12 then count s - 1 else count s).toNat = _
      by_cases full : n = 12
      · rw [if_pos full, cursorDec (count s) (by change 0 < n; omega)]
        change n - 1 = min n 11
        omega
      · rw [if_neg full]
        change n = min n 11
        omega
    have cap : cursor < 12 := by omega
    have fits : i ≤ cursor := by omega
    obtain ⟨mid, copies, next, mem', regs'⟩ :=
      allCopies (cursor - i) cursor entry ready cap
        (by change i + (cursor - i) ≤ cursor; omega) start.loopCanonical ends
    have atEnd : cursor - (cursor - i) = i := by omega
    rw [atEnd] at next
    have midEnds := endpointsAt ready next ends
    have slot : slotBase mid = rangeAddr s.regs.rdi i - 80 := by
      unfold slotBase
      rw [pairAddr, next.spaceReg, next.indexReg]
    have loAddr : slotBase mid + 80 = rangeAddr mid.regs.rdi i := by rw [slot, next.spaceReg]; bv_omega
    have hiAddr : slotBase mid + 88 = rangeAddr mid.regs.rdi i + 8 := by rw [slot, next.spaceReg]; bv_omega
    obtain ⟨loImage, loStack⟩ := midEnds i active.2 0 (.inl rfl)
    obtain ⟨hiImage, hiStack⟩ := midEnds i active.2 8 (.inr rfl)
    change Apart base (rangeAddr mid.regs.rdi i + 0#64) at loImage
    change StackApart mid (rangeAddr mid.regs.rdi i + 0#64) at loStack
    rw [BitVec.add_zero] at loImage loStack
    have done : mid.regs.r9.toNat ≤ mid.regs.rsi.toNat := by rw [next.cursorReg, next.indexReg]; exact Nat.le_refl i
    have countImage : Apart base (mid.regs.rdi + 72) := next.spaceReg.symm ▸ start.countApart
    have countStack : StackApart mid (mid.regs.rdi + 72) := by
      simpa only [StackApart, next.stackReg, next.spaceReg] using start.countStack
    obtain ⟨t, final, retPC, stack, code, running, finalMem, finalRegs⟩ :=
      exit_traced base mid next.image next.live next.pc start.exitCanonical
        (next.returnWord.symm ▸ start.returnCanonical) done
        (loAddr.symm ▸ loImage) (hiAddr.symm ▸ hiImage) countImage
        (loAddr.symm ▸ loStack) (hiAddr.symm ▸ hiStack) countStack
    rw [slot, next.spaceReg, next.stackReg] at final
    have traceEq : callTrace base s =
        entryTrace base s ++ loopTrace base s.regs.rdi cursor (cursor - i) ++
          exitTrace base (rangeAddr s.regs.rdi i - 80) s.regs.rdi s.regs.rsp := if_pos active
    refine ⟨t, traceEq ▸ appendTrace (appendTrace entryRun copies) final, ?_,
      retPC.trans next.returnWord, ?_, running, ?_, ?_, ?_⟩
    · rw [traceEq, List.length_append, List.length_append, copyLength]
      have a := entryLength base s
      have b : (exitTrace base (rangeAddr s.regs.rdi i - 80) s.regs.rdi s.regs.rsp).length = 10 := rfl
      omega
    · rw [stack, next.stackReg]
    · rw [code]
      have valid : valid n i := active.1
      change 0 = (status n i).toBitVec
      simp [status, valid]
    · unfold callMemory
      rw [if_pos active, finalMem]
      unfold finished
      dsimp only
      rw [loAddr, hiAddr, next.spaceReg, next.pnReg, next.countReg, mem', mem]
    · intro r h
      have keep : t.regs.get r = mid.regs.get r := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact finalRegs _ (by decide) (by decide) (by decide) (by decide)
      exact keep.trans ((regs' r h).trans (preservedEntry r h))
  · have traceEq : callTrace base s = entryTrace base s := if_neg active
    have steps : (callTrace base s).length ≤ 144 := by rw [traceEq]; exact Nat.le_trans (entryLength base s) (by decide)
    have outMem : entry.mem = callMemory s := mem.trans (if_neg active).symm
    by_cases accepted : valid n i
    · have full : i = 12 := by
        have bounds : n ≤ 12 ∧ i ≤ n := accepted
        omega
      obtain ⟨pc, stack, code⟩ := discard ⟨accepted, full⟩
      exact ⟨entry, traceEq ▸ entryRun, steps, pc, stack, live, code.trans (show 0 = (status n i).toBitVec by simp [status, accepted]),
        outMem, preservedEntry⟩
    · obtain ⟨pc, stack, code⟩ := reject accepted
      exact ⟨entry, traceEq ▸ entryRun, steps, pc, stack, live, code.trans (show 2 = (status n i).toBitVec by simp [status, accepted]),
        outMem, preservedEntry⟩

end Quic.RangeInsert.X86_64
