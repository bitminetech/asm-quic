import Proofs.QuicDetectLossARM64History

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (Word)

def Separated (a : Word) (sizeA : Nat) (b : Word) (sizeB : Nat) : Prop :=
  ∀ i, i < sizeA → ∀ j, j < sizeB → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

theorem stableCell (m : Memory) (p a value : Word)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

theorem stableAll {m n : Memory} (a : Word) (width : Nat)
    (cells : ∀ i, i < width → m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    (∀ p, m.allPerm p a width = n.allPerm p a width) ∧
    m.allNoLazyFree a width = n.allNoLazyFree a width := by
  induction width generalizing a with
  | zero => simp [Memory.allPerm, Memory.allNoLazyFree]
  | succ width ih =>
    have head := cells 0 (by omega)
    change m.cells (a + 0#64) = n.cells (a + 0#64) at head
    simp only [BitVec.add_zero] at head
    have tail : ∀ i, i < width → m.cells (a + 1#64 + BitVec.ofNat 64 i) =
        n.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using cells (1 + i) (by omega)
    have ⟨perm, lazy⟩ := ih (a + 1#64) tail
    simp only [Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, head, perm, lazy,
      and_self, implies_true]

theorem wordStable (m : Memory) (p a value : Word) (apart : Separated a 8 p 8) :
    (m.write64 p value).canRead a 8 = m.canRead a 8 ∧
    (m.write64 p value).canWrite a 8 = m.canWrite a 8 ∧
    (m.write64 p value).read64 a = m.read64 a := by
  have cells (i : Nat) (hi : i < 8) := stableCell m p (a + BitVec.ofNat 64 i) value
    (fun j hj => apart i hi j hj)
  have ⟨perm, lazy⟩ := stableAll a 8 cells
  simp only [Memory.canRead, Memory.canWrite, perm, lazy]
  simp only [true_and, Memory.read64, Memory.read8, cells 0 (by decide), cells 1 (by decide),
    cells 2 (by decide), cells 3 (by decide), cells 4 (by decide), cells 5 (by decide),
    cells 6 (by decide), cells 7 (by decide)]

theorem stableImage (base p : Word) (m : Memory) (value : Word) (loaded : HasImage base m)
    (apart : Separated base (4 * words.length) p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := instructionAddress base i.val
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a instructionAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := i.isLt
    exact apart (4 * i.val + j) (by omega) k hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = words[i]
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

theorem frameWordsSeparated (sp : Word) (a b : Nat)
    (aBound : a + 8 ≤ 176) (bBound : b + 8 ≤ 176)
    (different : a + 8 ≤ b ∨ b + 8 ≤ a) :
    Separated (sp + BitVec.ofNat 64 a) 8 (sp + BitVec.ofNat 64 b) 8 := by
  intro i hi j hj eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have cancel : ∀ x y : Word, sp + x = sp + y → x = y := by intro x y h; bv_omega
  have h := congrArg BitVec.toNat (cancel _ _ eq)
  simp only [BitVec.toNat_ofNat] at h
  omega

theorem stackWordSeparated (base sp : Word) (offset : Nat)
    (frame : Separated base (4 * words.length) sp 176) (bound : offset + 8 ≤ 176) :
    Separated base (4 * words.length) (sp + BitVec.ofNat 64 offset) 8 := by
  intro i hi j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame i hi _ (by omega)

/-- Private cursor/count stores preserve the two prior endpoints and all
linked instruction bytes. -/
theorem cursorStoresStable (base sp : Word) (m : Memory) (cursor remaining : Word)
    (loaded : HasImage base m) (frame : Separated base (4 * words.length) sp 176) :
    let n := (m.write64 (sp + 128) cursor).write64 (sp + 136) remaining
    HasImage base n ∧
    n.canRead (sp + 144) 8 = m.canRead (sp + 144) 8 ∧
    n.canRead (sp + 152) 8 = m.canRead (sp + 152) 8 ∧
    n.canWrite (sp + 144) 8 = m.canWrite (sp + 144) 8 ∧
    n.canWrite (sp + 152) 8 = m.canWrite (sp + 152) 8 ∧
    n.read64 (sp + 144) = m.read64 (sp + 144) ∧
    n.read64 (sp + 152) = m.read64 (sp + 152) := by
  let m' := m.write64 (sp + 128) cursor
  have a := wordStable m (sp + 128) (sp + 144) cursor
    (frameWordsSeparated sp 144 128 (by decide) (by decide) (by decide))
  have b := wordStable m (sp + 128) (sp + 152) cursor
    (frameWordsSeparated sp 152 128 (by decide) (by decide) (by decide))
  have c := wordStable m' (sp + 136) (sp + 144) remaining
    (frameWordsSeparated sp 144 136 (by decide) (by decide) (by decide))
  have d := wordStable m' (sp + 136) (sp + 152) remaining
    (frameWordsSeparated sp 152 136 (by decide) (by decide) (by decide))
  exact ⟨stableImage base (sp + 136) m' remaining
      (stableImage base (sp + 128) m cursor loaded (stackWordSeparated base sp 128 frame (by decide)))
      (stackWordSeparated base sp 136 frame (by decide)),
    c.1.trans a.1, d.1.trans b.1, c.2.1.trans a.2.1, d.2.1.trans b.2.1,
    c.2.2.trans a.2.2, d.2.2.trans b.2.2⟩

/-- The four private history and endpoint stores preserve the old span, its
access permissions, and linked instruction bytes. -/
theorem endpointStoresStable (base sp : Word) (m : Memory) (cursor remaining low high : Word)
    (loaded : HasImage base m) (frame : Separated base (4 * words.length) sp 176) :
    let n := (((m.write64 (sp + 128) cursor).write64 (sp + 136) remaining).write64
      (sp + 144) low).write64 (sp + 152) high
    HasImage base n ∧ n.canRead (sp + 160) 8 = m.canRead (sp + 160) 8 ∧
    n.canWrite (sp + 160) 8 = m.canWrite (sp + 160) 8 ∧
    n.read64 (sp + 160) = m.read64 (sp + 160) := by
  let a := m.write64 (sp + 128) cursor
  let b := a.write64 (sp + 136) remaining
  let c := b.write64 (sp + 144) low
  have x := wordStable m (sp + 128) (sp + 160) cursor
    (frameWordsSeparated sp 160 128 (by decide) (by decide) (by decide))
  have y := wordStable a (sp + 136) (sp + 160) remaining
    (frameWordsSeparated sp 160 136 (by decide) (by decide) (by decide))
  have z := wordStable b (sp + 144) (sp + 160) low
    (frameWordsSeparated sp 160 144 (by decide) (by decide) (by decide))
  have w := wordStable c (sp + 152) (sp + 160) high
    (frameWordsSeparated sp 160 152 (by decide) (by decide) (by decide))
  have imageB : HasImage base b := (cursorStoresStable base sp m cursor remaining loaded frame).1
  have imageC := stableImage base (sp + 144) b low imageB
    (stackWordSeparated base sp 144 frame (by decide))
  have imageD := stableImage base (sp + 152) c high imageC
    (stackWordSeparated base sp 152 frame (by decide))
  exact ⟨imageD, w.1.trans (z.1.trans (y.1.trans x.1)),
    w.2.1.trans (z.2.1.trans (y.2.1.trans x.2.1)),
    w.2.2.trans (z.2.2.trans (y.2.2.trans x.2.2))⟩

/-- The chronological ARM64 history scan and span update require access only
to the original history and private frame. They preserve image fetchability
across all stack stores and update the prior maximum by the selected span. -/
theorem history_span_frame (base : Word) (s : State) (rows : List HistoryEntry)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 103) (aligned : s.spAligned = true)
    (wordsOK : HistoryWords s.mem (value s 9) rows)
    (capacity : rows.length < 2^64)
    (count : value s 10 = BitVec.ofNat 64 rows.length)
    (frame : Separated base (4 * words.length) s.sp 176)
    (writable : ∀ offset : Nat, offset ∈ [128, 136, 144, 152, 160] →
      s.mem.canWrite (s.sp + BitVec.ofNat 64 offset) 8 = true)
    (readable : ∀ offset : Nat, offset ∈ [144, 152, 160] →
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset) 8 = true)
    (priorOrder : (s.mem.read64 (s.sp + 144)).toNat ≤ (value s 11).toNat)
    (previousOrder : (s.mem.read64 (s.sp + 152)).toNat ≤ (value s 11).toNat) :
    let early := fun row : HistoryEntry => decide (row.timeSent < (value s 11).toNat)
    let spent := rows.takeWhile early
    let cursor := value s 9 + BitVec.ofNat 64 (24 * spent.length)
    let remaining := BitVec.ofNat 64 (rows.dropWhile early).length
    let prior := s.mem.read64 (s.sp + 144)
    let previous := s.mem.read64 (s.sp + 152)
    let crossed := BitVec.ofNat 64 (scanNewestAck spent (value s 12).toNat)
    let earliest := spanSelection prior previous (value s 11) crossed
    let m := (s.mem.write64 (s.sp + 128) cursor).write64 (s.sp + 136) remaining
    let n := (m.write64 (s.sp + 144) earliest).write64 (s.sp + 152) (value s 11)
    let addr := instructionAddress base
    ∃ (t : State) (size : Word), Fetched (program base) s
      (historyTrace base (value s 11).toNat (value s 9) rows ++
        spanSelectTrace base s.sp prior previous crossed ++
        [.fetch (addr 121) 4, .write (s.sp + 144) 16,
          .fetch (addr 122) 4, .fetch (addr 123) 4, .read (s.sp + 160) 8,
          .fetch (addr 124) 4, .fetch (addr 125) 4,
          .fetch (addr 126) 4, .write (s.sp + 160) 8]) t ∧
      t.pc = addr 127 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = n.write64 (s.sp + 160) size ∧ HasImage base t.mem ∧
      size.toNat = max (s.mem.read64 (s.sp + 160)).toNat ((value s 11).toNat - earliest.toNat) ∧ HistorySaved s t := by
  have pairAccess (cursor remaining : Word) :=
    cursorStoresStable base s.sp s.mem cursor remaining image frame
  have spanAccess (cursor remaining low : Word) :=
    endpointStoresStable base s.sp s.mem cursor remaining low (value s 11) image frame
  obtain ⟨t, size, run, exit, active, sp, memory, maximum, saved⟩ :=
    history_span base s rows image running pc aligned wordsOK capacity count
      (writable 128 (by decide)) (writable 136 (by decide))
      (fun cursor remaining => by
        obtain ⟨code, loRead, hiRead, loWrite, hiWrite, lo, hi⟩ := pairAccess cursor remaining
        exact ⟨code, loRead.trans (readable 144 (by decide)), hiRead.trans (readable 152 (by decide)),
          loWrite.trans (writable 144 (by decide)), hiWrite.trans (writable 152 (by decide)),
          by rw [lo]; exact priorOrder, by rw [hi]; exact previousOrder⟩)
      (fun cursor remaining low => by
        obtain ⟨code, rd, wr, _⟩ := spanAccess cursor remaining low
        exact ⟨code, rd.trans (readable 160 (by decide)), wr.trans (writable 160 (by decide))⟩)
  let early := fun row : HistoryEntry => decide (row.timeSent < (value s 11).toNat)
  let cursor := value s 9 + BitVec.ofNat 64 (24 * (rows.takeWhile early).length)
  let remaining := BitVec.ofNat 64 (rows.dropWhile early).length
  obtain ⟨_, _, _, _, _, lo, hi⟩ := pairAccess cursor remaining
  dsimp only [cursor, remaining, early] at lo hi
  rw [lo, hi] at run memory maximum
  let earliest := spanSelection (s.mem.read64 (s.sp + 144)) (s.mem.read64 (s.sp + 152))
    (value s 11) (BitVec.ofNat 64 (scanNewestAck (rows.takeWhile early) (value s 12).toNat))
  obtain ⟨code, _, _, old⟩ := spanAccess cursor remaining earliest
  dsimp only [cursor, remaining, early, earliest] at old
  rw [old] at maximum
  refine ⟨t, size, run, exit, active, sp, memory, ?_, maximum, saved⟩
  rw [memory]
  exact stableImage _ _ _ _ code (stackWordSeparated base s.sp 160 frame (by decide))

/-- The word-sized endpoint and span outputs implement the chronological
cursor transition. Zero represents the absence of a prior endpoint. -/
theorem spanSelection_cursor (rows : List HistoryEntry) (old : Option SpanSweep)
    (prior previous current priorMax : Word)
    (encodes : match old with
      | none => prior.toNat = 0 ∧ priorMax.toNat = 0
      | some p => prior.toNat = p.earliest ∧ previous.toNat = p.last ∧
        priorMax.toNat = p.best ∧ 0 < p.earliest) :
    let early := fun row : HistoryEntry => decide (row.timeSent < current.toNat)
    let crossed := BitVec.ofNat 64 (scanNewestAck (rows.takeWhile early) 0)
    let lowest := spanSelection prior previous current crossed
    cursorStep (rows, old) current.toNat =
      (rows.dropWhile early, some ⟨lowest.toNat, current.toNat,
        max priorMax.toNat (current.toNat - lowest.toNat)⟩) := by
  let early := fun row : HistoryEntry => decide (row.timeSent < current.toNat)
  let newest := scanNewestAck (rows.takeWhile early) 0
  let crossed := BitVec.ofNat 64 newest
  have fits : newest < 2^64 := by
    rcases scanNewestAckMember (rows.takeWhile early) 0 with empty | ⟨p, found, _, time⟩
    · rw [show newest = 0 from empty]; decide
    · have selected := prefixBefore rows current.toNat p found
      have earlier : p.timeSent < current.toNat := selected
      have currentFits := current.isLt
      change newest = p.timeSent at time
      omega
  have crossedNat : crossed.toNat = newest := by
    change newest % 2^64 = newest
    exact Nat.mod_eq_of_lt fits
  cases old with
  | none =>
    obtain ⟨absent, noSpan⟩ := encodes
    have priorZero : prior = 0 := BitVec.eq_of_toNat_eq absent
    change (rows.dropWhile early, some (SpanSweep.mk current.toNat current.toNat 0)) =
      (rows.dropWhile early, some (SpanSweep.mk (spanSelection prior previous current crossed).toNat
        current.toNat (max priorMax.toNat (current.toNat - (spanSelection prior previous current crossed).toNat))))
    rw [spanSelection, if_pos priorZero, noSpan, Nat.sub_self, Nat.max_self]
  | some p =>
    obtain ⟨lo, hi, mx, pos⟩ := encodes
    have present : prior ≠ 0 := by
      intro zero
      rw [zero] at lo
      change 0 = p.earliest at lo
      omega
    have clear : crossed = 0 ↔ newest = 0 := by
      rw [← crossedNat]
      exact ⟨fun h => congrArg BitVec.toNat h, fun h =>
        BitVec.eq_of_toNat_eq (show crossed.toNat = (0 : Word).toNat from h)⟩
    have tie : crossed = previous ↔ p.last = newest := by
      rw [← crossedNat, ← hi]
      exact ⟨fun h => (congrArg BitVec.toNat h).symm,
        fun h => BitVec.eq_of_toNat_eq h.symm⟩
    let first := if newest = 0 then p.earliest else if p.last = newest then p.last else current.toNat
    change (rows.dropWhile early, some (SpanSweep.mk first current.toNat (max p.best (current.toNat - first)))) =
      (rows.dropWhile early, some (SpanSweep.mk (spanSelection prior previous current crossed).toNat
        current.toNat (max priorMax.toNat (current.toNat - (spanSelection prior previous current crossed).toNat))))
    have earliest : (spanSelection prior previous current crossed).toNat = first := by
      unfold spanSelection first
      rw [if_neg present]
      by_cases zero : newest = 0
      · rw [if_pos zero, if_pos (clear.mpr zero), lo]
      · rw [if_neg zero, if_neg (mt clear.mp zero)]
        by_cases tied : p.last = newest
        · rw [if_pos tied, if_pos (tie.mpr tied), hi]
        · rw [if_neg tied, if_neg (mt tie.mp tied)]
    rw [earliest, mx]

/-- The newly lost endpoint consumes the correct history prefix and updates
the decoded chronological sweep state through the linked ARM64 sequence. -/
theorem fetched_cursor_step (base : Word) (s : State) (rows : List HistoryEntry)
    (old : Option SpanSweep)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 101) (aligned : s.spAligned = true)
    (wordsOK : HistoryWords s.mem (s.mem.read64 (s.sp + 128)) rows)
    (capacity : rows.length < 2^64)
    (count : s.mem.read64 (s.sp + 136) = BitVec.ofNat 64 rows.length)
    (frame : Separated base (4 * words.length) s.sp 176)
    (writable : ∀ offset : Nat, offset ∈ [128, 136, 144, 152, 160] →
      s.mem.canWrite (s.sp + BitVec.ofNat 64 offset) 8 = true)
    (readable : ∀ offset : Nat, offset ∈ [128, 136, 144, 152, 160] →
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset) 8 = true)
    (priorOrder : (s.mem.read64 (s.sp + 144)).toNat ≤ (value s 11).toNat)
    (previousOrder : (s.mem.read64 (s.sp + 152)).toNat ≤ (value s 11).toNat)
    (encodes : let low := (s.mem.read64 (s.sp + 144)).toNat
      let high := (s.mem.read64 (s.sp + 152)).toNat
      let size := (s.mem.read64 (s.sp + 160)).toNat
      match old with
      | none => low = 0 ∧ size = 0
      | some p => low = p.earliest ∧ high = p.last ∧ size = p.best ∧ 0 < p.earliest) :
    let current := value s 11
    let early := fun row : HistoryEntry => decide (row.timeSent < current.toNat)
    let spent := rows.takeWhile early
    let cursor := s.mem.read64 (s.sp + 128)
    let remaining := rows.dropWhile early
    let newCursor := cursor + BitVec.ofNat 64 (24 * spent.length)
    let newCount := BitVec.ofNat 64 remaining.length
    let prior := s.mem.read64 (s.sp + 144)
    let previous := s.mem.read64 (s.sp + 152)
    let crossed := BitVec.ofNat 64 (scanNewestAck spent 0)
    let earliest := spanSelection prior previous current crossed
    let m := (s.mem.write64 (s.sp + 128) newCursor).write64 (s.sp + 136) newCount
    let n := (m.write64 (s.sp + 144) earliest).write64 (s.sp + 152) current
    let addr := instructionAddress base
    ∃ (t : State) (size : Word), Fetched (program base) s
      ([.fetch (addr 101) 4, .read (s.sp + 128) 16, .fetch (addr 102) 4] ++
        (historyTrace base current.toNat cursor rows ++
          spanSelectTrace base s.sp prior previous crossed ++
          [.fetch (addr 121) 4, .write (s.sp + 144) 16,
            .fetch (addr 122) 4, .fetch (addr 123) 4, .read (s.sp + 160) 8,
            .fetch (addr 124) 4, .fetch (addr 125) 4,
            .fetch (addr 126) 4, .write (s.sp + 160) 8])) t ∧
      t.pc = addr 127 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = n.write64 (s.sp + 160) size ∧ HasImage base t.mem ∧
      cursorStep (rows, old) current.toNat =
        (remaining, some ⟨earliest.toNat, current.toNat, size.toNat⟩) ∧ HistorySaved s t := by
  obtain ⟨a, start, aPC, aMem, aSP, aRunning, cursor, count', current, cleared, loadSaved⟩ :=
    load_history_cursor base s image running pc aligned (readable 128 (by decide)) (readable 136 (by decide))
  have aImage : HasImage base a.mem := by rw [aMem]; exact image
  have aAligned : a.spAligned = true := by simpa only [State.spAligned, aSP] using aligned
  have wordsA : HistoryWords a.mem (value a 9) rows := by rw [aMem, cursor]; exact wordsOK
  have countA : value a 10 = BitVec.ofNat 64 rows.length := count'.trans count
  have layout : Separated base (4 * words.length) a.sp 176 := by rw [aSP]; exact frame
  have w : ∀ offset : Nat, offset ∈ [128, 136, 144, 152, 160] →
      a.mem.canWrite (a.sp + BitVec.ofNat 64 offset) 8 = true := by
    intro offset m
    rw [aMem, aSP]
    exact writable offset m
  have r : ∀ offset : Nat, offset ∈ [144, 152, 160] →
      a.mem.canRead (a.sp + BitVec.ofNat 64 offset) 8 = true := by
    intro offset m
    rw [aMem, aSP]
    exact readable offset (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢; exact Or.inr (Or.inr m))
  have p : (a.mem.read64 (a.sp + 144)).toNat ≤ (value a 11).toNat := by
    rw [aMem, aSP, current]; exact priorOrder
  have q : (a.mem.read64 (a.sp + 152)).toNat ≤ (value a 11).toNat := by
    rw [aMem, aSP, current]; exact previousOrder
  obtain ⟨t, size, run, exit, active, sp, mem, code, maximum, saved⟩ :=
    history_span_frame base a rows aImage aRunning aPC aAligned wordsA capacity countA layout w r p q
  rw [aSP, aMem, cursor, current, cleared] at run mem
  rw [aSP, aMem, current, cleared] at maximum
  have matchCursor := spanSelection_cursor rows old (s.mem.read64 (s.sp + 144))
    (s.mem.read64 (s.sp + 152)) (value s 11) (s.mem.read64 (s.sp + 160)) (by cases old <;> exact encodes)
  refine ⟨t, size, fetchedAppend base s a t _ _ start run, exit, active, sp.trans aSP, mem, code, ?_, loadSaved.trans saved⟩
  rw [matchCursor, maximum]
  rfl

end Quic.DetectLoss.ARM64
