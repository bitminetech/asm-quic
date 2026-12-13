import Proofs.QuicStreamReadX86Entry

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def SafeEvents (os : OS) (k : Public) (events : List Access) : Prop :=
  ∀ e ∈ events, Safe os.profile k e

theorem SafeEvents.append {os : OS} {k : Public} {a b : List Access}
    (first : SafeEvents os k a) (second : SafeEvents os k b) : SafeEvents os k (a ++ b) := by
  intro e member
  rcases List.mem_append.mp member with x | y
  · exact first e x
  · exact second e y

private theorem codeWithin {os : OS} {k : Public} (g : Geometry os.profile k) (i n : Nat)
    (positive : 0 < n) (bound : offsets[i]! + n ≤ image.length) :
    Within (codeRegion os.profile k) (site k.entry i) n := by
  have size : (codeRegion os.profile k).size = X86_64.image.length := by cases os <;> rfl
  exact address_within _ (g.validReads _ (by simp [readLoans])) _ _ positive (size.symm ▸ bound)

private theorem safeIdle {os : OS} {k : Public} (g : Geometry os.profile k) {i n : Nat}
    (positive : 0 < n) (bound : offsets[i]! + n ≤ image.length) : Safe os.profile k (idle k.entry i n) :=
  ⟨positive, codeWithin g i n positive bound, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem safeRead {os : OS} {k : Public} (g : Geometry os.profile k) {i n w : Nat}
    {a : Address} {r : Region} (positive : 0 < n) (bound : offsets[i]! + n ≤ image.length)
    (loan : r ∈ dataLoans os.profile k) (bytes : 0 < w) (within : Within r a w) :
    Safe os.profile k (readAt k.entry i n a w) := by
  refine ⟨positive, codeWithin g i n positive bound, ?_, (fun _ _ h => by cases h)⟩
  intro p q eq
  cases eq
  exact ⟨bytes,r,loan,within⟩

private theorem safeWrite {os : OS} {k : Public} (g : Geometry os.profile k) {i n : Nat}
    {a : Address} (positive : 0 < n) (bound : offsets[i]! + n ≤ image.length)
    (within : Within (destination k) a 1) :
    Safe os.profile k (writeAt k.entry i n a) := by
  refine ⟨positive, codeWithin g i n positive bound, (fun _ _ h => by cases h), ?_⟩
  intro p q eq
  cases eq
  exact ⟨rfl,within⟩

private theorem loanAt {os : OS} {k : Public} (g : Geometry os.profile k)
    {r : Region} (loan : r ∈ dataLoans os.profile k) (off w : Nat) (positive : 0 < w)
    (bound : off+w ≤ r.size) : Within r (address r.base off) w :=
  address_within _ (g.validReads _ (List.mem_cons_of_mem _ loan)) _ _ positive bound

private theorem stackLoad {os : OS} {k : Public} (g : Geometry os.profile k) (i n : Nat)
    (positive : 0 < n) (bound : offsets[i]! + n ≤ image.length) :
    Safe os.profile k (readAt k.entry i n k.sp) := by
  have loan : stackRegion os.profile k ∈ dataLoans os.profile k := by simp [dataLoans]
  have h := loanAt g loan 0 8 (by decide) (by cases os <;> change 8 ≤ 8 <;> decide)
  exact safeRead g positive bound loan (by decide) (by simpa using h)

private theorem capacitySafe {os : OS} {k : Public} (g : Geometry os.profile k) :
    SafeEvents os k (capacityEvents k) ∧ (capacityEvents k).length ≤ 9 := by
  have extent : extentsRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have request : requestRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have h0 : Safe os.profile k (readAt k.entry 0 4 (k.extents + 16)) :=
    safeRead g (by decide) (by decide) extent (by decide) (loanAt g extent 16 8 (by decide) (by change 16+8 ≤ 24; decide))
  have h1 : Safe os.profile k (readAt k.entry 1 4 (k.extents + 8)) :=
    safeRead g (by decide) (by decide) extent (by decide) (loanAt g extent 8 8 (by decide) (by change 8+8 ≤ 24; decide))
  have h4 : Safe os.profile k (readAt k.entry 4 4 (k.request + 8)) :=
    safeRead g (by decide) (by decide) request (by decide) (loanAt g request 8 8 (by decide) (by change 8+8 ≤ 16; decide))
  simp only [capacityEvents]
  split <;> try split
  all_goals
    simp only [SafeEvents, List.forall_mem_cons, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append]
    repeat' first | assumption | exact safeIdle g (by decide) (by decide) | apply And.intro | decide | intro e h; cases h

private theorem setupSafe {os : OS} {k : Public} (g : Geometry os.profile k) :
    SafeEvents os k (setupEvents k) ∧ (setupEvents k).length ≤ 20 := by
  have extent : extentsRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have request : requestRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have stream : streamRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have h10 : Safe os.profile k (readAt k.entry 10 3 k.request) :=
    safeRead g (by decide) (by decide) request (by decide) (by
      simpa using loanAt g request 0 8 (by decide) (by change 0+8 ≤ 16; decide))
  have h11 : Safe os.profile k (readAt k.entry 11 3 k.extents) :=
    safeRead g (by decide) (by decide) extent (by decide) (by
      simpa using loanAt g extent 0 8 (by decide) (by change 0+8 ≤ 24; decide))
  have h12 : Safe os.profile k (readAt k.entry 12 4 (k.stream + 96)) :=
    safeRead g (by decide) (by decide) stream (by decide) (loanAt g stream 96 8 (by decide) (by change 96+8 ≤ 352; decide))
  have h20 : Safe os.profile k (readAt k.entry 20 4 (k.stream + 88)) :=
    safeRead g (by decide) (by decide) stream (by decide) (loanAt g stream 88 8 (by decide) (by change 88+8 ≤ 352; decide))
  have h27 : Safe os.profile k (readAt k.entry 27 4 (k.stream + 72)) :=
    safeRead g (by decide) (by decide) stream (by decide) (loanAt g stream 72 8 (by decide) (by change 72+8 ≤ 352; decide))
  simp only [setupEvents]
  split <;> try split <;> try split <;> try split <;> try split <;> try split
  all_goals
    simp only [SafeEvents, List.forall_mem_cons, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append]
    repeat' first | assumption | exact safeIdle g (by decide) (by decide) | apply And.intro | decide | intro e h; cases h

private theorem headerSafe {os : OS} {k : Public} (g : Geometry os.profile k)
    (link remaining len : Nat) :
    SafeEvents os k (headerEvents k link remaining len) ∧
      (headerEvents k link remaining len).length ≤ 16 := by
  have arena : arenaRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have metadataReads (inside : link + 16 ≤ k.values.arenaExtent) :
      Safe os.profile k (readAt k.entry 36 5 (address k.arena (link+8))) ∧
      Safe os.profile k (readAt k.entry 44 4 (address k.arena link)) :=
    ⟨safeRead g (by decide) (by decide) arena (by decide) (loanAt g arena (link+8) 8 (by decide) inside),
      safeRead g (by decide) (by decide) arena (by decide) (loanAt g arena link 8 (by decide) (by
        change link + 8 ≤ k.values.arenaExtent
        omega))⟩
  unfold headerEvents
  split
  · simp only [SafeEvents, List.forall_mem_cons, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append]
    repeat' first | exact safeIdle g (by decide) (by decide) | apply And.intro | decide | intro e h; cases h
  split
  · simp only [SafeEvents, List.forall_mem_cons, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append]
    repeat' first | exact safeIdle g (by decide) (by decide) | apply And.intro | decide | intro e h; cases h
  split
  · simp only [SafeEvents, List.forall_mem_cons, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append]
    repeat' first | exact safeIdle g (by decide) (by decide) | apply And.intro | decide | intro e h; cases h
  rename_i bounds
  have ⟨h36, h44⟩ := metadataReads (Nat.le_of_not_gt bounds)
  split <;> try split <;> try split
  all_goals
    simp only [SafeEvents, List.forall_mem_cons, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append]
    repeat' first | assumption | exact safeIdle g (by decide) (by decide) | apply And.intro | decide | intro e h; cases h

private theorem selectionSafe {os : OS} {k : Public} (g : Geometry os.profile k)
    (skip len count : Nat) :
    SafeEvents os k (selectionEvents k.entry skip len count) ∧
      (selectionEvents k.entry skip len count).length ≤ 6 := by
  unfold selectionEvents
  split <;> try split
  all_goals
    simp only [SafeEvents, List.forall_mem_cons, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append]
    repeat' first | exact safeIdle g (by decide) (by decide) | apply And.intro | decide | intro e h; cases h

private theorem copySafe {os : OS} {k : Public} (g : Geometry os.profile k) (fits : destinationFits k.values)
    (n : Nat) : ∀ src dst count, src+n ≤ k.values.arenaExtent → dst+n ≤ k.values.count →
      SafeEvents os k (copyEvents k.entry (address k.arena src) (address (destination k).base dst) count n) ∧
        (copyEvents k.entry (address k.arena src) (address (destination k).base dst) count n).length ≤ 8*n := by
  induction n with
  | zero =>
    intro src dst count _ _
    simp [copyEvents, SafeEvents]
  | succ n ih =>
    intro src dst count srcFit dstFit
    have ⟨tailSafe, tailBound⟩ := ih (src+1) (dst+1) (count-1) (by omega) (by omega)
    have arena : arenaRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
    have h51 : Safe os.profile k (readAt k.entry 51 3 (address k.arena src) 1) :=
      safeRead g (by decide) (by decide) arena (by decide) (loanAt g arena src 1 (by decide) (by
        change src + 1 ≤ k.values.arenaExtent
        omega))
    have h52 : Safe os.profile k (writeAt k.entry 52 3 (address (destination k).base dst)) :=
      safeWrite g (by decide) (by decide) (fits_output_address g fits (by omega))
    have increment (a : Address) (i : Nat) : address a i + 1 = address a (i+1) :=
      address_add a i 1
    rw [copyEvents, increment, increment]
    refine ⟨SafeEvents.append (SafeEvents.append ?_ ?_) tailSafe, ?_⟩
    · simp only [SafeEvents, List.forall_mem_cons]
      repeat' first | assumption | exact safeIdle g (by decide) (by decide) | apply And.intro | intro e h; cases h
    · split
      · exact fun _ h => (List.not_mem_nil h).elim
      · simp only [SafeEvents, List.forall_mem_cons]
        repeat' first | exact safeIdle g (by decide) (by decide) | apply And.intro | intro e h; cases h
    · simp only [List.length_append, List.length_cons, List.length_nil]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem checkedSafe {os : OS} {k : Public} (g : Geometry os.profile k) (fits : destinationFits k.values)
    {link len skip count written : Nat} (source : link + 16 + len ≤ k.values.arenaExtent)
    (target : written + count ≤ k.values.count) :
    SafeEvents os k (checkedEvents k skip len count link written) ∧
      (checkedEvents k skip len count link written).length ≤ 8 + 8 * min count (len-skip) := by
  have ⟨se, sl⟩ := selectionSafe g skip len count
  unfold checkedEvents
  split
  · simp only [List.append_nil]
    exact ⟨se, by omega⟩
  rename_i h
  have room : skip < len := Nat.lt_of_not_ge (fun yes => h (Or.inl yes))
  have ⟨ce, cl⟩ := copySafe g fits (min count (len-skip)) (link+16+skip) written count (by omega) (by omega)
  have clear : SafeEvents os k [idle k.entry 59 3, idle k.entry 60 2] := by
    simp only [SafeEvents, List.forall_mem_cons]
    repeat' first | exact safeIdle g (by decide) (by decide) | apply And.intro | intro e h; cases h
  exact ⟨se.append (ce.append clear), by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

private theorem invalidSafe {os : OS} {k : Public} (g : Geometry os.profile k) :
    SafeEvents os k (invalidEvents k) := by
  simp only [SafeEvents, invalidEvents, List.forall_mem_cons]
  exact ⟨safeIdle g (by decide) (by decide), stackLoad g 66 1 (by decide) (by decide), fun _ h => (List.not_mem_nil h).elim⟩

private theorem okSafe {os : OS} {k : Public} (g : Geometry os.profile k) :
    SafeEvents os k (okEvents k) := by
  simp only [SafeEvents, okEvents, List.forall_mem_cons]
  exact ⟨safeIdle g (by decide) (by decide), stackLoad g 70 1 (by decide) (by decide), fun _ h => (List.not_mem_nil h).elim⟩

private theorem failSafe {os : OS} {k : Public} (g : Geometry os.profile k) :
    SafeEvents os k (capacityFailEvents k) := by
  simp only [SafeEvents, capacityFailEvents, List.forall_mem_cons]
  exact ⟨safeIdle g (by decide) (by decide), stackLoad g 68 1 (by decide) (by decide), fun _ h => (List.not_mem_nil h).elim⟩

private theorem terminalSafe {os : OS} {k : Public} (g : Geometry os.profile k) (remaining : Nat) :
    SafeEvents os k (terminalEvents k remaining) ∧ (terminalEvents k remaining).length = 4 := by
  unfold terminalEvents
  have testSafe : SafeEvents os k [idle k.entry 63 3, idle k.entry 64 2] := by
    simp only [SafeEvents, List.forall_mem_cons]
    exact ⟨safeIdle g (by decide) (by decide), safeIdle g (by decide) (by decide),
      fun _ h => (List.not_mem_nil h).elim⟩
  split
  · exact ⟨testSafe.append (okSafe g),rfl⟩
  · exact ⟨testSafe.append (invalidSafe g),rfl⟩

theorem loopSafety {os : OS} {k : Public} (g : Geometry os.profile k) (fits : destinationFits k.values)
    (md : Nat → Chunk) :
    ∀ remaining link skip count written, written + count ≤ k.values.count →
      let trace := loopEvents k md link remaining skip count written
      SafeEvents os k trace ∧ trace.length ≤ 20 + 24 * remaining + 8 * count := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro link skip count written target
    have ⟨he, hl⟩ := headerSafe g link remaining (md link).length
    rw [loopEvents]
    split
    · have ⟨te, tl⟩ := terminalSafe g remaining
      exact ⟨he.append te, by simp only [List.length_append, tl]; omega⟩
    split
    · split
      · rename_i header chunk
        have source := chunk.2.2
        change link + 16 + (md link).length ≤ k.values.arenaExtent at source
        have ⟨ce, cl⟩ := checkedSafe g fits (skip := skip) source target
        let n := min count ((md link).length - skip)
        have shorter : remaining - (md link).length < remaining := by
          have pos := chunk.1
          have lim := chunk.2.1
          omega
        have ⟨te, tl⟩ := ih _ shorter (md link).next (skip-(md link).length)
          (count-n) (written+n) (by unfold n; omega)
        refine ⟨he.append (ce.append te), ?_⟩
        dsimp only
        simp only [List.length_append]
        have consumed := chunk.2.1
        have valid := chunk.1
        change _ ≤ 8 + 8*n at cl
        change _ ≤ 20 + 24*(remaining-(md link).length) + 8*(count-n) at tl
        change (headerEvents k link remaining (md link).length).length +
          ((checkedEvents k skip (md link).length count link written).length +
            (loopEvents k md (md link).next (remaining - (md link).length)
              (skip - (md link).length) (count - n) (written + n)).length) ≤ _
        omega
      · exact ⟨he.append (invalidSafe g), by simp only [List.length_append, invalidEvents,
          List.length_cons, List.length_nil]; omega⟩
    · exact ⟨he.append (invalidSafe g), by simp only [List.length_append, invalidEvents,
        List.length_cons, List.length_nil]; omega⟩

theorem invocationSafety {os : OS} {k : Public} (g : Geometry os.profile k) (md : Nat → Chunk) :
    SafeEvents os k (invocationEvents k md) ∧ (invocationEvents k md).length ≤ workBound k := by
  have ⟨ce, cl⟩ := capacitySafe g
  unfold invocationEvents
  split
  · exact ⟨ce.append (failSafe g), by simp only [List.length_append, capacityFailEvents,
      List.length_cons, List.length_nil, workBound]; omega⟩
  rename_i fits
  split
  · exact ⟨ce.append (okSafe g), by simp only [List.length_append, okEvents,
      List.length_cons, List.length_nil, workBound]; omega⟩
  have ⟨se, sl⟩ := setupSafe g
  split
  · rename_i checked
    have ⟨le, ll⟩ := loopSafety g (Classical.not_not.mp fits) md
      (k.queue.written-k.queue.base) k.queue.head (k.values.offset-k.queue.base) k.values.count 0 (by omega)
    have budget := checked.1.2.2.2
    exact ⟨ce.append (se.append le), by simp only [List.length_append, workBound]; omega⟩
  · exact ⟨ce.append (se.append (invalidSafe g)), by simp only [List.length_append, invalidEvents,
      List.length_cons, List.length_nil, workBound]; omega⟩

end Quic.StreamRead.X86_64
