import Proofs.QuicStreamCreditX86_64Run

namespace Quic.StreamCredit.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem finalMemory_agrees {os : OS} {l : Load os.profile} {s : Cpu} (e : Loaded os l s) :
    let p := publicKey (os := os) l s
    readState ((finalMemory p s.mem).readSize .q) p.buffers = reference p.windows p.state := by
  intro p
  have g : Geometry os.profile p := e.geometry
  have streamKeep (i : Nat) (fit : i + 8 ≤ streamSize) :
      (finalMemory p s.mem).readSize .q (address p.buffers.stream i) =
        (streamMemory p s.mem).readSize .q (address p.buffers.stream i) := by
    have maxApart : ApartWords (address p.buffers.stream i)
        (address p.buffers.connection connectionMaxOffset) :=
      wordApart (r := p.buffers.streamRegion) (q := p.buffers.connectionRegion)
        (i := i) (j := connectionMaxOffset) g.streamValid g.connectionValid
        (streamSeparateConnection g) fit (show connectionMaxOffset + 8 ≤ connectionSize by decide)
    have flagApart : ApartWords (address p.buffers.stream i)
        (address p.buffers.connection connectionFlagsOffset) :=
      wordApart (r := p.buffers.streamRegion) (q := p.buffers.connectionRegion)
        (i := i) (j := connectionFlagsOffset) g.streamValid g.connectionValid
        (streamSeparateConnection g) fit (show connectionFlagsOffset + 8 ≤ connectionSize by decide)
    exact stageMemory_keeps_word .connection (streamMemory p s.mem) p.buffers
      p.windows.connection p.state.connection (address p.buffers.stream i) maxApart flagApart
  have finalKeep : (streamMemory p s.mem).readSize .q (address p.buffers.stream streamFinalOffset) =
      p.state.streamFinal := by
    have maxApart : ApartWords (address p.buffers.stream streamFinalOffset)
        (address p.buffers.stream streamMaxOffset) :=
      sameRegionApart (r := p.buffers.streamRegion) (i := streamFinalOffset) (j := streamMaxOffset) g.streamValid
        (show streamFinalOffset + 8 ≤ streamSize by decide)
        (show streamMaxOffset + 8 ≤ streamSize by decide) (by decide)
    have flagApart : ApartWords (address p.buffers.stream streamFinalOffset)
        (address p.buffers.stream streamFlagsOffset) :=
      sameRegionApart (r := p.buffers.streamRegion) (i := streamFinalOffset) (j := streamFlagsOffset) g.streamValid
        (show streamFinalOffset + 8 ≤ streamSize by decide)
        (show streamFlagsOffset + 8 ≤ streamSize by decide) (by decide)
    exact streamMemory_keeps_word p s.mem _ maxApart flagApart
  have streamCredit : readCredit .stream (finalMemory p s.mem) p.buffers =
      (reference p.windows p.state).stream := by
    have kept : readCredit .stream (finalMemory p s.mem) p.buffers =
        readCredit .stream (streamMemory p s.mem) p.buffers := by
      change (⟨(finalMemory p s.mem).readSize .q (address p.buffers.stream streamDoneOffset),
        (finalMemory p s.mem).readSize .q (address p.buffers.stream streamMaxOffset),
        (finalMemory p s.mem).readSize .q (address p.buffers.stream streamFlagsOffset)⟩ : Credit) = _
      rw [streamKeep _ (by decide), streamKeep _ (by decide), streamKeep _ (by decide)]
      rfl
    rw [kept]
    by_cases opened : streamOpen p.state
    · simp only [streamMemory, if_pos opened, reference]
      exact stageMemory_agrees _ e.geometry _ _ _ rfl
        e.geometry.creditValid.1 e.geometry.creditValid.2.2.1
    · simp only [streamMemory, if_neg opened, reference]
      rfl
  have connectionInput : readCredit .connection (streamMemory p s.mem) p.buffers = p.state.connection := by
    change (⟨(streamMemory p s.mem).readSize .q (address p.buffers.connection connectionDoneOffset),
        (streamMemory p s.mem).readSize .q (address p.buffers.connection connectionMaxOffset),
        (streamMemory p s.mem).readSize .q (address p.buffers.connection connectionFlagsOffset)⟩ : Credit) = _
    rw [streamMemory_keeps_connection e.geometry _ _ (by decide),
      streamMemory_keeps_connection e.geometry _ _ (by decide),
      streamMemory_keeps_connection e.geometry _ _ (by decide)]
    rfl
  have connectionCredit : readCredit .connection (finalMemory p s.mem) p.buffers =
      (reference p.windows p.state).connection :=
    stageMemory_agrees _ e.geometry _ _ _ connectionInput
      e.geometry.creditValid.2.1 e.geometry.creditValid.2.2.2
  change (⟨readCredit .stream (finalMemory p s.mem) p.buffers,
    (finalMemory p s.mem).readSize .q (address p.buffers.stream streamFinalOffset),
    readCredit .connection (finalMemory p s.mem) p.buffers⟩ : Quic.StreamCredit.State) = _
  rw [streamCredit, connectionCredit, streamKeep streamFinalOffset (by decide), finalKeep]
  change _ = { p.state with
    stream := (reference p.windows p.state).stream
    connection := (reference p.windows p.state).connection }
  cases p.state
  rfl

theorem finalMemory_frame {profile} {p : Public} (g : Geometry profile p) (mem : Mem) :
    ∀ a, (∀ r ∈ mutableWords p, ¬ r.Contains a) → (finalMemory p mem).read a = mem.read a := by
  have wordValid (side : Side) (i : Nat) (fit : i + 8 ≤ (side.region p.buffers).size) :
      (Region.mk (address (side.slot p.buffers) i) 8).Valid := by
    have he : address (side.slot p.buffers) i = address (side.region p.buffers).base i := by cases side <;> rfl
    change (address (side.slot p.buffers) i).toNat + 8 ≤ 2^64
    rw [he, offset_toNat _ (side.regionValid g) (by omega)]
    have limit := side.regionValid g
    unfold Region.Valid at limit
    omega
  have maxValid (side : Side) : (Region.mk (side.maxAddress p.buffers) 8).Valid := by
    exact wordValid side side.maxOffset (by cases side <;> credit_offsets)
  have flagValid (side : Side) : (Region.mk (side.flagsAddress p.buffers) 8).Valid := by
    exact wordValid side side.flagsOffset (by cases side <;> credit_offsets)
  intro a frame
  have outside (x : Address) (valid : (Region.mk x 8).Valid) (inList : x ∈ writeAddresses p.buffers) :
      ∀ i < 8, a ≠ address x i := by
    intro i hi same
    have deny := frame ⟨x, 8⟩ (List.mem_map.mpr ⟨x, inList, rfl⟩)
    exact deny (same ▸ offset_mem ⟨x, 8⟩ valid hi)
  have maxApart (side : Side) : ∀ i < 8, a ≠ address (side.maxAddress p.buffers) i := by
    apply outside (side.maxAddress p.buffers) (maxValid side)
    cases side <;> simp [Side.maxAddress, Side.slot, Side.maxOffset, writeAddresses]
  have flagApart (side : Side) : ∀ i < 8, a ≠ address (side.flagsAddress p.buffers) i := by
    apply outside (side.flagsAddress p.buffers) (flagValid side)
    cases side <;> simp [Side.flagsAddress, Side.slot, Side.flagsOffset, writeAddresses]
  unfold finalMemory
  rw [stageMemory_byte _ _ _ _ _ _ (maxApart .connection) (flagApart .connection)]
  unfold streamMemory
  split
  · exact stageMemory_byte _ _ _ _ _ _ (maxApart .stream) (flagApart .stream)
  · rfl

private theorem fitsInst {os : OS} {p : Public} (g : Geometry os.profile p) (i n : Nat)
    (h : i + n ≤ 169) (positive : 0 < n) : Fits (codeRegion os.profile p) (address p.entry i) n :=
  fetch_fits _ g.codeValid positive (by cases os <;> exact h)

private theorem plainAllowed {os : OS} {p : Public} (g : Geometry os.profile p) (i n : Nat)
    (h : i + n ≤ 169) (pos : 0 < n) : Allowed os.profile p (plain p.entry i n) :=
  ⟨fitsInst g i n h pos, trivial, trivial⟩

private theorem readAllowed {os : OS} {p : Public} (g : Geometry os.profile p) (i n : Nat)
    (h : i + n ≤ 169) (pos : 0 < n) (a : Address) (ha : a ∈ readAddresses p.buffers) :
    Allowed os.profile p (loadAt p.entry i n a) := ⟨fitsInst g i n h pos, Or.inl ⟨ha, rfl⟩, trivial⟩

private theorem writeAllowed {os : OS} {p : Public} (g : Geometry os.profile p) (i n : Nat)
    (h : i + n ≤ 169) (pos : 0 < n) (a : Address) (ha : a ∈ writeAddresses p.buffers) :
    Allowed os.profile p (writeAt p.entry i n a) := ⟨fitsInst g i n h pos, trivial, ⟨ha, rfl⟩⟩

private theorem traceAllowed {os : OS} {p : Public} (g : Geometry os.profile p) :
    ∀ a ∈ trace p, Allowed os.profile p a := by
  have guard : ∀ a ∈ guardTrace p.entry p.buffers p.state.stream.flags, Allowed os.profile p a := by
    intro a h
    unfold guardTrace at h
    split at h
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact plainAllowed g _ _ (by decide) (by decide)
        | exact readAllowed g _ _ (by decide) (by decide) _ (by simp [readAddresses, streamFlagsOffset, streamFinalOffset])
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        first
        | exact plainAllowed g _ _ (by decide) (by decide)
        | exact readAllowed g _ _ (by decide) (by decide) _ (by simp [readAddresses, streamFlagsOffset, streamFinalOffset])
  have body (side : Side) (w : Word) (c : Credit) :
      ∀ a ∈ side.stageTrace p.entry p.buffers w c, Allowed os.profile p a := by
    intro a h
    unfold Side.stageTrace at h
    simp only [List.mem_append] at h
    rcases h with (loads | math) | stores
    · cases side <;> simp only [Side.loadTrace, List.mem_cons, List.not_mem_nil, or_false] at loads <;>
        rcases loads with rfl | rfl | rfl <;>
        exact readAllowed g _ _ (by decide) (by decide) _ (by simp [Side.slot, Side.windowOffset,
          Side.doneOffset, Side.maxOffset, readAddresses])
    · unfold Side.mathTrace at math
      have first : ∀ a ∈ [plain p.entry side.math 3, plain p.entry (side.math+3) 3,
          plain p.entry (side.math+6) 3, plain p.entry (side.math+9) 3, plain p.entry (side.math+12) 2],
          Allowed os.profile p a := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          exact plainAllowed g _ _ (by cases side <;> decide) (by decide)
      simp only [List.mem_append] at math
      rcases math with ((main | cap) | test) | branch
      · exact first a main
      · split at cap
        · simp at cap
        · simp only [List.mem_singleton] at cap
          subst a
          exact plainAllowed g _ _ (by cases side <;> decide) (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at test
        rcases test with rfl | rfl | rfl <;>
          exact plainAllowed g _ _ (by cases side <;> decide) (by decide)
      · split at branch
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at branch
          rcases branch with rfl | rfl <;>
            exact plainAllowed g _ _ (by cases side <;> decide) (by decide)
        · simp at branch
    · split at stores
      · cases side <;> simp only [Side.commitTrace, Side.flagsReadTrace, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at stores
        · rcases stores with rfl | rfl | rfl <;>
            first
            | exact plainAllowed g _ _ (by decide) (by decide)
            | exact writeAllowed g _ _ (by decide) (by decide) _ (by simp [Side.maxAddress, Side.flagsAddress,
                Side.slot, Side.maxOffset, Side.flagsOffset, writeAddresses])
        · rcases stores with rfl | rfl | rfl | rfl <;>
            first
            | exact plainAllowed g _ _ (by decide) (by decide)
            | exact writeAllowed g _ _ (by decide) (by decide) _ (by simp [Side.maxAddress, Side.flagsAddress,
                Side.slot, Side.maxOffset, Side.flagsOffset, writeAddresses])
            | exact readAllowed g _ _ (by decide) (by decide) _ (by simp [Side.flagsAddress, Side.slot, Side.flagsOffset, readAddresses])
      · simp at stores
  intro a h
  simp only [trace, List.mem_append] at h
  rcases h with ((hg | hs) | hc) | hr
  · exact guard a hg
  · unfold streamPart at hs
    split at hs
    · exact body .stream _ _ a hs
    · simp at hs
  · exact body .connection _ _ a hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact plainAllowed g _ _ (by decide) (by decide)
    · exact ⟨fitsInst g 168 1 (by decide) (by decide), Or.inr ⟨by cases os <;> decide, rfl, rfl⟩, trivial⟩

private theorem traceBound (p : Public) : (trace p).length ≤ 43 := by
  simp only [trace, List.length_append]
  have guard : (guardTrace p.entry p.buffers p.state.stream.flags).length ≤ 6 := by
    unfold guardTrace
    split <;> simp
  have stages (side : Side) (w : Word) (c : Credit) :
      (side.stageTrace p.entry p.buffers w c).length ≤ (match side with | .stream => 17 | .connection => 18) := by
    unfold Side.stageTrace Side.mathTrace
    cases side <;> split <;> split <;> split <;> simp [Side.loadTrace, Side.commitTrace, Side.flagsReadTrace]
  have stream : (streamPart p).length ≤ 17 := by
    unfold streamPart
    split
    · exact stages .stream _ _
    · simp
  have conn : (Side.connection.stageTrace p.entry p.buffers p.windows.connection p.state.connection).length ≤ 18 :=
    stages .connection _ _
  change _ + _ + _ + 2 ≤ 43
  omega

theorem x86_64_equal (os : OS) : Baseline.Equal (requirements (registered os)) := by
  apply equal_of_execution
  · intro l s e
    let p := publicKey (os := os) l s
    obtain ⟨t, run, pc, alive, memory, ok, sp, preserve⟩ := replay e
    have final := finalMemory_agrees e
    have frame := finalMemory_frame e.geometry s.mem
    refine ⟨trace p, t, run, ⟨ok, ?_, ?_, traceAllowed e.geometry, ⟨pc, alive, sp, preserve⟩,
      traceBound p, preserve.2.2.1.symm⟩⟩
    · change readState (t.mem.readSize .q) p.buffers = _
      rw [memory]
      exact final
    · refine ⟨True.intro, ?_⟩
      intro a outside
      change t.mem.read a = s.mem.read a
      rw [memory]
      exact frame a outside
  · intro l s es fs t u left right
    exact executes_deterministic left right
  · intro l l' s s' es es' t t' h h' r r' same
    obtain ⟨_, first, _⟩ := replay h
    obtain ⟨_, second, _⟩ := replay h'
    exact (executes_deterministic r first).1.trans
      ((congrArg trace same).trans (executes_deterministic r' second).1.symm)

theorem linux_equal : LinuxExpected := x86_64_equal .linux
theorem macos_equal : MacosExpected := x86_64_equal .macos
theorem windows_equal : WindowsExpected := x86_64_equal .windows

end Quic.StreamCredit.X86_64
