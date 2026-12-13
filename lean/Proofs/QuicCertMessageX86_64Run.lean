import Proofs.QuicCertMessageX86_64Validate
import Proofs.QuicCertMessageX86_64Validate
import Proofs.QuicCertMessageX86_64Finish

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def headTrace (k : Public) : List Access := (validation k).map Prod.snd

def trace (k : Public) : List Access :=
  headTrace k ++
    if successful k then
      (headerRows k.entry (output k)).map Prod.snd ++
        loopTrace k.entry (input k) (atOffset (output k) 11) k.count ++
        (tailRows k.entry (atOffset (output k) (11 + k.count)) k.written k.sp).map Prod.snd
    else (failureRows k.entry k.sp (expectedStatus k)).map Prod.snd

structure Execution (os : OS) (l : Load os.profile) (s : State) where
  terminal : State
  run : (machine os).run l s (trace (key l s)) terminal
  status : (machine os).status terminal = BitVec.ofNat 64 (expectedStatus (key l s))
  abi : (machine os).abi l s terminal
  result : OutputAgrees (machine os) (key l s) s terminal
  frame : Frame (machine os) (key l s) s terminal
  rollback : ¬ successful (key l s) → terminal.cpu.mem = s.cpu.mem

private theorem noOverlap {a b : Region} {p q : Val} (apart : a.Disjoint b)
    (hp : a.Contains p) (hq : b.Contains q) : p ≠ q :=
  fun e => apart q (e ▸ hp) hq

theorem validationIndices (k : Public) : Indices (validation k) := by
  intro row h
  unfold validation at h
  dsimp only at h
  repeat' split at h
  all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals repeat' (first | subst row | rcases h with h | h)
  all_goals simp [bare, reading, InScalar]

theorem validationNoWrite (k : Public) :
    ∀ e ∈ headTrace k, e.write = none := by
  intro e h
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp h
  unfold validation at member
  dsimp only at member
  repeat' split at member
  all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' (first | subst row | rcases member with member | member)
  all_goals rfl

private theorem validationWritesAway (k : Public) : WritesAway k.entry (validation k) := by
  intro i e h a w someWrite
  have none := validationNoWrite k e (List.mem_map.mpr ⟨(i,e), h, rfl⟩)
  rw [none] at someWrite
  contradiction

private theorem frameOf (s : State) (t : Cpu) (c : CoreFrame s.cpu t) :
    frame s {s with cpu := t} :=
  ⟨c.1, c.2, rfl⟩

private theorem headAway (b d : Val)
    (separate : ∀ i < 11, ∀ j < 173, atOffset d i ≠ atOffset b j) :
    WritesAway b (headerRows b d) := by
  intro i e member a w eq j jlt l llt
  simp only [headerRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same |
    same | same | same | same | same | same | same | same | same <;>
    cases same <;>
    simp [bare, writing, reading, plain, writeAt, readAt] at eq
  all_goals
    obtain ⟨rfl, rfl⟩ := eq
    have zero : j = 0 := by omega
    subst j
    rw [offset_add, Nat.add_zero]
    exact separate _ (by decide) l llt

private theorem tailAway (b d w sp : Val)
    (apart : ∀ i < 2, ∀ j < 173, atOffset d i ≠ atOffset b j)
    (apartWritten : ∀ i < 8, ∀ j < 173, atOffset w i ≠ atOffset b j) :
    WritesAway b (tailRows b d w sp) := by
  intro i e member a width eq j jlt l llt
  simp only [tailRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same <;>
    cases same <;>
    simp [bare, writing, reading, plain, writeAt, readAt] at eq
  · obtain ⟨rfl, rfl⟩ := eq
    have zero : j = 0 := by omega
    subst j
    simpa [atOffset] using apart 0 (by decide) l llt
  · obtain ⟨rfl, rfl⟩ := eq
    have zero : j = 0 := by omega
    subst j
    simpa [atOffset] using apart 1 (by decide) l llt
  · obtain ⟨rfl, rfl⟩ := eq
    exact apartWritten j jlt l llt

private theorem resultFromChunks (os : OS) (k : Public) (s : State) (t : Cpu)
    (ok : successful k) (word : t.mem.readSize .q k.written = BitVec.ofNat 64 (size k))
    (head : snapshot t.mem.read (output k) 11 = header k.count)
    (body : snapshot t.mem.read (atOffset (output k) 11) k.count = content (machine os) k s)
    (tail : snapshot t.mem.read (atOffset (output k) (11 + k.count)) 2 = [0, 0]) :
    OutputAgrees (machine os) k s {s with cpu := t} := by
  exact @output_of_chunks os.profile (machine os) k s {s with cpu := t} ok word head body tail

private theorem assemble (os : OS) (l : Load os.profile) (s : State) (t : Cpu)
    (ran : Steps (key l s).entry (key l s).resume s (trace (key l s)) {s with cpu := t})
    (status : t.regs.rax = BitVec.ofNat 64 (expectedStatus (key l s)))
    (pc : t.rip = continuation l) (live : t.ms = none)
    (sp : t.regs.rsp = atOffset s.cpu.regs.rsp 8)
    (core : CoreFrame s.cpu t)
    (output : OutputAgrees (machine os) (key l s) s {s with cpu := t})
    (outside : ∀ q, ¬(writtenRegion (key l s)).Contains q → ¬(outputRegion (key l s)).Contains q →
      t.mem.read q = s.cpu.mem.read q)
    (rollback : ¬ successful (key l s) → t.mem = s.cpu.mem) :
    Nonempty (Execution os l s) := by
  have fr := frameOf s t core
  exact ⟨⟨{s with cpu := t}, ran, status, ⟨pc, live, sp, fr⟩, output, ⟨fr, outside⟩, rollback⟩⟩

theorem execute (entry : Loaded os l s) : Nonempty (Execution os l s) := by
  let k := key l s
  let b := k.entry
  let r := k.resume
  let n := k.count
  let d := output k
  let src := input k
  let w := k.written
  have g : Geometry os.profile 173 k := entry.geometry
  have codeValid : (codeRegion 173 k).Valid := g.validReads _ (by simp [reads])
  have away (i : Nat) (hi : i < 173) : atOffset b i ≠ r := by
    intro eq
    apply g.resumeOutside
    change (codeRegion 173 k).Contains r
    rw [← eq]
    exact inside_offset codeValid hi
  let a := along b s.cpu (validation k)
  have valid : ValidationResult k s.cpu a := validate entry
  obtain ⟨checkSegment, aImage, aLive, aFrame⟩ :=
    segmentOfPlan (resume := r) valid.worked (validationIndices k) away entry.image entry.live entry.canonicalCode
      (validationWritesAway k)
  have aLink : a.mem.readSize .q a.regs.rsp = r := by rw [valid.memory, valid.stack]; exact entry.link
  by_cases success : successful k
  · have full := (status_success k).mp success
    have srcValid := input_valid g success
    have dstValid := output_valid g success
    have srcContains (i : Nat) (hi : i < n) : (srcRegion k).Contains (atOffset src i) :=
      input_contains success (inside_offset srcValid (by rwa [input_size success]))
    have outputContains (i : Nat) (hi : i < size k) : (outputRegion k).Contains (atOffset d i) :=
      inside_offset dstValid (by rwa [output_size success])
    have dstContains (i : Nat) (hi : i < size k) : (dstRegion k).Contains (atOffset d i) :=
      output_contains g success (outputContains i hi)
    have dstCode (i : Nat) (hi : i < size k) (j : Nat) (hj : j < 173) :
        atOffset d i ≠ atOffset b j :=
      noOverlap (g.destinationSeparate (codeRegion 173 k) (by simp [reads]))
        (dstContains i hi) (inside_offset codeValid hj)
    have writtenCode (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 173) :
        atOffset w i ≠ atOffset b j :=
      noOverlap (g.writtenSeparate (codeRegion 173 k) (by simp [reads]))
        (inside_offset g.validWritten hi) (inside_offset codeValid hj)
    have dstWritten (i : Nat) (hi : i < size k) (j : Nat) (hj : j < 8) :
        atOffset d i ≠ atOffset w j :=
      noOverlap g.outputsSeparate (dstContains i hi) (inside_offset g.validWritten hj)
    have dstSrc (i : Nat) (hi : i < size k) (j : Nat) (hj : j < n) :
        atOffset d i ≠ atOffset src j :=
      noOverlap (g.destinationSeparate (srcRegion k) (by simp [reads]))
        (dstContains i hi) (srcContains j hj)
    have distinct (i j : Nat) (hi : i < size k) (hj : j < size k)
        (same : atOffset d i = atOffset d j) : i = j :=
      offset_unique dstValid (by rwa [output_size success]) (by rwa [output_size success]) same
    have stackValid := g.validReads (stackRegion os.profile k) (by simp [reads])
    have dstStack (i : Nat) (hi : i < size k) (j : Nat) (hj : j < 8) :
        atOffset d i ≠ atOffset k.sp j :=
      noOverlap (g.destinationSeparate (stackRegion os.profile k) (by simp [reads]))
        (dstContains i hi) (inside_offset stackValid (by cases os <;> exact hj))
    have writtenStack (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
        atOffset w i ≠ atOffset k.sp j :=
      noOverlap (g.writtenSeparate (stackRegion os.profile k) (by simp [reads]))
        (inside_offset g.validWritten hi) (inside_offset stackValid (by cases os <;> exact hj))
    have length : size k = 13 + n := rfl
    have ec : expectedStatus k = 0 := success
    have aPC : a.rip = site b 15 := by simpa [validatedSite, ec] using valid.pc
    have bits : a.regs.r8 = BitVec.ofNat 64 k.destinationOffset := by
      rw [← valid.offset success]
      exact (BitVec.ofNat_toNat 64 a.regs.r8).symm
    have sum : a.regs.rdx + a.regs.r8 = d := by rw [valid.destination, bits]; rfl
    let h := along b a (headerRows b d)
    have head : HeaderResult b d a h := emitHeader aPC sum
    have headerIdx : Indices (headerRows b d) := by
      intro row member
      simp only [headerRows, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        subst row <;> simp [bare, writing, reading, InScalar]
    obtain ⟨emit, hImage, hLive, hFrame⟩ :=
      segmentOfPlan (resume := r) head.worked headerIdx away aImage aLive entry.canonicalCode
        (headAway b d (fun i hi => dstCode i (by omega)))
    have hMem : h.mem = headerMemory s.cpu.mem d a.regs.rax := by rw [head.memory, valid.memory]
    have hSrc : h.regs.rdi = src := head.source.trans valid.source
    have writtenPtr : h.regs.rcx = w := head.output.trans valid.result
    have hCount : h.regs.rax.toNat = n := by rw [head.count, valid.count]
    have hDst : h.regs.rdx = atOffset d 11 := head.destination
    have loan : CopyLoan b n {s with cpu := h} := by
      refine ⟨hCount, ?_, hImage, hLive, ?_, ?_, ?_⟩
      · simpa [show n ≠ 0 by omega] using head.pc
      · intro i hi j hj
        rw [show ({s with cpu := h} : State).cpu.regs.rdi = src from hSrc,
          show ({s with cpu := h} : State).cpu.regs.rdx = atOffset d 11 from hDst, offset_add]
        exact (dstSrc (11 + j) (by omega) i hi).symm
      · intro i hi j hj
        rw [show ({s with cpu := h} : State).cpu.regs.rdx = atOffset d 11 from hDst, offset_add]
        exact dstCode _ (by omega) j hj
      · intro i hi j hj same
        change atOffset h.regs.rdx i = atOffset h.regs.rdx j at same
        rw [hDst, offset_add, offset_add] at same
        have := distinct (11+i) (11+j) (by omega) (by omega) same
        omega
    obtain ⟨v, body, copied⟩ := copyLoop (resume := r) (entry.canonicalCode 131 (by decide)) away loan
    change Segment b r {s with cpu := h} (loopTrace b h.regs.rdi h.regs.rdx n) v at body
    rw [hSrc, hDst] at body
    have vFrame := aFrame.trans (hFrame.trans copied.core)
    have vWritten := copied.transcript.trans writtenPtr
    have vTotal : v.cpu.regs.r10 = BitVec.ofNat 64 (size k) :=
      copied.total.trans (head.total.trans (valid.total success))
    let endDst := atOffset d (11+n)
    have vDst : v.cpu.regs.rdx = endDst := by
      rw [copied.destinationEnd]
      change atOffset h.regs.rdx n = _
      rw [hDst, offset_add]
    have vSP : v.cpu.regs.rsp = k.sp := copied.stack.trans (head.stack.trans valid.stack)
    let t := along b v.cpu (tailRows b endDst w k.sp)
    have vStack (j : Nat) (hj : j < 8) :
        v.cpu.mem.read (atOffset k.sp j) = s.cpu.mem.read (atOffset k.sp j) := by
      rw [copied.unchanged, hMem, headerOutside]
      · exact fun i hi => (dstStack i (by omega) j hj).symm
      · intro i hi
        change atOffset k.sp j ≠ atOffset h.regs.rdx i
        rw [hDst, offset_add]
        exact (dstStack _ (by omega) j hj).symm
    have outStack (j : Nat) (hj : j < 8) :
        (tailMemory v.cpu.mem endDst w v.cpu.regs.r10).read (atOffset k.sp j) =
          s.cpu.mem.read (atOffset k.sp j) := by
      rw [tailOutside, vStack j hj]
      · exact (dstStack (11+n) (by omega) j hj).symm
      · rw [offset_add]
        exact (dstStack (11+n+1) (by omega) j hj).symm
      · exact fun i hi => (writtenStack i hi j hj).symm
    have link : (tailMemory v.cpu.mem endDst w v.cpu.regs.r10).readSize .q v.cpu.regs.rsp = r := by
      rw [vSP]
      refine Eq.trans ?_ entry.link
      apply Mem.readN_congr
      exact outStack
    obtain ⟨endPlan, endPC, endStatus, endSP, endMem⟩ :=
      tailPlan (b := b) (resume := r) copied.pc vDst vWritten entry.returnCanonical link
    rw [vSP] at endPlan endPC endStatus endSP endMem
    have endIdx : Indices (tailRows b endDst w k.sp) := by
      intro row member
      simp only [tailRows, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h | h <;> subst row <;> simp [bare, writing, reading, InScalar]
    obtain ⟨ending, _, tLive, endFrame⟩ :=
      segmentOfPlan (resume := r) endPlan endIdx away copied.image copied.live entry.canonicalCode
        (tailAway b endDst w k.sp (fun i hi j hj => by rw [offset_add]; exact dstCode _ (by omega) j hj) writtenCode)
    have tMem : t.mem = tailMemory v.cpu.mem endDst w (BitVec.ofNat 64 (size k)) := by exact endMem.trans (congrArg (tailMemory v.cpu.mem endDst w) vTotal)
    have metadata : {v with cpu := h} = {s with cpu := h} := copied.metadata
    have same : {v with cpu := t} = {s with cpu := t} := congrArg (fun q : State => {q with cpu := t}) metadata
    let target : State := {s with cpu := t}
    have ran : Steps b r s (trace k) target := by
      change Steps b r s (trace k) {s with cpu := t}
      rw [← same]
      simpa only [trace, headTrace, if_pos success, List.append_assoc, List.append_nil] using
        (((checkSegment.join emit).join body).join ending).appendTo (Steps.returned _ endPC tLive)
    have word : t.mem.readSize .q w = BitVec.ofNat 64 (size k) := by
      rw [tMem, tailMemory, wordRoundtrip]
    have separateTail (i : Nat) (hi : i < 11+n) (j : Nat) (hj : j < 2) :
        atOffset d i ≠ atOffset endDst j := by
      rw [offset_add]
      intro same
      have := distinct i (11+n+j) (by omega) (by omega) same
      omega
    have tailStable (i : Nat) (hi : i < 11+n) :
        t.mem.read (atOffset d i) = v.cpu.mem.read (atOffset d i) := by
      rw [tMem]
      apply tailOutside
      · simpa [atOffset] using separateTail i hi 0 (by decide)
      · exact separateTail i hi 1 (by decide)
      · intro j hj
        exact dstWritten i (by omega) j hj
    have headBytes : snapshot t.mem.read d 11 = header n := by
      have nEq : (a.regs.rax).toNat = n := valid.count
      rw [← nEq]
      refine (snapshot_eq_of_bytes d d 11 _ _ ?_).trans (headerBytes s.cpu.mem d (a.regs.rax) (by rw [valid.count]; exact full.2.1) ?_)
      · intro i hi
        rw [tailStable i (by omega), copied.unchanged, hMem]
        intro j hj same
        change atOffset d i = atOffset h.regs.rdx j at same
        rw [hDst, offset_add] at same
        have := distinct i (11+j) (by omega) (by omega) same
        omega
      · exact fun i hi j hj => distinct i j (by omega) (by omega)
    have bodyBytes : snapshot t.mem.read (atOffset d 11) n = content (machine os) k s := by
      unfold content
      rw [input_size success]
      apply snapshot_eq_of_bytes
      intro i hi
      rw [offset_add, tailStable _ (by omega)]
      have matchCopy := copied.copied i hi
      change v.cpu.mem.read (atOffset h.regs.rdx i) = h.mem.read (atOffset h.regs.rdi i) at matchCopy
      rw [hDst, offset_add, hSrc, hMem, headerOutside] at matchCopy
      · exact matchCopy
      · intro j hj
        exact (dstSrc j (by omega) i hi).symm
    have tailBytes : snapshot t.mem.read endDst 2 = [0, 0] := by
      have out (i : Nat) (hi : i < 2) (j : Nat) (hj : j < 8) :
          atOffset endDst i ≠ atOffset w j := by rw [offset_add]; exact dstWritten _ (by omega) j hj
      have distinctEnd : endDst ≠ atOffset endDst 1 := by
        intro same
        have eq : atOffset d (11+n) = atOffset d (11+n+1) := by
          change atOffset d (11+n) = atOffset (atOffset d (11+n)) 1 at same
          rwa [offset_add] at same
        have := distinct (11+n) (11+n+1) (by omega) (by omega) eq
        omega
      change [UInt8.ofBitVec (t.mem.read (atOffset endDst 0)),
        UInt8.ofBitVec (t.mem.read (atOffset endDst 1))] = _
      rw [tMem, tailMemory, wordOther _ _ _ _ (out 0 (by decide)), wordOther _ _ _ _ (out 1 (by decide))]
      rw [show atOffset endDst 0 = endDst by simp [atOffset], Mem.read_write_ne _ _ _ _ distinctEnd,
        readSame, readSame]
      rfl
    have bytesOutside : ∀ q, ¬(writtenRegion k).Contains q → ¬(outputRegion k).Contains q →
        t.mem.read q = s.cpu.mem.read q := by
      intro q outW outD
      have noD (i : Nat) (hi : i < size k) : q ≠ atOffset d i :=
        fun e => outD (e ▸ outputContains i hi)
      rw [tMem, tailOutside v.cpu.mem endDst w (BitVec.ofNat 64 (size k)) q
        (noD (11+n) (by omega))
        (by rw [offset_add]; exact noD _ (by omega))
        (fun i hi e => outW (e ▸ inside_offset g.validWritten hi))]
      rw [copied.unchanged q (by
        intro i hi
        change q ≠ atOffset h.regs.rdx i
        rw [hDst, offset_add]
        exact noD _ (by omega)), hMem, headerOutside s.cpu.mem d (a.regs.rax) q (fun i hi => noD i (by omega))]
    have result := resultFromChunks os k s t success word headBytes bodyBytes tailBytes
    have status : t.regs.rax = BitVec.ofNat 64 (expectedStatus k) := by rw [ec]; exact endStatus
    exact assemble os l s t ran status endPC tLive endSP (vFrame.trans endFrame) result bytesOutside
      (fun bad => (bad success).elim)
  · have codes : expectedStatus k = 1 ∨ expectedStatus k = 2 :=
      (expectedStatus_cases k).resolve_left success
    have aPC : a.rip = site b (if expectedStatus k = 1 then 45 else 47) := by
      rcases codes with h | h <;> simpa [validatedSite, h] using valid.pc
    let t := along b a (failureRows b k.sp (expectedStatus k))
    obtain ⟨failure, pc, status, sp, memory⟩ := failurePlan (b := b) (resume := r) codes aPC entry.returnCanonical aLink
    rw [valid.stack] at failure pc status sp memory
    have failureIdx : Indices (failureRows b k.sp (expectedStatus k)) := by
      rcases codes with h | h <;> intro row member <;>
        simp only [failureRows, h, if_pos, if_false, Nat.reduceEqDiff,
          List.mem_cons, List.not_mem_nil, or_false] at member <;>
        rcases member with h | h <;> subst row <;> simp [bare, reading, InScalar]
    have failureWrite : WritesAway b (failureRows b k.sp (expectedStatus k)) := by
      rcases codes with h | h <;> intro i e member x width eq <;>
        simp only [failureRows, h, if_pos, if_false, Nat.reduceEqDiff,
          List.mem_cons, List.not_mem_nil, or_false] at member <;>
        rcases member with h | h <;> cases h <;> contradiction
    obtain ⟨returning, _, live, c⟩ :=
      segmentOfPlan (resume := r) failure failureIdx away aImage aLive entry.canonicalCode failureWrite
    have tMem : t.mem = s.cpu.mem := memory.trans valid.memory
    let target : State := {s with cpu := t}
    have ran : Steps b r s (trace k) target := by
      simpa only [trace, headTrace, if_neg success, List.append_nil] using
        (checkSegment.join returning).appendTo (Steps.returned _ pc live)
    exact assemble os l s t ran status pc live sp (aFrame.trans c)
      (fun h => (success h).elim) (fun q _ _ => congrArg (fun m : Mem => m.read q) tMem)
      (fun _ => tMem)

end Quic.CertMessage.X86_64
