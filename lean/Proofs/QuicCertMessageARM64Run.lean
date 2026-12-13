import Proofs.QuicCertMessageARM64Validate
import Proofs.QuicCertMessageARM64Finish

namespace Quic.CertMessage.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def headTrace (k : Public) : List Access := (validation k).map Prod.snd

def trace (k : Public) : List Access :=
  headTrace k ++
    if successful k then
      (headerRows k.entry (output k)).map Prod.snd ++
        loopTrace k.entry (input k) (atOffset (output k) 11) k.count ++
        (tailRows k.entry (atOffset (output k) (11 + k.count)) k.written).map Prod.snd
    else (failureRows k.entry (expectedStatus k)).map Prod.snd

structure Execution (os : OS) (l : Load os.profile) (s : State) where
  terminal : State
  run : (machine os).run l s (trace (key l s)) terminal
  status : (machine os).status terminal = BitVec.ofNat 64 (expectedStatus (key l s))
  abi : (machine os).abi l s terminal
  result : OutputAgrees (machine os) (key l s) s terminal
  frame : Frame (machine os) (key l s) s terminal
  rollback : ¬ successful (key l s) → terminal.cpu.mem = s.cpu.mem

private theorem noOverlap {a b : Region} {p q : Word} (apart : a.Disjoint b)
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

private theorem frameOf (s : State) (t : CPU) (c : CoreFrame s.cpu t)
    (p : t.mem.perm = s.cpu.mem.perm) : frame s {s with cpu := t} :=
  ⟨c.1, c.2, p, rfl, rfl, rfl⟩

private theorem spOf (c : CoreFrame s t) : t.sp = s.sp := by
  have h := congrArg Arm64.State.sp c.2
  exact h

private theorem headAway (b d : Word)
    (separate : ∀ i < 11, ∀ j < 188, atOffset d i ≠ atOffset b j) :
    WritesAway b (headerRows b d) := by
  intro i e member a w eq j jlt l llt
  simp only [headerRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same | same |
    same | same | same | same | same | same | same | same | same <;>
    cases same <;>
    simp [bare, writing, plain, writeEvent] at eq
  all_goals
    obtain ⟨rfl, rfl⟩ := eq
    have zero : j = 0 := by omega
    subst j
    rw [offset_add, Nat.add_zero]
    exact separate _ (by decide) l llt

private theorem tailAway (b d w : Word)
    (apart : ∀ i < 2, ∀ j < 188, atOffset d i ≠ atOffset b j)
    (apartWritten : ∀ i < 8, ∀ j < 188, atOffset w i ≠ atOffset b j) :
    WritesAway b (tailRows b d w) := by
  intro i e member a width eq j jlt l llt
  simp only [tailRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same <;>
    cases same <;>
    simp [bare, writing, plain, writeEvent] at eq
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

theorem execute (entry : Loaded os l s) : Nonempty (Execution os l s) := by
  let k := key l s
  let b := k.entry
  let r := k.resume
  let n := k.count
  let d := output k
  let src := input k
  let w := k.written
  have g : Geometry os.profile 188 k := entry.geometry
  have codeValid : (codeRegion 188 k).Valid := g.validReads _ (by simp [reads])
  have away (i : Nat) (hi : i < 47) : site b i ≠ r := by
    intro eq
    apply g.resumeOutside
    change (codeRegion 188 k).Contains r
    rw [← eq]
    exact inside_offset codeValid (by change 4 * i < 188; omega)
  let a := along b s.cpu (validation k)
  have valid : ValidationResult k s.cpu a := validate entry
  obtain ⟨checkSegment, aImage, aLive, aFrame⟩ :=
    segmentOfPlan (resume := r) valid.worked (validationIndices k) away entry.image entry.live
      (validationWritesAway k)
  have aLink : reg a 30 = r := (aFrame.1 30 (by decide)).trans entry.link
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
    have dstCode (i : Nat) (hi : i < size k) (j : Nat) (hj : j < 188) :
        atOffset d i ≠ atOffset b j :=
      noOverlap (g.destinationSeparate (codeRegion 188 k) (by simp [reads]))
        (dstContains i hi) (inside_offset codeValid hj)
    have writtenCode (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 188) :
        atOffset w i ≠ atOffset b j :=
      noOverlap (g.writtenSeparate (codeRegion 188 k) (by simp [reads]))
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
    have length : size k = 13 + n := rfl
    have ec : expectedStatus k = 0 := success
    have aPC : a.pc = site b 15 := by simpa [validatedSite, ec] using valid.pc
    have bits : reg a 5 = BitVec.ofNat 64 k.destinationOffset := by
      rw [← valid.offset success]
      exact (BitVec.ofNat_toNat 64 (reg a 5)).symm
    have sum : reg a 2 + reg a 5 = d := by rw [valid.destination, bits]; rfl
    have dstWritable (i : Nat) (hi : i < size k) :
        s.cpu.mem.canWrite (atOffset d i) 1 = true := by
      have fits := full.2.2.2.2
      rw [show atOffset d i = atOffset k.dst (k.destinationOffset + i) from offset_add ..]
      exact entry.destinationWrite _ (by change k.destinationOffset + i < k.destinationExtent; omega)
    let h := along b a (headerRows b d)
    have head : HeaderResult b d a h := emitHeader aPC sum (fun i hi => valid.memory.symm ▸ dstWritable i (by omega))
    have headerIdx : Indices (headerRows b d) := by
      intro row member
      simp only [headerRows, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        subst row <;> simp [bare, writing, InScalar]
    obtain ⟨emit, hImage, hLive, hFrame⟩ :=
      segmentOfPlan (resume := r) head.worked headerIdx away aImage aLive
        (headAway b d (fun i hi => dstCode i (by omega)))
    have hMem : h.mem = headerMemory s.cpu.mem d (reg a 4) := by rw [head.memory, valid.memory]
    have hPerm : h.mem.perm = s.cpu.mem.perm := by rw [hMem, headerPerm]
    have hSrc : reg h 0 = src := head.source.trans valid.source
    have writtenPtr : reg h 3 = w := head.output.trans valid.result
    have hCount : (reg h 4).toNat = n := by rw [head.count, valid.count]
    have hDst : reg h 2 = atOffset d 11 := head.destination
    have loan : CopyLoan b n h := by
      refine ⟨hCount, by simpa [show n ≠ 0 by omega] using head.pc, hImage, hLive,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hSrc, hMem]
        exact headerSourcePerm _ _ _ _ (entry.sourceRead i (by have fit : n ≤ s.sourceExtent := full.2.2.1; omega))
      · intro i hi
        rw [hDst, offset_add, writePermUnchanged hPerm]
        exact dstWritable _ (by omega)
      · intro i hi j hj
        rw [hSrc, hDst, offset_add]
        exact (dstSrc (11 + j) (by omega) i hi).symm
      · intro i hi j hj
        rw [hDst, offset_add]
        exact dstCode _ (by omega) j hj
      · intro i hi j hj hsame
        rw [hDst, offset_add, offset_add] at hsame
        have := distinct (11+i) (11+j) (by omega) (by omega) hsame
        omega
    obtain ⟨v, body, copied⟩ := copyLoop (resume := r) away loan
    rw [hSrc, hDst] at body
    have vFrame := aFrame.trans (hFrame.trans copied.core)
    have vWritten := copied.lengthPointer.trans writtenPtr
    have vTotal : reg v 7 = BitVec.ofNat 64 (size k) :=
      copied.total.trans (head.total.trans (valid.total success))
    let endDst := atOffset d (11+n)
    have vDst : reg v 2 = endDst := by rw [copied.destinationEnd, hDst, offset_add]
    have vPerm := copied.permissions.trans hPerm
    have vLink : reg v 30 = r := (vFrame.1 30 (by decide)).trans entry.link
    let t := along b v (tailRows b endDst w)
    have w0 : v.mem.canWrite endDst 1 = true := by
      rw [writePermUnchanged vPerm]
      exact dstWritable _ (by omega)
    have w1 : v.mem.canWrite (atOffset endDst 1) 1 = true := by
      rw [writePermUnchanged vPerm, offset_add]
      exact dstWritable _ (by omega)
    have ww : v.mem.canWrite w 8 = true := by rw [writePermUnchanged vPerm]; exact entry.writtenWrite
    obtain ⟨endPlan, endPC, endStatus, endMem⟩ := tailPlan copied.pc vDst vWritten vLink w0 w1 ww
    have endIdx : Indices (tailRows b endDst w) := by
      intro row member
      simp only [tailRows, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h | h <;> subst row <;> simp [bare, writing, InScalar]
    obtain ⟨ending, _, tLive, endFrame⟩ :=
      segmentOfPlan (resume := r) endPlan endIdx away copied.image copied.live
        (tailAway b endDst w (fun i hi j hj => by rw [offset_add]; exact dstCode _ (by omega) j hj) writtenCode)
    have tMem : t.mem = tailMemory v.mem endDst w (BitVec.ofNat 64 (size k)) := by rw [endMem, vTotal]
    have tPerm : t.mem.perm = s.cpu.mem.perm := by rw [tMem, tailPerm, vPerm]
    have cf := frameOf s t (vFrame.trans endFrame) tPerm
    let target : State := {s with cpu := t}
    have ran : Steps b r s.cpu (trace k) t := by
      simpa only [trace, headTrace, if_pos success, List.append_assoc] using
        (((checkSegment.join emit).join body).join ending).appendTo (Steps.returned _ endPC tLive)
    have word : t.mem.read64 w = BitVec.ofNat 64 (size k) := by rw [tMem, tailMemory, wordRoundtrip]
    have separateTail (i : Nat) (hi : i < 11+n) (j : Nat) (hj : j < 2) :
        atOffset d i ≠ atOffset endDst j := by
      rw [offset_add]
      intro same
      have := distinct i (11+n+j) (by omega) (by omega) same
      omega
    have tailStable (i : Nat) (hi : i < 11+n) :
        t.mem.read8 (atOffset d i) = v.mem.read8 (atOffset d i) := by
      rw [tMem]
      apply tailOutside
      · simpa [atOffset] using separateTail i hi 0 (by decide)
      · exact separateTail i hi 1 (by decide)
      · intro j hj
        exact dstWritten i (by omega) j hj
    have headBytes : snapshot t.mem.read8 d 11 = header n := by
      have nEq : (reg a 4).toNat = n := valid.count
      rw [← nEq]
      refine (snapshot_eq_of_bytes d d 11 _ _ ?_).trans (headerBytes s.cpu.mem d (reg a 4) (by rw [valid.count]; exact full.2.1) ?_)
      · intro i hi
        rw [tailStable i (by omega), copied.unchanged, hMem]
        intro j hj same
        rw [hDst, offset_add] at same
        have := distinct i (11+j) (by omega) (by omega) same
        omega
      · exact fun i hi j hj => distinct i j (by omega) (by omega)
    have bodyBytes : snapshot t.mem.read8 (atOffset d 11) n = content (machine os) k s := by
      unfold content
      rw [input_size success]
      apply snapshot_eq_of_bytes
      intro i hi
      rw [offset_add, tailStable _ (by omega)]
      have matchCopy := copied.copied i hi
      rw [hDst, offset_add, hSrc, hMem, headerOutside] at matchCopy
      · exact matchCopy
      · intro j hj
        exact (dstSrc j (by omega) i hi).symm
    have tailBytes : snapshot t.mem.read8 endDst 2 = [0, 0] := by
      have out (i : Nat) (hi : i < 2) (j : Nat) (hj : j < 8) :
          atOffset endDst i ≠ atOffset w j := by rw [offset_add]; exact dstWritten _ (by omega) j hj
      have distinctEnd : endDst ≠ atOffset endDst 1 := by
        intro same
        have eq : atOffset d (11+n) = atOffset d (11+n+1) := by
          change atOffset d (11+n) = atOffset (atOffset d (11+n)) 1 at same
          rwa [offset_add] at same
        have := distinct (11+n) (11+n+1) (by omega) (by omega) eq
        omega
      change [UInt8.ofBitVec (t.mem.read8 (atOffset endDst 0)),
        UInt8.ofBitVec (t.mem.read8 (atOffset endDst 1))] = _
      rw [tMem, tailMemory, wordOther _ _ _ _ (out 0 (by decide)), wordOther _ _ _ _ (out 1 (by decide))]
      rw [show atOffset endDst 0 = endDst by simp [atOffset], readUnchanged _ _ _ _ distinctEnd,
        readWritten, readWritten]
      rfl
    have bytesOutside : ∀ q, ¬(writtenRegion k).Contains q → ¬(outputRegion k).Contains q →
        t.mem.read8 q = s.cpu.mem.read8 q := by
      intro q outW outD
      have noD (i : Nat) (hi : i < size k) : q ≠ atOffset d i :=
        fun e => outD (e ▸ outputContains i hi)
      rw [tMem, tailOutside v.mem endDst w (BitVec.ofNat 64 (size k)) q
        (noD (11+n) (by omega))
        (by rw [offset_add]; exact noD _ (by omega))
        (fun i hi e => outW (e ▸ inside_offset g.validWritten hi))]
      rw [copied.unchanged q (by
        intro i hi
        rw [hDst, offset_add]
        exact noD _ (by omega)), hMem, headerOutside s.cpu.mem d (reg a 4) q (fun i hi => noD i (by omega))]
    exact ⟨⟨target, ⟨ran, rfl, rfl, rfl⟩, by change reg t 0 = BitVec.ofNat 64 (expectedStatus k); rw [ec]; exact endStatus,
      ⟨endPC, tLive, spOf (vFrame.trans endFrame), cf⟩,
      output_of_chunks (m := machine os) k s target success word headBytes bodyBytes tailBytes, ⟨cf, bytesOutside⟩,
      fun bad => (bad success).elim⟩⟩
  · have codes : expectedStatus k = 1 ∨ expectedStatus k = 2 :=
      (expectedStatus_cases k).resolve_left success
    have aPC : a.pc = site b (if expectedStatus k = 1 then 43 else 45) := by
      rcases codes with h | h <;> simpa [validatedSite, h] using valid.pc
    let t := along b a (failureRows b (expectedStatus k))
    obtain ⟨failure, pc, status, memory⟩ := failurePlan codes aPC aLink
    have failureIdx : Indices (failureRows b (expectedStatus k)) := by
      rcases codes with h | h <;> intro row member <;>
        simp only [failureRows, h, if_pos, if_false, Nat.reduceEqDiff,
          List.mem_cons, List.not_mem_nil, or_false] at member <;>
        rcases member with h | h <;> subst row <;> simp [bare, writing, InScalar]
    have failureWrite : WritesAway b (failureRows b (expectedStatus k)) := by
      rcases codes with h | h <;> intro i e member x width eq <;>
        simp only [failureRows, h, if_pos, if_false, Nat.reduceEqDiff,
          List.mem_cons, List.not_mem_nil, or_false] at member <;>
        rcases member with h | h <;> cases h <;> contradiction
    obtain ⟨returning, _, live, c⟩ :=
      segmentOfPlan (resume := r) failure failureIdx away aImage aLive failureWrite
    have tMem : t.mem = s.cpu.mem := memory.trans valid.memory
    have cf := frameOf s t (aFrame.trans c) (congrArg Memory.perm tMem)
    let target : State := {s with cpu := t}
    have ran : Steps b r s.cpu (trace k) t := by
      simpa only [trace, headTrace, if_neg success, List.append_nil] using
        (checkSegment.join returning).appendTo (Steps.returned _ pc live)
    exact ⟨⟨target, ⟨ran, rfl, rfl, rfl⟩, status, ⟨pc, live, spOf (aFrame.trans c), cf⟩,
      fun h => (success h).elim, ⟨cf, fun q _ _ => congrArg (fun m : Memory => m.read8 q) tMem⟩, fun _ => tMem⟩⟩

end Quic.CertMessage.ARM64
