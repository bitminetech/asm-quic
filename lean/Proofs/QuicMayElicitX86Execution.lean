import Expected.QuicMayElicitX86Observed
import Expected.QuicMayElicitX86Execution
import Proofs.QuicMayElicitX86Prefix
import Proofs.QuicMayElicitX86Middle
import Proofs.QuicRingFreeX86Baseline

namespace Quic.MayElicit.X86Frame

open X86 Quic.Put24.Contract Quic.RingFree.X86_64

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {os : OS} {load : Load os.profile} {base : Val} {s : Cpu} {g : Grants}

private theorem slotOffset (s : Cpu) : slot s = link s + BitVec.ofNat 64 48 := by
  unfold slot frame link
  bv_omega

private theorem stableByte (s : Cpu) (p : Val)
    (sep : ∀ i, i < 64 → p ≠ link s + BitVec.ofNat 64 i) :
    (expectedMem s).read p = s.mem.read p ∧ (afterRing s).read p = s.mem.read p := by
  have stable (m : Mem) (q v : Val) (k : Nat) (hk : k ≤ 56)
      (atK : q = link s + BitVec.ofNat 64 k) :
      (m.writeSize .q q v).read p = m.read p := by
    apply writeOutput_frame
    intro j hj
    rw [atK, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sep _ (by omega)
  have outside (m : Mem) (q v : Val)
      (hq : q ∈ [frame s, frame s + 8, frame s + 16, frame s + 24, frame s + 32,
        s.regs.rsp - 64, slot s]) : (m.writeSize .q q v).read p = m.read p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply stable _ _ _ 8 (by decide) <;> simp [frame, link] <;> bv_omega
    · apply stable _ _ _ 16 (by decide) <;> simp [frame, link] <;> bv_omega
    · apply stable _ _ _ 24 (by decide) <;> simp [frame, link] <;> bv_omega
    · apply stable _ _ _ 32 (by decide) <;> simp [frame, link] <;> bv_omega
    · apply stable _ _ _ 40 (by decide) <;> simp [frame, link] <;> bv_omega
    · apply stable _ _ _ 0 (by decide) <;> simp [link]
    · exact stable _ _ _ 48 (by decide) (slotOffset s)
  simp (disch := simp) only [afterRing, expectedMem, spilled, List.foldl, outside, and_self]

private theorem stableWord (e : ExecutionEntry os load base g s)
    (p : Val) (hp : p ∈ inputs s) :
    (expectedMem s).readSize .q p = s.mem.readSize .q p ∧
    (afterRing s).readSize .q p = s.mem.readSize .q p := by
  have atByte (i : Nat) (hi : i < 8) := stableByte s (p + BitVec.ofNat 64 i)
    (fun j hj => (e.frameData p hp j i hj hi).symm)
  exact ⟨Mem.readN_congr _ _ _ _ (fun i hi => (atByte i hi).1),
    Mem.readN_congr _ _ _ _ (fun i hi => (atByte i hi).2)⟩

private theorem restored (s : Cpu) :
    (afterRing s).readSize .q (frame s + 0) = s.regs.rdi ∧
    (afterRing s).readSize .q (frame s + 8) = s.regs.rsi ∧
    (afterRing s).readSize .q (frame s + 16) = s.regs.rdx ∧
    (afterRing s).readSize .q (frame s + 24) = s.regs.rcx ∧
    (afterRing s).readSize .q (frame s + 32) = s.regs.r8 := by
  have other (m : Mem) (q p v : Val) (diff : Apart p 8 q 8) :
      (m.writeSize .q q v).readSize .q p = m.readSize .q p :=
    output_preserves_return _ _ _ _ diff
  rw [show frame s + 0 = frame s by simp]
  simp (disch := unfold Apart; intro i j hi hj; bv_omega) only
    [afterRing, slot, expectedMem, spilled, List.foldl, frame,
     ↓roundtrip_readSize_writeSize_q, other, and_self]

private theorem admit (e : ExecutionEntry os load base g s) {c : Cpu}
    (live : c.ms = none) (sp : c.regs.rsp = link s) (ip : c.rip = base - 0x5dc0)
    (mem : c.mem = expectedMem s) (conn : c.regs.rdi = s.regs.rdi)
    (out : c.regs.rsi = slot s) (df : c.flags.df = s.flags.df) :
    Nonempty (LoadedEntry os load c) := by
  have image : memoryImage load.actualEntry c.mem = byteImage := by
    rw [mem, ← e.ringImage, memoryImage, memoryImage]
    apply List.map_congr_left
    intro i hi
    rw [(stableByte s _ (fun j hj => (e.frameRing j i hj (List.mem_range.mp hi)).symm)).1]
  have linkWord : c.mem.readSize .q c.regs.rsp = base + 38 := by
    rw [mem, sp]
    simp only [expectedMem, spilled, List.foldl, link, roundtrip_readSize_writeSize_q, e.ip]
  have addr : load.actualCall + 5 = base + 38 := by rw [e.branch]; bv_omega
  refine ⟨⟨g.read, g.write, g.exec, ?_, linkWord.trans addr.symm, e.callExtent, ?_, ?_⟩⟩
  · refine ⟨live, image, ip.trans e.target.symm, ?_, ?_, ?_, ?_, df.trans e.direction,
      ?_, ?_, ?_, e.ringExtent, ?_, ?_, ?_, e.ringExec, ?_, ?_, ?_⟩
    · rw [linkWord]; exact e.ringReturn
    · rw [conn]; exact e.connAligned
    · rw [out]; exact e.slotAligned
    · rw [sp]; exact e.stackAligned
    · rw [conn]; exact e.connExtent
    · rw [out]; exact e.slotExtent
    · rw [sp]; exact e.linkExtent
    · rw [conn]; exact e.connRead
    · intro i hi
      rw [out, slotOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact e.stackWrite _ (by omega)
    · rw [sp]; exact fun i hi => e.stackRead _ (by omega)
    · rw [conn, out]; exact e.slotConn
    · rw [sp, out, slotOffset]
      intro i j hi hj
      bv_omega
    · rw [out, slotOffset]
      intro i j hi hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (e.frameRing (48+j) i (by omega) hi).symm
  · intro i hi
    rw [addr]
    change g.exec (base + BitVec.ofNat 64 38 + _)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.gateExec _ (by omega)
  · rw [out]; exact e.slotCall

private theorem postEntry (e : ExecutionEntry os load base g s) {r : Cpu}
    (pc : r.rip = base + 38) (live : r.ms = none) (mem : r.mem = afterRing s)
    (sp : r.regs.rsp = frame s) :
    SuffixEntry (base + 38) r ∧ resumeInput r = entryInput s ∧ saved r 32 = s.regs.r8 ∧
      RingCutpoint (resumeInput r) (saved r 40) ∧ returnTarget r = s.mem.readSize .q s.regs.rsp := by
  obtain ⟨conn, packet, space, needs, out⟩ := restored s
  have regs : saved r 0 = s.regs.rdi ∧ saved r 8 = s.regs.rsi ∧ saved r 16 = s.regs.rdx ∧
      saved r 24 = s.regs.rcx ∧ saved r 32 = s.regs.r8 := by
    simp only [saved, mem, sp, conn, packet, space, needs, out, and_self]
  obtain ⟨c0, c1, c2, c3, c4⟩ := regs
  have data (p : Val) (hp : p ∈ inputs s) := (stableWord e p hp).2
  have eq : resumeInput r = entryInput s := by
    simp (disch := simp [inputs]) only [resumeInput, entryInput, c0, c1, c2, c3, mem, data]
  have ret : r.regs.rsp + 56 = s.regs.rsp := by rw [sp, frame]; bv_omega
  have target : returnTarget r = s.mem.readSize .q s.regs.rsp := by
    rw [returnTarget, mem, ret, data _ (by simp [inputs])]
  have code (i : Nat) (hi : i < 162) := (stableByte s (base + BitVec.ofNat 64 i)
    (fun j hj => (e.frameGate j i hj hi).symm)).2
  have exit (i : Nat) : base + 38 + 109 + BitVec.ofNat 64 i =
      base + BitVec.ofNat 64 (147 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    bv_omega
  refine ⟨?_, eq, c4, ?_, target⟩
  · refine ⟨⟨pc, live, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [mem, ← e.middleImage i]
      have hi : i.val < 109 := i.isLt
      change (afterRing s).read (base + BitVec.ofNat 64 38 + _) =
        s.mem.read (base + BitVec.ofNat 64 38 + _)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code _ (by omega)
    · intro i
      rw [mem, ← e.exitImage i, exit]
      have hi : i.val < 15 := i.isLt
      exact code _ (by omega)
    · intro i j hi hj
      rw [c4, exit]
      change j < 15 at hj
      exact e.outGate i (147+j) hi (by omega)
    · rw [c4, ret]; exact e.outReturn
    · rw [target]; exact e.callerReturn
  · rw [eq, saved, mem, sp, afterRing]
    exact roundtrip_readSize_writeSize_q _ (slot s) _

private theorem execute (os : OS) (certificate : Baseline.Equal (registered os).Requirements) :
    ExecutionExpected os := by
  intro load base g s e
  obtain ⟨c, prefixPath, live, sp, pc, mem, conn, out, df, prefixABI⟩ := fetched_prefix base s e.toEntry
  have nested := admit e live sp pc mem conn out df
  obtain ⟨r, run⟩ := certificate.terminationAndBounds.1 load c nested
  have returned := certificate.callingConvention.2 load c _ r nested run
  have output := certificate.referenceOutput load c _ r nested run
  change r.rip = load.actualCall + 5 ∧ r.regs.rsp = c.regs.rsp + 8 ∧ r.ms = none ∧ _ at returned
  have actual : r.rip = base + 38 := by rw [returned.1, e.branch]; bv_omega
  have stack : r.regs.rsp = frame s := by rw [returned.2.1, sp, frame]; bv_omega
  have ring : r.mem = afterRing s := by
    have h := output.1
    change r.mem = c.mem.writeSize .q c.regs.rsi (Quic.RingFree.Registered.result
      (c.mem.readSize .q (c.regs.rdi + 0x8a8)) (c.mem.readSize .q (c.regs.rdi + 0x898))) at h
    have data (p : Val) (hp : p ∈ inputs s) := (stableWord e p hp).1
    rw [h, conn, out, mem, data _ (by simp [inputs]), data _ (by simp [inputs])]
    rfl
  obtain ⟨entry, eq, arg, cut, target⟩ := postEntry e actual returned.2.2.1 ring stack
  obtain ⟨u, t, middle, last, ok, rsp, ret, written, status, suffixABI⟩ := fetched_suffix _ _ entry cut
  have ringABI : abi r = abi c :=
    Prod.ext returned.2.2.2.1 returned.2.2.2.2
  refine ⟨c, r, u, t, prefixPath, nested, run.1, middle, last, ok, ?_, ?_, status, ret.trans target,
    suffixABI.trans (ringABI.trans prefixABI)⟩
  · rw [written, eq, arg, ring]
  · rw [rsp, stack, frame]; bv_omega

theorem linux_execution : LinuxExecution := execute .linux linux_equal
theorem windows_execution : WindowsExecution := execute .windows windows_equal
theorem macos_execution : MacosExecution := execute .macos macos_equal

open Resources

private theorem observed_call (os : OS) (load : Load os.profile) (c s : Cpu) (base : Val)
    (sp : c.regs.rsp = link s) (conn : c.regs.rdi = s.regs.rdi) (out : c.regs.rsi = slot s)
    (h : modeledTrace c = Quic.RingFree.Registered.trace os.profile
      ((registered os).publicKey load c)) :
    observedRing os.profile (modeledTrace c) =
      (ringRows os.profile).map (fun row =>
        some ((row.spans os.profile .ring).map (Span.event (gateKey s base load.actualEntry)))) := by
  rw [h]
  cases os <;>
    simp [registered, OS.profile, Quic.RingFree.Registered.trace, Quic.RingFree.Registered.fetchSites,
      observedRing, ringRows, Row.spans, Span.event, gateKey, addresses, rd, wr,
      Profile.stack, sp, conn, out, slotOffset]

private theorem trace_from_execution (os : OS)
    (certificate : Baseline.Equal (registered os).Requirements) : TraceExpected os := by
  intro load base g s e c' r' u' f1 f2 f3
  obtain ⟨c, prefixPath, live, sp, pc, mem, conn, out, df, prefixABI⟩ := fetched_prefix base s e.toEntry
  have nested := admit e live sp pc mem conn out df
  obtain ⟨r, run⟩ := certificate.terminationAndBounds.1 load c nested
  have returned := certificate.callingConvention.2 load c _ r nested run
  have output := certificate.referenceOutput load c _ r nested run
  change r.rip = load.actualCall + 5 ∧ r.regs.rsp = c.regs.rsp + 8 ∧ r.ms = none ∧ _ at returned
  have actual : r.rip = base + 38 := by rw [returned.1, e.branch]; bv_omega
  have stack : r.regs.rsp = frame s := by rw [returned.2.1, sp, frame]; bv_omega
  have ring : r.mem = afterRing s := by
    have h := output.1
    change r.mem = c.mem.writeSize .q c.regs.rsi (Quic.RingFree.Registered.result
      (c.mem.readSize .q (c.regs.rdi + 0x8a8)) (c.mem.readSize .q (c.regs.rdi + 0x898))) at h
    have data (p : Val) (hp : p ∈ inputs s) := (stableWord e p hp).1
    rw [h, conn, out, mem, data _ (by simp [inputs]), data _ (by simp [inputs])]
    rfl
  obtain ⟨entry, eq, arg, cut, target⟩ := postEntry e actual returned.2.2.1 ring stack
  have seen := certificate.publicControlAndAddresses.1 load c _ r nested run
  have measured := observed_call os load c s base sp conn out (run.2.symm.trans seen)
  have ceq := Option.some.inj (f1.symm.trans prefixPath)
  subst c'
  have req := Option.some.inj (f2.symm.trans run.1)
  subst r'
  obtain ⟨u, path, live', pc', mem', sp', out', _, _⟩ := fetched_middle _ _ entry.toMiddleEntry
  have ueq := Option.some.inj (f3.symm.trans path)
  subst u'
  have ret' : returnTarget u = returnTarget r := by rw [returnTarget, mem', sp', returnTarget]
  have exit : ExitEntry (base + 38 + 109) u :=
    ⟨pc', live', by rw [mem']; exact entry.exitImage,
     by rw [out']; exact entry.codeSeparate,
     by rw [out', sp']; exact entry.returnSeparate,
     by rw [ret']; exact entry.returnCanonical⟩
  obtain ⟨a, b, d, f, _⟩ := restored s
  have mid := middle_trace entry.toMiddleEntry load.actualEntry stack
    (by rw [saved, ring, stack, a]) (by rw [saved, ring, stack, b])
    (by rw [saved, ring, stack, d]) (by rw [saved, ring, stack, f])
  have last := exit_trace exit s load.actualEntry (sp'.trans stack) (out'.trans arg)
  dsimp only [observed]
  rw [prefix_trace e.toEntry load.actualEntry, measured, mid, last]
  constructor
  · simp only [expectedBlock, List.length_append, List.length_map]
    cases os <;> rfl
  · rw [List.append_assoc, expectedBlock, expectedBlock, expectedBlock,
      ← List.map_append, List.take_append_drop]
    cases os <;> rfl

theorem linux_trace : LinuxTrace := trace_from_execution .linux linux_equal
theorem windows_trace : WindowsTrace := trace_from_execution .windows windows_equal
theorem macos_trace : MacosTrace := trace_from_execution .macos macos_equal

end Quic.MayElicit.X86Frame
