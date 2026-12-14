import Expected.QuicMayElicitARM64Baseline
import Expected.QuicMayElicitARM64Execution
import Proofs.QuicMayElicitARM64Middle
import Proofs.QuicRingFreeARM64Baseline
import Proofs.QuicElicitARM64

namespace Quic.MayElicit.ARM64Frame

open Arm64 Quic.Put24.Contract
open Quic.RingFree.ARM64 (CountedSteps OS registered LoadedEntry)
open Quic.Elicit.ARM64 (read64_write64)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

private theorem lazy_write8 (m : Memory) (a q : Word) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 a v).isLazyFree q = false := by
  by_cases eq : q = a
  · subst q
    unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

private theorem nonLazy_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 a v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at ⊢ h
      exact ⟨lazy_write8 m a q v h.1, ih _ h.2⟩

private theorem writable_write64 (m : Memory) (a q v : Word) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

private theorem readable_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at ⊢ h
  exact ⟨h.1, nonLazy_write8 _ _ _ _ _ h.2⟩

private theorem readable_write64 (m : Memory) (a q v : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 a v).canRead q n = true := by
  unfold Memory.write64
  repeat' apply readable_write8
  exact h

private theorem stableReads (m : Memory) (a : Word) (slots : List (Word × Word))
    (h : m.canRead a 8 = true) :
    (slots.foldl (fun m (p, v) => m.write64 p v) m).canRead a 8 = true := by
  induction slots generalizing m with
  | nil => exact h
  | cons w slots ih => exact ih _ (readable_write64 _ _ _ _ _ h)

private theorem stableWord (m : Memory) (a : Word) (slots : List (Word × Word))
    (h : ∀ w ∈ slots, Apart a 8 w.1 8) :
    (slots.foldl (fun m (p, v) => m.write64 p v) m).read64 a = m.read64 a := by
  induction slots generalizing m with
  | nil => rfl
  | cons w slots ih =>
    exact (ih _ (fun v hv => h v (by simp [hv]))).trans (sameRead64 _ _ _ _ (h w (by simp)))

variable {os : OS} {load : Load os.profile} {base : Word} {s : State}

private theorem separatedSlot {a : Word} {n : Nat} (apart : Apart (frameBase s) 64 a n)
    (w : Word × Word) (member : w ∈ spills s) : Apart a n w.1 8 := by
  obtain ⟨k, bound, eq⟩ := spillOffset s w member
  intro i j hi hj
  rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Ne.symm (apart (k+j) i (by omega) hi)

private theorem spillWord (e : ExecutionEntry os load base s) (a : Word) (ha : a ∈ inputs s) :
    (memAt s 7).read64 a = s.mem.read64 a := by
  exact stableWord s.mem a (spills s) (separatedSlot (e.frameData a ha))

private theorem frameSeparation {a : Word} {n : Nat} (apart : Apart (frameBase s) 64 a n) :
    Apart a n (frameBase s + 56) 8 := by
  intro i j hi hj
  change _ ≠ frameBase s + BitVec.ofNat 64 56 + _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Ne.symm (apart (56+j) i (by omega) hi)

private theorem afterWord (e : ExecutionEntry os load base s) (a : Word) (ha : a ∈ inputs s) :
    (afterRing s).read64 a = s.mem.read64 a :=
  (sameRead64 _ _ _ _ (frameSeparation (e.frameData a ha))).trans (spillWord e a ha)

private theorem spillCode (a : Word) (ha : Apart (frameBase s) 64 a 4) :
    (memAt s 7).read32 a = s.mem.read32 a ∧
    (memAt s 7).canExec a 4 = s.mem.canExec a 4 :=
  stableRead32 s.mem a (spills s) (separatedSlot ha)

private theorem codeSlice {a b : Word} {n k : Nat} (sep : Apart a n b k)
    (offset : Nat) (bound : offset + 4 ≤ k) :
    Apart a n (b + BitVec.ofNat 64 offset) 4 := by
  intro i j hi hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact sep i (offset+j) hi (by omega)

private theorem afterCode (a : Word) (ha : Apart (frameBase s) 64 a 4) :
    (afterRing s).read32 a = s.mem.read32 a ∧ (afterRing s).canExec a 4 = s.mem.canExec a 4 :=
  ⟨(sameRead32 _ _ _ _ (frameSeparation ha)).trans (spillCode a ha).1,
   (sameCanExec _ _ _ _ _).trans (spillCode a ha).2⟩

private theorem admit (e : ExecutionEntry os load base s) {c : State}
    (mem : c.mem = memAt s 7) (live : c.status = .Running) (sp : c.sp = frameBase s)
    (x : reg c 0 = reg s 0) (o : reg c 1 = frameBase s + 56) (lr : reg c 30 = base + 28)
    (pc : c.pc = base - 0x5c70) : LoadedEntry os load c := by
  have continuation : load.actualCall + 4 = base + 28 := by
    rw [e.branch, BitVec.add_assoc]
    rfl
  unfold reg at x o lr
  refine ⟨?_, lr.trans continuation.symm, e.callExtent, ?_, ?_⟩
  · constructor
    · intro i
      have width : i.val < 7 := i.isLt
      have stable := spillCode _ (codeSlice e.frameRing (4*i.val) (by omega))
      obtain ⟨a, b, d⟩ := e.ringImage i
      exact ⟨a, by rw [mem, stable.2]; exact b, by rw [mem, stable.1]; exact d⟩
    · exact live
    · exact pc.trans e.target.symm
    · rw [x]; exact e.connAligned
    · rw [o]; exact e.slotAligned
    · rw [sp]; exact e.frameAligned
    · rw [x]
      have full := e.connExtent
      simp only [Baseline.Region.Valid, reg] at full ⊢
      omega
    · rw [o]; exact e.slotExtent
    · exact e.ringExtent
    · rw [x, mem]
      exact stableReads s.mem _ (spills s) (e.dataReads (reg s 0 + 0x8a8) (by simp [inputs]))
    · rw [x, mem]
      exact stableReads s.mem _ (spills s) (e.dataReads (reg s 0 + 0x898) (by simp [inputs]))
    · rw [o, mem, memAt, stableWrite]; exact e.slotWrite
    · rw [x, o]
      exact fun i hi j hj => e.slotConn i j hi hj
    · rw [o]
      exact fun i hi j hj => Ne.symm (frameSeparation e.frameRing j i hj hi)
  · have stable := spillCode _ (codeSlice e.frameGate 28 (by decide))
    rw [continuation, mem]
    exact stable.2.trans (e.gateImage 7 (by decide) (by decide)).2.1
  · rw [o]; exact e.slotCall

private theorem field (b v : Word) (m : Memory) (p q : Word)
    (sep : p.toNat + 8 ≤ q.toNat) (bound : q.toNat ≤ 56) :
    (m.write64 (b + q) v).read64 (b + p) = m.read64 (b + p) := by
  apply sameRead64
  intro i j hi hj same
  rw [BitVec.add_assoc, BitVec.add_assoc] at same
  have h := congrArg (fun a : Word => (a - b).toNat) same
  simp only [BitVec.add_comm b, BitVec.add_sub_cancel] at h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

private theorem restoredSlots (s : State) :
    let m := afterRing s
    let b := frameBase s
    m.read64 b = reg s 29 ∧ m.read64 (b + 8) = reg s 30 ∧
    m.read64 (b + 16) = reg s 0 ∧ m.read64 (b + 24) = reg s 1 ∧
    m.read64 (b + 32) = reg s 2 ∧ m.read64 (b + 40) = reg s 3 ∧
    m.read64 (b + 48) = reg s 4 := by
  have savedFP : (afterRing s).read64 (frameBase s) = reg s 29 := by
    have add : frameBase s = frameBase s + 0 := (BitVec.add_zero _).symm
    rw [add]
    simp (disch := decide) only [afterRing, memAt, spills, List.take, List.foldl, field]
    simpa using read64_write64 s.mem (frameBase s) (reg s 29)
  refine ⟨savedFP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [afterRing, memAt, spills, List.take, List.foldl,
    field, read64_write64]

private theorem postImage (e : ExecutionEntry os load base s)
    (i : Nat) (lo : 7 ≤ i) (hi : i < 38) :
    let pc := base + BitVec.ofNat 64 (4 * i)
    pc.toNat % 4 = 0 ∧ (afterRing s).canExec pc 4 = true ∧
      (afterRing s).read32 pc = words[i]! := by
  have stable := afterCode _ (codeSlice e.frameGate (4*i) (by omega))
  obtain ⟨a, b, c⟩ := e.gateImage i lo hi
  exact ⟨a, stable.2.trans b, stable.1.trans c⟩

private theorem postReads (p : Word) (h : s.mem.canRead p 8 = true) :
    (afterRing s).canRead p 8 = true :=
  readable_write64 _ _ _ _ _ (stableReads s.mem p (spills s) h)

private theorem postEntry (e : ExecutionEntry os load base s) {r : State}
    (pc : r.pc = base + 28) (live : r.status = .Running)
    (mem : r.mem = afterRing s) (sp : r.sp = frameBase s) :
    SuffixEntry base r ∧ resumeInput r = entryInput s ∧ saved r 48 = reg s 4 ∧
      RingCutpoint (resumeInput r) (saved r 56) := by
  obtain ⟨_, _, conn, packet, space, needs, out⟩ := restoredSlots s
  have wordsEq : saved r 16 = reg s 0 ∧ saved r 24 = reg s 1 ∧ saved r 32 = reg s 2 ∧
      saved r 40 = reg s 3 ∧ saved r 48 = reg s 4 := by
    simp only [saved, mem, sp, conn, packet, space, needs, out, and_self]
  obtain ⟨c0, c1, c2, c3, c4⟩ := wordsEq
  have eq : resumeInput r = entryInput s := by
    simp (disch := simp [inputs]) only [resumeInput, entryInput, mem, c0, c1, c2, c3, afterWord e]
  have read (k : Word) (hk : k ∈ frameSlots) : r.mem.canRead (r.sp + k) 8 = true := by
    rw [mem, sp]
    exact postReads _ (e.frameReads k hk)
  have data (p : Word) (hp : p ∈ inputs s) : r.mem.canRead p 8 = true := by
    rw [mem]
    exact postReads _ (e.dataReads p hp)
  refine ⟨?_, eq, c4, ?_⟩
  · constructor
    · refine ⟨pc, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [State.spAligned, sp, beq_iff_eq]
        rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_zero]
        change (frameBase s).toNat &&& (2^4 - 1) = 0
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact e.frameAligned
      · intro off member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl <;> apply read <;> decide
      · rw [c1]; apply data; simp [inputs]
      · rw [c1]; apply data; simp [inputs]
      · rw [c2]; apply data; simp [inputs]
      · rw [c3]; apply data; simp [inputs]
      · rw [c0]; apply data; simp [inputs]
      · rw [c0]; apply data; simp [inputs]
      · intro i
        rw [mem, show 28 + 4 * i.val = 4 * (7 + i.val) by omega]
        exact postImage e (7 + i.val) (by omega) (by omega)
    · exact read 56 (by decide)
    · simpa using read 0 (by decide)
    · exact read 8 (by decide)
    · rw [mem, c4, afterRing, sameCanWrite, memAt, stableWrite]; exact e.outputWrite
    · rw [sp, c4]; exact fun i j hi hj => e.outFrame i j hi (by omega)
    · rw [c4]
      intro i j hi hj
      change _ ≠ base + BitVec.ofNat 64 128 + _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact e.outGate i (128+j) hi (by omega)
    · intro i
      dsimp only
      change (base + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4*i.val)).toNat % 4 = 0 ∧ _
      have addr : base + 128 + BitVec.ofNat 64 (4*i.val) =
          base + BitVec.ofNat 64 (4*(32 + i.val)) := by
        change base + BitVec.ofNat 64 128 + _ = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 + 4*i.val = 4*(32+i.val) by omega]
      have img := postImage e (32 + i.val) (by omega) (by omega)
      rw [← addr] at img
      rw [mem]
      exact img
  · rw [eq, saved, mem, sp, afterRing, read64_write64]
    rfl

private theorem execute (os : OS) (certificate : Baseline.Equal (registered os).Requirements) :
    ExecutionExpected os := by
  intro load base s e
  obtain ⟨c, prefixPath, mem, live, sp, x, o, _, lr, pc, prefixABI⟩ := fetched_prefix base s e.toEntry
  have nested := admit e mem live sp x o lr pc
  obtain ⟨r, run⟩ := certificate.terminationAndBounds.1 load c nested
  have returned := certificate.callingConvention.2 load c _ r nested run
  have output := certificate.referenceOutput load c _ r nested run
  change r.pc = load.actualCall + 4 ∧ r.sp = c.sp ∧ r.status = .Running ∧ _ at returned
  have actual : r.pc = base + 28 := by
    rw [returned.1, e.branch, BitVec.add_assoc]
    rfl
  have ring : r.mem = afterRing s := by
    have h := output.1
    change r.mem = c.mem.write64 (reg c 1) (Quic.RingFree.Registered.result
      (c.mem.read64 (reg c 0 + 0x8a8)) (c.mem.read64 (reg c 0 + 0x898))) at h
    rw [h, x, o, mem, spillWord e _ (by simp [inputs]), spillWord e _ (by simp [inputs])]
    rfl
  have frame := returned.2.1.trans sp
  obtain ⟨suffixEntry, input, out, word⟩ := postEntry e actual returned.2.2.1 ring frame
  obtain ⟨t, suffixPath, ok, written, restored, fp, link, status, ret, suffixABI⟩ :=
    fetched_suffix base r suffixEntry word
  obtain ⟨oldFP, oldLR, _⟩ := restoredSlots s
  have ringABI : abi r = abi c := by
    unfold abi
    have same := returned.2.2.2.1
    have ambient : Quic.RingFree.ARM64.ambient r = Quic.RingFree.ARM64.ambient c := returned.2.2.2.2
    simp (disch := decide) only [same, ambient]
  refine ⟨c, r, t, prefixPath, nested, run.1, suffixPath, ok, ?_, ?_, ?_, ?_, status, ?_,
    suffixABI.trans (ringABI.trans prefixABI)⟩
  · rw [written, input, out, ring]
  · rw [restored, frame, frameBase, BitVec.sub_add_cancel]
  · rw [fp, ring, frame, oldFP]
  · rw [link, ring, frame, oldLR]
  · rw [ret, ring, frame, oldLR]

theorem linux_execution : LinuxExecution := execute .linux Quic.RingFree.ARM64.linux_equal
theorem windows_execution : WindowsExecution := execute .windows Quic.RingFree.ARM64.windows_equal
theorem macos_execution : MacosExecution := execute .macos Quic.RingFree.ARM64.macos_equal

open Resources Contract

private theorem observed_call (os : OS) (load : Load os.profile) (c s : State) (base : Word)
    (conn : reg c 0 = reg s 0) (out : reg c 1 = frameBase s + 56)
    (h : Quic.RingFree.ARM64.modeledTrace load.actualEntry c =
      Quic.RingFree.Registered.trace os.profile ((registered os).publicKey load c)) :
    observedRing os.profile (Quic.RingFree.ARM64.modeledTrace load.actualEntry c) =
      (ringRows os.profile).map (fun row =>
        some ((row.spans os.profile .ring).map (Span.event (gateKey s base load.actualEntry)))) := by
  unfold reg at conn out
  cases os <;> rw [h] <;>
    simp [registered, OS.profile, Quic.RingFree.Registered.trace, Quic.RingFree.Registered.fetchSites,
      observedRing, ringRows, Row.spans, Span.event, gateKey, reg, rd, wr, Profile.stack] <;> exact ⟨conn, out⟩

theorem trace_execution (os : OS) (certificate : Baseline.Equal (registered os).Requirements)
    (a : Invocation os) (e : ExecutionEntry os a.load a.base a.cpu) :
    ∃ t, run a (planned os.profile (gateKey a.cpu a.base a.load.actualEntry)) t := by
  obtain ⟨load, base, s⟩ := a
  change ExecutionEntry os load base s at e
  obtain ⟨c, prefixPath, mem, live, sp, x, o, _, lr, pc, prefixABI⟩ := fetched_prefix base s e.toEntry
  have nested := admit e mem live sp x o lr pc
  obtain ⟨r, run⟩ := certificate.terminationAndBounds.1 load c nested
  have returned := certificate.callingConvention.2 load c _ r nested run
  have output := certificate.referenceOutput load c _ r nested run
  change r.pc = load.actualCall + 4 ∧ r.sp = c.sp ∧ r.status = .Running ∧ _ at returned
  have actual : r.pc = base + 28 := by
    rw [returned.1, e.branch, BitVec.add_assoc]
    rfl
  have ring : r.mem = afterRing s := by
    have h := output.1
    change r.mem = c.mem.write64 (reg c 1) (Quic.RingFree.Registered.result
      (c.mem.read64 (reg c 0 + 0x8a8)) (c.mem.read64 (reg c 0 + 0x898))) at h
    rw [h, x, o, mem, spillWord e _ (by simp [inputs]), spillWord e _ (by simp [inputs])]
    rfl
  have frame := returned.2.1.trans sp
  obtain ⟨suffixEntry, _, out, _⟩ := postEntry e actual returned.2.2.1 ring frame
  have seen := certificate.publicControlAndAddresses.1 load c _ r nested run
  have measured := observed_call os load c s base x o (run.2.symm.trans seen)
  have head := prefix_trace e.toEntry load.actualEntry
  have same := counted_unique (fun _ => rfl) head.counted prefixPath
  rw [same] at head
  obtain ⟨_, _, conn, packet, space, needs, _⟩ := restoredSlots s
  obtain ⟨t, tail⟩ := suffix_trace suffixEntry load.actualEntry frame
    (by rw [saved, ring, frame, conn]) (by rw [saved, ring, frame, packet])
    (by rw [saved, ring, frame, space]) (by rw [saved, ring, frame, needs]) out
  refine ⟨t, c, r, _, _, head, rfl, run.1, tail, rfl, ?_⟩
  dsimp only
  rw [measured]
  cases os <;> rfl

end Quic.MayElicit.ARM64Frame
