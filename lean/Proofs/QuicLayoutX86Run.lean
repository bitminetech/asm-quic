import Proofs.QuicLayoutX86Publish
import Proofs.QuicLayoutX86Validate

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem containsAt (region : Region) (valid : region.Valid) (i : Nat) (hi : i < region.size) :
    region.Contains (region.base + BitVec.ofNat 64 i) := by
  unfold Region.Valid at valid
  have small : i < 2^64 := by omega
  have bounded : region.base.toNat + i < 2^64 := by omega
  unfold Region.Contains
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bounded]
  omega

private theorem disjointAddresses {base out : Address} {left right : Nat}
    (leftValid : (Region.mk base left).Valid) (rightValid : (Region.mk out right).Valid)
    (disjoint : (Region.mk out right).Disjoint ⟨base, left⟩)
    (i j : Nat) (hi : i < left) (hj : j < right) :
    base + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 j := by
  intro equal
  have origin := containsAt ⟨base, left⟩ leftValid i hi
  have destination := containsAt ⟨out, right⟩ rightValid j hj
  exact disjoint _ destination (Eq.mp (congrArg (Region.mk base left).Contains equal) origin)

def publishMemory (m : Mem) (out : Address) (result : Result) : Mem :=
  let m₁ := m.writeSize .q out (BitVec.ofNat 64 result.stateSize)
  let m₂ := m₁.writeSize .q (out + 8) (BitVec.ofNat 64 result.connectionOffset)
  let m₃ := m₂.writeSize .q (out + 16) (BitVec.ofNat 64 result.streamOffset)
  m₃.writeSize .q (out + 24) (BitVec.ofNat 64 result.heapOffset)

def finalMemory (s : Cpu) (outcome : Outcome) : Mem :=
  match outcome with
  | .layout result => publishMemory s.mem s.regs.rdx result
  | _ => s.mem

structure ExecutionEffects (os : OS) (load : Load os.profile) (s : Cpu)
    (trace : List Observation) (t : Cpu) : Prop where
  executed : Fetched load.actualEntry s trace t
  bounded : trace.length ≤ 72
  status : t.regs.rax = BitVec.ofNat 64 (status ((registered os).reference load s))
  memory : t.mem = finalMemory s ((registered os).reference load s)
  abi : (registered os).returned load s t

/-- An actual first-return execution with status, whole memory, and ABI effects. -/
theorem executionEffects {os : OS} {load : Load os.profile} {s : Cpu} (entry : Entry os load s) :
    ∃ trace t, ExecutionEffects os load s trace t := by
  let k := key os load s
  by_cases outputShort : k.outputExtent < resultSize
  · obtain ⟨trace, t, ran, steps, mem, value, pc, stack, live, saved, ambientState⟩ :=
      small_execution_effects entry outputShort
    have reference : (registered os).reference load s = .small := by
      change evaluate k.configExtent k.outputExtent (byteAt s s.regs.rdi) = _
      simp only [evaluate, outputShort, if_true]
    refine ⟨trace, t, ran, by omega, ?_, ?_, pc, stack, live, saved, ambientState⟩
    · simpa [reference, status] using value
    · simpa [reference, finalMemory] using mem
  have outputRoom : resultSize ≤ k.outputExtent := Nat.le_of_not_gt outputShort
  by_cases inputShort : k.configExtent < configPrefix
  · obtain ⟨trace, t, ran, steps, mem, value, pc, stack, live, saved, ambientState⟩ :=
      short_config_execution_effects entry outputRoom inputShort
    have reference : (registered os).reference load s = .invalid := by
      change evaluate k.configExtent k.outputExtent (byteAt s s.regs.rdi) = _
      simp only [evaluate, outputShort, inputShort, if_false, if_true]
    refine ⟨trace, t, ran, by omega, ?_, ?_, pc, stack, live, saved, ambientState⟩
    · simpa [reference, status] using value
    · simpa [reference, finalMemory] using mem
  have inputRoom : configPrefix ≤ k.configExtent := Nat.le_of_not_gt inputShort
  obtain ⟨pre, q, ranPre, stepsPre, pcPre, memPre, livePre, regsPre, ambientPre⟩ :=
    enterValidation entry outputRoom inputRoom
  have codePre : memoryImage load.actualEntry q.mem = x86Image := memPre ▸ entry.code
  have configPre : q.regs.rdi = s.regs.rdi := by rw [regsPre]; rfl
  have stackPre : q.regs.rsp = s.regs.rsp := by rw [regsPre]; rfl
  have outPre : q.regs.rsi = s.regs.rdx := by rw [regsPre]; rfl
  have savedPre : nonvolatile q = nonvolatile s := by simp [nonvolatile, regsPre, Regs.set]
  have bytesPre : byteAt q q.regs.rdi = byteAt s s.regs.rdi := by
    funext i
    simp [byteAt, memPre, configPre]
  obtain ⟨checks, r, ranChecks, stepsChecks, goodPC, badPC, memChecks, liveChecks,
    savedChecks, stackChecks, ambientChecks, loaded⟩ :=
    validateConfig codePre livePre pcPre (entry.canonicalCode 71 (by decide))
      (entry.canonicalCode 362 (by decide))
  have codeChecks : memoryImage load.actualEntry r.mem = x86Image := memChecks ▸ codePre
  have savedStack : r.mem.readSize .q r.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [memChecks, memPre, stackChecks, stackPre]
  have canonicalReturn : canonical (r.mem.readSize .q r.regs.rsp) = true :=
    savedStack ▸ entry.canonicalReturn
  let c := config (byteAt s s.regs.rdi)
  have cfg : config (byteAt q q.regs.rdi) = c := congrArg config bytesPre
  by_cases good : valid c
  · have checksGood : valid (config (byteAt q q.regs.rdi)) := cfg ▸ good
    obtain ⟨out, conn, stream, heap⟩ := loaded checksGood
    rw [cfg] at conn stream heap
    have connections : r.regs.r8.toNat < 2^16 := conn ▸ good.2.2.2.1.2
    have streams : r.regs.r9.toNat ≤ 2^20 := stream ▸ good.2.2.2.2.1.2
    obtain ⟨arith, u, ranArith, stepsArith, pcArith, memArith, liveArith,
      total, streamsWord, heapOffset, outArith, rspArith, savedArith, ambientArith⟩ :=
      calculatePrefix codeChecks liveChecks (goodPC checksGood) connections streams
    have codeArith : memoryImage load.actualEntry u.mem = x86Image := memArith ▸ codeChecks
    have retArith : u.mem.readSize .q u.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [memArith, rspArith, savedStack]
    have stackApart : ∀ i j, i < 8 → j < 32 →
        u.regs.rsp + BitVec.ofNat 64 i ≠ u.regs.rsi + BitVec.ofNat 64 j := by
      intro i j hi hj
      rw [rspArith, stackChecks, stackPre, outArith, out, outPre]
      exact disjointAddresses entry.stackExtent entry.outputExtent entry.outputStack i j hi
        (Nat.lt_of_lt_of_le hj outputRoom)
    have codeApart : ∀ i j, i < x86Image.length → j < 32 →
        load.actualEntry + BitVec.ofNat 64 i ≠ u.regs.rsi + BitVec.ofNat 64 j := by
      intro i j hi hj
      rw [outArith, out, outPre]
      exact disjointAddresses entry.codeExtent entry.outputExtent entry.outputCode i j hi
        (Nat.lt_of_lt_of_le hj outputRoom)
    obtain ⟨publish, t, ranPublish, stepsPublish, memory, registers, finalAmbient, finalPC, finalLive⟩ :=
      publishTail liveArith pcArith codeArith (retArith ▸ entry.canonicalReturn) codeApart stackApart
    have reference : (registered os).reference load s = .layout (calculate c) := by
      change evaluate k.configExtent k.outputExtent (byteAt s s.regs.rdi) = _
      simp [evaluate, outputShort, inputShort, c, good]
    refine ⟨_, t, (ranPre.join (ranChecks.join ranArith)).thenReturn ranPublish, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp [reference, status, registers]
    · have ⟨streamExact, heapExact, totalExact⟩ := calculation_exact c good
        r.regs.r8 r.regs.r9 r.regs.r10 conn stream heap
      have ws : streamWord r.regs.r8 = BitVec.ofNat 64 (calculate c).streamOffset := by
        rw [← streamExact, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have wh : heapWord r.regs.r8 r.regs.r9 = BitVec.ofNat 64 (calculate c).heapOffset := by
        rw [← heapExact, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have wt : totalWord r.regs.r8 r.regs.r9 r.regs.r10 = BitVec.ofNat 64 (calculate c).stateSize := by
        rw [← totalExact, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [memory, memArith, memChecks, memPre, outArith, out, outPre, total, streamsWord,
        heapOffset, wt, ws, wh, reference]
      have header : (1480 : Address) = BitVec.ofNat 64 1480 := rfl
      simp only [finalMemory, publishMemory, calculate, header]
    · refine ⟨finalPC.trans (retArith.trans entry.link), ?_, finalLive, ?_, ?_⟩
      · rw [registers, rspArith, stackChecks, stackPre]
      · have goodRegs : nonvolatile t = nonvolatile u := by simp [nonvolatile, registers]
        exact goodRegs.trans (savedArith.trans (savedChecks.trans savedPre))
      · exact finalAmbient.trans (ambientArith.trans (ambientChecks.trans ambientPre))
  · have checksBad : ¬ valid (config (byteAt q q.regs.rdi)) := cfg ▸ good
    obtain ⟨tail, t, ranTail, stepsTail, memory, registers, finalPC, finalLive, finalAmbient⟩ :=
      rejectConfig codeChecks liveChecks (badPC checksBad) canonicalReturn
    have reference : (registered os).reference load s = .invalid := by
      change evaluate k.configExtent k.outputExtent (byteAt s s.regs.rdi) = _
      simp [evaluate, outputShort, inputShort, c, good]
    refine ⟨_, t, (ranPre.join ranChecks).thenReturn ranTail, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp [reference, status, registers]
    · simpa [reference, finalMemory] using memory.trans (memChecks.trans memPre)
    · refine ⟨finalPC.trans (savedStack.trans entry.link), ?_, finalLive, ?_, ?_⟩
      · rw [registers, stackChecks, stackPre]
      · have keep : nonvolatile t = nonvolatile r := by simp [nonvolatile, registers]
        exact keep.trans (savedChecks.trans savedPre)
      · exact finalAmbient.trans (ambientChecks.trans ambientPre)

end Quic.Layout.X86_64
