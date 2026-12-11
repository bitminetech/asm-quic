import Expected.QuicStreamHandleARM64Call
import Proofs.QuicStreamHandleARM64
import Proofs.QuicStreamHandleReference
import Proofs.QuicHandleARM64

namespace Quic.StreamHandle.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
open Quic.Handle.Registered (StateLayout)
open Quic.CloseTimer.ARM64 (stableImage subApart write64_canRead write64_canWrite
  write64_readOutside word_roundtrip separateOffset apartSymm)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem covered (s : State) (n : Nat) (base : Address) (w : Address × Address)
    (h : w ∈ saves s) (sep : apart base n (frame s) 32) : apart base n w.1 8 := by
  have part (k : Nat) (bound : k + 8 ≤ 32) : apart base n (atOffset (frame s) k) 8 := by
    intro i hi j hj
    simp only [atOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sep i hi (k+j) (by omega)
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · simpa [atOffset] using part 0 (by decide)
  · exact part 8 (by decide)
  · exact part 16 (by decide)
  · exact part 24 (by decide)

private theorem foldSaved (s : State) (p : Memory → Prop) (h : p s.mem)
    (stable : ∀ m w, w ∈ saves s → p m → p (m.write64 w.1 w.2)) : p (savedMemory s) := by
  have loop (xs : List (Address × Address)) (m : Memory) (ok : p m)
      (sub : ∀ w ∈ xs, w ∈ saves s) :
      p (xs.foldl (fun m (a,v) => m.write64 a v) m) := by
    induction xs generalizing m with
    | nil => exact ok
    | cons w rest ih =>
      exact ih _ (stable m w (sub w (by simp)) ok) (fun x hx => sub x (by simp [hx]))
  exact loop _ _ h (fun _ hw => hw)

private theorem volatileByte (m : Memory) (address output word : Address)
    (sep : ∀ j < 8, address ≠ atOffset output j) :
    (m.write64 output word).read8 address = m.read8 address := by
  have h0 : address ≠ output := by simpa [atOffset] using sep 0 (by decide)
  have h1 := sep 1 (by decide)
  have h2 := sep 2 (by decide)
  have h3 := sep 3 (by decide)
  have h4 := sep 4 (by decide)
  have h5 := sep 5 (by decide)
  have h6 := sep 6 (by decide)
  have h7 := sep 7 (by decide)
  simp only [atOffset] at h1 h2 h3 h4 h5 h6 h7
  simp [Memory.write64, Memory.write8, Memory.read8, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem read32Outside (m : Memory) (a b v : Address) (sep : apart a 4 b 8) :
    (m.write64 b v).read32 a = m.read32 a := by
  have part (i : Nat) (hi : i < 4) :
      (m.write64 b v).read8 (atOffset a i) = m.read8 (atOffset a i) := volatileByte _ _ _ _ (sep i hi)
  have h0 : (m.write64 b v).read8 (a + 0#64) = m.read8 (a + 0#64) := part 0 (by decide)
  have h1 : (m.write64 b v).read8 (a + 1#64) = m.read8 (a + 1#64) := part 1 (by decide)
  have h2 : (m.write64 b v).read8 (a + 2#64) = m.read8 (a + 2#64) := part 2 (by decide)
  have h3 : (m.write64 b v).read8 (a + 3#64) = m.read8 (a + 3#64) := part 3 (by decide)
  simp only [Memory.read32, h0, h1, h2, h3]

private theorem keep64 (s : State) (base : Address) (sep : apart base 8 (frame s) 32) :
    (savedMemory s).read64 base = s.mem.read64 base := by
  apply foldSaved s (fun m => m.read64 base = _) rfl
  intro m w hw h
  rw [write64_readOutside _ _ _ _ (covered s _ _ w hw sep), h]

private theorem keep32 (s : State) (base : Address) (sep : apart base 4 (frame s) 32) :
    (savedMemory s).read32 base = s.mem.read32 base := by
  apply foldSaved s (fun m => m.read32 base = _) rfl
  intro m w hw h
  rw [read32Outside _ _ _ _ (covered s _ _ w hw sep), h]

private theorem readSaved (s : State) (a : Address) (n : Nat) (h : s.mem.canRead a n = true) :
    (savedMemory s).canRead a n = true :=
  foldSaved s _ h (fun m w _ ok => write64_canRead m w.1 a w.2 n ok)

private theorem writeSaved (s : State) (a : Address) (n : Nat) (h : s.mem.canWrite a n = true) :
    (savedMemory s).canWrite a n = true :=
  foldSaved s _ h (fun m w _ ok => (write64_canWrite m w.1 a w.2 n).trans ok)

private theorem savedValues (s : State) :
    (savedMemory s).read64 (frame s) = argument s 29 ∧
    (savedMemory s).read64 (frame s + 8#64) = argument s 30 ∧
    (savedMemory s).read64 (frame s + 16#64) = argument s 1 - argument s 0 ∧
    (savedMemory s).read64 (frame s + 24#64) = 352 := by
  have order (i j : Nat) (h : i + 8 ≤ j) (bound : j + 8 ≤ 2^64) :
      apart (atOffset (frame s) i) 8 (atOffset (frame s) j) 8 :=
    separateOffset (frame s) h bound
  have h08 : apart (frame s) 8 (frame s + 8#64) 8 := by simpa [atOffset] using order 0 8 (by decide) (by decide)
  have h016 : apart (frame s) 8 (frame s + 16#64) 8 := by simpa [atOffset] using order 0 16 (by decide) (by decide)
  have h024 : apart (frame s) 8 (frame s + 24#64) 8 := by simpa [atOffset] using order 0 24 (by decide) (by decide)
  have h816 : apart (frame s + 8#64) 8 (frame s + 16#64) 8 := order 8 16 (by decide) (by decide)
  have h824 : apart (frame s + 8#64) 8 (frame s + 24#64) 8 := order 8 24 (by decide) (by decide)
  have h1624 : apart (frame s + 16#64) 8 (frame s + 24#64) 8 := order 16 24 (by decide) (by decide)
  dsimp [savedMemory, saves]
  exact ⟨by rw [write64_readOutside _ _ _ _ h024, write64_readOutside _ _ _ _ h016,
                write64_readOutside _ _ _ _ h08, word_roundtrip],
    by rw [write64_readOutside _ _ _ _ h824, write64_readOutside _ _ _ _ h816, word_roundtrip],
    by rw [write64_readOutside _ _ _ _ h1624, word_roundtrip],
    word_roundtrip _ _ _⟩

private theorem frame_nat (s : State) (bound : 32 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 32 :=
  BitVec.toNat_sub_of_le (x := s.sp) (y := 32#64) bound

private theorem addr_nat (a : Address) (n : Nat) (valid : a.toNat + n < 2^64) :
    (atOffset a n).toNat = a.toNat + n := by
  have b : n < 2^64 := by omega
  simp [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt valid]

private theorem stackPart {os : OS} {outer inner : Load os.profile} {s : State}
    (e : Entry os outer inner s) (i : Nat) (h : i + 8 ≤ 32) :
    (Region.mk (atOffset (frame s) i) 8).Valid := by
  have valid : (frame s).toNat + 32 ≤ 2^64 := e.stackExtent
  change (atOffset (frame s) i).toNat + 8 ≤ 2^64
  rw [addr_nat _ _ (by omega)]
  omega

private theorem stackSeparate {os : OS} {outer inner : Load os.profile} {s : State}
    (e : Entry os outer inner s) (i : Nat) (h : i + 8 ≤ 32) :
    (Region.mk (argument s 2) 8).Disjoint ⟨atOffset (frame s) i, 8⟩ := by
  intro p out st
  apply e.outputStack p out
  have valid : (frame s).toNat + 32 ≤ 2^64 := e.stackExtent
  change (atOffset (frame s) i).toNat ≤ p.toNat ∧ p.toNat < (atOffset (frame s) i).toNat + 8 at st
  rw [addr_nat _ _ (by omega)] at st
  change (frame s).toNat ≤ p.toNat ∧ p.toNat < (frame s).toNat + 32
  omega

private theorem inputAt {os : OS} {outer inner : Load os.profile} {s t : State}
    (e : Entry os outer inner s) (mem : t.mem = savedMemory s)
    (a0 : argument t 0 = argument s 0) (a1 : argument t 1 = argument s 0 + 928)
    (a2 : argument t 2 = frame s + 24#64) (a3 : argument t 3 = frame s + 16#64) :
    Quic.Handle.ARM64.input t = outerInput s ∧ Quic.Handle.ARM64.generationPtr t = argument s 1 := by
  obtain ⟨_, _, slot, stride⟩ := savedValues s
  have generation : Quic.Handle.ARM64.generationPtr t = argument s 1 := by
    change argument t 0 + t.mem.read64 (argument t 3) = argument s 1
    rw [a0, mem, a3, slot]
    bv_omega
  refine ⟨?_, generation⟩
  change ⟨t.mem.read64 (argument t 1), t.mem.read64 (argument t 2), t.mem.read64 (argument t 3),
    t.mem.read32 (Quic.Handle.ARM64.generationPtr t)⟩ = outerInput s
  rw [a1, a2, a3, mem, generation, slot, stride, keep64 _ _ e.stackTable, keep32 _ _ e.stackStream]
  rfl

private theorem nestedReady {os : OS} {outer inner : Load os.profile} {s t : State}
    (e : Entry os outer inner s) (live : t.status = .Running) (stack : t.sp = frame s)
    (pc : t.pc = outer.actualEntry + 40 - 232) (mem : t.mem = savedMemory s)
    (a0 : argument t 0 = argument s 0) (a1 : argument t 1 = argument s 0 + 928)
    (a2 : argument t 2 = frame s + 24#64) (a3 : argument t 3 = frame s + 16#64)
    (a4 : argument t 4 = argument s 2) (lr : argument t 30 = outer.actualEntry + 44) :
    Quic.Handle.ARM64.ReplayEntry os inner t := by
  obtain ⟨inputs, gen⟩ := inputAt e mem a0 a1 a2 a3
  change Quic.Handle.ARM64.outputPtr t = _ at a4
  change Quic.Handle.ARM64.slotPtr t = _ at a3
  change Quic.Handle.ARM64.stridePtr t = _ at a2
  change Quic.Handle.ARM64.tablePtr t = _ at a1
  have code : Quic.Handle.ARM64.HasImage inner.actualEntry t.mem := by
    rw [mem]
    apply foldSaved s _ e.nestedCode
    intro m w hw image
    exact stableImage image (covered s 80 _ w hw e.stackCallee)
  have align : ∀ i : Nat, i + 8 ≤ 32 → i % 8 = 0 → (atOffset (frame s) i).toNat % 8 = 0 := by
    intro i fit divisible
    have v : (frame s).toNat + 32 ≤ 2^64 := e.stackExtent
    rw [addr_nat _ _ (by omega), frame_nat _ e.stackLimit]
    have := e.alignment
    have := e.stackLimit
    omega
  refine
    { running := live
      code := code
      pc := by rw [pc, e.nestedActualEntry]; bv_omega
      layout := ?_
      link := by change argument t 30 = _; rw [lr, e.nestedActualCall]; bv_omega
      tableAligned := a1 ▸ e.tableAligned
      strideAligned := a2 ▸ align 24 (by decide) (by decide)
      slotAligned := a3 ▸ align 16 (by decide) (by decide)
      generationAligned := gen ▸ e.streamAligned
      outputAligned := a4 ▸ e.outputAligned
      stackAligned := by rw [stack, frame_nat _ e.stackLimit]; have := e.alignment; have := e.stackLimit; omega
      tableExtent := a1 ▸ e.tableExtent
      strideExtent := a2 ▸ stackPart e 24 (by decide)
      slotExtent := a3 ▸ stackPart e 16 (by decide)
      generationExtent := gen ▸ e.streamExtent
      outputExtent := a4 ▸ e.outputExtent
      codeExtent := e.nestedExtent
      tableReadable := ?_
      strideReadable := ?_
      slotReadable := ?_
      generationReadable := ?_
      outputWritable := ?_
      outputTable := ?_
      outputStride := ?_
      outputSlot := ?_
      outputCode := ?_ }
  · change StateLayout (Quic.Handle.ARM64.input t) (argument t 0) (argument t 1) (argument t 4)
    rw [inputs, a0]; change StateLayout _ _ (Quic.Handle.ARM64.tablePtr t) (Quic.Handle.ARM64.outputPtr t)
    rw [a1, a4]; exact e.layout
  · exact (mem ▸ a1 ▸ readSaved s _ _ e.tableReadable)
  · exact (mem ▸ a2 ▸ readSaved s _ _ (e.stackReadable 3))
  · exact (mem ▸ a3 ▸ readSaved s _ _ (e.stackReadable 2))
  · exact (mem ▸ gen ▸ readSaved s _ _ e.streamReadable)
  · exact (mem ▸ a4 ▸ writeSaved s _ _ e.outputWritable)
  · exact a4 ▸ a1 ▸ e.outputTable
  · exact a4 ▸ a2 ▸ stackSeparate e 24 (by decide)
  · exact a4 ▸ a3 ▸ stackSeparate e 16 (by decide)
  · rw [a4]; intro i j hi hj; exact e.outputCallee i hi j hj


private theorem unique {prog : Program} {s a b : State}
    {left right : List Quic.Handle.Registered.TraceEvent}
    (ha : Fetched prog s left a) (hb : Fetched prog s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ inst _ ih =>
    cases hb with
    | done => simp at len
    | next _ other rest =>
      cases Option.some.inj (inst.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private theorem bodyUnique {prog : Program} {s a b : State}
    {left right : List Quic.Handle.Registered.TraceEvent}
    (ha : Quic.Handle.ARM64.Fetched prog s left a) (hb : Quic.Handle.ARM64.Fetched prog s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ inst _ ih =>
    cases hb with
    | done => simp at len
    | next _ other rest =>
      cases Option.some.inj (inst.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private theorem afterImage {os : OS} {outer inner : Load os.profile} {s : State}
    (e : Entry os outer inner s) :
    HasImage outer.actualEntry ((savedMemory s).write64 (argument s 2) (expectedResult s)) := by
  apply stableImage (ws := words) _ e.outputWrapper
  apply foldSaved s _ e.code
  intro m w hw image
  have sep : apart outer.actualEntry 52 (frame s) 32 := e.stackCodeApart
  exact stableImage image (covered s 52 _ w hw sep)

private theorem afterRead {os : OS} {outer inner : Load os.profile} {s : State}
    (e : Entry os outer inner s) :
    ((savedMemory s).write64 (argument s 2) (expectedResult s)).read64 (frame s) = argument s 29 ∧
    ((savedMemory s).write64 (argument s 2) (expectedResult s)).read64 (frame s + 8#64) = argument s 30 := by
  have sep0 : apart (frame s) 8 (argument s 2) 8 := fun i hi j hj =>
    e.outputStackBytes i (by omega) j hj
  have sep8 : apart (frame s + 8#64) 8 (argument s 2) 8 := by
    intro i hi j hj
    change atOffset (atOffset (frame s) 8) i ≠ atOffset (argument s 2) j
    simp only [atOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e.outputStackBytes (8+i) (by omega) j hj
  rw [write64_readOutside _ _ _ _ sep0, write64_readOutside _ _ _ _ sep8]
  exact ⟨(savedValues s).1, (savedValues s).2.1⟩

private theorem savedOutside (s : State) (a : Address)
    (sep : ∀ i < 32, a ≠ atOffset (frame s) i) :
    (savedMemory s).read8 a = s.mem.read8 a := by
  apply foldSaved s (fun m => m.read8 a = _) rfl
  intro m w hw keep
  have apartFrame : apart a 1 (frame s) 32 := by
    intro i hi j hj
    have zero : i = 0 := by omega
    simpa [atOffset, zero] using sep j hj
  have apartWord := covered s 1 a w hw apartFrame
  exact (volatileByte _ _ _ _ (by simpa [atOffset] using apartWord 0 (by decide))).trans keep

private theorem inputWord (s : State) :
    (outerInput s).word = expectedResult s := by
  unfold expectedResult Quic.Handle.Registered.Input.word
  rw [result_bridge]
  rfl

theorem complete (os : OS) : CompleteExpected os := by
  intro outer inner s e
  obtain ⟨first, hhead, live, stack, pc, mem, a0, a1, a2, a3, a4, _, lr, regs⟩ :=
    setup outer.actualEntry s e.toSetupEntry
  have firstPC : first.pc = outer.actualEntry + 40 - 232 := by rw [pc]; bv_omega
  obtain ⟨inputs, generation⟩ := inputAt e mem a0 a1 a2 a3
  have path : ((Quic.Handle.ARM64.input first).stride == 352) = true := by rw [inputs]; rfl
  obtain ⟨last, hbody, ⟨lastMem, _, bytes⟩, ⟨lastPC, lastStack, lastLive, lastRegs, _⟩, lastStatus⟩ :=
    Quic.Handle.ARM64.replayStream os inner first
      (nestedReady e live stack firstPC mem a0 a1 a2 a3 a4 lr) path
  change last.mem = first.mem.write64 (argument first 4) (Quic.Handle.ARM64.input first).word at lastMem
  change last.pc = inner.actualCall + 4 at lastPC
  change last.sp = first.sp at lastStack
  rw [mem, a4, inputs, inputWord] at lastMem
  rw [e.nestedActualCall] at lastPC
  have lastAt : last.pc = outer.actualEntry + 44 := by rw [lastPC]; bv_omega
  have lastTop : last.sp = frame s := lastStack.trans stack
  have lastAlign : last.spAligned = true := by
    have valid : last.sp.toNat % 16 = 0 := by
      rw [lastTop, frame_nat _ e.stackLimit]
      have := e.alignment
      have := e.stackLimit
      omega
    have mask : last.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod last.sp.toNat 4).trans valid
    simp only [State.spAligned, mask, BEq.rfl]
  have lastReadable (k : Fin 4) : last.mem.canRead (atOffset (frame s) (8*k.val)) 8 = true := by
    rw [lastMem]
    apply write64_canRead
    exact readSaved _ _ _ (e.stackReadable k)
  have finishEntry : FinishEntry outer.actualEntry last := by
    refine ⟨lastAt, lastLive, lastMem ▸ afterImage e, lastAlign, ?_, ?_⟩
    · rw [lastTop]; simpa [atOffset] using lastReadable 0
    · rw [lastTop]; exact lastReadable 1
  obtain ⟨final, hfinish, running, fstack, fpc, fmem, f29, f30, fregs⟩ := finish _ _ finishEntry
  have key : (Quic.Handle.ARM64.registered os).publicKey inner first =
      ⟨inner.actualEntry, argument s 0 + 928, frame s + 24#64, frame s + 16#64, argument s 1,
        argument s 2, frame s, outer.actualEntry + 44, true⟩ := by
    change (⟨inner.actualEntry, argument first 1, argument first 2, argument first 3,
      Quic.Handle.ARM64.generationPtr first, argument first 4, first.sp,
      inner.actualCall + 4, (Quic.Handle.ARM64.input first).stride == 352⟩ : Quic.Handle.Registered.Public) = _
    rw [a1, a2, a3, generation, a4, stack, path, e.nestedActualCall]
    congr 1
    bv_omega
  have traceEq : CallTrace os outer inner s = setupTrace outer.actualEntry s ++
      Quic.Handle.Registered.trace os.profile ((Quic.Handle.ARM64.registered os).publicKey inner first) ++
      finishTrace outer.actualEntry last := by
    unfold CallTrace finishTrace
    rw [key, lastTop]
  have invocation : Invocation os outer inner s (CallTrace os outer inner s) final :=
    ⟨_, _, _, first, last, rfl, rfl, hhead, hbody, hfinish, traceEq⟩
  refine ⟨⟨final, invocation⟩, ?_⟩
  intro es t h
  obtain ⟨head', body', finish', first', last', hlen, flen, hh, hb, hf, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := unique hhead hh hlen.symm
  obtain ⟨rfl, rfl⟩ := bodyUnique hbody.2 hb.2 (hbody.1.trans hb.1.symm)
  obtain ⟨rfl, rfl⟩ := unique hfinish hf flen.symm
  have status : argument last 0 = 0 := Option.some.inj lastStatus
  have finalStatus : argument final 0 = 0 := (fregs 0 (by decide) (by decide)).trans status
  have finalStack : final.sp = s.sp := by rw [fstack, lastTop]; unfold frame; bv_omega
  have lastRead0 : last.mem.read64 last.sp = argument s 29 := by
    rw [lastTop, lastMem, (afterRead e).1]
  have lastRead8 : last.mem.read64 (last.sp + 8#64) = argument s 30 := by
    rw [lastTop, lastMem, (afterRead e).2]
  have finalPC : final.pc = outer.actualCall + 4 := fpc.trans (lastRead8.trans e.returnAddress)
  refine ⟨traceEq.symm, running, finalStatus, finalPC, finalStack, fmem.trans lastMem, ?_, ?_, ?_⟩
  · intro i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    by_cases fp : i = 29
    · subst i; exact f29.trans lastRead0
    by_cases lr' : i = 30
    · subst i; exact f30.trans lastRead8
    exact (fregs i fp lr').trans ((lastRegs i h0 h5 h6 h7 h8).trans (regs i h1 h2 h3 h4 h9 fp lr'))
  · intro i hi
    have b := bytes i hi
    change some (last.mem.read8 (atOffset (argument first 4) i)) =
      some ((((Quic.Handle.ARM64.input first).word) >>> (8*i)).setWidth 8) at b
    rw [a4, inputs, inputWord] at b
    exact fmem ▸ Option.some.inj b
  · intro a stackOut outputOut
    rw [fmem, lastMem, volatileByte _ _ _ _ outputOut, savedOutside s a stackOut]

end Quic.StreamHandle.ARM64
