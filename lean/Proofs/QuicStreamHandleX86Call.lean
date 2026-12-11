import Expected.QuicStreamHandleX86Call
import Proofs.QuicStreamHandleX86
import Proofs.QuicStreamHandleReference
import Proofs.QuicHandleX86

namespace Quic.StreamHandle.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
open Quic.Rd8.X86_64 (writeOutput_frame)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

-- Little-endian memory readback from QuicTlsHashX86_64Execute.
private theorem writeN_outside (m : Mem) (base addr value : Address) (n : Nat)
    (outside : ∀ i < n, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read addr = m.read addr := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have head : addr ≠ base := by simpa using outside 0 (by omega)
    unfold Mem.writeN
    rw [ih, Mem.read_write_ne _ _ _ _ head]
    intro i hi
    rw [BitVec.add_assoc]
    change addr ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact outside _ (by omega)

private theorem read_written_byte (m : Mem) (base value : Address) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [writeN_outside, Mem.read_write_same]
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

private theorem readN_bit (m : Mem) (a : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Address) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem read_write_word (m : Mem) (addr value : Address) :
    (m.writeSize .q addr value).readSize .q addr = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change ((m.writeN addr value 8).readN addr 8).getLsbD i = value.getLsbD i
  calc
    ((m.writeN addr value 8).readN addr 8).getLsbD i =
        ((m.writeN addr value 8).readN addr 8).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = value.getLsbD i := by
      rw [readN_bit _ _ 8 _ _ b (by omega) (by omega), read_written_byte _ _ _ 8 _ b (by decide),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]

private theorem addNatAssoc (a : Address) (i j : Nat) :
    addNat (addNat a i) j = addNat a (i+j) := by
  simp [addNat, BitVec.ofNat_add, BitVec.add_assoc]

private theorem slot_pos (s : Cpu) : frame s = addNat (protectedStack s) 8 := by
  unfold frame addNat protectedStack
  bv_omega

private theorem stride_pos (s : Cpu) : frame s + 8 = addNat (protectedStack s) 16 := by
  unfold frame addNat protectedStack
  bv_omega

private theorem return_pos (s : Cpu) : s.regs.rsp = addNat (protectedStack s) 32 := by
  unfold addNat protectedStack
  bv_omega

private theorem stops (s : Cpu) (base : Address) (w : Address × Address)
    (h : w ∈ setupStores s base) : ∃ k, k + 8 ≤ 32 ∧ w.1 = addNat (protectedStack s) k := by
  simp only [setupStores, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨8, by decide, slot_pos s⟩
  · exact ⟨16, by decide, stride_pos s⟩
  · exact ⟨0, by decide, by simp [addNat, protectedStack]⟩

private theorem savedOutside (s : Cpu) (base a : Address)
    (apart : ∀ i < 32, a ≠ addNat (protectedStack s) i) :
    (savedMemory s base).read a = s.mem.read a := by
  have keep (m : Mem) (w : Address × Address) (hw : w ∈ setupStores s base) :
      (m.writeSize .q w.1 w.2).read a = m.read a := by
    obtain ⟨k, h, eq⟩ := stops s base w hw
    apply writeOutput_frame
    intro j hj
    simpa [addNat, eq, BitVec.ofNat_add, BitVec.add_assoc] using apart (k+j) (by omega)
  have fold (ws : List (Address × Address)) (sub : ∀ w ∈ ws, w ∈ setupStores s base)
      (m : Mem) :
      (ws.foldl (fun m (address, value) => m.writeSize .q address value) m).read a = m.read a := by
    induction ws generalizing m with
    | nil => rfl
    | cons row tail ih =>
      change (tail.foldl (fun m (address, value) => m.writeSize .q address value)
        (m.writeSize .q row.1 row.2)).read a = m.read a
      rw [ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))]
      exact keep m row (sub row (by simp))
  exact fold _ (fun w h => h) _

private theorem readSizeOutside (a b : Address) (m : Mem) (value : Address) (w : Size)
    (apart : Apart a w.bytes b 8) :
    (m.writeSize .q b value).readSize w a = m.readSize w a := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m b _ value (apart i hi)

private theorem below_frame (a : Address) (i j n m : Nat)
    (h : i + n ≤ j ∨ j + m ≤ i)
    (ni : i + n ≤ 2^64) (mj : j + m ≤ 2^64) :
    Apart (addNat a i) n (addNat a j) m := by
  intro k hk l hl
  rw [addNatAssoc, addNatAssoc]
  unfold addNat
  intro eq
  have e : BitVec.ofNat 64 (i+k) = BitVec.ofNat 64 (j+l) := by bv_omega
  have nat := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i+k < 2^64 by omega),
    Nat.mod_eq_of_lt (show j+l < 2^64 by omega)] at nat
  omega

private theorem savedValues (base : Address) (s : Cpu) :
    (savedMemory s base).readSize .q (frame s) = s.regs.rsi - s.regs.rdi ∧
    (savedMemory s base).readSize .q (frame s + 8) = 352 ∧
    (savedMemory s base).readSize .q (protectedStack s) = base + 43 := by
  have sep8_0 : Apart (frame s) 8 (protectedStack s) 8 := by
    rw [slot_pos]
    simpa only [show addNat (protectedStack s) 0 = protectedStack s by simp [addNat]] using
      below_frame (protectedStack s) 8 0 8 8 (by decide) (by decide) (by decide)
  have sep16_0 : Apart (frame s + 8) 8 (protectedStack s) 8 := by
    rw [stride_pos]
    simpa only [show addNat (protectedStack s) 0 = protectedStack s by simp [addNat]] using
      below_frame (protectedStack s) 16 0 8 8 (by decide) (by decide) (by decide)
  have sep8_16 : Apart (frame s) 8 (frame s + 8) 8 := by
    rw [show frame s + 8 = addNat (frame s) 8 from rfl]
    simpa only [show addNat (frame s) 0 = frame s by simp [addNat]] using
      below_frame (frame s) 0 8 8 8 (by decide) (by decide) (by decide)
  dsimp [savedMemory, setupStores]
  refine ⟨?_, ?_, read_write_word _ _ _⟩
  · rw [readSizeOutside _ _ _ _ _ sep8_0, readSizeOutside _ _ _ _ _ sep8_16, read_write_word]
  · rw [readSizeOutside _ _ _ _ _ sep16_0, read_write_word]

private theorem keepSize (base : Address) (s : Cpu) (a : Address) (w : Size)
    (sep : Apart a w.bytes (protectedStack s) 32) :
    (savedMemory s base).readSize w a = s.mem.readSize w a := by
  apply Mem.readN_congr
  intro i hi
  exact savedOutside s base _ (sep i hi)

private theorem keepImage (base target : Address) (s : Cpu)
    (sep : Apart target 57 (protectedStack s) 32) :
    Quic.Handle.X86_64.memoryImage target (savedMemory s base) =
    Quic.Handle.X86_64.memoryImage target s.mem := by
  unfold Quic.Handle.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (savedOutside s base _ (sep i (List.mem_range.mp hi)))

private theorem stack_nat (s : Cpu) (limit : 32 ≤ s.regs.rsp.toNat) :
    (protectedStack s).toNat = s.regs.rsp.toNat - 32 := by
  exact BitVec.toNat_sub_of_le (x := s.regs.rsp) (y := 32#64) limit

private theorem offset_nat (a : Address) (i : Nat) (ok : a.toNat + i < 2^64) :
    (addNat a i).toNat = a.toNat + i := by
  have small : i < 2^64 := by omega
  simp [addNat, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt ok]

private theorem equiv (a : Address) (n : Nat) (valid : (Region.mk a n).Valid) (p : Address)
    (inside : (Region.mk a n).Contains p) : ∃ i < n, p = addNat a i := by
  have extent : a.toNat + n ≤ 2^64 := valid
  have ⟨low, hi⟩ := inside
  change a.toNat ≤ p.toNat at low
  change p.toNat < a.toNat + n at hi
  let i := p.toNat - a.toNat
  have sum : a.toNat + i = p.toNat := by dsimp [i]; omega
  refine ⟨i, by dsimp [i]; omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [offset_nat _ _ (by rw [sum]; exact p.isLt), sum]

private theorem stackPart {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) (k n : Nat) (part : k+n ≤ 40) (positive : n ≠ 0) :
    (Region.mk (addNat (protectedStack s) k) n).Valid := by
  have ext : (protectedStack s).toNat + 40 ≤ 2^64 := e.stackExtent
  change (addNat (protectedStack s) k).toNat + n ≤ 2^64
  rw [offset_nat _ _ (by omega)]
  omega

private theorem outputApart {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) (k : Nat) (part : k+8 ≤ 40) :
    (Region.mk s.regs.rdx 8).Disjoint ⟨addNat (protectedStack s) k, 8⟩ := by
  intro p out stack
  obtain ⟨i, hi, eq⟩ := equiv _ _ e.outputExtent _ out
  obtain ⟨j, hj, st⟩ := equiv _ _ (stackPart e k 8 part (by decide)) _ stack
  rw [addNatAssoc] at st
  exact e.outputStack (k+j) (by omega) i hi (st.symm.trans eq)

private theorem inputAt {os : OS} {outer inner : Load os.profile} {s t : Cpu}
    (e : Entry os outer inner s) (mem : t.mem = savedMemory s outer.actualEntry)
    (base : t.regs.rdi = s.regs.rdi) (table : t.regs.rsi = s.regs.rdi + 928)
    (stride : t.regs.rdx = frame s + 8) (slot : t.regs.rcx = frame s) :
    Quic.Handle.X86_64.input t = outerInput s ∧ Quic.Handle.X86_64.generationPtr t = s.regs.rsi := by
  obtain ⟨readSlot, readStride, _⟩ := savedValues outer.actualEntry s
  have generation : Quic.Handle.X86_64.generationPtr t = s.regs.rsi := by
    unfold Quic.Handle.X86_64.generationPtr
    rw [base, mem, slot, readSlot]
    bv_omega
  refine ⟨?_, generation⟩
  unfold Quic.Handle.X86_64.input outerInput
  rw [generation, table, stride, slot, mem, readSlot, readStride,
    keepSize _ _ _ .q e.stackTable, keepSize _ _ _ .d e.stackStream]

private def nestedReady {os : OS} {outer inner : Load os.profile} {s t : Cpu}
    (e : Entry os outer inner s) (live : t.ms = none) (stack : t.regs.rsp = protectedStack s)
    (pc : t.rip = outer.actualEntry - 272) (mem : t.mem = savedMemory s outer.actualEntry)
    (base : t.regs.rdi = s.regs.rdi) (table : t.regs.rsi = s.regs.rdi + 928)
    (stride : t.regs.rdx = frame s + 8) (slot : t.regs.rcx = frame s)
    (output : t.regs.r8 = s.regs.rdx) (amb : Quic.Handle.X86_64.ambient t = Quic.Handle.X86_64.ambient s) :
    Quic.Handle.X86_64.ReplayEntry os inner t := by
  obtain ⟨inputs, generation⟩ := inputAt e mem base table stride slot
  have profile : os.profile = .linuxX86 ∨ os.profile = .windowsX86 ∨ os.profile = .macosX86 := by
    cases os <;> decide
  have linked : Quic.Handle.X86_64.memoryImage inner.actualEntry t.mem =
      Quic.Handle.Registered.image os.profile := by
    rw [mem, keepImage _ _ _ e.stackCallee, e.nestedCode, linked_callee_bytes]
  have push := (savedValues outer.actualEntry s).2.2
  have link : t.mem.readSize .q t.regs.rsp = inner.actualCall + 5 := by
    rw [mem, stack, push, e.nestedActualCall]
    bv_omega
  have linkCanon : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [mem, stack, push]
    exact e.innerReturnCanonical
  have d : t.flags.df = false := by
    have close := congrArg (fun (parts : _ × _ × _ × _ × _ × Bool) => parts.2.2.2.2.2) amb
    change t.flags.df = s.flags.df at close
    exact close.trans e.directionClear
  refine
    { readable := e.readable
      writable := e.writable
      executable := e.executable
      running := live
      code := linked
      pc := pc.trans e.nestedActualEntry.symm
      layout := ?_
      link := link
      canonicalReturn := linkCanon
      tableAligned := table ▸ e.tableAligned
      strideAligned := ?_
      slotAligned := ?_
      generationAligned := generation ▸ e.streamAligned
      outputAligned := output ▸ e.outputAligned
      stackAligned := ?_
      directionClear := d
      tableExtent := table ▸ e.tableExtent
      strideExtent := ?_
      slotExtent := ?_
      generationExtent := generation ▸ e.streamExtent
      outputExtent := output ▸ e.outputExtent
      stackExtent := ?_
      codeExtent := e.nestedExtent
      codeCanonical := e.nestedCanonical
      tableReadable := table ▸ e.tableReadable
      strideReadable := ?_
      slotReadable := ?_
      generationReadable := generation ▸ e.streamReadable
      outputWritable := output ▸ e.outputWritable
      stackReadable := ?_
      codeExecutable := e.nestedExecutable
      outputTable := ?_
      outputStride := ?_
      outputSlot := ?_
      outputStack := ?_
      outputCode := ?_ }
  · rw [inputs, base, table, output]
    exact e.layout
  · rw [stride, stride_pos, offset_nat]
    · rw [stack_nat _ e.stackLimit]
      have := e.stackAligned
      have := e.stackLimit
      omega
    · have h : (protectedStack s).toNat + 40 ≤ 2^64 := e.stackExtent
      omega
  · rw [slot, slot_pos, offset_nat]
    · rw [stack_nat _ e.stackLimit]
      have := e.stackAligned
      have := e.stackLimit
      omega
    · have h : (protectedStack s).toNat + 40 ≤ 2^64 := e.stackExtent
      omega
  · rw [stack, stack_nat _ e.stackLimit]
    have := e.stackAligned
    have := e.stackLimit
    omega
  · rw [stride, stride_pos]
    exact stackPart e 16 8 (by decide) (by decide)
  · rw [slot, slot_pos]
    exact stackPart e 8 8 (by decide) (by decide)
  · rw [stack]
    simpa [addNat] using stackPart e 0 8 (by decide) (by decide)
  · intro i hi
    rw [stride, stride_pos]
    change e.readable (addNat (addNat (protectedStack s) 16) i)
    rw [addNatAssoc]
    exact e.stackReadable (16+i) (by omega)
  · intro i hi
    rw [slot, slot_pos]
    change e.readable (addNat (addNat (protectedStack s) 8) i)
    rw [addNatAssoc]
    exact e.stackReadable (8+i) (by omega)
  · intro i hi
    rw [stack]
    exact e.stackReadable i (by omega)
  · rw [output, table]
    exact e.outputTable
  · rw [output, stride, stride_pos]
    exact outputApart e 16 (by decide)
  · rw [output, slot, slot_pos]
    exact outputApart e 8 (by decide)
  · intro i j hi hj
    rw [stack, output]
    exact e.outputStack i (by omega) j hj
  · intro i j hi hj
    rw [output]
    exact e.outputCallee i hi j hj

private theorem unique {base : Address} {s a b : Cpu} {left right : List Quic.Handle.Registered.TraceEvent}
    (ha : Fetched base s left a) (hb : Fetched base s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private theorem bodyUnique {base : Address} {s a b : Cpu} {left right : List Quic.Handle.Registered.TraceEvent}
    (ha : Quic.Handle.X86_64.Fetched base s left a) (hb : Quic.Handle.X86_64.Fetched base s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private theorem afterImage {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) :
    code outer.actualEntry ((savedMemory s outer.actualEntry).writeSize .q s.regs.rdx (expectedResult s)) =
      wrapperImage := by
  rw [← e.image]
  unfold code
  apply List.map_congr_left
  intro i hi
  have bound : i < 48 := List.mem_range.mp hi
  apply congrArg UInt8.ofBitVec
  change ((savedMemory s outer.actualEntry).writeSize .q s.regs.rdx (expectedResult s)).read
    (addNat outer.actualEntry i) = s.mem.read (addNat outer.actualEntry i)
  rw [writeOutput_frame _ _ _ _ (fun j hj => e.outputWrapper i bound j hj)]
  exact savedOutside s outer.actualEntry _ (e.stackCodeApart i bound)

private theorem afterReturn {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) :
    ((savedMemory s outer.actualEntry).writeSize .q s.regs.rdx (expectedResult s)).readSize .q s.regs.rsp =
    outer.actualCall + 5 := by
  rw [readSizeOutside, keepSize, e.returnAddress]
  · rw [return_pos]
    simpa only [show addNat (protectedStack s) 0 = protectedStack s by simp [addNat]] using
      below_frame (protectedStack s) 32 0 8 32 (by decide) (by decide) (by decide)
  · intro i hi j hj
    rw [return_pos, addNatAssoc]
    exact e.outputStack (32+i) (by change i < 8 at hi; omega) j hj

private theorem inputWord (s : Cpu) :
    (outerInput s).word = expectedResult s := by
  unfold expectedResult Quic.Handle.Registered.Input.word
  rw [result_bridge]
  rfl

theorem complete (os : OS) : CompleteExpected os := by
  intro outer inner s e
  obtain ⟨first, hhead, live, stack, pc, mem, base, table, stride, slot, out, nv, amb⟩ :=
    setup outer.actualEntry s e.toSetupEntry
  obtain ⟨inputs, generation⟩ := inputAt e mem base table stride slot
  have path : ((Quic.Handle.X86_64.input first).stride == 352) = true := by rw [inputs]; rfl
  obtain ⟨last, hbody, ⟨lastMem, _, bytes⟩, ⟨lastPC, lastStack, lastLive, lastNV, lastAmb⟩, lastStatus⟩ :=
    Quic.Handle.X86_64.replayStream os inner first
      (nestedReady e live stack pc mem base table stride slot out amb) path
  change last.mem = first.mem.writeSize .q first.regs.r8 (Quic.Handle.X86_64.input first).word at lastMem
  change last.rip = inner.actualCall + 5 at lastPC
  change last.regs.rsp = first.regs.rsp + 8 at lastStack
  rw [mem, out, inputs, inputWord] at lastMem
  rw [e.nestedActualCall] at lastPC
  have lastAt : last.rip = outer.actualEntry + 43 := by rw [lastPC]; bv_omega
  have lastTop : last.regs.rsp + 24 = s.regs.rsp := by rw [lastStack, stack]; bv_omega
  have ret : last.mem.readSize .q (last.regs.rsp + 24) = outer.actualCall + 5 := by
    rw [lastTop, lastMem, afterReturn e]
  obtain ⟨final, hfinish, running, fstack, fpc, fmem, frax, fnv, famb⟩ := finish outer.actualEntry last
    ⟨lastAt, lastLive, lastMem ▸ afterImage e, ret ▸ e.returnCanonical⟩
  have key : (Quic.Handle.X86_64.registered os).publicKey inner first =
      ⟨inner.actualEntry, s.regs.rdi + 928, frame s + 8, frame s, s.regs.rsi,
        s.regs.rdx, protectedStack s, outer.actualEntry + 43, true⟩ := by
    change (⟨inner.actualEntry, first.regs.rsi, first.regs.rdx, first.regs.rcx,
      Quic.Handle.X86_64.generationPtr first, first.regs.r8, first.regs.rsp,
      inner.actualCall + 5, (Quic.Handle.X86_64.input first).stride == 352⟩ : Quic.Handle.Registered.Public) = _
    rw [table, stride, slot, generation, out, stack, path, e.nestedActualCall]
    congr 1
    bv_omega
  have traceEq : CallTrace os outer inner s = setupTrace outer.actualEntry s ++
      Quic.Handle.Registered.trace os.profile ((Quic.Handle.X86_64.registered os).publicKey inner first) ++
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
  have rax : last.regs.rax = 0 := Option.some.inj lastStatus
  have finalTop : final.regs.rsp = s.regs.rsp + 8 := by rw [fstack, ← lastTop]; bv_omega
  refine ⟨traceEq.symm, running, frax.trans rax, fpc.trans ret, finalTop, fmem.trans lastMem,
    fnv.trans (lastNV.trans nv), famb.trans (lastAmb.trans amb), ?_, ?_⟩
  · intro i hi
    have b := bytes i hi
    change some (last.mem.read (first.regs.r8 + BitVec.ofNat 64 i)) =
      some ((((Quic.Handle.X86_64.input first).word) >>> (8*i)).setWidth 8) at b
    rw [out, inputs, inputWord] at b
    exact fmem ▸ Option.some.inj b
  · intro a privateOut outputOut
    rw [fmem, lastMem, writeOutput_frame _ _ _ _ outputOut]
    exact savedOutside s outer.actualEntry a privateOut

private theorem calleeCondition (os : OS) : CalleeCondition os := by
  intro outer inner s e
  obtain ⟨first, hhead, live, stack, pc, mem, base, table, stride, slot, out, _, amb⟩ :=
    setup outer.actualEntry s e.toSetupEntry
  have ready := nestedReady e live stack pc mem base table stride slot out amb
  exact ⟨first, hhead, ready.pc, ready.running, ready.code, ready.link, base, table, stride, slot, out,
    congrArg Quic.Handle.Registered.Input.stride (inputAt e mem base table stride slot).1⟩

private theorem frameStack {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) (k n : Nat) (bound : k+n ≤ 40) :
    ∀ i < n, e.readable (addNat (addNat (protectedStack s) k) i) := by
  intro i hi
  rw [addNatAssoc]
  exact e.stackReadable (k+i) (by omega)

private theorem frameWritable {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) (k n : Nat) (bound : k+n ≤ 32) :
    ∀ i < n, e.writable (addNat (addNat (protectedStack s) k) i) := by
  intro i hi
  rw [addNatAssoc]
  exact e.stackWritable (k+i) (by omega)

private theorem mappedHead {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) : MappedEvents e (setupTrace outer.actualEntry s) := by
  intro event member
  simp only [setupTrace, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, by simp, ?_⟩
  all_goals first
    | simpa only [addNat, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using e.wrapperExecutable 0 (by decide)
    | exact e.wrapperExecutable 4 (by decide)
    | exact e.wrapperExecutable 7 (by decide)
    | exact e.wrapperExecutable 11 (by decide)
    | exact e.wrapperExecutable 20 (by decide)
    | exact e.wrapperExecutable 23 (by decide)
    | exact e.wrapperExecutable 30 (by decide)
    | exact e.wrapperExecutable 35 (by decide)
    | exact e.wrapperExecutable 38 (by decide)
    | simp only [Option.some.injEq, Prod.mk.injEq, and_imp]; intro a n ha hn; subst a; subst n
    | simp
  · rw [slot_pos]
    exact frameWritable e 8 8 (by decide)
  · rw [stride_pos]
    exact frameWritable e 16 8 (by decide)
  · exact fun i hi => e.stackWritable i (by omega)

private def middleTrace (os : OS) (outer inner : Load os.profile) (s : Cpu) :=
  Quic.Handle.Registered.trace os.profile
    ⟨inner.actualEntry, s.regs.rdi + 928, frame s + 8, frame s, s.regs.rsi,
      s.regs.rdx, protectedStack s, outer.actualEntry + 43, true⟩

private theorem mappedBody {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) : MappedEvents e (middleTrace os outer inner s) := by
  intro event member
  have bytes : middleTrace os outer inner s =
      [(addNat inner.actualEntry 0, some (frame s,8), none), (addNat inner.actualEntry 3, none, none),
       (addNat inner.actualEntry 6, some (s.regs.rdi + 928,8), none), (addNat inner.actualEntry 9, none, none),
       (addNat inner.actualEntry 12, some (s.regs.rsi,4), none), (addNat inner.actualEntry 15, some (frame s + 8,8), none),
       (addNat inner.actualEntry 22, none, none), (addNat inner.actualEntry 33, none, none),
       (addNat inner.actualEntry 40, none, none), (addNat inner.actualEntry 44, none, none),
       (addNat inner.actualEntry 48, none, none), (addNat inner.actualEntry 51, none, some (s.regs.rdx,8)),
       (addNat inner.actualEntry 54, none, none), (addNat inner.actualEntry 56, some (protectedStack s,8), none)] := by
    cases os <;> rfl
  rw [bytes] at member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨e.nestedExecutable _ (by decide), ?_, ?_⟩ <;>
    first
    | simp only [Option.some.injEq, Prod.mk.injEq, and_imp]; intro a n ha hn; subst a; subst n
    | simp
  · rw [slot_pos]
    exact frameStack e 8 8 (by decide)
  · exact e.tableReadable
  · exact e.streamReadable
  · rw [stride_pos]
    exact frameStack e 16 8 (by decide)
  · exact e.outputWritable
  · exact fun i hi => e.stackReadable i (by omega)

private def tailTrace {os : OS} (outer : Load os.profile) (s : Cpu) : List Quic.Handle.Registered.TraceEvent :=
  [(outer.actualEntry + 43, none, none), (outer.actualEntry + 47, some (s.regs.rsp,8), none)]

private theorem mappedTail {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) : MappedEvents e (tailTrace outer s) := by
  intro event member
  simp only [tailTrace, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨e.wrapperExecutable 43 (by decide), by simp, by simp⟩
  · refine ⟨e.wrapperExecutable 47 (by decide), ?_, by simp⟩
    simp only [Option.some.injEq, Prod.mk.injEq, and_imp]
    intro a n ha hn
    subst a
    subst n
    rw [return_pos]
    exact frameStack e 32 8 (by decide)

private theorem mapped {os : OS} {outer inner : Load os.profile} {s : Cpu}
    (e : Entry os outer inner s) : MappedEvents e (CallTrace os outer inner s) := by
  intro event member
  change event ∈ setupTrace outer.actualEntry s ++ middleTrace os outer inner s ++ tailTrace outer s at member
  simp only [List.mem_append] at member
  rcases member with (member | member) | member
  · exact mappedHead e event member
  · exact mappedBody e event member
  · exact mappedTail e event member

private theorem frameWritten (s : Cpu) (k n : Nat) (bound : k+n ≤ 32) :
    ∀ i < n, ∃ j < 32, addNat (addNat (protectedStack s) k) i = addNat (protectedStack s) j := by
  intro i hi
  exact ⟨k+i, by omega, addNatAssoc _ _ _⟩

private theorem writes {os : OS} (outer inner : Load os.profile) (s : Cpu) :
    WrittenWithin s (CallTrace os outer inner s) := by
  intro event member a n write i hi
  have writes : (CallTrace os outer inner s).filterMap (fun event => event.2.2) =
      [(frame s,8), (frame s+8,8), (protectedStack s,8), (s.regs.rdx,8)] := by
    cases os <;> rfl
  have found : (a,n) ∈ (CallTrace os outer inner s).filterMap (fun event => event.2.2) :=
    List.mem_filterMap.mpr ⟨event, member, write⟩
  rw [writes] at found
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at found
  rcases found with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; rw [slot_pos]; exact frameWritten s 8 8 (by decide) i hi
  · left; rw [stride_pos]; exact frameWritten s 16 8 (by decide) i hi
  · exact Or.inl ⟨i, by omega, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

private theorem samePublic (os : OS) : SamePublic os := by
  intro outer inner s other publicEq
  simp only [PublicInputs, Prod.mk.injEq, true_and] at publicEq
  obtain ⟨base, stream, output, stack⟩ := publicEq
  simp only [CallTrace, setupTrace, frame, protectedStack, base, stream, output, stack]

private theorem loading (os : OS) : Loaded os := by
  intro outer inner s e
  have slidePreserved (load : Load os.profile) :
      load.actualCall + load.displacement = load.actualEntry := by
    rw [load.callIdentity, load.entryIdentity]
    calc
      load.linkedCall + load.slide + load.displacement =
          load.linkedCall + load.displacement + load.slide := by bv_omega
      _ = _ := by rw [load.linkedTarget]
  have target : outer.actualEntry + BitVec.ofNat 64 (Linked.calleeCall os.profile) +
      Linked.branchDelta os.profile (Linked.nestedBytes os.profile) = inner.actualEntry := by
    rw [outer.entryIdentity, inner.entryIdentity, e.caller.1, e.nestedEntry, e.nestedSlide]
    have link := (nested_link os.profile).2
    bv_omega
  exact ⟨slidePreserved outer, slidePreserved inner, target⟩

theorem equal (os : OS) : Equal (Requirements os) := by
  have proved := complete os
  have all : All os (Correct os) := fun outer inner s es t e h => (proved outer inner s e).2 es t h
  have length : ∀ (outer inner : Load os.profile) s, (CallTrace os outer inner s).length = 25 := by
    intro outer inner s
    cases os <;> rfl
  have exec : Execution os :=
    ⟨fun outer inner s e => (proved outer inner s e).1,
      fun outer inner s es t e h => (congrArg List.length (all outer inner s es t e h).1).trans (length outer inner s)⟩
  have inter : Interaction os := by
    intro outer inner s es t e h
    have tr := (all outer inner s es t e h).1
    exact ⟨tr ▸ writes outer inner s, tr⟩
  have callee := calleeCondition os
  have linked := loading os
  have same := samePublic os
  have timing : Timing os := by
    intro cost outer inner s other h
    rw [same outer inner s other h]
  refine {
    referenceStatus := ?_
    sufficientCapacity := ?_
    referenceOutput := ?_
    priorContentsIndependent := ?_
    rollback := ?_
    commitPropagation := ?_
    memoryBounds := ?_
    resourceOwnership := inter
    lifetime := ⟨exec, inter⟩
    noBorrowedPendingAccess := inter
    cancellationSafety := inter
    noDoubleRelease := inter
    transferredObligations := inter
    calleePreconditions := callee
    callingConvention := ⟨linked, ?_⟩
    concurrency := inter
    memoryOrdering := inter
    terminationAndBounds := exec
    progressAssumptions := ⟨exec, callee⟩
    confidentialityClassification := same
    publicControlAndAddresses := ⟨?_, same⟩
    callerConfidentialityObligations := same
    timingModel := timing
    permittedDisclosure := ?_
    otherTimingClaims := timing
    interactionReference := inter
    effectPaths := inter
    queuedOwnership := inter
    integrationClaims := ⟨linked, callee⟩ }
  all_goals intro outer inner s es t e h
  all_goals obtain ⟨tr, live, status, pc, stack, mem, nv, amb, output, frame⟩ := all outer inner s es t e h
  · exact status
  · rw [status]; decide
  · exact output
  · intro input inEq
    simpa only [expectedResult, inEq] using output
  · exact fun fail => False.elim (fail status)
  · exact ⟨status, output, frame⟩
  · exact ⟨tr ▸ mapped e, frame⟩
  · exact ⟨live, pc, stack, nv, amb⟩
  · exact tr
  · exact ⟨status, output, frame⟩

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.StreamHandle.X86_64
