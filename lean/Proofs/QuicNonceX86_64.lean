import Proofs.QuicNonceX86_64Prefix

namespace Quic.Nonce.X86_64
open X86
open Quic.RingFree.X86_64 (writeN_frame roundtrip_writeN_in roundtrip_readN_bytes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

private theorem offsets_cases (n : Nat) (h : n < 14) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega

private theorem writtenFrame (n : Nat) (s : Cpu) (a : Val)
    (apart : ∀ i, i < 16 → a ≠ s.regs.rdx + BitVec.ofNat 64 i) :
    (prefixMemory n s).read a = s.mem.read a := by
  have h8 (i : Nat) (hi : i < 4) : a ≠ s.regs.rdx + 8 + BitVec.ofNat 64 i := by
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (8 + i) (by omega)
  have h12 (i : Nat) (hi : i < 4) : a ≠ s.regs.rdx + 12 + BitVec.ofNat 64 i := by
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (12 + i) (by omega)
  have lowFrame (m : Mem) : (m.writeSize .q s.regs.rdx (low s)).read a = m.read a :=
    writeN_frame m _ _ _ 8 (fun i hi => apart i (by omega))
  have highFrame (m : Mem) : (m.writeSize .d (s.regs.rdx + 8) (high s)).read a = m.read a :=
    writeN_frame m _ _ _ 4 h8
  have padFrame (m : Mem) : (m.writeSize .d (s.regs.rdx + 12) 0).read a = m.read a :=
    writeN_frame m _ _ _ 4 h12
  by_cases hp : 12 ≤ n
  · simp only [prefixMemory, if_pos hp, if_pos (show 11 ≤ n by omega),
      if_pos (show 10 ≤ n by omega), padFrame, highFrame, lowFrame]
  by_cases hh : 11 ≤ n
  · simp only [prefixMemory, if_neg hp, if_pos hh, if_pos (show 10 ≤ n by omega),
      highFrame, lowFrame]
  by_cases hl : 10 ≤ n
  · simp only [prefixMemory, if_neg hp, if_neg hh, if_pos hl, lowFrame]
  · simp only [prefixMemory, if_neg hp, if_neg hh, if_neg hl]

private theorem prefixImage (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : Entry s base r w x) (n : Nat) (hn : n < 14) :
    memoryImage base (executePrefix n s).mem = byteImage := by
  rw [(prefix_effects s e.running n hn).2.1, ← e.image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  rw [writtenFrame n s _ (fun j hj => e.outputCode i j (List.mem_range.mp hi) hj)]

private theorem fetch_at (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : Entry s base r w x) (n : Nat) (hn : n < 14) :
    fetch base (executePrefix n s) = some instructions[n]! := by
  have facts := prefix_effects s e.running n hn
  have current : (executePrefix n s).rip = base + BitVec.ofNat 64 offsets[n]! :=
    e.ip ▸ facts.2.2.2.2.2.2.2.1
  unfold fetch
  rw [prefixImage s base r w x e n hn, current, BitVec.add_comm base, BitVec.add_sub_cancel]
  rcases offsets_cases n hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem prefix_next (s : Cpu) (n : Nat) (hn : n < 14) :
    executePrefix (n + 1) s = step instructions[n]! (executePrefix n s) := by
  rcases offsets_cases n hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem fetched : Fetched := by
  intro s base r w x e
  change runFetched base s 14 = some (executePrefix 14 s)
  have inductionStep : ∀ n, n ≤ 14 → runFetched base s n = some (executePrefix n s) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have bound : n < 14 := by omega
      simp [runFetched, ih (by omega), fetch_at _ _ _ _ _ e n bound, prefix_next s n bound]
  exact inductionStep 14 (by decide)

private theorem call_effect (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : Entry s base r w x) : (call s).mem = prefixMemory 13 s ∧
    (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
    (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none ∧
    nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s := by
  let pre := executePrefix 13 s
  obtain ⟨running, mem, _, _, _, rsp, rax, _, nv, amb⟩ := prefix_effects s e.running 13 (by decide)
  have stack : pre.mem.readSize .q pre.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [show pre.mem = prefixMemory 13 s from mem, show pre.regs.rsp = s.regs.rsp from rsp]
    apply Mem.readN_congr
    intro i hi
    exact writtenFrame 13 s _ (fun j hj => e.outputStack i j hi hj)
  have canon : canonical (pre.mem.readSize .q pre.regs.rsp) = true := by rw [stack, e.canonicalReturn]
  obtain ⟨retPC, retMem, retRegs, retLive⟩ := Quic.RingFree.X86_64.return_effect pre running canon
  have retAmbient := Quic.RingFree.X86_64.return_ambient pre running canon
  change (step Quic.RingFree.X86_64.returnInstruction pre).mem = _ ∧ _
  have regFrame : nonvolatile (step Quic.RingFree.X86_64.returnInstruction pre) =
      nonvolatile pre := by
    unfold nonvolatile
    rw [retRegs]
  refine ⟨retMem.trans mem, ?_, ?_, retPC.trans stack, retLive, regFrame.trans nv, ?_⟩
  · change (step Quic.RingFree.X86_64.returnInstruction pre).regs.rax = 0
    rw [retRegs]
    exact rax rfl
  · change (step Quic.RingFree.X86_64.returnInstruction pre).regs.rsp = _
    rw [retRegs]
    change pre.regs.rsp + 8 = _
    rw [show pre.regs.rsp = s.regs.rsp from rsp]
  · exact retAmbient.trans amb

theorem call_abi : ABI := by
  intro s base r w x e
  exact (call_effect _ _ _ _ _ e).2

theorem frame : Frame := by
  intro s base r w x e a apart
  rw [(call_effect _ _ _ _ _ e).1]
  exact writtenFrame 13 s a apart

private theorem observe_at (s : Cpu) (base : Val) (r w x : Val → Prop)
    (e : Entry s base r w x) (n : Nat) (hn : n < 14) :
    observe instructions[n]! (executePrefix n s) =
      (expectedTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp)[n]! := by
  obtain ⟨_, _, keys, pn, dst, stack, _, pc, _, _⟩ := prefix_effects s e.running n hn
  rcases offsets_cases n hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [observe, instructions, expectedTrace, offsets, loadLowIV, loadHighIV, loadNumber,
      reverseNumber, copyNumber, shiftLeft, xorLowIV, shiftRight, xorHighIV, storeLow,
      storeHigh, storePadding, clearStatus, returnInstruction, pc, keys, pn, dst, stack,
      Ea.addr, Ea.offset, Cpu.getReg, Regs.get, e.ip, Size.bytes]

theorem trace : Trace := by
  intro s base r w x e
  unfold modeledTrace
  rw [show (List.range 14).map (fun n => observe instructions[n]! (executePrefix n s)) =
    (List.range 14).map (fun n => (expectedTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp)[n]!) from
    List.map_congr_left (fun n hn => observe_at _ _ _ _ _ e n (List.mem_range.mp hn))]
  rfl

theorem publicTrace : PublicTrace := by
  intro s t base r w x es et keys pn dst stack
  rw [trace s base r w x es, trace t base r w x et, keys, pn, dst, stack]

private theorem addr_eq (p a b : Val) : (p + a = p + b) ↔ a = b := by bv_omega

private theorem outOfRange {n : Nat} (x : BitVec n) (bit : Nat) (h : n ≤ bit) :
    x.getLsbD bit = false := BitVec.getLsbD_of_ge x bit h

private theorem result_correct (s : Cpu) (i : Fin 16) :
    (prefixMemory 13 s).read (s.regs.rdx + BitVec.ofNat 64 i.val) =
      (outputByte (iv s) (number s) i).toBitVec := by
  rw [show number s = UInt64.ofBitVec (number s).toBitVec by rfl, outputBits]
  obtain ⟨i, hi⟩ := i
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [addr_eq, prefixMemory, low, high, Value.trunc, Size.mask,
      Mem.writeSize, Size.bytes, Mem.writeN, iv, BitVec.add_assoc] <;>
    (apply BitVec.eq_of_getLsbD_eq
     intro bit
     by_cases h : bit < 8
     · have choices : bit = 0 ∨ bit = 1 ∨ bit = 2 ∨ bit = 3 ∨
           bit = 4 ∨ bit = 5 ∨ bit = 6 ∨ bit = 7 := by omega
       rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> clear h <;>
         simp (config := {decide := true}) only [Value.bswap, Value.trunc, Size.mask, Size.bytes,
           Value.byteRev, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
           List.foldl_cons, List.foldl_nil, Mem.readSize, Mem.readN,
           BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
           BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
           BitVec.getLsbD_zero, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
           Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, Bool.xor_false,
           Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT,
           BitVec.add_assoc, if_true, if_false, decide_true, decide_false, true_implies] <;>
         simp (config := {decide := true}) (disch := decide) [outOfRange, BitVec.getLsbD_ofNat,
           Nat.testBit, BitVec.reduceAdd]
     · simp [BitVec.getLsbD_of_ge _ _ (show 8 ≤ bit by omega)])

theorem result : Result := by
  intro s base r w x e i
  rw [(call_effect _ _ _ _ _ e).1]
  exact result_correct s i

theorem priorIndependent : PriorIndependent := by
  intro s t bs bt r w x es et iv pn i
  rw [result s bs r w x es i, result t bt r w x et i, iv, pn]

theorem equal : EqualExpected := by
  unfold EqualExpected
  constructor <;> first
    | exact call_abi
    | exact result
    | exact priorIndependent
    | exact frame
    | exact ⟨trace, frame⟩
    | exact fetched
    | exact publicTrace
    | exact trace
    | exact ⟨result, frame⟩

end Quic.Nonce.X86_64

#print axioms Quic.Nonce.X86_64.equal
