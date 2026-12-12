import Expected.QuicExtUnderstoodX86_64Baseline
import Proofs.QuicExtUnderstoodReference
import Proofs.QuicExtUnderstoodBaseline

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

namespace Quic.ExtUnderstood.X86_64
open X86
private abbrev Word := BitVec 64
open Quic.Baseline (Address)

private def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 63 :=
  (by decide : ∀ j : Fin encodings.length, offset j < 63) i

private theorem tableBound (i : Fin encodings.length) :
    offset i + width (offset i) ≤ image.length :=
  (by decide : ∀ j : Fin encodings.length, offset j + width (offset j) ≤ image.length) i

private theorem tableDecoded (i : Fin encodings.length) :
    decode ((List.range (width (offset i))).map (fun j => image[offset i + j]!)) = some (inst i) :=
  (by decide : ∀ j : Fin encodings.length,
    decode ((List.range (width (offset j))).map (fun k => image[offset j + k]!)) = some (inst j)) i

private theorem fetchImage (base : Address) (s : Cpu) (i : Fin encodings.length)
    (img : HasImage base s.mem) (pc : s.rip = address base (offset i)) :
    fetch base s = some (inst i) := by
  have ptr : s.rip - base = BitVec.ofNat 64 (offset i) := by
    rw [pc]
    unfold address
    bv_omega
  unfold fetch
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := offsetFits i; omega)]
  have same : (List.range (width (offset i))).map
      (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (List.range (width (offset i))).map (fun j => image[offset i + j]!) := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    rw [pc]
    have sum : address (address base (offset i)) j = address base (offset i + j) := by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum, img _ (by omega)]
  dsimp only
  rw [same]
  exact tableDecoded i

private theorem join {base s t u head tail}
    (first : Executes base head s t) (second : Executes base tail t u) :
    Executes base (head ++ tail) s u := by
  induction first with
  | stop => exact second
  | next live fetched _ ih => exact .next live fetched (ih second)

private theorem atSite (base : Address) (s t : Cpu) (i : Fin encodings.length)
    (img : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = address base (offset i))
    (executed : step (inst i) s = t) (seen : observe (inst i) s = e) :
    Executes base [e] s t := by
  rw [← executed, ← seen]
  exact .next live (fetchImage base s i img pc) (.stop _)

private theorem assurePC (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem qMask (a : Word) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private def atPC (s : Cpu) (base : Address) (i : Nat) := {s with rip := address base i}

private theorem frameTrans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r a b c d => (tu.1 r a b c d).trans (st.1 r a b c d),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have h := congrArg (fun t : Cpu =>
      {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) tu.2.2.2
  exact h.trans st.2.2.2

private theorem memoryOther (m : Mem) (p q v : Word) (n : Nat)
    (apart : ∀ i, i < n → q ≠ address p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [address] using apart 0 (by omega)
    · intro i hi
      have eq : address (p + 1) i = address p (i+1) := by
        simp [address, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [eq]
      exact apart (i+1) (by omega)

private theorem keepImage (base p v : Address) (m : Mem)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 63 → address base j ≠ address p i) :
    HasImage base (m.writeSize .q p v) := by
  intro j hj
  unfold Mem.writeSize
  rw [memoryOther, img j hj]
  intro i hi
  exact apart i hi j hj

private def finished (s : Cpu) (ret : Address) : Cpu :=
  let r := { s.regs with rax := 0, rsp := s.regs.rsp + 8 }
  {s.undefBit.2 with
    regs := r
    rip := ret
    flags := Flags.logic .d 0 s.undefBit.1 s.flags
    mem := s.mem.writeSize .q s.regs.rdx s.regs.rax}

private theorem finish (base : Address) (s : Cpu) (ret : Address)
    (pc : s.rip = address base 57) (img : HasImage base s.mem) (live : s.ms = none)
    (canonicalReturn : canonical ret = true) (returnWord : s.mem.readSize .q s.regs.rsp = ret)
    (apart : ∀ i, i < 8 → ∀ j, j < 63 → address base j ≠ address s.regs.rdx i)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rsp j ≠ address s.regs.rdx i) :
    Executes base [writeAt base 57 s.regs.rdx 8, event base 60, readAt base 62 s.regs.rsp 8] s
      (finished s ret) ∧ Frame s (finished s ret) := by
  let m := s.mem.writeSize .q s.regs.rdx s.regs.rax
  let a := atPC {s with mem := m} base 60
  let b := atPC {a.undefBit.2 with
    regs := {a.regs with rax := 0}
    flags := Flags.logic .d 0 a.undefBit.1 a.flags} base 62
  have ea : step (inst ⟨17, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset,
      Value.trunc, Size.mask, Regs.get, qMask, a, m, atPC, pc, assurePC]
  have eb : step (inst ⟨18, by decide⟩) a = b := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, atPC, a, b, assurePC, Cpu.undefBit]
  have stack : m.readSize .q s.regs.rsp = ret := by
    rw [← returnWord]
    apply Mem.readN_congr
    intro j hj
    apply memoryOther
    intro i hi
    exact stackApart i hi j hj
  have er : step (inst ⟨19, by decide⟩) b = finished s ret := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
      Regs.get, Regs.set, Value.writeView, b, a, finished, atPC, Cpu.undefBit, stack, canonicalReturn]
    rfl
  have img' : HasImage base m := keepImage base s.regs.rdx s.regs.rax s.mem img apart
  refine ⟨join (atSite base s a ⟨17, by decide⟩ img live pc ea ?_)
    (join (atSite base a b ⟨18, by decide⟩ img' live rfl eb rfl)
      (atSite base b _ ⟨19, by decide⟩ img' live rfl er rfl)), ?_⟩
  · simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, writeAt, event]
  · refine ⟨?_, rfl, rfl, rfl⟩
    intro r a b c d
    cases r <;> first | rfl | contradiction

/- The following memory round-trip proof is adapted from x86lean X86/Effects.lean
at pinned x86lean commit 2a32a6e; its original author credits vir's
VIRBridge/Mem.lean (Apache-2.0). -/

/-- A store of `n` bytes at `a` leaves every byte outside its span as it was. -/
private theorem roundtrip_writeN_frame (m : Mem) (a b v : BitVec 64) : ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) →
    (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [roundtrip_writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

/-- Inside its span (`n ≤ 8`), a store of `n` bytes reads back byte `k` of the value at `a + k`. -/
private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [roundtrip_writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
private theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]


open Quic.Put24.Contract (Load)

private theorem observePC (i : Instr) (s : Cpu) : (observe i s).pc = s.rip := by
  unfold observe
  split <;> rfl

private theorem uniqueReturn {base ret : Address} {s t u : Cpu} {events other : List Access}
    (one : Executes base events s t) (two : Executes base other s u)
    (onePC : t.rip = ret) (twoPC : u.rip = ret)
    (oneEarly : ∀ e ∈ events, e.pc ≠ ret) (twoEarly : ∀ e ∈ other, e.pc ≠ ret) :
    t = u ∧ events = other := by
  induction one generalizing other u with
  | stop =>
    cases two with
    | stop => exact ⟨rfl, rfl⟩
    | next =>
      have never := twoEarly _ List.mem_cons_self
      exact False.elim (never ((observePC _ _).trans onePC))
  | next live loaded path ih =>
    cases two with
    | stop =>
      have never := oneEarly _ List.mem_cons_self
      exact False.elim (never ((observePC _ _).trans twoPC))
    | next live' loaded' trail =>
      have same := Option.some.inj (loaded.symm.trans loaded')
      cases same
      obtain ⟨out, traceEq⟩ := ih trail onePC twoPC
        (fun e he => oneEarly e (List.mem_cons_of_mem _ he))
        (fun e he => twoEarly e (List.mem_cons_of_mem _ he))
      exact ⟨out, congrArg (List.cons _) traceEq⟩


set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

private theorem branch_count (w : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q w 3 f) = decide (w ≠ 3) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Cc.eval, qMask]
  bv_omega

private theorem branch_first (b : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (b.zeroExtend 64) 85 f) = decide (b ≠ 85) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Cc.eval, BitVec.sub_eq_add_neg]
  cases b
  decide +revert +kernel

private theorem branch_second (b : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (b.zeroExtend 64) 29 f) = decide (b ≠ 29) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Cc.eval, BitVec.sub_eq_add_neg]
  cases b
  decide +revert +kernel

private theorem lowSuffix (b : BitVec 8) :
    b.zeroExtend 64 &&& 4294967295#64 = b.zeroExtend 64 := by
  cases b
  decide +revert +kernel

private theorem branch_high (b : BitVec 8) (f : Flags) :
    Cc.a.eval (Flags.sub .d (b.zeroExtend 64) 37 f) = decide (37 < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Flags.sub, Flags.subResult, Flags.subCF, Flags.fromResult, Value.isZero, Value.uval,
    Value.trunc, Size.mask, Cc.eval, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, BitVec.and_assoc, BitVec.and_self]
  change (¬(b.zeroExtend 64 &&& 4294967295#64).toNat < (37#64 &&& 4294967295#64).toNat ∧
    (b.zeroExtend 64 - 37#64) &&& 4294967295#64 ≠ 0#64) ↔ 37 < b.toNat
  rw [lowSuffix]
  have hw : (b.zeroExtend 64 - 37#64) &&& 4294967295#64 ≠ 0#64 ↔ b ≠ 37#8 := by
    cases b
    decide +revert +kernel
  rw [hw]
  have h := b.isLt
  have hz : b.toNat < 18446744073709551616 := by omega
  have he : b = 37#8 ↔ b.toNat = 37 := by
    exact BitVec.toNat_inj.symm
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hz, he]
  omega

private def compareBranch (base : Address) (s : Cpu) (w : Size) (a b : Word)
    (go : Prop) [Decidable go] (next : Nat) : Cpu :=
  atPC {s with flags := Flags.sub w a b s.flags} base (if go then 55 else next)

private theorem frameCompare (base : Address) (s : Cpu) (w : Size) (a b : Word)
    (go : Prop) [Decidable go] (next : Nat) :
    Frame s (compareBranch base s w a b go next) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intros
    rfl
  · rfl

private theorem test_count (base : Address) (s : Cpu) (pc : s.rip = base)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 55) = true) :
    Executes base [readAt base 0 s.regs.rsi 8, event base 4] s
      (compareBranch base s .q (extent s) 3 (extent s ≠ 3) 6) := by
  let a := atPC {s with flags := Flags.sub .q (extent s) 3 s.flags} base 4
  have ea : step (inst ⟨0, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc,
      qMask, Size.mask, extent, Regs.get, a, atPC, pc, address]
  have at55 : address base 4 + 2#64 + 49#64 = address base 55 := by unfold address; bv_omega
  have eb : step (inst ⟨1, by decide⟩) a =
      compareBranch base s .q (extent s) 3 (extent s ≠ 3) 6 := by
    have cond := branch_count (extent s) s.flags
    have cond' : Cc.ne.eval a.flags = _ := cond
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 4 from rfl, cond', at55]
    by_cases hn : extent s = 3#64 <;>
      simp [hn, Cpu.setRipChecked, Cpu.setRip, canon, compareBranch, a, atPC, assurePC]
  exact join (atSite base s a ⟨0, by decide⟩ img live (by simpa [offset, offsets, address] using pc) ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨1, by decide⟩ img live rfl eb rfl)

private theorem test_first (base : Address) (s : Cpu) (pc : s.rip = address base 6)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 55) = true) :
    let b := s.mem.read (address s.regs.rdi 0)
    Executes base [readAt base 6 (address s.regs.rdi 0) 1, event base 9] s
      (compareBranch base s .b (b.zeroExtend 64) 85 (b ≠ 85#8) 11) := by
  let b := s.mem.read (address s.regs.rdi 0)
  let a := atPC {s with flags := Flags.sub .b (b.zeroExtend 64) 85 s.flags} base 9
  have ea : step (inst ⟨2, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Mem.readSize, Mem.readN, Value.trunc, Size.mask, Regs.get, b, a, atPC, pc, address,
      assurePC, BitVec.zeroExtend, BitVec.setWidth_and, BitVec.and_allOnes]
    bv_omega
  have at55 : address base 9 + 2#64 + 44#64 = address base 55 := by unfold address; bv_omega
  have eb : step (inst ⟨3, by decide⟩) a =
      compareBranch base s .b (b.zeroExtend 64) 85 (b ≠ 85#8) 11 := by
    have cond := branch_first b s.flags
    have cond' : Cc.ne.eval a.flags = _ := cond
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 9 from rfl, cond', at55]
    by_cases hn : b = 85#8 <;>
      simp [hn, Cpu.setRipChecked, Cpu.setRip, canon, compareBranch, a, atPC, assurePC]
  exact join (atSite base s a ⟨2, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨3, by decide⟩ img live rfl eb rfl)

private theorem test_second (base : Address) (s : Cpu) (pc : s.rip = address base 11)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 55) = true) :
    let b := s.mem.read (address s.regs.rdi 1)
    Executes base [readAt base 11 (address s.regs.rdi 1) 1, event base 15] s
      (compareBranch base s .b (b.zeroExtend 64) 29 (b ≠ 29#8) 17) := by
  let b := s.mem.read (address s.regs.rdi 1)
  let a := atPC {s with flags := Flags.sub .b (b.zeroExtend 64) 29 s.flags} base 15
  have ea : step (inst ⟨4, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Mem.readSize, Mem.readN, Value.trunc, Size.mask, Regs.get, b, a, atPC, pc, address,
      assurePC, BitVec.zeroExtend, BitVec.setWidth_and, BitVec.and_allOnes]
    bv_omega
  have at55 : address base 15 + 2#64 + 38#64 = address base 55 := by unfold address; bv_omega
  have eb : step (inst ⟨5, by decide⟩) a =
      compareBranch base s .b (b.zeroExtend 64) 29 (b ≠ 29#8) 17 := by
    have cond := branch_second b s.flags
    have cond' : Cc.ne.eval a.flags = _ := cond
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 15 from rfl, cond', at55]
    by_cases hn : b = 29#8 <;>
      simp [hn, Cpu.setRipChecked, Cpu.setRip, canon, compareBranch, a, atPC, assurePC]
  exact join (atSite base s a ⟨4, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨5, by decide⟩ img live rfl eb rfl)

private def loadedSuffix (base : Address) (s : Cpu) (b : BitVec 8) : Cpu :=
  atPC {s with regs := {s.regs with rcx := b.zeroExtend 64}} base 21

private theorem frameSuffix (base : Address) (s : Cpu) (b : BitVec 8) :
    Frame s (loadedSuffix base s b) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r a b c d
  cases r <;> first | rfl | contradiction

private theorem test_suffix (base : Address) (s : Cpu) (pc : s.rip = address base 17)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 55) = true) :
    let b := s.mem.read (address s.regs.rdi 2)
    Executes base [readAt base 17 (address s.regs.rdi 2) 1, event base 21, event base 24] s
      (compareBranch base (loadedSuffix base s b) .d (b.zeroExtend 64) 37 (37 < b.toNat) 26) := by
  let b := s.mem.read (address s.regs.rdi 2)
  let a := loadedSuffix base s b
  let c := atPC {a with flags := Flags.sub .d (b.zeroExtend 64) 37 s.flags} base 24
  have ea : step (inst ⟨6, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc,
      Size.mask, Mem.readSize, Mem.readN, Value.writeView, Regs.get, Regs.set, b, a,
      loadedSuffix, atPC, pc, assurePC, address, Value.zext, BitVec.zeroExtend, BitVec.setWidth_and]
    constructor
    · change b.zeroExtend 64 &&& 255#64 &&& 4294967295#64 = b.zeroExtend 64
      generalize b = byte
      cases byte
      decide +revert +kernel
    · bv_omega
  have ec : step (inst ⟨7, by decide⟩) a = c := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      Regs.get, b, a, c, loadedSuffix, atPC, assurePC, lowSuffix]
  have at55 : address base 24 + 2#64 + 29#64 = address base 55 := by unfold address; bv_omega
  have ee : step (inst ⟨8, by decide⟩) c =
      compareBranch base a .d (b.zeroExtend 64) 37 (37 < b.toNat) 26 := by
    have cond : Cc.a.eval c.flags = decide (37 < b.toNat) := branch_high b s.flags
    simp [inst, encodings, step, Cpu.stopped, show c.ms = none from live, Op.lockIllegal,
      show c.rip = address base 24 from rfl, cond, at55]
    by_cases h : 37 < b.toNat <;> simp [h, compareBranch, a, c, loadedSuffix, atPC,
      Cpu.setRip, Cpu.setRipChecked, canon, assurePC]
  exact join (atSite base s a ⟨6, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (join (atSite base a c ⟨7, by decide⟩ img live rfl ec rfl)
      (atSite base c _ ⟨8, by decide⟩ img live rfl ee rfl))

private def rejected (base : Address) (s : Cpu) : Cpu :=
  atPC {s.undefBit.2 with
    regs := {s.regs with rax := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags} base 57

private theorem reject (base : Address) (s : Cpu) (pc : s.rip = address base 55)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 55] s (rejected base s) ∧ Frame s (rejected base s) := by
  have eq : step (inst ⟨16, by decide⟩) s = rejected base s := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, atPC, rejected, pc, assurePC, Cpu.undefBit]
  refine ⟨atSite base s _ ⟨16, by decide⟩ img live pc eq ?_, ?_⟩
  · simp [observe, inst, encodings, pc, event]
  · refine ⟨?_, rfl, rfl, rfl⟩
    intro r a b c d
    cases r <;> first | rfl | contradiction

private theorem shiftCount (w : Word) :
    Flags.shiftCount .q (w.setWidth 8 &&& 255#8) = w.toNat % 64 := by
  have a : w.setWidth 8 &&& 255#8 = w.setWidth 8 := BitVec.and_allOnes
  rw [a]
  simp [Flags.shiftCount, BitVec.toNat_setWidth]

private theorem lowByteSelection (x y : Word) :
    ((x &&& 18446744073709551360#64) ||| y) &&& 255#64 = y &&& 255#64 := by
  simp [BitVec.and_or_distrib_right, BitVec.and_assoc]

private def shiftState (s : Cpu) (n : Nat) : Cpu :=
  if n = 0 then s else
    let (cf, a) := s.undefBit
    let (overflow, b) := a.undefBit
    let (af, c) := b.undefBit
    {c with flags := Flags.shiftFlags .shl .q 1 (1#64 <<< n) n cf overflow af c.flags}

private def maskWord (s : Cpu) : Word := (1#64 <<< (s.regs.rcx.toNat % 64)) &&& 0x28000ac000

private def accepted (base : Address) (s : Cpu) : Cpu :=
  let shift := shiftState s (s.regs.rcx.toNat % 64)
  let m := maskWord s
  atPC {shift.undefBit.2 with
    regs := {s.regs with rax := if m ≠ 0 then 1 else 0, r8 := 0x28000ac000},
    flags := Flags.logic .q m shift.undefBit.1 shift.flags} base 57

private theorem masked (base : Address) (s : Cpu) (pc : s.rip = address base 26)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 57) = true) :
    Executes base (sites base [26,31,34,44,47,50,53]) s (accepted base s) ∧
      Frame s (accepted base s) ∧ (accepted base s).mem = s.mem ∧ (accepted base s).ms = none := by
  let n := s.regs.rcx.toNat % 64
  let shifted := 1#64 <<< n
  let u := shiftState s n
  let m := maskWord s
  let value : Word := if m ≠ 0 then 1 else 0
  let a := atPC {s with regs := {s.regs with rax := 1}} base 31
  let b := atPC {u with regs := {s.regs with rax := shifted}} base 34
  let c := atPC {u with regs := {s.regs with rax := shifted, r8 := 0x28000ac000}} base 44
  let d := atPC {u.undefBit.2 with
    regs := {c.regs with rax := m}
    flags := Flags.logic .q m u.undefBit.1 u.flags} base 47
  let e := atPC {d with regs := {d.regs with rax := Value.writeView .b m value}} base 50
  let f := atPC {d with regs := {d.regs with rax := value}} base 53
  have umem : u.mem = s.mem := by by_cases hn : n = 0 <;> simp [u, shiftState, hn, Cpu.undefBit]
  have ulive : u.ms = none := by by_cases hn : n = 0 <;> simp [u, shiftState, hn, Cpu.undefBit, live]
  have ea : step (inst ⟨9, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, a, atPC, pc, assurePC]
  have eb : step (inst ⟨10, by decide⟩) a = b := by
    by_cases hn : n = 0 <;> simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, Cpu.undefBit,
      a, b, atPC, assurePC, shiftCount, ← show n = s.regs.rcx.toNat % 64 from rfl,
      hn, shifted, u, shiftState, BitVec.setWidth_and]
  have ec : step (inst ⟨11, by decide⟩) b = c := by
    simp [inst, encodings, step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, c, b, atPC, assurePC, qMask, ulive]
  have ed : step (inst ⟨12, by decide⟩) c = d := by
    simp [inst, encodings, step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, d, c, atPC, assurePC,
      qMask, ulive, Cpu.undefBit, m, maskWord, shifted, n]
  have ee : step (inst ⟨13, by decide⟩) d = e := by
    simp [inst, encodings, step, Cpu.stopped, Op.lockIllegal, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Cc.eval, Value.trunc, Value.writeView, Size.mask, e, d, atPC, assurePC,
      ulive, Cpu.undefBit, value, Flags.logic, Flags.fromResult, Value.isZero]
    by_cases hz : m = 0#64 <;> simp [qMask, hz, beq_iff_eq]
  have ef : step (inst ⟨14, by decide⟩) e = f := by
    simp [inst, encodings, step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, e, f, d, atPC, assurePC, ulive, Cpu.undefBit, lowByteSelection]
    by_cases hm : m = 0#64 <;> simp [Value.zext, Value.trunc, Size.mask, value, hm]
  have dest : address base 53 + 2#64 + 2#64 = address base 57 := by unfold address; bv_omega
  have eg : step (inst ⟨15, by decide⟩) f = accepted base s := by
    simp [inst, encodings, step, Cpu.stopped, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip,
      f, d, c, atPC, accepted, Cpu.undefBit, ulive, canon, value, m, u, n, dest]
  refine ⟨?_, ?_, ?_, ulive⟩
  · exact join (atSite base s a ⟨9, by decide⟩ img live pc ea (by simp [observe, inst, encodings, pc, event]))
      (join (atSite base a b ⟨10, by decide⟩ img live rfl eb rfl)
        (join (atSite base b c ⟨11, by decide⟩ (umem ▸ img) ulive rfl ec rfl)
          (join (atSite base c d ⟨12, by decide⟩ (umem ▸ img) ulive rfl ed rfl)
            (join (atSite base d e ⟨13, by decide⟩ (umem ▸ img) ulive rfl ee rfl)
              (join (atSite base e f ⟨14, by decide⟩ (umem ▸ img) ulive rfl ef rfl)
                (atSite base f _ ⟨15, by decide⟩ (umem ▸ img) ulive rfl eg rfl))))))
  · have df (sz : Size) (a res : Word) (n : Nat) (cf ofl af : Bool) (f : Flags) :
        (Flags.shiftFlags .shl sz a res n cf ofl af f).df = f.df := by
      unfold Flags.shiftFlags
      repeat' split <;> rfl
    by_cases hn : n = 0 <;>
      refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      first
      | intro r a b c d; cases r <;> first | rfl | contradiction
      | simp [accepted, shiftState, ← show n = s.regs.rcx.toNat % 64 from rfl, hn,
          atPC, Cpu.undefBit, Flags.logic, Flags.fromResult, df]
  · exact umem


private theorem maskResult (b : BitVec 8) (hb : ¬ 37 < b.toNat) :
    (if (1#64 <<< ((b.zeroExtend 64).toNat % 64)) &&& 0x28000ac000 ≠ 0 then 1#64 else 0) =
      (if b = 14 ∨ b = 15 ∨ b = 17 ∨ b = 19 ∨ b = 35 ∨ b = 37 then 1#64 else 0) := by
  have bounded : b ≤ 37#8 := by change b.toNat ≤ 37; omega
  have eq : (b.zeroExtend 64).toNat % 64 = ((b.zeroExtend 64) &&& 63).toNat := by
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 6).symm
  rw [eq]
  exact mask_evaluates b bounded

private theorem leaves {os : OS} (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry ((trace (key (os := os) l s)).take
      ((trace (key (os := os) l s)).length-3)) s t ∧
      t.rip = address l.actualEntry 57 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ Frame s t ∧ t.regs.rax = (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  let n := extent s
  have canon55 := h.codeCanonical 55 (by decide)
  have canon57 := h.codeCanonical 57 (by decide)
  let a := compareBranch base s .q n 3 (n ≠ 3) 6
  have ca := test_count base s h.pc h.image h.live canon55
  have frameA := frameCompare base s .q n 3 (n ≠ 3) 6
  have size : p.bytes.length = n.toNat := slice_length _ _ _
  by_cases hn : n = 3
  · have n3 : n.toNat = 3 := by rw [hn]; decide
    have pa : a.rip = address base 6 := by
      change address base (if n ≠ 3 then 55 else 6) = _
      rw [if_neg (not_not_intro hn)]
    let x := s.mem.read (address s.regs.rdi 0)
    let y := s.mem.read (address s.regs.rdi 1)
    let z := s.mem.read (address s.regs.rdi 2)
    have preview : p.bytes = [UInt8.ofBitVec x, UInt8.ofBitVec y, UInt8.ofBitVec z] := by
      change slice s.mem.read s.regs.rdi n.toNat = _
      rw [n3, slice_three]
      dsimp only [x,y,z]
      rw [show address s.regs.rdi 0 = s.regs.rdi by simp [address]]
    have path : route p.bytes = route3 x y z := preview ▸ route_three x y z
    let b := compareBranch base a .b (x.zeroExtend 64) 85 (x ≠ 85#8) 11
    have cb := test_first base a pa h.image h.live canon55
    have frameB := frameTrans frameA (frameCompare base a .b (x.zeroExtend 64) 85 (x ≠ 85#8) 11)
    by_cases hx : x = 85#8
    · have pb : b.rip = address base 11 := by
        change address base (if x ≠ 85#8 then 55 else 11) = _
        rw [if_neg (not_not_intro hx)]
      let c := compareBranch base b .b (y.zeroExtend 64) 29 (y ≠ 29#8) 17
      have cc := test_second base b pb h.image h.live canon55
      have frameC := frameTrans frameB (frameCompare base b .b (y.zeroExtend 64) 29 (y ≠ 29#8) 17)
      by_cases hy : y = 29#8
      · have pc : c.rip = address base 17 := by
          change address base (if y ≠ 29#8 then 55 else 17) = _
          rw [if_neg (not_not_intro hy)]
        let c' := loadedSuffix base c z
        let d := compareBranch base c' .d (z.zeroExtend 64) 37 (37 < z.toNat) 26
        have cd := test_suffix base c pc h.image h.live canon55
        have frameD := frameTrans (frameTrans frameC (frameSuffix base c z))
          (frameCompare base c' .d (z.zeroExtend 64) 37 (37 < z.toNat) 26)
        by_cases hz : 37 < z.toNat
        · have pd : d.rip = address base 55 := by
            change address base (if 37 < z.toNat then 55 else 26) = _
            rw [if_pos hz]
          obtain ⟨re, reFrame⟩ := reject base d pd h.image h.live
          refine ⟨rejected base d, ?_, rfl, rfl, h.live, rfl, frameTrans frameD reFrame, ?_⟩
          · rw [trace, path, show route3 x y z = .highSuffix by simp [route3, hx, hy, hz]]
            exact join ca (join cb (join cc (join cd re)))
          · rw [preview, reference_bytes]
            change 0#64 = _
            rw [if_neg]
            · rfl
            rintro ⟨_, _, k⟩
            rcases k with eq | eq | eq | eq | eq | eq <;> rw [eq] at hz <;> contradiction
        · have pd : d.rip = address base 26 := by
            change address base (if 37 < z.toNat then 55 else 26) = _
            rw [if_neg hz]
          obtain ⟨re, reFrame, reMem, reLive⟩ := masked base d pd h.image h.live canon57
          refine ⟨accepted base d, ?_, rfl, reMem, reLive, rfl, frameTrans frameD reFrame, ?_⟩
          · rw [trace, path, show route3 x y z = .mask by simp [route3, hx, hy, hz]]
            exact join ca (join cb (join cc (join cd re)))
          · rw [preview, reference_bytes]
            change (if (1#64 <<< ((z.zeroExtend 64).toNat % 64)) &&& 0x28000ac000 ≠ 0
              then 1#64 else 0) = _
            simp only [show x = 85 from hx, show y = 29 from hy, true_and]
            exact maskResult z hz
      · have pc : c.rip = address base 55 := by
          change address base (if y ≠ 29#8 then 55 else 17) = _
          rw [if_pos hy]
        obtain ⟨re, reFrame⟩ := reject base c pc h.image h.live
        refine ⟨rejected base c, ?_, rfl, rfl, h.live, rfl, frameTrans frameC reFrame, ?_⟩
        · rw [trace, path, show route3 x y z = .wrongSecond by simp [route3, hx, hy]]
          exact join ca (join cb (join cc re))
        · rw [preview, reference_bytes]; change 0#64 = _; simp [hy]
    · have pb : b.rip = address base 55 := by
        change address base (if x ≠ 85#8 then 55 else 11) = _
        rw [if_pos hx]
      obtain ⟨re, reFrame⟩ := reject base b pb h.image h.live
      refine ⟨rejected base b, ?_, rfl, rfl, h.live, rfl, frameTrans frameB reFrame, ?_⟩
      · rw [trace, path, show route3 x y z = .wrongFirst by simp [route3, hx]]
        exact join ca (join cb re)
      · rw [preview, reference_bytes]; change 0#64 = _; simp [hx]
  · have pa : a.rip = address base 55 := by
      change address base (if n ≠ 3 then 55 else 6) = _
      rw [if_pos hn]
    have notSize : p.bytes.length ≠ 3 := by rw [size]; exact fun e => hn (BitVec.eq_of_toNat_eq e)
    obtain ⟨path, value⟩ := wrong_length p.bytes notSize
    obtain ⟨re, reFrame⟩ := reject base a pa h.image h.live
    refine ⟨rejected base a, ?_, rfl, rfl, h.live, rfl, frameTrans frameA reFrame, ?_⟩
    · rw [trace, path]
      exact join ca re
    · rw [value]; rfl

private theorem traceSafe (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ ordinary p.entry := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite os.profile offsets r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite os.profile offsets r i)) = true := by
      cases os <;> cases r <;> decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  exact approved_observation p g loc (approved _ loc hloc)

private theorem suffixTrace (p : Public) :
    (trace p).drop ((trace p).length - 3) =
      [writeAt p.entry 57 p.output 8, event p.entry 60, readAt p.entry 62 p.stack 8] := by
  unfold trace
  cases route p.bytes <;> rfl

private theorem modelExec (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  obtain ⟨u, ran, pc, mem, live, spEq, frame, value⟩ := leaves l s h
  have outEq : u.regs.rdx = s.regs.rdx :=
    frame.1 .rdx (by decide) (by decide) (by decide) (by decide)
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 63) :
      address base j ≠ address u.regs.rdx i := by
    rw [outEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have codeIn := address_inside p.entry 63 j (by cases os <;> exact h.geometry.codeValid) hj
    change address p.entry j = address p.output i at same
    exact h.geometry.separatedImage _ outIn (by rw [← same]; cases os <;> exact codeIn)
  have stackApart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
      address u.regs.rsp j ≠ address u.regs.rdx i := by
    rw [outEq, spEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have inStack := address_inside p.stack 8 j (by cases os <;> exact h.geometry.stackValid) hj
    change address p.stack j = address p.output i at same
    exact h.geometry.separatedStack _ outIn (by rw [← same]; cases os <;> exact inStack)
  have im : HasImage base u.mem := mem ▸ h.image
  have word : u.mem.readSize .q u.regs.rsp = callReturn l := by rw [mem, spEq]; exact h.returnWord
  obtain ⟨ending, finalFrame⟩ := finish base u (callReturn l) pc im live h.canonical word apart stackApart
  rw [outEq, spEq] at ending
  let t := finished u (callReturn l)
  have combined := join ran ending
  have actual : Executes base (trace p) s t := by
    change Executes base ((trace p).take ((trace p).length - 3) ++
      [writeAt p.entry 57 p.output 8, event p.entry 60, readAt p.entry 62 p.stack 8]) s t at combined
    rw [← suffixTrace p, List.take_append_drop] at combined
    exact combined
  refine ⟨t, ⟨actual, rfl, ?_⟩, rfl, live, ?_, frameTrans frame finalFrame, ?_⟩
  · intro e member eq
    apply h.returnOutside
    rw [← eq]
    cases os <;> exact (traceSafe _ p h.geometry e member).1
  · change u.regs.rsp + 8 = _
    rw [spEq]
  · change u.mem.writeSize .q u.regs.rdx u.regs.rax = _
    rw [mem, outEq, value]

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : Cpu) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (reference (key (os := os) l s).bytes).2 ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, sp, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, sp, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.2.1
    change t.mem.readSize .q p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read a = s.mem.read a) ∧ True
    rw [mem]
    refine ⟨roundtrip_readSize_writeSize_q _ _ _, ?_, trivial⟩
    intro a outside
    apply memoryOther
    intro i hi eq
    exact outside (eq ▸ address_inside p.output 8 i h.geometry.outputValid hi)
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe os (key (os := os) l s) h.geometry e member
    exact ⟨by cases os <;> exact code, read, write⟩
  · intro l s t h run
    have r := result l s t _ h run
    exact ⟨run.2.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      let p := key (os := os) l s
      change (trace p).length ≤ 20
      unfold trace
      rw [List.length_map]
      cases route p.bytes <;> decide +kernel
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    have pc := (traceSafe os (key (os := os) l s) h.geometry e member).2.2.2
    change (if e.pc ∈ ordinary l.actualEntry then none else some _) = none
    exact if_pos (show e.pc ∈ ordinary l.actualEntry from pc)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.ExtUnderstood.X86_64
