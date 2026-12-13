import Expected.QuicCertAlgX86_64Baseline
import Proofs.QuicCertAlgReference
import Proofs.QuicCertAlgBaseline

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace Quic.CertAlg.X86_64
open X86
private abbrev Word := BitVec 64
open Quic.Baseline (Address)

private def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 72 :=
  (by decide : ∀ j : Fin encodings.length, offset j < 72) i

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
    (apart : ∀ i, i < 8 → ∀ j, j < 72 → address base j ≠ address p i) :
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
    (pc : s.rip = address base 66) (img : HasImage base s.mem) (live : s.ms = none)
    (canonicalReturn : canonical ret = true) (returnWord : s.mem.readSize .q s.regs.rsp = ret)
    (apart : ∀ i, i < 8 → ∀ j, j < 72 → address base j ≠ address s.regs.rdx i)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rsp j ≠ address s.regs.rdx i) :
    Executes base [writeAt base 66 s.regs.rdx 8, event base 69, readAt base 71 s.regs.rsp 8] s
      (finished s ret) ∧ Frame s (finished s ret) := by
  let m := s.mem.writeSize .q s.regs.rdx s.regs.rax
  let a := atPC {s with mem := m} base 69
  let b := atPC {a.undefBit.2 with
    regs := {a.regs with rax := 0}
    flags := Flags.logic .d 0 a.undefBit.1 a.flags} base 71
  have ea : step (inst ⟨18, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset,
      Value.trunc, Size.mask, Regs.get, qMask, a, m, atPC, pc, assurePC]
  have eb : step (inst ⟨19, by decide⟩) a = b := by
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
  have er : step (inst ⟨20, by decide⟩) b = finished s ret := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
      Regs.get, Regs.set, Value.writeView, b, a, finished, atPC, Cpu.undefBit, stack, canonicalReturn]
    rfl
  have img' : HasImage base m := keepImage base s.regs.rdx s.regs.rax s.mem img apart
  refine ⟨join (atSite base s a ⟨18, by decide⟩ img live pc ea ?_)
    (join (atSite base a b ⟨19, by decide⟩ img' live rfl eb rfl)
      (atSite base b _ ⟨20, by decide⟩ img' live rfl er rfl)), ?_⟩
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

private theorem readPack (m : Mem) (a : Address) (n : Nat) :
    m.readN a n = pack (slice m.read a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have byte : (UInt8.ofNat (m.read a).toNat).toBitVec = m.read a := by
      change BitVec.ofNat 8 (m.read a).toNat = m.read a
      simp
    simp [Mem.readN, slice, pack, ih, byte, BitVec.zeroExtend]

private theorem truncRead (m : Mem) (a : Address) (sz : Size) :
    Value.trunc sz (m.readSize sz a) = m.readSize sz a := by
  have mask (i : Nat) (hi : i < 64) :
      sz.mask.getLsbD i = decide (i < sz.bytes * 8) := by
    have eq : sz.mask = (BitVec.allOnes (sz.bytes * 8)).zeroExtend 64 := by
      cases sz <;> decide
    simp [eq, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Value.trunc, BitVec.getLsbD_and, mask i hi]
  by_cases low : i < sz.bytes * 8
  · simp [low]
  · have high := pack_high (slice m.read a sz.bytes) i
      (by rw [slice_length]; omega)
    simp [low, Mem.readSize, readPack, high]

private theorem branch_q (a b : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Cc.eval, qMask]
  bv_omega

private theorem branch_w (a b : Word) (f : Flags)
    (aLow : Value.trunc .w a = a) (bLow : Value.trunc .w b = b) :
    Cc.ne.eval (Flags.sub .w a b f) = decide (a ≠ b) := by
  change a &&& 65535 = a at aLow
  change b &&& 65535 = b at bLow
  have bound (x : Word) (hx : x &&& 65535#64 = x) : x.toNat < 2^16 := by
    have eq := congrArg BitVec.toNat hx
    change x.toNat &&& (2^16-1) = x.toNat at eq
    rw [Nat.and_two_pow_sub_one_eq_mod] at eq
    have hrem := Nat.mod_lt x.toNat (by decide : 0 < 2^16)
    omega
  have ha := bound a aLow
  have hb := bound b bLow
  have h : ((a-b) &&& 65535#64) = 0#64 ↔ a = b := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sub]
    change ((2^64 - b.toNat + a.toNat) % 2^64) &&& (2^16 - 1) = 0 ↔ a.toNat = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ 2^64)]
    omega
  change (!((((a-b) &&& 65535#64) &&& 65535#64) == 0#64)) = _
  simp only [BitVec.and_assoc, BitVec.and_self, beq_iff_eq, h]
  by_cases he : a = b
  · subst b
    simp
  · have neq : ((a-b) &&& 65535#64) ≠ 0#64 := fun e => he (h.mp e)
    have lhsFalse := beq_eq_false_iff_ne.mpr neq
    have rhsTrue : decide (a ≠ b) = true := decide_eq_true he
    rw [lhsFalse, rhsTrue]
    rfl


private theorem branch_d (a b : Word) (f : Flags)
    (aLow : Value.trunc .d a = a) (bLow : Value.trunc .d b = b) :
    Cc.ne.eval (Flags.sub .d a b f) = decide (a ≠ b) := by
  change a &&& 4294967295 = a at aLow
  change b &&& 4294967295 = b at bLow
  have bound (x : Word) (hx : x &&& 4294967295#64 = x) : x.toNat < 2^32 := by
    have eq := congrArg BitVec.toNat hx
    change x.toNat &&& (2^32-1) = x.toNat at eq
    rw [Nat.and_two_pow_sub_one_eq_mod] at eq
    have hrem := Nat.mod_lt x.toNat (by decide : 0 < 2^32)
    omega
  have ha := bound a aLow
  have hb := bound b bLow
  have h : ((a-b) &&& 4294967295#64) = 0#64 ↔ a = b := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sub]
    change ((2^64 - b.toNat + a.toNat) % 2^64) &&& (2^32 - 1) = 0 ↔ a.toNat = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
    omega
  change (!((((a-b) &&& 4294967295#64) &&& 4294967295#64) == 0#64)) = _
  simp only [BitVec.and_assoc, BitVec.and_self, beq_iff_eq, h]
  by_cases he : a = b
  · subst b
    simp
  · have neq : ((a-b) &&& 4294967295#64) ≠ 0#64 := fun e => he (h.mp e)
    have lhsFalse := beq_eq_false_iff_ne.mpr neq
    have rhsTrue : decide (a ≠ b) = true := decide_eq_true he
    rw [lhsFalse, rhsTrue]
    rfl


private theorem branch_b (a b : Word) (f : Flags)
    (aLow : Value.trunc .b a = a) (bLow : Value.trunc .b b = b) :
    Cc.ne.eval (Flags.sub .b a b f) = decide (a ≠ b) := by
  change a &&& 255 = a at aLow
  change b &&& 255 = b at bLow
  have bound (x : Word) (hx : x &&& 255#64 = x) : x.toNat < 2^8 := by
    have eq := congrArg BitVec.toNat hx
    change x.toNat &&& (2^8-1) = x.toNat at eq
    rw [Nat.and_two_pow_sub_one_eq_mod] at eq
    have hrem := Nat.mod_lt x.toNat (by decide : 0 < 2^8)
    omega
  have ha := bound a aLow
  have hb := bound b bLow
  have h : ((a-b) &&& 255#64) = 0#64 ↔ a = b := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sub]
    change ((2^64 - b.toNat + a.toNat) % 2^64) &&& (2^8 - 1) = 0 ↔ a.toNat = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64)]
    omega
  change (!((((a-b) &&& 255#64) &&& 255#64) == 0#64)) = _
  simp only [BitVec.and_assoc, BitVec.and_self, beq_iff_eq, h]
  by_cases he : a = b
  · subst b
    simp
  · have neq : ((a-b) &&& 255#64) ≠ 0#64 := fun e => he (h.mp e)
    have lhsFalse := beq_eq_false_iff_ne.mpr neq
    have rhsTrue : decide (a ≠ b) = true := decide_eq_true he
    rw [lhsFalse, rhsTrue]
    rfl


private def compared (s : Cpu) (sz : Size) (a b : Word) : Cpu :=
  {s with flags := Flags.sub sz a b s.flags}

private def zeroed (s : Cpu) : Cpu :=
  {s.undefBit.2 with
    regs := {s.regs with rax := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags}

private theorem beginCall (base : Address) (s : Cpu) (hpc : s.rip = base)
    (loaded : HasImage base s.mem) (live : s.ms = none) :
    Executes base [readAt base 0 s.regs.rsi 8, event base 3] s
      (atPC (zeroed {s with regs := {s.regs with rcx := extent s}}) base 5) := by
  let a := atPC {s with regs := {s.regs with rcx := extent s}} base 3
  have first : step (inst ⟨0, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setRip, Cpu.writeOperand, Cpu.setReg,
      Ea.addr, Ea.offset, Value.trunc, Value.writeView, qMask, Size.mask, Regs.get, Regs.set,
      extent, a, atPC, hpc, address]
  have second : step (inst ⟨1, by decide⟩) a =
      atPC (zeroed {s with regs := {s.regs with rcx := extent s}}) base 5 := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, atPC, a, zeroed, assurePC, Cpu.undefBit]
  refine join (atSite base s a ⟨0, by decide⟩ loaded live
    (by simpa [offset, offsets, address] using hpc) first ?_)
    (atSite base a _ ⟨1, by decide⟩ loaded live rfl second rfl)
  simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, hpc, readAt, event, address]

private theorem loadP256 (base : Address) (s : Cpu) (pc : s.rip = address base 11)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 11] s
      (atPC {s with regs := {s.regs with r8 := 0x043dce48862a0806}} base 21) := by
  apply atSite base s _ ⟨4, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]

private theorem test_size10 (base : Address) (s : Cpu) (pc : s.rip = address base 5)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 41) = true) :
    let lhs := s.regs.rcx
    let rhs : Word := 10
    Executes base [event base 5, event base 9] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 41 else 11)) := by
  let lhs := s.regs.rcx
  let rhs : Word := 10
  let a := atPC (compared s .q lhs rhs) base 9
  have ea : step (inst ⟨2, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 9 + 2#64 + 30#64 = address base 41 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨3, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 41 else 11) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 9 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨2, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨3, by decide⟩ img live rfl eb rfl)

private theorem test_pHead (base : Address) (s : Cpu) (pc : s.rip = address base 21)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 66) = true) :
    let lhs := s.mem.readSize .q s.regs.rdi
    let rhs : Word := s.regs.r8
    Executes base [readAt base 21 (address s.regs.rdi 0) 8, event base 24] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 66 else 26)) := by
  let lhs := s.mem.readSize .q s.regs.rdi
  let rhs : Word := s.regs.r8
  let a := atPC (compared s .q lhs rhs) base 24
  have ea : step (inst ⟨5, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 24 + 2#64 + 40#64 = address base 66 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨6, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 66 else 26) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 24 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨5, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨6, by decide⟩ img live rfl eb rfl)

private theorem test_pTail (base : Address) (s : Cpu) (pc : s.rip = address base 26)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 66) = true) :
    let lhs := s.mem.readSize .w (address s.regs.rdi 8)
    let rhs : Word := 0x0203
    Executes base [readAt base 26 (address s.regs.rdi 8) 2, event base 32] s
      (atPC (compared s .w lhs rhs) base (if lhs ≠ rhs then 66 else 34)) := by
  let lhs := s.mem.readSize .w (address s.regs.rdi 8)
  let rhs : Word := 0x0203
  let a := atPC (compared s .w lhs rhs) base 32
  have low : Value.trunc .w lhs = lhs := truncRead s.mem (address s.regs.rdi 8) .w
  have ea : step (inst ⟨7, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, a, atPC, compared, pc, assurePC, lhs, rhs, address]
    constructor
    · bv_omega
    · rfl
  have dest : address base 32 + 2#64 + 32#64 = address base 66 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨8, by decide⟩) a =
      atPC (compared s .w lhs rhs) base (if lhs ≠ rhs then 66 else 34) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_w lhs rhs s.flags low (by decide)
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 32 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨7, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨8, by decide⟩ img live rfl eb rfl)

private theorem test_size5 (base : Address) (s : Cpu) (pc : s.rip = address base 41)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 66) = true) :
    let lhs := s.regs.rcx
    let rhs : Word := 5
    Executes base [event base 41, event base 45] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 66 else 47)) := by
  let lhs := s.regs.rcx
  let rhs : Word := 5
  let a := atPC (compared s .q lhs rhs) base 45
  have ea : step (inst ⟨11, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 45 + 2#64 + 19#64 = address base 66 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨12, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 66 else 47) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 45 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨11, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨12, by decide⟩ img live rfl eb rfl)

private theorem test_eHead (base : Address) (s : Cpu) (pc : s.rip = address base 47)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 66) = true) :
    let lhs := s.mem.readSize .d s.regs.rdi
    let rhs : Word := 0x652b0306
    Executes base [readAt base 47 (address s.regs.rdi 0) 4, event base 53] s
      (atPC (compared s .d lhs rhs) base (if lhs ≠ rhs then 66 else 55)) := by
  let lhs := s.mem.readSize .d s.regs.rdi
  let rhs : Word := 0x652b0306
  let a := atPC (compared s .d lhs rhs) base 53
  have low : Value.trunc .d lhs = lhs := truncRead s.mem s.regs.rdi .d
  have ea : step (inst ⟨13, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, a, atPC, compared, pc, assurePC, lhs, rhs, address]
    constructor
    · bv_omega
    · rfl
  have dest : address base 53 + 2#64 + 11#64 = address base 66 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨14, by decide⟩) a =
      atPC (compared s .d lhs rhs) base (if lhs ≠ rhs then 66 else 55) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_d lhs rhs s.flags low (by decide)
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 53 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨13, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨14, by decide⟩ img live rfl eb rfl)

private theorem test_eTail (base : Address) (s : Cpu) (pc : s.rip = address base 55)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 66) = true) :
    let lhs := s.mem.readSize .b (address s.regs.rdi 4)
    let rhs : Word := 0x70
    Executes base [readAt base 55 (address s.regs.rdi 4) 1, event base 59] s
      (atPC (compared s .b lhs rhs) base (if lhs ≠ rhs then 66 else 61)) := by
  let lhs := s.mem.readSize .b (address s.regs.rdi 4)
  let rhs : Word := 0x70
  let a := atPC (compared s .b lhs rhs) base 59
  have low : Value.trunc .b lhs = lhs := truncRead s.mem (address s.regs.rdi 4) .b
  have ea : step (inst ⟨15, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, a, atPC, compared, pc, assurePC, lhs, rhs, address]
    constructor
    · bv_omega
    · rfl
  have dest : address base 59 + 2#64 + 5#64 = address base 66 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨16, by decide⟩) a =
      atPC (compared s .b lhs rhs) base (if lhs ≠ rhs then 66 else 61) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_b lhs rhs s.flags low (by decide)
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 59 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨15, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨16, by decide⟩ img live rfl eb rfl)

private theorem p256Kind (base : Address) (s : Cpu) (pc : s.rip = address base 34)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 66) = true) :
    Executes base [event base 34, event base 39] s
      (atPC {s with regs := {s.regs with rax := 1}} base 66) := by
  let a := atPC {s with regs := {s.regs with rax := 1}} base 39
  have ea : step (inst ⟨9, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, a, atPC, pc, assurePC]
  have dest : address base 39 + 2#64 + 25#64 = address base 66 := by unfold address; bv_omega
  have eb : step (inst ⟨10, by decide⟩) a =
      atPC {s with regs := {s.regs with rax := 1}} base 66 := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked,
      Cpu.setRip, canon, a, atPC, dest]
  exact join (atSite base s a ⟨9, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, pc, event]))
    (atSite base a _ ⟨10, by decide⟩ img live rfl eb rfl)

private theorem edKind (base : Address) (s : Cpu) (pc : s.rip = address base 61)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 61] s
      (atPC {s with regs := {s.regs with rax := 2}} base 66) := by
  apply atSite base s _ ⟨17, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]

private theorem memoryRoute (m : Mem) (p : Address) (n : Nat) :
    route (slice m.read p n) = wordRoute n (m.readSize .q p)
      (m.readSize .w (address p 8)) (m.readSize .d p) (m.readSize .b (address p 4)) := by
  simpa only [Mem.readSize, Size.bytes, readPack] using slice_route m.read p n


local macro "prove_prefix_frame" : tactic =>
  `(tactic| (refine ⟨?_, rfl, rfl, rfl⟩
             intro r e0 e1 e2 e3
             cases r <;> first | rfl | contradiction))

set_option maxHeartbeats 12000000 in
private theorem leaves {os : OS} (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry ((trace (key (os := os) l s)).take
      ((trace (key (os := os) l s)).length-3)) s t ∧
      t.rip = address l.actualEntry 66 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ Frame s t ∧ t.regs.rax = (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  change ∃ t, Executes base ((trace p).take ((trace p).length - 3)) s t ∧
    t.rip = address base 66 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.rsp = s.regs.rsp ∧ Frame s t ∧ t.regs.rax = (reference p.bytes).2
  let n := extent s
  let ph := s.mem.readSize .q s.regs.rdi
  let pt := s.mem.readSize .w (address s.regs.rdi 8)
  let eh := s.mem.readSize .d s.regs.rdi
  let et := s.mem.readSize .b (address s.regs.rdi 4)
  have preview : route p.bytes = wordRoute n.toNat ph pt eh et := memoryRoute _ _ _
  have canon41 := h.codeCanonical 41 (by decide)
  have canon66 := h.codeCanonical 66 (by decide)
  let a := atPC (zeroed {s with regs := {s.regs with rcx := n}}) base 5
  have ranA : Executes base [readAt base 0 s.regs.rsi 8, event base 3] s a :=
    beginCall base s h.pc h.image h.live
  by_cases h10 : n = 10
  · let b := atPC (compared a .q n 10) base 11
    have ranB := test_size10 base a rfl h.image h.live canon41
    change Executes base _ a (atPC (compared a .q n 10) base (if n ≠ 10 then 41 else 11)) at ranB
    rw [if_neg (not_not_intro h10)] at ranB
    let c := atPC {b with regs := {b.regs with r8 := 0x043dce48862a0806}} base 21
    have ranC : Executes base [event base 11] b c := loadP256 base b rfl h.image h.live
    have ranD := test_pHead base c rfl h.image h.live canon66
    change Executes base _ c
      (atPC (compared c .q ph 0x043dce48862a0806) base
        (if ph ≠ 0x043dce48862a0806#64 then 66 else 26)) at ranD
    have n10 : n.toNat = 10 := by rw [h10]; decide
    by_cases head : ph = 0x043dce48862a0806#64
    · rw [if_neg (not_not_intro head)] at ranD
      let d := atPC (compared c .q ph 0x043dce48862a0806) base 26
      have ranE := test_pTail base d rfl h.image h.live canon66
      change Executes base _ d (atPC (compared d .w pt 0x0203) base
        (if pt ≠ 0x0203#64 then 66 else 34)) at ranE
      by_cases tail : pt = 0x0203#64
      · rw [if_neg (not_not_intro tail)] at ranE
        let e := atPC (compared d .w pt 0x0203) base 34
        have ranF := p256Kind base e rfl h.image h.live canon66
        have path : route p.bytes = .p256 := by simp [preview, wordRoute, n10, head, tail]
        let t := atPC {e with regs := {e.regs with rax := 1}} base 66
        refine ⟨t, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
        · rw [trace, path]
          exact join ranA (join ranB (join ranC (join ranD (join ranE ranF))))
        · prove_prefix_frame
        · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos tail] at ranE
        have path : route p.bytes = .p256Tail := by simp [preview, wordRoute, n10, head, tail]
        let t := atPC (compared d .w pt 0x0203) base 66
        refine ⟨t, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
        · rw [trace, path]
          exact join ranA (join ranB (join ranC (join ranD ranE)))
        · prove_prefix_frame
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos head] at ranD
      have path : route p.bytes = .p256Head := by simp [preview, wordRoute, n10, head]
      let t := atPC (compared c .q ph 0x043dce48862a0806) base 66
      refine ⟨t, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
      · rw [trace, path]
        exact join ranA (join ranB (join ranC ranD))
      · prove_prefix_frame
      · rw [reference_correct, routeValue, path]; rfl
  · let b := atPC (compared a .q n 10) base 41
    have ranB := test_size10 base a rfl h.image h.live canon41
    change Executes base _ a (atPC (compared a .q n 10) base (if n ≠ 10 then 41 else 11)) at ranB
    rw [if_pos h10] at ranB
    have n10 : n.toNat ≠ 10 := fun e => h10 (BitVec.eq_of_toNat_eq e)
    have ranC := test_size5 base b rfl h.image h.live canon66
    change Executes base _ b (atPC (compared b .q n 5) base (if n ≠ 5 then 66 else 47)) at ranC
    by_cases h5 : n = 5
    · rw [if_neg (not_not_intro h5)] at ranC
      let c := atPC (compared b .q n 5) base 47
      have n5 : n.toNat = 5 := by rw [h5]; decide
      have ranD := test_eHead base c rfl h.image h.live canon66
      change Executes base _ c (atPC (compared c .d eh 0x652b0306) base
         (if eh ≠ 0x652b0306#64 then 66 else 55)) at ranD
      by_cases head : eh = 0x652b0306#64
      · rw [if_neg (not_not_intro head)] at ranD
        let d := atPC (compared c .d eh 0x652b0306) base 55
        have ranE := test_eTail base d rfl h.image h.live canon66
        change Executes base _ d (atPC (compared d .b et 0x70) base
          (if et ≠ 0x70#64 then 66 else 61)) at ranE
        by_cases tail : et = 0x70#64
        · rw [if_neg (not_not_intro tail)] at ranE
          let e := atPC (compared d .b et 0x70) base 61
          have ranF := edKind base e rfl h.image h.live
          have path : route p.bytes = .ed := by simp [preview, wordRoute, n10, n5, head, tail]
          let t := atPC {e with regs := {e.regs with rax := 2}} base 66
          refine ⟨t, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
          · rw [trace, path]
            exact join ranA (join ranB (join ranC (join ranD (join ranE ranF))))
          · prove_prefix_frame
          · rw [reference_correct, routeValue, path]; rfl
        · rw [if_pos tail] at ranE
          have path : route p.bytes = .edTail := by simp [preview, wordRoute, n10, n5, head, tail]
          let t := atPC (compared d .b et 0x70) base 66
          refine ⟨t, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
          · rw [trace, path]
            exact join ranA (join ranB (join ranC (join ranD ranE)))
          · prove_prefix_frame
          · rw [reference_correct, routeValue, path]; rfl
      · rw [if_pos head] at ranD
        have path : route p.bytes = .edHead := by simp [preview, wordRoute, n10, n5, head]
        let t := atPC (compared c .d eh 0x652b0306) base 66
        refine ⟨t, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
        · rw [trace, path]
          exact join ranA (join ranB (join ranC ranD))
        · prove_prefix_frame
        · rw [reference_correct, routeValue, path]; rfl
    · rw [if_pos h5] at ranC
      have n5 : n.toNat ≠ 5 := fun e => h5 (BitVec.eq_of_toNat_eq e)
      have path : route p.bytes = .wrongLength := by simp [preview, wordRoute, n10, n5]
      let t := atPC (compared b .q n 5) base 66
      refine ⟨t, ?_, rfl, rfl, h.live, rfl, ?_, ?_⟩
      · rw [trace, path]
        exact join ranA (join ranB ranC)
      · prove_prefix_frame
      · rw [reference_correct, routeValue, path]; rfl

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
      [writeAt p.entry 66 p.output 8, event p.entry 69, readAt p.entry 71 p.stack 8] := by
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
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 72) :
      address base j ≠ address u.regs.rdx i := by
    rw [outEq]
    intro same
    have outIn := address_inside p.output 8 i h.geometry.outputValid hi
    have codeIn := address_inside p.entry 72 j (by cases os <;> exact h.geometry.codeValid) hj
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
      [writeAt p.entry 66 p.output 8, event p.entry 69, readAt p.entry 71 p.stack 8]) s t at combined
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

end Quic.CertAlg.X86_64
