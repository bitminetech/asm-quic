import Expected.QuicCertSpkiX86_64Baseline
import Proofs.QuicCertSpkiReference
import Proofs.QuicCertSpkiBaseline

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace Quic.CertSpki.X86_64
open X86
abbrev Word := BitVec 64
open Quic.Baseline (Address)

def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

theorem offsetFits (i : Fin encodings.length) : offset i < 110 :=
  (by decide : ∀ j : Fin encodings.length, offset j < 110) i

theorem tableBound (i : Fin encodings.length) :
    offset i + width (offset i) ≤ image.length :=
  (by decide : ∀ j : Fin encodings.length, offset j + width (offset j) ≤ image.length) i

theorem tableDecoded (i : Fin encodings.length) :
    decode ((List.range (width (offset i))).map (fun j => image[offset i + j]!)) = some (inst i) :=
  (by decide : ∀ j : Fin encodings.length,
    decode ((List.range (width (offset j))).map (fun k => image[offset j + k]!)) = some (inst j)) i

theorem fetchImage (base : Address) (s : Cpu) (i : Fin encodings.length)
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

theorem join {base s t u head tail}
    (first : Executes base head s t) (second : Executes base tail t u) :
    Executes base (head ++ tail) s u := by
  induction first with
  | stop => exact second
  | next live fetched _ ih => exact .next live fetched (ih second)

theorem atSite (base : Address) (s t : Cpu) (i : Fin encodings.length)
    (img : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = address base (offset i))
    (executed : step (inst i) s = t) (seen : observe (inst i) s = e) :
    Executes base [e] s t := by
  rw [← executed, ← seen]
  exact .next live (fetchImage base s i img pc) (.stop _)

theorem assurePC (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem qMask (a : Word) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

def atPC (s : Cpu) (base : Address) (i : Nat) := {s with rip := address base i}

theorem frameTrans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r a b c d => (tu.1 r a b c d).trans (st.1 r a b c d),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have h := congrArg (fun t : Cpu =>
      {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) tu.2.2.2
  exact h.trans st.2.2.2

theorem memoryOther (m : Mem) (p q v : Word) (n : Nat)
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

theorem keepImage (base p v : Address) (m : Mem)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 110 → address base j ≠ address p i) :
    HasImage base (m.writeSize .q p v) := by
  intro j hj
  unfold Mem.writeSize
  rw [memoryOther, img j hj]
  intro i hi
  exact apart i hi j hj

def finished (s : Cpu) (ret : Address) : Cpu :=
  let r := { s.regs with rax := 0, rsp := s.regs.rsp + 8 }
  {s.undefBit.2 with
    regs := r
    rip := ret
    flags := Flags.logic .d 0 s.undefBit.1 s.flags
    mem := s.mem.writeSize .q s.regs.rdx s.regs.rax}

theorem finish (base : Address) (s : Cpu) (ret : Address)
    (pc : s.rip = address base 104) (img : HasImage base s.mem) (live : s.ms = none)
    (canonicalReturn : canonical ret = true) (returnWord : s.mem.readSize .q s.regs.rsp = ret)
    (apart : ∀ i, i < 8 → ∀ j, j < 110 → address base j ≠ address s.regs.rdx i)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rsp j ≠ address s.regs.rdx i) :
    Executes base [writeAt base 104 s.regs.rdx 8, event base 107, readAt base 109 s.regs.rsp 8] s
      (finished s ret) ∧ Frame s (finished s ret) := by
  let m := s.mem.writeSize .q s.regs.rdx s.regs.rax
  let a := atPC {s with mem := m} base 107
  let b := atPC {a.undefBit.2 with
    regs := {a.regs with rax := 0}
    flags := Flags.logic .d 0 a.undefBit.1 a.flags} base 109
  have ea : step (inst ⟨25, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset,
      Value.trunc, Size.mask, Regs.get, qMask, a, m, atPC, pc, assurePC]
  have eb : step (inst ⟨26, by decide⟩) a = b := by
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
  have er : step (inst ⟨27, by decide⟩) b = finished s ret := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
      Regs.get, Regs.set, Value.writeView, b, a, finished, atPC, Cpu.undefBit, stack, canonicalReturn]
    rfl
  have img' : HasImage base m := keepImage base s.regs.rdx s.regs.rax s.mem img apart
  refine ⟨join (atSite base s a ⟨25, by decide⟩ img live pc ea ?_)
    (join (atSite base a b ⟨26, by decide⟩ img' live rfl eb rfl)
      (atSite base b _ ⟨27, by decide⟩ img' live rfl er rfl)), ?_⟩
  · simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, writeAt, event]
  · refine ⟨?_, rfl, rfl, rfl⟩
    intro r a b c d
    cases r <;> first | rfl | contradiction

/- The following memory round-trip proof is adapted from x86lean X86/Effects.lean
at pinned x86lean commit 2a32a6e; its original author credits vir's
VIRBridge/Mem.lean (Apache-2.0). -/

/-- A store of `n` bytes at `a` leaves every byte outside its span as it was. -/
theorem roundtrip_writeN_frame (m : Mem) (a b v : BitVec 64) : ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) →
    (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [roundtrip_writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

/-- Inside its span (`n ≤ 8`), a store of `n` bytes reads back byte `k` of the value at `a + k`. -/
theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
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
theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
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
theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]


open Quic.Put24.Contract (Load)

theorem observePC (i : Instr) (s : Cpu) : (observe i s).pc = s.rip := by
  unfold observe
  split <;> rfl

theorem uniqueReturn {base ret : Address} {s t u : Cpu} {events other : List Access}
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

theorem readPack (m : Mem) (a : Address) (n : Nat) :
    m.readN a n = pack (slice m.read a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have byte : (UInt8.ofNat (m.read a).toNat).toBitVec = m.read a := by
      change BitVec.ofNat 8 (m.read a).toNat = m.read a
      simp
    simp [Mem.readN, slice, pack, ih, byte, BitVec.zeroExtend]

theorem truncRead (m : Mem) (a : Address) (sz : Size) :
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

theorem branch_q (a b : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Cc.eval, qMask]
  bv_omega

theorem branch_w (a b : Word) (f : Flags)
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


theorem branch_d (a b : Word) (f : Flags)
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


theorem branch_b (a b : Word) (f : Flags)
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


def compared (s : Cpu) (sz : Size) (a b : Word) : Cpu :=
  {s with flags := Flags.sub sz a b s.flags}

def zeroed (s : Cpu) : Cpu :=
  {s.undefBit.2 with
    regs := {s.regs with rax := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags}

theorem beginCall (base : Address) (s : Cpu) (hpc : s.rip = base)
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

theorem load_4 (base : Address) (s : Cpu) (pc : s.rip = address base 11)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 11] s
      (atPC {s with regs := {s.regs with r8 := 0xce48862a07061330}} base 21) := by
  apply atSite base s _ ⟨4, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]

theorem load_7 (base : Address) (s : Cpu) (pc : s.rip = address base 26)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 26] s
      (atPC {s with regs := {s.regs with r8 := 0x48862a080601023d}} base 36) := by
  apply atSite base s _ ⟨7, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]

theorem load_10 (base : Address) (s : Cpu) (pc : s.rip = address base 42)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 42] s
      (atPC {s with regs := {s.regs with r8 := 0x42030701033dce}} base 52) := by
  apply atSite base s _ ⟨10, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]

theorem load_19 (base : Address) (s : Cpu) (pc : s.rip = address base 77)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 77] s
      (atPC {s with regs := {s.regs with r8 := 0x370652b03060530}} base 87) := by
  apply atSite base s _ ⟨19, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]

theorem test_2 (base : Address) (s : Cpu) (pc : s.rip = address base 5)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 71) = true) :
    let lhs := s.regs.rcx
    let rhs : Word := 89
    Executes base [event base 5, event base 9] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 71 else 11)) := by
  let lhs := s.regs.rcx
  let rhs : Word := 89
  let a := atPC (compared s .q lhs rhs) base 9
  have ea : step (inst ⟨2, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 9 + 2#64 + 60#64 = address base 71 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨3, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 71 else 11) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 9 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨2, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨3, by decide⟩ img live rfl eb rfl)

theorem test_5 (base : Address) (s : Cpu) (pc : s.rip = address base 21)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    let lhs := s.mem.readSize .q s.regs.rdi
    let rhs : Word := s.regs.r8
    Executes base [readAt base 21 (address s.regs.rdi 0) 8, event base 24] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 26)) := by
  let lhs := s.mem.readSize .q s.regs.rdi
  let rhs : Word := s.regs.r8
  let a := atPC (compared s .q lhs rhs) base 24
  have ea : step (inst ⟨5, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 24 + 2#64 + 78#64 = address base 104 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨6, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 26) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 24 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨5, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨6, by decide⟩ img live rfl eb rfl)

theorem test_8 (base : Address) (s : Cpu) (pc : s.rip = address base 36)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    let lhs := s.mem.readSize .q (address s.regs.rdi 8)
    let rhs : Word := s.regs.r8
    Executes base [readAt base 36 (address s.regs.rdi 8) 8, event base 40] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 42)) := by
  let lhs := s.mem.readSize .q (address s.regs.rdi 8)
  let rhs : Word := s.regs.r8
  let a := atPC (compared s .q lhs rhs) base 40
  have ea : step (inst ⟨8, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 40 + 2#64 + 62#64 = address base 104 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨9, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 42) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 40 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨8, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨9, by decide⟩ img live rfl eb rfl)

theorem test_11 (base : Address) (s : Cpu) (pc : s.rip = address base 52)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    let lhs := s.mem.readSize .q (address s.regs.rdi 16)
    let rhs : Word := s.regs.r8
    Executes base [readAt base 52 (address s.regs.rdi 16) 8, event base 56] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 58)) := by
  let lhs := s.mem.readSize .q (address s.regs.rdi 16)
  let rhs : Word := s.regs.r8
  let a := atPC (compared s .q lhs rhs) base 56
  have ea : step (inst ⟨11, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 56 + 2#64 + 46#64 = address base 104 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨12, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 58) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 56 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨11, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨12, by decide⟩ img live rfl eb rfl)

theorem test_13 (base : Address) (s : Cpu) (pc : s.rip = address base 58)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    let lhs := s.mem.readSize .b (address s.regs.rdi 24)
    let rhs : Word := 0x04
    Executes base [readAt base 58 (address s.regs.rdi 24) 1, event base 62] s
      (atPC (compared s .b lhs rhs) base (if lhs ≠ rhs then 104 else 64)) := by
  let lhs := s.mem.readSize .b (address s.regs.rdi 24)
  let rhs : Word := 0x04
  let a := atPC (compared s .b lhs rhs) base 62
  have low : Value.trunc .b lhs = lhs := truncRead s.mem (address s.regs.rdi 24) .b
  have ea : step (inst ⟨13, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, a, atPC, compared, pc, assurePC, lhs, rhs, address]
    constructor
    · bv_omega
    · rfl
  have dest : address base 62 + 2#64 + 40#64 = address base 104 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨14, by decide⟩) a =
      atPC (compared s .b lhs rhs) base (if lhs ≠ rhs then 104 else 64) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_b lhs rhs s.flags low (by decide)
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 62 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨13, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨14, by decide⟩ img live rfl eb rfl)

theorem test_17 (base : Address) (s : Cpu) (pc : s.rip = address base 71)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    let lhs := s.regs.rcx
    let rhs : Word := 42
    Executes base [event base 71, event base 75] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 77)) := by
  let lhs := s.regs.rcx
  let rhs : Word := 42
  let a := atPC (compared s .q lhs rhs) base 75
  have ea : step (inst ⟨17, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 75 + 2#64 + 27#64 = address base 104 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨18, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 77) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 75 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨17, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨18, by decide⟩ img live rfl eb rfl)

theorem test_20 (base : Address) (s : Cpu) (pc : s.rip = address base 87)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    let lhs := s.mem.readSize .q s.regs.rdi
    let rhs : Word := s.regs.r8
    Executes base [readAt base 87 (address s.regs.rdi 0) 8, event base 90] s
      (atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 92)) := by
  let lhs := s.mem.readSize .q s.regs.rdi
  let rhs : Word := s.regs.r8
  let a := atPC (compared s .q lhs rhs) base 90
  have ea : step (inst ⟨20, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      a, atPC, compared, pc, assurePC, lhs, rhs, address, truncRead, qMask]
    all_goals try simp [Value.trunc, Size.mask]
    all_goals first | rfl | bv_omega | (constructor <;> bv_omega)
  have dest : address base 90 + 2#64 + 12#64 = address base 104 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨21, by decide⟩) a =
      atPC (compared s .q lhs rhs) base (if lhs ≠ rhs then 104 else 92) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_q lhs rhs s.flags
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 90 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨20, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨21, by decide⟩ img live rfl eb rfl)

theorem test_22 (base : Address) (s : Cpu) (pc : s.rip = address base 92)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    let lhs := s.mem.readSize .w (address s.regs.rdi 8)
    let rhs : Word := 0x21
    Executes base [readAt base 92 (address s.regs.rdi 8) 2, event base 97] s
      (atPC (compared s .w lhs rhs) base (if lhs ≠ rhs then 104 else 99)) := by
  let lhs := s.mem.readSize .w (address s.regs.rdi 8)
  let rhs : Word := 0x21
  let a := atPC (compared s .w lhs rhs) base 97
  have low : Value.trunc .w lhs = lhs := truncRead s.mem (address s.regs.rdi 8) .w
  have ea : step (inst ⟨22, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, a, atPC, compared, pc, assurePC, lhs, rhs, address]
    constructor
    · bv_omega
    · rfl
  have dest : address base 97 + 2#64 + 5#64 = address base 104 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨23, by decide⟩) a =
      atPC (compared s .w lhs rhs) base (if lhs ≠ rhs then 104 else 99) := by
    have cond : Cc.ne.eval a.flags = decide (lhs ≠ rhs) := branch_w lhs rhs s.flags low (by decide)
    simp [inst, encodings, step, Cpu.stopped, show a.ms = none from live, Op.lockIllegal,
      show a.rip = address base 97 from rfl, cond, dest]
    by_cases equal : lhs = rhs <;>
      simp [equal, Cpu.setRipChecked, Cpu.setRip, canon, a, atPC, assurePC]
  exact join (atSite base s a ⟨22, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨23, by decide⟩ img live rfl eb rfl)

theorem p256Kind (base : Address) (s : Cpu) (pc : s.rip = address base 64)
    (img : HasImage base s.mem) (live : s.ms = none)
    (canon : canonical (address base 104) = true) :
    Executes base [event base 64, event base 69] s
      (atPC {s with regs := {s.regs with rax := 1}} base 104) := by
  let a := atPC {s with regs := {s.regs with rax := 1}} base 69
  have ea : step (inst ⟨15, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, a, atPC, pc, assurePC]
  have dest : address base 69 + 2#64 + 33#64 = address base 104 := by unfold address; bv_omega
  have eb : step (inst ⟨16, by decide⟩) a =
      atPC {s with regs := {s.regs with rax := 1}} base 104 := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked,
      Cpu.setRip, canon, a, atPC, dest]
  exact join (atSite base s a ⟨15, by decide⟩ img live pc ea
    (by simp [observe, inst, encodings, pc, event]))
    (atSite base a _ ⟨16, by decide⟩ img live rfl eb rfl)

theorem edKind (base : Address) (s : Cpu) (pc : s.rip = address base 99)
    (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 99] s
      (atPC {s with regs := {s.regs with rax := 2}} base 104) := by
  apply atSite base s _ ⟨24, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]

theorem memoryRoute (m : Mem) (p : Address) (n : Nat) :
    route (slice m.read p n) = wordRoute n (m.readSize .q p)
      (m.readSize .q (address p 8)) (m.readSize .q (address p 16)) (m.readSize .b (address p 24))
      (m.readSize .q p) (m.readSize .w (address p 8)) := by
  simpa only [Mem.readSize, Size.bytes, readPack] using slice_route m.read p n

end Quic.CertSpki.X86_64
