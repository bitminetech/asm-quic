import Expected.QuicOnVNX86
import Proofs.QuicOnVNReference

namespace Quic.OnVN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Fits)

private def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

private def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 147 :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j < 147) i

private theorem tableBound (i : Fin encodings.length) :
    offset i + width (offset i) ≤ image.length :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j + width (offset j) ≤ image.length) i

private theorem tableDecoded (i : Fin encodings.length) :
    decoder ((List.range (width (offset i))).map (fun j => image[offset i + j]!)) = some (inst i) :=
  (by decide +kernel : ∀ j : Fin encodings.length,
    decoder ((List.range (width (offset j))).map (fun k => image[offset j + k]!)) = some (inst j)) i

private theorem fetchImage (base : Val) (s : State) (i : Fin encodings.length)
    (img : Image base s) (pc : s.cpu.rip = atOffset base (offset i)) :
    fetch base s.cpu = some (inst i) := by
  have ptr : s.cpu.rip - base = BitVec.ofNat 64 (offset i) := by
    rw [pc]
    unfold atOffset
    bv_omega
  unfold fetch
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := offsetFits i; omega)]
  have same : (List.range (width (offset i))).map
      (fun j => UInt8.ofBitVec (s.cpu.mem.read (atOffset s.cpu.rip j))) =
      (List.range (width (offset i))).map (fun j => image[offset i + j]!) := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    rw [pc]
    have sum : atOffset (atOffset base (offset i)) j = atOffset base (offset i + j) := by
      simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum, (img _ (by omega)).1]
  rw [same]
  exact tableDecoded i


private theorem tableLengths (i : Fin encodings.length) : width (offset i) = (inst i).len :=
  (by decide +kernel : ∀ j : Fin encodings.length, width (offset j) = (inst j).len) i

private theorem executeAt (i : Fin encodings.length) (img : Image base s)
    (pc : s.cpu.rip = atOffset base (offset i)) (away : s.cpu.rip ≠ resume)
    (live : s.cpu.ms = none)
    (executed : X86.step (inst i) s.cpu = u.cpu)
    (perms : {s with cpu := u.cpu} = u)
    (seen : observe (inst i) s.cpu = e)
    (rest : Steps base resume u trace t) : Steps base resume s (e :: trace) t := by
  rw [← seen]
  apply Steps.step away live (fetchImage base s i img pc)
  · intro j hj
    rw [pc, show atOffset (atOffset base (offset i)) j = atOffset base (offset i+j) by
      simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]]
    have := tableBound i
    rw [← tableLengths i] at hj
    exact (img _ (by omega)).2
  · rwa [executed, perms]

private theorem deterministic (a : Steps base resume s xs t) (b : Steps base resume s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | returned _ reached =>
    cases b with
    | returned => exact ⟨rfl, rfl⟩
    | step h => exact (h reached).elim
  | step h _ fetched _ _ ih =>
    cases b with
    | returned _ reached => exact (h reached).elim
    | step _ _ fetched' _ rest =>
      cases Option.some.inj (fetched.symm.trans fetched')
      rcases ih rest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false

private theorem qMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem cmp64 (x y : Val) (f : Flags) :
    (Flags.sub .q x y f).zf = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, qMask]
  bv_omega

private theorem branch (s : Cpu) (len : Nat) (c : Cc) (d : Val)
    (live : s.ms = none) (canon : canonical (atOffset s.rip len + d) = true) :
    X86.step ⟨.jcc c d, len⟩ s =
      {s with rip := if c.eval s.flags then atOffset s.rip len + d else atOffset s.rip len} := by
  cases h : c.eval s.flags <;>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, atOffset,
      Cpu.setRipChecked, Cpu.setRip, h, canon, atOffset] at *

private theorem testCount (s : Cpu) (live : s.ms = none) :
    X86.step (inst ⟨1, by decide⟩) s = {s.undefBit.2 with
      flags := Flags.logic .q s.regs.rdx s.undefBit.1 s.flags
      rip := atOffset s.rip 3} := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, qMask, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, atOffset]

private theorem loadCount (s : Cpu) (live : s.ms = none) :
    X86.step (inst ⟨0, by decide⟩) s =
      {s with
        regs := {s.regs with rdx := s.mem.readSize .q s.regs.rdx}
        rip := atOffset s.rip 3} := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask, Cpu.setRip, atOffset]

private def plain (base : Val) (off len : Nat) : Observation :=
  ⟨⟨.fetch, atOffset base off, len⟩, none, none⟩

private def readAt (base : Val) (off len : Nat) (p : Val) (n : Nat) : Observation :=
  ⟨⟨.fetch, atOffset base off, len⟩, some (p,n), none⟩

private def cleared (base : Val) (s : Cpu) : Cpu :=
  {s.undefBit.2 with
    regs := {s.regs with rax := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags
    rip := atOffset base 146}

private def retired (base resume : Val) (s : Cpu) : Cpu :=
  let u := cleared base s
  {u with
    regs := {u.regs with rsp := atOffset s.regs.rsp 8}
    rip := resume}

theorem returnTail (s : State) (base resume : Val)
    (imageAt : Image base s) (pc : s.cpu.rip = atOffset base 144)
    (live : s.cpu.ms = none) (canon : canonical resume = true)
    (link : s.cpu.mem.readSize .q s.cpu.regs.rsp = resume)
    (away0 : atOffset base 144 ≠ resume) (away1 : atOffset base 146 ≠ resume) :
    Steps base resume s [plain base 144 2, readAt base 146 1 s.cpu.regs.rsp 8]
      {s with cpu := retired base resume s.cpu} ∧
    frame s {s with cpu := retired base resume s.cpu} := by
  let a : State := {s with cpu := cleared base s.cpu}
  let b : State := {s with cpu := retired base resume s.cpu}
  have ea : X86.step (inst ⟨27, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, cleared, pc, atOffset, a, Cpu.undefBit,
      BitVec.add_assoc]
  have eb : X86.step (inst ⟨28, by decide⟩) a.cpu = b.cpu := by
    have al : a.cpu.ms = none := live
    simp [inst, encodings, X86.step, Cpu.stopped, al, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
      Regs.get, Regs.set, Value.writeView, a, b, cleared, retired, Cpu.undefBit, link, canon, atOffset, live]
    try rfl
  have one : Steps base resume a [readAt base 146 1 s.cpu.regs.rsp 8] b :=
    executeAt ⟨28, by decide⟩ imageAt rfl away1 live eb rfl rfl (.returned _ rfl)
  refine ⟨executeAt ⟨27, by decide⟩ imageAt pc (by rwa [pc]) live ea rfl ?_ one, ?_⟩
  · simp [observe, inst, encodings, plain, pc]
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem sumOffset (base : Val) (i j : Nat) :
    atOffset (atOffset base i) j = atOffset base (i+j) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetNat {r : Region} (valid : r.Valid) {i : Nat} (bound : i < r.size) :
    (atOffset r.base i).toNat = r.base.toNat + i := by
  have h : r.base.toNat + r.size ≤ 2^64 := valid
  have lt : r.base.toNat + i < 2^64 := by omega
  simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt lt]

private theorem offsetContains {r : Region} (v : r.Valid) {i : Nat} (bound : i < r.size) :
    r.Contains (atOffset r.base i) := by
  have h := offsetNat v bound
  unfold Region.Contains
  omega

private theorem codeSize (os : OS) : codeLength os.profile = image.length := by
  cases os <;> decide +kernel

private theorem codeAway {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (h : Loaded os l s) (i : Nat) (hi : i < image.length) :
    atOffset l.actualEntry i ≠ returnAddress l := by
  let k := key l s
  have valid : (code os.profile k).Valid := h.geometry.valid _
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have inCode : (code os.profile k).Contains (atOffset l.actualEntry i) := by
    apply offsetContains valid
    change i < codeLength os.profile
    rwa [codeSize]
  intro equal
  apply h.geometry.resume
  change (code os.profile k).Contains (returnAddress l)
  rwa [← equal]

theorem stableByte (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i, i < n → q ≠ atOffset p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [atOffset] using apart 0 (by omega)
    · intro i hi
      have addr : atOffset (p + 1) i = atOffset p (i+1) := by
        simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [addr]
      exact apart (i+1) (by omega)

private theorem storeDisjoint {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (h : Loaded os l s) (off : Nat) (bound : off + 8 ≤ connectionSize)
    (r : Region) (hr : r ∈ sharedLoans os.profile (key l s)) :
    ∀ i < 8, ∀ j < r.size, atOffset r.base j ≠ atOffset (atOffset s.cpu.regs.rsi off) i := by
  intro i hi j hj equal
  let k := key l s
  have vc : (conn k).Valid := h.geometry.valid _ List.mem_cons_self
  have vr : r.Valid := h.geometry.valid _ (List.mem_cons_of_mem _ hr)
  have c : (conn k).Contains (atOffset (atOffset s.cpu.regs.rsi off) i) := by
    rw [sumOffset]
    exact offsetContains vc (show off+i < connectionSize by omega)
  exact h.geometry.separate r hr _ c (equal ▸ offsetContains vr hj)

theorem wordStoreKeepsCodeAndReturn {os : OS} {l : Quic.Put24.Contract.Load os.profile}
    {s current : State} (h : Loaded os l s) (img : Image l.actualEntry current)
    (stackLink : current.cpu.mem.readSize .q s.cpu.regs.rsp = returnAddress l)
    (off : Nat) (hOff : off + 8 ≤ connectionSize) (value : Val) :
    let mem := current.cpu.mem.writeSize .q (atOffset s.cpu.regs.rsi off) value
    Image l.actualEntry {current with cpu := {current.cpu with mem := mem}} ∧
      mem.readSize .q s.cpu.regs.rsp = returnAddress l := by
  let k := key l s
  let p := atOffset s.cpu.regs.rsi off
  constructor
  · intro j hj
    obtain ⟨b, exec⟩ := img j hj
    refine ⟨?_, exec⟩
    change (current.cpu.mem.writeN p value 8).read (atOffset l.actualEntry j) = image[j]!.toBitVec
    rw [stableByte, b]
    intro i hi
    have he : j < (code os.profile k).size := by
      change j < codeLength os.profile
      rwa [codeSize]
    exact storeDisjoint h off hOff (code os.profile k) List.mem_cons_self i hi j he
  · rw [← stackLink]
    apply Mem.readN_congr
    intro j hj
    apply stableByte
    intro i hi
    have he : j < (stack os.profile k).size := by cases os <;> exact hj
    exact storeDisjoint h off hOff (stack os.profile k) (by dsimp [sharedLoans, k]; simp) i hi j he

theorem readVersion (m : Mem) (a : Val) :
    m.readSize .d a =
      (m.read (a + 3#64) ++ m.read (a + 2#64) ++ m.read (a + 1#64) ++ m.read a).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Mem.readSize, Mem.readN, Size.bytes, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_zero, Bool.false_or, BitVec.add_assoc]
  simp (config := {decide := true}) only [BitVec.reduceAdd, Bool.and_false, Bool.false_or]
  have h64a : i - 8 < 64 := by omega
  have h64b : i - 16 < 64 := by omega
  have h64c : i - 24 < 64 := by omega
  have d1 : i - 8 < 8 ↔ i < 16 := by omega
  have d2 : i - 16 < 8 ↔ i < 24 := by omega
  have d3 : i - 24 < 8 ↔ i < 32 := by omega
  simp only [Nat.sub_sub, Nat.reduceAdd, h64a, h64b, h64c, hi, decide_true,
    Bool.true_and, d1, d2, d3]
  have outside (b : BitVec 8) (j : Nat) (h : ¬ j < 8) : b.getLsbD j = false := by
    rw [BitVec.getLsbD_eq_getElem?_getD, getElem?_neg b j h]
    rfl
  by_cases h0 : i < 8 <;> by_cases h1 : i < 16 <;> by_cases h2 : i < 24 <;>
    by_cases h3 : i < 32 <;> first | omega |
      simp (disch := omega) [h0, h1, h2, h3, outside]

private def withIP (s : State) (base : Val) (i : Nat) : State :=
  {s with cpu := {s.cpu with rip := atOffset base i}}

private def extentLoaded (s : State) (base : Val) : State :=
  withIP {s with cpu := {s.cpu with regs := {s.cpu.regs with rdx := s.cpu.mem.readSize .q s.cpu.regs.rdx}}}
    base 3

private def testFlags (s : State) (base : Val) (next : Nat) (sz : Size) (v : Val) : State :=
  withIP {s with cpu := {s.cpu.undefBit.2 with flags := Flags.logic sz v s.cpu.undefBit.1 s.cpu.flags}}
    base next

private theorem logicZero (v : Val) (b : Bool) (f : Flags) :
    (Flags.logic .q v b f).zf = (v == 0) := by
  simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, qMask]

theorem loadExtentAndBranch {os : OS} {l : Quic.Put24.Contract.Load os.profile}
    {s t : State} (entry : Loaded os l s) (trace : List Observation)
    (rest : Steps l.actualEntry (returnAddress l)
      (let base := l.actualEntry
       let a := extentLoaded s base
       let b := testFlags a base 6 .q a.cpu.regs.rdx
       withIP b base (if a.cpu.regs.rdx = 0 then 144 else 12)) trace t) :
    Steps l.actualEntry (returnAddress l) s
      ([readAt l.actualEntry 0 3 s.cpu.regs.rdx 8, plain l.actualEntry 3 3, plain l.actualEntry 6 6] ++ trace) t := by
  let base := l.actualEntry
  let a := extentLoaded s base
  let b := testFlags a base 6 .q a.cpu.regs.rdx
  let c := withIP b base (if a.cpu.regs.rdx = 0 then 144 else 12)
  have orig : s.cpu.rip = atOffset base 0 := by simpa [base, atOffset] using entry.pc
  have e0 : X86.step (inst ⟨0, by decide⟩) s.cpu = a.cpu := by
    rw [loadCount _ entry.live, orig, sumOffset]
    rfl
  have e1 : X86.step (inst ⟨1, by decide⟩) a.cpu = b.cpu := by
    rw [testCount _ (show a.cpu.ms = none from entry.live)]
    have ea : a.cpu.rip = atOffset base 3 := rfl
    rw [ea, sumOffset]
    rfl
  have dest : atOffset b.cpu.rip 6 + (132 : Val) = atOffset base 144 := by
    change (base + 6#64) + 6#64 + 132#64 = base + 144#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have conditional : Cc.e.eval b.cpu.flags = (a.cpu.regs.rdx == 0) :=
    logicZero _ _ _
  have e2 : X86.step (inst ⟨2, by decide⟩) b.cpu = c.cpu := by
    change X86.step ⟨.jcc .e 132, 6⟩ b.cpu = c.cpu
    rw [branch _ _ _ _ (show b.cpu.ms = none from entry.live)
      (by rw [dest]; exact entry.canonicalCode 144 (by decide +kernel)), dest, conditional]
    have pc : b.cpu.rip = atOffset base 6 := rfl
    rw [pc, sumOffset]
    simp only [c, withIP, beq_iff_eq]
    split <;> rfl
  have h0 : s.cpu.rip ≠ returnAddress l := by rw [orig]; exact codeAway entry 0 (by decide +kernel)
  have h1 : a.cpu.rip ≠ returnAddress l := codeAway entry 3 (by decide +kernel)
  have h2 : b.cpu.rip ≠ returnAddress l := codeAway entry 6 (by decide +kernel)
  refine executeAt ⟨0, by decide⟩ entry.image orig h0 entry.live e0 rfl ?_ ?_
  · simp [observe, inst, encodings, orig, Ea.addr, Ea.offset, Regs.get, readAt, base]
  · exact executeAt ⟨1, by decide⟩ entry.image rfl h1 entry.live e1 rfl rfl
      (executeAt ⟨2, by decide⟩ entry.image rfl h2 entry.live e2 rfl rfl rest)

end Quic.OnVN.X86_64
