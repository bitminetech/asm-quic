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

theorem emptyExtent {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (entry : Loaded os l s) (count : s.cpu.mem.readSize .q s.cpu.regs.rdx = 0) :
    ∃ t, Steps l.actualEntry (returnAddress l) s
      [readAt l.actualEntry 0 3 s.cpu.regs.rdx 8, plain l.actualEntry 3 3, plain l.actualEntry 6 6,
       plain l.actualEntry 144 2, readAt l.actualEntry 146 1 s.cpu.regs.rsp 8] t ∧
      (machine os).returned l s t ∧ (machine os).status t = 0 ∧
      (machine os).initialMemory t = (machine os).expectedMemory l s := by
  let base := l.actualEntry
  let a := extentLoaded s base
  let b := testFlags a base 6 .q a.cpu.regs.rdx
  let c := withIP b base 144
  let t : State := {c with cpu := retired base (returnAddress l) c.cpu}
  have originalCount : a.cpu.regs.rdx = 0 := count
  have loadImage : Image base c := entry.image
  have link : c.cpu.mem.readSize .q c.cpu.regs.rsp = returnAddress l := entry.link
  have bounds : ∀ i < image.length, atOffset base i ≠ returnAddress l := codeAway entry
  obtain ⟨tail, _⟩ := returnTail c base (returnAddress l) loadImage rfl entry.live
    entry.returnCanonical link (bounds 144 (by decide +kernel)) (bounds 146 (by decide +kernel))
  have ret : Steps base (returnAddress l) c
      [plain base 144 2, readAt base 146 1 s.cpu.regs.rsp 8] t := tail
  refine ⟨t, ?_, ⟨rfl, rfl, entry.live, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · apply loadExtentAndBranch entry [plain base 144 2, readAt base 146 1 s.cpu.regs.rsp 8]
    change Steps base (returnAddress l) (withIP b base (if a.cpu.regs.rdx = 0 then 144 else 12)) _ t
    rw [if_pos originalCount]
    exact ret
  · change s.cpu.mem = applyWrites s (referenceWrites
      (wireBytes (UInt8.ofBitVec ∘ s.cpu.mem.read) s.cpu.regs.rdi (s.cpu.mem.readSize .q s.cpu.regs.rdx).toNat)
      (readConnection (s.cpu.mem.readSize .q) s.cpu.regs.rsi))
    rw [count]
    simp [referenceWrites_eq, abandons, properExtent, wireBytes, applyWrites]

private def compareFlags (s : State) (base : Val) (next : Nat) (sz : Size) (a b : Val) : State :=
  withIP {s with cpu := {s.cpu with flags := Flags.sub sz a b s.cpu.flags}} base next

private theorem memCompare64 (s : Cpu) (disp imm : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.mem {base := some .rsi, disp := disp}) (.imm imm), len⟩ s =
      {s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsi + disp)) imm s.flags
        rip := atOffset s.rip len} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, qMask, Regs.get, atOffset]

set_option maxHeartbeats 3000000 in
private theorem gateCompare {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry s t : State}
    (h : Loaded os l entry) (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (load jump : Fin encodings.length) (disp imm delta : Val)
    (hc : inst load = ⟨.bin .cmp .q (.mem {base := some .rsi, disp := disp}) (.imm imm), 5⟩)
    (hj : inst jump = ⟨.jcc .ne delta, 2⟩)
    (consecutive : offset load + 5 = offset jump)
    (target : atOffset (atOffset l.actualEntry (offset jump)) 2 + delta = atOffset l.actualEntry 144)
    (pc : s.cpu.rip = atOffset l.actualEntry (offset load))
    (tr : List Observation)
    (rest : Steps l.actualEntry (returnAddress l)
      (let base := l.actualEntry
       let word := s.cpu.mem.readSize .q (s.cpu.regs.rsi + disp)
       let compared := compareFlags s base (offset jump) .q word imm
       withIP compared base (if word = imm then offset jump+2 else 144)) tr t) :
    Steps l.actualEntry (returnAddress l) s
      (readAt l.actualEntry (offset load) 5 (s.cpu.regs.rsi + disp) 8 ::
       plain l.actualEntry (offset jump) 2 :: tr) t := by
  let base := l.actualEntry
  let word := s.cpu.mem.readSize .q (s.cpu.regs.rsi + disp)
  let a := compareFlags s base (offset jump) .q word imm
  let b := withIP a base (if word = imm then offset jump+2 else 144)
  have cmp : X86.step (inst load) s.cpu = a.cpu := by
    rw [hc, memCompare64 _ _ _ _ live, pc, sumOffset, consecutive]
    rfl
  have pcA : a.cpu.rip = atOffset base (offset jump) := rfl
  have canonA : canonical (atOffset a.cpu.rip 2 + delta) = true := by
    rw [pcA, target]
    exact h.canonicalCode 144 (by decide +kernel)
  have jmp : X86.step (inst jump) a.cpu = b.cpu := by
    have al : a.cpu.ms = none := live
    have bf : Cc.ne.eval a.cpu.flags = (!(word == imm)) := by
      change (!((Flags.sub .q word imm s.cpu.flags).zf)) = (!(word == imm))
      rw [cmp64]
    rw [hj, branch a.cpu 2 .ne delta al canonA, pcA, target, sumOffset, bf]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, b, withIP]
    by_cases eq : word = imm <;> simp [eq, base]
  have hl : offset load < image.length := offsetFits _
  have hj' : offset jump < image.length := offsetFits _
  have awayL : s.cpu.rip ≠ returnAddress l := by rw [pc]; exact codeAway h _ hl
  refine executeAt load img pc awayL live cmp rfl ?_ ?_
  · simp [hc, observe, readAt, Ea.addr, Ea.offset, Regs.get, pc]
  · refine executeAt jump img rfl (codeAway h _ hj') live jmp rfl ?_ rest
    simp [hj, observe, plain, a, compareFlags, withIP, base]

private def writeAt (base : Val) (off len : Nat) (a : Val) (width : Nat) : Observation :=
  ⟨⟨.fetch, atOffset base off, len⟩, none, some (a,width)⟩

private def stored (s : State) (base : Val) (next off : Nat) (v : Val) : State :=
  let a := atOffset s.cpu.regs.rsi off
  withIP {s with cpu := {s.cpu with mem := s.cpu.mem.writeSize .q a v}} base next

private theorem storeImm (s : Cpu) (disp val : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.mov .q (.mem {base := some .rsi, disp := disp}) (.imm val), len⟩ s =
      {s with
        mem := s.mem.writeSize .q (s.regs.rsi + disp) val
        rip := atOffset s.rip len} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, qMask, Regs.get, atOffset]

private theorem storeRCX (s : Cpu) (disp : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.mov .q (.mem {base := some .rsi, disp := disp}) (.reg .rcx), len⟩ s =
      {s with
        mem := s.mem.writeSize .q (s.regs.rsi + disp) s.regs.rcx
        rip := atOffset s.rip len} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Cpu.getReg, Value.trunc, Size.mask, qMask, Regs.get, atOffset]

private theorem emitStore {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry s t : State}
    (h : Loaded os l entry) (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (i : Fin encodings.length) (off len : Nat) (v : Val)
    (instruction : (inst i = ⟨.mov .q (.mem {base := some .rsi, disp := BitVec.ofNat 64 off}) (.imm v), len⟩) ∨
      ((inst i = ⟨.mov .q (.mem {base := some .rsi, disp := BitVec.ofNat 64 off}) (.reg .rcx), len⟩) ∧
       v = s.cpu.regs.rcx))
    (pc : s.cpu.rip = atOffset l.actualEntry (offset i)) (ev : List Observation)
    (rest : Steps l.actualEntry (returnAddress l)
      (stored s l.actualEntry (offset i + len) off v) ev t) :
    Steps l.actualEntry (returnAddress l) s
      (writeAt l.actualEntry (offset i) len (atOffset s.cpu.regs.rsi off) 8 :: ev) t := by
  let a := stored s l.actualEntry (offset i + len) off v
  have e : X86.step (inst i) s.cpu = a.cpu := by
    rcases instruction with imm | ⟨r, value⟩
    · rw [imm, storeImm _ _ _ _ live, pc, sumOffset]
      rfl
    · rw [r, storeRCX _ _ _ live, pc, sumOffset]
      simp [a, stored, withIP, atOffset, value]
  have notReturn : s.cpu.rip ≠ returnAddress l := by rw [pc]; exact codeAway h _ (offsetFits i)
  refine executeAt i img pc notReturn live e rfl ?_ rest
  rcases instruction with imm | ⟨r, _⟩
  · simp [imm, observe, pc, writeAt, Ea.addr, Ea.offset, Regs.get, atOffset]
  · simp [r, observe, pc, writeAt, Ea.addr, Ea.offset, Regs.get, atOffset]

private structure ImmStore where
  loc : Fin encodings.length
  off : Nat
  width : Nat
  value : Val

private def stores : List ImmStore :=
  [⟨⟨20, by decide⟩, stateOffset, 8, 4⟩, ⟨⟨21, by decide⟩, errorOffset, 8, 0⟩, ⟨⟨22, by decide⟩, reasonOffset, 8, 7⟩,
   ⟨⟨23, by decide⟩, ptoOffset, 11, 0⟩, ⟨⟨24, by decide⟩, lossOffset, 11, -1⟩, ⟨⟨25, by decide⟩, closeOffset, 11, 0⟩, ⟨⟨26, by decide⟩, pingOffset, 11, -1⟩]

private def storePlan (base pointer : Val) (rows : List ImmStore) : List Observation :=
  rows.map fun r => writeAt base (offset r.loc) r.width (atOffset pointer r.off) 8

private def afterStores (base : Val) (s : State) (rows : List ImmStore) : State :=
  rows.foldl (fun st row => stored st base (offset row.loc + row.width) row.off row.value) s

private def beginsAt : List ImmStore → Nat
  | [] => 144
  | row :: _ => offset row.loc

private def contiguous : List ImmStore → Prop
  | [] => True
  | row :: tail => offset row.loc + row.width = beginsAt tail ∧ contiguous tail

private theorem storesContiguous : contiguous stores := by simp [contiguous, beginsAt, stores, offset, offsets]

private theorem goodStore (row : ImmStore) (h : row ∈ stores) :
    row.off + 8 ≤ connectionSize ∧
    inst row.loc = ⟨.mov .q (.mem {base := some .rsi, disp := BitVec.ofNat 64 row.off})
      (.imm row.value), row.width⟩ := by
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem runStores {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (entry : Loaded os l s) (rows : List ImmStore) (valid : ∀ row ∈ rows, row ∈ stores)
    (cont : contiguous rows) (current : State) (pc : current.cpu.rip = atOffset l.actualEntry (beginsAt rows))
    (img : Image l.actualEntry current) (live : current.cpu.ms = none)
    (connReg : current.cpu.regs.rsi = s.cpu.regs.rsi) (stackReg : current.cpu.regs.rsp = s.cpu.regs.rsp)
    (link : current.cpu.mem.readSize .q s.cpu.regs.rsp = returnAddress l) :
    ∃ t,
      Steps l.actualEntry (returnAddress l) current
        (storePlan l.actualEntry s.cpu.regs.rsi rows ++
          [plain l.actualEntry 144 2, readAt l.actualEntry 146 1 s.cpu.regs.rsp 8]) t ∧
      t = {current with cpu := retired l.actualEntry (returnAddress l) (afterStores l.actualEntry current rows).cpu} := by
  induction rows generalizing current with
  | nil =>
    change current.cpu.rip = atOffset l.actualEntry 144 at pc
    rw [← stackReg] at link
    obtain ⟨run, _⟩ := returnTail current l.actualEntry (returnAddress l) img pc live
      entry.returnCanonical link (codeAway entry 144 (by decide +kernel)) (codeAway entry 146 (by decide +kernel))
    exact ⟨_, by simpa only [storePlan, List.map_nil, List.nil_append, stackReg] using run, rfl⟩
  | cons r rest ih =>
    obtain ⟨size, decoded⟩ := goodStore r (valid r List.mem_cons_self)
    have eqPC : (stored current l.actualEntry (offset r.loc + r.width) r.off r.value).cpu.rip =
        atOffset l.actualEntry (beginsAt rest) := by
      change atOffset l.actualEntry (offset r.loc + r.width) = _
      rw [cont.1]
    obtain ⟨img', link'⟩ := wordStoreKeepsCodeAndReturn entry img link r.off size r.value
    have img'' : Image l.actualEntry
        (stored current l.actualEntry (offset r.loc + r.width) r.off r.value) := by
      intro j hj
      simpa only [stored, withIP, connReg] using img' j hj
    have link'' : (stored current l.actualEntry (offset r.loc + r.width) r.off r.value).cpu.mem.readSize .q
        s.cpu.regs.rsp = returnAddress l := by
      simpa only [stored, withIP, connReg] using link'
    obtain ⟨t, tr, endAt⟩ := ih (fun row mem => valid row (List.mem_cons_of_mem _ mem)) cont.2
      _ eqPC img'' live connReg stackReg link''
    refine ⟨t, ?_, endAt⟩
    rw [show storePlan l.actualEntry s.cpu.regs.rsi (r :: rest) ++
        [plain l.actualEntry 144 2, readAt l.actualEntry 146 1 s.cpu.regs.rsp 8] =
        writeAt l.actualEntry (offset r.loc) r.width (atOffset current.cpu.regs.rsi r.off) 8 ::
          (storePlan l.actualEntry s.cpu.regs.rsi rest ++
            [plain l.actualEntry 144 2, readAt l.actualEntry 146 1 s.cpu.regs.rsp 8]) by
          simp [storePlan, connReg]]
    exact emitStore entry img live r.loc r.off r.width r.value (.inl decoded) pc _ tr

private def logicRCX (s : State) (base : Val) (next : Nat) (v : Val) : State :=
  let t := testFlags s base next .q v
  {t with cpu := {t.cpu with regs := {t.cpu.regs with rcx := v}}}

private def stoppedFields (f : Val) : List (Nat × Word) :=
  (flagsOffset, (f ||| 4) &&& ~~~512) :: stores.map (fun r => (r.off, r.value))

private def commitTrace (base ptr rsp : Val) : List Observation :=
  [plain base 61 4, plain base 65 7, writeAt base 72 4 (atOffset ptr flagsOffset) 8] ++
  storePlan base ptr stores ++ [plain base 144 2, readAt base 146 1 rsp 8]

set_option maxHeartbeats 2500000 in
private theorem commitTerminal {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry s : State}
    (h : Loaded os l entry) (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (pc : s.cpu.rip = atOffset l.actualEntry 61)
    (connReg : s.cpu.regs.rsi = entry.cpu.regs.rsi) (stackReg : s.cpu.regs.rsp = entry.cpu.regs.rsp)
    (link : s.cpu.mem.readSize .q entry.cpu.regs.rsp = returnAddress l) :
    ∃ t,
      Steps l.actualEntry (returnAddress l) s
        (commitTrace l.actualEntry entry.cpu.regs.rsi entry.cpu.regs.rsp) t ∧
      t.cpu.mem = applyWrites s (stoppedFields s.cpu.regs.rcx) ∧
      t.cpu.rip = returnAddress l ∧ t.cpu.regs.rsp = atOffset s.cpu.regs.rsp 8 ∧
      t.cpu.regs.rax = 0 ∧ t.cpu.ms = none ∧ frame s t := by
  let base := l.actualEntry
  let a := logicRCX s base 65 (s.cpu.regs.rcx ||| 4)
  let mask : Val := ~~~512
  let b := logicRCX a base 72 (a.cpu.regs.rcx &&& mask)
  let c := stored b base 76 flagsOffset b.cpu.regs.rcx
  have e0 : X86.step (inst ⟨17, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Size.mask, qMask, Value.writeView, logicRCX, a, withIP, testFlags,
      pc, atOffset, BitVec.add_assoc, base]
  have e1 : X86.step (inst ⟨18, by decide⟩) a.cpu = b.cpu := by
    have ml : a.cpu.ms = none := live
    simp [inst, encodings, X86.step, Cpu.stopped, ml, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Size.mask, qMask, Value.writeView, logicRCX, a, b, mask, withIP,
      testFlags, atOffset, BitVec.add_assoc]
  obtain ⟨img', link'⟩ := wordStoreKeepsCodeAndReturn h (show Image base b from img) link flagsOffset
    (by decide +kernel) b.cpu.regs.rcx
  have ci : Image base c := by
    intro j hj
    simpa only [c, b, a, logicRCX, testFlags, stored, withIP, Cpu.undefBit, connReg] using img' j hj
  have cl : c.cpu.mem.readSize .q entry.cpu.regs.rsp = returnAddress l := by
    simpa only [c, b, a, logicRCX, testFlags, stored, withIP, Cpu.undefBit, connReg] using link'
  obtain ⟨t, run, final⟩ := runStores h stores (fun _ h => h) storesContiguous c rfl ci live connReg stackReg cl
  have run' : Steps base (returnAddress l) b
      (writeAt base 72 4 (atOffset entry.cpu.regs.rsi flagsOffset) 8 ::
       (storePlan base entry.cpu.regs.rsi stores ++ [plain base 144 2, readAt base 146 1 entry.cpu.regs.rsp 8])) t := by
    have move := emitStore h (show Image base b from img) (show b.cpu.ms = none from live) ⟨19, by decide⟩
      flagsOffset 4 b.cpu.regs.rcx (.inr ⟨rfl, rfl⟩) rfl _ run
    simpa only [show b.cpu.regs.rsi = entry.cpu.regs.rsi from connReg] using move
  refine ⟨t, ?_, ?_⟩
  · unfold commitTrace
    have away : ∀ i < image.length, atOffset base i ≠ returnAddress l := codeAway h
    have ps : s.cpu.rip ≠ returnAddress l := by rw [pc]; exact away 61 (by decide +kernel)
    refine executeAt ⟨17, by decide⟩ img pc ps live e0 rfl ?_ ?_
    · simp [observe, inst, encodings, plain, pc, base]
    · exact executeAt ⟨18, by decide⟩ (show Image base a from img) rfl
        (away 65 (by decide +kernel)) live e1 rfl rfl run'
  · rw [final]
    exact ⟨rfl, rfl, rfl, rfl, live, rfl, rfl, rfl, rfl, rfl⟩

private theorem lowWidth (x : Val) (n : Nat) (_hn : n ≤ 64) :
    x &&& (BitVec.allOnes n).zeroExtend 64 = (x.setWidth n).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, Bool.and_comm]

private theorem low32 (x : Val) : x &&& 4294967295#64 = (x.setWidth 32).zeroExtend 64 :=
  lowWidth x 32 (by decide)

private theorem subLow32 (x y : BitVec 32) :
    (x.zeroExtend 64 - y.zeroExtend 64).setWidth 32 = x - y := by
  apply BitVec.eq_of_toNat_eq
  have xBound := x.isLt
  have yBound := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega

private theorem equalConcat {n m : Nat} {a b : BitVec n} {c d : BitVec m}
    (h : a ++ c = b ++ d) : a = b ∧ c = d := by
  constructor
  · simpa only [BitVec.extractLsb'_append_eq_left] using
      congrArg (fun v : BitVec (n + m) => v.extractLsb' m n) h
  · simpa only [BitVec.extractLsb'_append_eq_right] using
      congrArg (fun v : BitVec (n + m) => v.extractLsb' 0 m) h

private def matchesVersion (m : Mem) (a : Val) : Bool :=
  versionOne (UInt8.ofBitVec (m.read a)) (UInt8.ofBitVec (m.read (a+1)))
    (UInt8.ofBitVec (m.read (a+2))) (UInt8.ofBitVec (m.read (a+3)))

private theorem compareVersion (m : Mem) (a : Val) (f : Flags) :
    (Flags.sub .d (m.readSize .d a) 0x1000000 f).zf = matchesVersion m a := by
  let value := m.read (a+3) ++ m.read (a+2) ++ m.read (a+1) ++ m.read a
  have exactValue : m.readSize .d a = value.zeroExtend 64 := readVersion m a
  have trunc : (value.zeroExtend 64 &&& 4294967295#64) = value.zeroExtend 64 := by
    rw [low32]
    simp [BitVec.setWidth_setWidth_of_le]
  rw [exactValue]
  simp only [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
    BitVec.and_assoc, BitVec.and_self, trunc]
  change (((value.zeroExtend 64 - (0x1000000#32).zeroExtend 64) &&& 4294967295#64) == 0) = _
  rw [low32, subLow32]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, matchesVersion, versionOne, Bool.and_eq_true]
  have inv (x : BitVec 32) : x.zeroExtend 64 = (0 : Val) ↔ x = (0 : BitVec 32) := by
    constructor
    · intro eq
      have z := congrArg (fun b : Val => b.setWidth 32) eq
      simpa [BitVec.setWidth_setWidth_of_le] using z
    · rintro rfl
      rfl
  rw [inv, show (value - 0x1000000#32 = 0) ↔ value = 0x1000000#32 by bv_omega]
  have inj (x y : BitVec 8) : UInt8.ofBitVec x = UInt8.ofBitVec y ↔ x = y :=
    ⟨fun h => congrArg UInt8.toBitVec h, fun h => congrArg UInt8.ofBitVec h⟩
  change value = 1#8 ++ 0#8 ++ 0#8 ++ 0#8 ↔
    ((UInt8.ofBitVec (m.read a) = UInt8.ofBitVec 0#8 ∧
      UInt8.ofBitVec (m.read (a+1)) = UInt8.ofBitVec 0#8) ∧
      UInt8.ofBitVec (m.read (a+2)) = UInt8.ofBitVec 0#8) ∧
      UInt8.ofBitVec (m.read (a+3)) = UInt8.ofBitVec 1#8
  simp only [inj]
  constructor
  · intro h
    obtain ⟨h, h0⟩ := equalConcat h
    obtain ⟨h, h1⟩ := equalConcat h
    obtain ⟨h3, h2⟩ := equalConcat h
    exact ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
    unfold value
    rw [h0,h1,h2,h3]

private def versionChecked (s : State) (base : Val) : State :=
  let a := s.cpu.regs.rdi
  let checked := compareFlags s base 49 .d (s.cpu.mem.readSize .d a) 0x1000000
  withIP checked base (if matchesVersion s.cpu.mem a then 144 else 51)

private theorem scanHead {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry s t : State}
    (h : Loaded os l entry) (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (pc : s.cpu.rip = atOffset l.actualEntry 43)
    (tr : List Observation) (rest : Steps l.actualEntry (returnAddress l) (versionChecked s l.actualEntry) tr t) :
    Steps l.actualEntry (returnAddress l) s
      (readAt l.actualEntry 43 6 s.cpu.regs.rdi 4 :: plain l.actualEntry 49 2 :: tr) t := by
  let base := l.actualEntry
  let ptr := s.cpu.regs.rdi
  let a := compareFlags s base 49 .d (s.cpu.mem.readSize .d ptr) 0x1000000
  have e0 : X86.step (inst ⟨12, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Value.trunc, Size.mask, Regs.get, atOffset, pc, BitVec.add_assoc, compareFlags, withIP, ptr, a, base]
  have target : atOffset a.cpu.rip 2 + (93 : Val) = atOffset base 144 := by
    change base + 49#64 + 2#64 + 93#64 = base + 144#64
    simp [BitVec.add_assoc]
  have e1 : X86.step (inst ⟨13, by decide⟩) a.cpu = (versionChecked s base).cpu := by
    have big : canonical (atOffset a.cpu.rip 2 + (93 : Val)) = true := by
      rw [target]
      exact h.canonicalCode 144 (by decide +kernel)
    have flag : Cc.e.eval a.cpu.flags = matchesVersion s.cpu.mem ptr := compareVersion _ _ _
    change X86.step ⟨.jcc .e 93, 2⟩ a.cpu = _
    rw [branch a.cpu 2 .e 93 live big, target, flag]
    have here : a.cpu.rip = atOffset base 49 := rfl
    rw [here, sumOffset]
    simp only [versionChecked, ptr, withIP, base]
    split <;> rfl
  have away : ∀ i < image.length, atOffset base i ≠ returnAddress l := codeAway h
  have ps : s.cpu.rip ≠ returnAddress l := by rw [pc]; exact away 43 (by decide +kernel)
  refine executeAt ⟨12, by decide⟩ img pc ps live e0 rfl ?_ ?_
  · simp [observe, inst, encodings, readAt, pc, Ea.addr, Ea.offset, Regs.get]
  · exact executeAt ⟨13, by decide⟩ (show Image base a from img) rfl (away 49 (by decide +kernel))
      live e1 rfl rfl rest

private def pointerNext (s : State) (base : Val) : State :=
  let a := s.cpu.regs.rdi
  let b := s.cpu.regs.rdx
  let f0 := Flags.add .q a 4 s.cpu.flags
  let f1 := Flags.sub .q b 4 f0
  withIP {s with cpu := {s.cpu with regs := {s.cpu.regs with rdi := a+4, rdx := b-4}, flags := f1}}
    base (if b = 4 then 61 else 43)

private theorem scanAdvance {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry s t : State}
    (h : Loaded os l entry) (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (pc : s.cpu.rip = atOffset l.actualEntry 51)
    (tr : List Observation) (rest : Steps l.actualEntry (returnAddress l) (pointerNext s l.actualEntry) tr t) :
    Steps l.actualEntry (returnAddress l) s
      (plain l.actualEntry 51 4 :: plain l.actualEntry 55 4 :: plain l.actualEntry 59 2 :: tr) t := by
  let base := l.actualEntry
  let p := s.cpu.regs.rdi
  let n := s.cpu.regs.rdx
  let a := withIP {s with cpu := {s.cpu with
    flags := Flags.add .q p 4 s.cpu.flags
    regs := {s.cpu.regs with rdi := p + 4}}} base 55
  let b := withIP {a with cpu := {a.cpu with
    flags := Flags.sub .q n 4 a.cpu.flags
    regs := {a.cpu.regs with rdx := n - 4}}} base 59
  have e0 : X86.step (inst ⟨14, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Size.mask, qMask, Value.writeView, Flags.addResult,
      a, pc, withIP, atOffset, BitVec.add_assoc, p, base]
  have e1 : X86.step (inst ⟨15, by decide⟩) a.cpu = b.cpu := by
    have ar : a.cpu.rip = atOffset base 55 := rfl
    have ap : a.cpu.regs.rdx = n := rfl
    have al : a.cpu.ms = none := live
    simp [inst, encodings, X86.step, Cpu.stopped, al, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Size.mask, qMask, Value.writeView, Flags.subResult,
      b, ap, ar, withIP, atOffset, BitVec.add_assoc, n]
  have target : atOffset b.cpu.rip 2 + (-18 : Val) = atOffset base 43 := by
    change base + 59#64 + 2#64 + (-18 : Val) = base + 43#64
    simp [BitVec.add_assoc]
  have e2 : X86.step (inst ⟨16, by decide⟩) b.cpu = (pointerNext s base).cpu := by
    have can : canonical (atOffset b.cpu.rip 2 + (-18 : Val)) = true := by
      rw [target]
      exact h.canonicalCode 43 (by decide +kernel)
    have flag : Cc.ne.eval b.cpu.flags = (!(n == 4)) := by
      change (!((Flags.sub .q n 4 a.cpu.flags).zf)) = _
      rw [cmp64]
    change X86.step ⟨.jcc .ne (-18), 2⟩ b.cpu = _
    rw [branch b.cpu 2 .ne (-18) live can, target, flag]
    have here : b.cpu.rip = atOffset base 59 := rfl
    rw [here, sumOffset]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, pointerNext, withIP, b, a, n, p, base]
    split <;> simp_all
  have away : ∀ i < image.length, atOffset base i ≠ returnAddress l := codeAway h
  have ps : s.cpu.rip ≠ returnAddress l := by rw [pc]; exact away 51 (by decide +kernel)
  refine executeAt ⟨14, by decide⟩ img pc ps live e0 rfl ?_ ?_
  · simp [observe, inst, encodings, plain, pc]
  · exact executeAt ⟨15, by decide⟩ (show Image base a from img) rfl (away 55 (by decide +kernel))
      live e1 rfl rfl (executeAt ⟨16, by decide⟩ (show Image base b from img) rfl
        (away 59 (by decide +kernel)) live e2 rfl rfl rest)

private theorem frameRefl (s : State) : frame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem frameTrans {s t u : State} (a : frame s t) (b : frame t u) : frame s u := by
  refine ⟨?_, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩
  let restore (c : Cpu) : Cpu :=
    let r := { c.regs with
      rax := s.cpu.regs.rax
      rcx := s.cpu.regs.rcx
      rdx := s.cpu.regs.rdx
      rdi := s.cpu.regs.rdi
      rsp := s.cpu.regs.rsp }
    {c with
      regs := r
      rip := s.cpu.rip
      flags := s.cpu.flags
      mem := s.cpu.mem
      oracle := s.cpu.oracle}
  exact (congrArg restore b.1).trans a.1

private def rejected (base rsp : Val) : List Observation :=
  [plain base 144 2, readAt base 146 1 rsp 8]

private def scanSchedule (base ptr : Val) : List UInt8 → List Observation
  | a :: b :: c :: d :: rest =>
    readAt base 43 6 ptr 4 :: plain base 49 2 ::
      if versionOne a b c d then []
      else [plain base 51 4, plain base 55 4, plain base 59 2] ++ scanSchedule base (ptr+4) rest
  | _ => []

private theorem wireLength (read : Word → UInt8) (p : Word) (n : Nat) :
    (wireBytes read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (p+1))

private theorem wireSplit (read : Word → UInt8) (p : Word) (n : Nat) :
    wireBytes read p (n+4) =
      read p :: read (p+1) :: read (p+2) :: read (p+3) :: wireBytes read (p+4) n := by
  simp [wireBytes, BitVec.add_assoc]

private def scanWire (s : State) (n : Nat) : List UInt8 :=
  wireBytes (UInt8.ofBitVec ∘ s.cpu.mem.read) s.cpu.regs.rdi n

private theorem scanWireSplit (s : State) (n : Nat) :
    scanWire s (n+4) =
      UInt8.ofBitVec (s.cpu.mem.read s.cpu.regs.rdi) ::
      UInt8.ofBitVec (s.cpu.mem.read (s.cpu.regs.rdi+1)) ::
      UInt8.ofBitVec (s.cpu.mem.read (s.cpu.regs.rdi+2)) ::
      UInt8.ofBitVec (s.cpu.mem.read (s.cpu.regs.rdi+3)) ::
      wireBytes (UInt8.ofBitVec ∘ s.cpu.mem.read) (s.cpu.regs.rdi+4) n :=
  wireSplit _ _ _

private theorem countWhen {n : Nat} (u : n < 2^64) :
    BitVec.ofNat 64 n = (4 : Val) ↔ n = 4 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt u]
  rfl

private theorem countMinus {n : Nat} (h : 4 ≤ n) (u : n < 2^64) :
    BitVec.ofNat 64 n - (4 : Val) = BitVec.ofNat 64 (n-4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt u]
  change (2^64 - 4 + n) % 2^64 = (n-4) % 2^64
  omega

set_option maxHeartbeats 3000000 in
private theorem scan {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry : State}
    (h : Loaded os l entry) (s : State) (n : Nat)
    (count : s.cpu.regs.rdx = BitVec.ofNat 64 n) (pos : 0 < n) (multiple : n % 4 = 0) (cap : n < 2^64)
    (pc : s.cpu.rip = atOffset l.actualEntry 43)
    (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (connReg : s.cpu.regs.rsi = entry.cpu.regs.rsi) (stackReg : s.cpu.regs.rsp = entry.cpu.regs.rsp)
    (link : s.cpu.mem.readSize .q entry.cpu.regs.rsp = returnAddress l) :
    let input := scanWire s n
    let tr := scanSchedule l.actualEntry s.cpu.regs.rdi input ++
      if containsOne input then rejected l.actualEntry entry.cpu.regs.rsp
      else commitTrace l.actualEntry entry.cpu.regs.rsi entry.cpu.regs.rsp
    ∃ t,
      Steps l.actualEntry (returnAddress l) s tr t ∧
      t.cpu.mem = (if containsOne input then s.cpu.mem else applyWrites s (stoppedFields s.cpu.regs.rcx)) ∧
      t.cpu.rip = returnAddress l ∧ t.cpu.regs.rsp = atOffset s.cpu.regs.rsp 8 ∧
      t.cpu.regs.rax = 0 ∧ t.cpu.ms = none ∧ frame s t := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    dsimp only
    let base := l.actualEntry
    let a := versionChecked s base
    let b := pointerNext a base
    have enough : 4 ≤ n := by omega
    have nStep : n = (n-4)+4 := by omega
    have blocks := scanWireSplit s (n-4)
    rw [← nStep] at blocks
    have cl : a.cpu.ms = none := live
    have ci : Image base a := img
    have cf : frame s a := frameRefl s
    have bf : frame a b := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have bp : b.cpu.regs.rdi = s.cpu.regs.rdi + 4 := rfl
    have bc : b.cpu.regs.rdx = BitVec.ofNat 64 (n-4) := by
      change s.cpu.regs.rdx - 4 = _
      rw [count]
      exact countMinus enough cap
    have advance : n = 4 ↔ a.cpu.regs.rdx = 4 := by
      change n = 4 ↔ s.cpu.regs.rdx = 4
      rw [count, countWhen cap]
    rw [blocks]
    change (∃ t, Steps l.actualEntry (returnAddress l) s
      (scanSchedule base s.cpu.regs.rdi _ ++
        if containsOne _ then rejected base entry.cpu.regs.rsp else commitTrace base entry.cpu.regs.rsi entry.cpu.regs.rsp) t ∧ _)
    have vm : versionOne (UInt8.ofBitVec (s.cpu.mem.read s.cpu.regs.rdi))
        (UInt8.ofBitVec (s.cpu.mem.read (s.cpu.regs.rdi+1)))
        (UInt8.ofBitVec (s.cpu.mem.read (s.cpu.regs.rdi+2)))
        (UInt8.ofBitVec (s.cpu.mem.read (s.cpu.regs.rdi+3))) =
        matchesVersion s.cpu.mem s.cpu.regs.rdi := rfl
    simp only [scanSchedule, containsOne.eq_1, vm, List.cons_append]
    cases hit : matchesVersion s.cpu.mem s.cpu.regs.rdi
    · have no : a.cpu.rip = atOffset base 51 := by
        change atOffset base (if matchesVersion s.cpu.mem s.cpu.regs.rdi then 144 else 51) = _
        rw [hit]; rfl
      by_cases last : n = 4
      · have bpc : b.cpu.rip = atOffset base 61 := by
          change atOffset base (if a.cpu.regs.rdx = 4 then 61 else 43) = _
          rw [if_pos (advance.mp last)]
        obtain ⟨t, run, mem, rip, rsp, status, stopped, af⟩ :=
          commitTerminal h (show Image base b from img) live bpc connReg stackReg link
        have runA := scanAdvance h ci cl no _ run
        have runS := scanHead h img live pc _ runA
        rw [last]
        simp only [Nat.sub_self, wireBytes, containsOne, hit, Bool.false_or, if_false, scanSchedule, List.append_nil]
        refine ⟨t, runS, mem, rip, rsp, status, stopped, frameTrans cf (frameTrans bf af)⟩
      · have bpc : b.cpu.rip = atOffset base 43 := by
          change atOffset base (if a.cpu.regs.rdx = 4 then 61 else 43) = _
          rw [if_neg (fun eq => last (advance.mpr eq))]
        have shorter : 0 < n-4 := by omega
        have good : (n-4)%4 = 0 := by omega
        obtain ⟨t, run, mem, rip, rsp, status, stopped, af⟩ := ih (n-4) (by omega) b bc shorter good
          (by omega) bpc img live connReg stackReg link
        have runA := scanAdvance h ci cl no _ run
        have runS := scanHead h img live pc _ runA
        have tail : scanWire b (n-4) = wireBytes (UInt8.ofBitVec ∘ s.cpu.mem.read) (s.cpu.regs.rdi+4) (n-4) := rfl
        rw [tail] at runS mem
        simp only [hit, Bool.false_or, if_false]
        refine ⟨t, ?_, mem, rip, rsp, status, stopped, frameTrans cf (frameTrans bf af)⟩
        simpa only [hit, Bool.false_or, if_false, bp, List.append_assoc, List.cons_append] using runS
    · have yes : a.cpu.rip = atOffset base 144 := by
        change atOffset base (if matchesVersion s.cpu.mem s.cpu.regs.rdi then 144 else 51) = _
        rw [hit]; rfl
      have actualLink : a.cpu.mem.readSize .q a.cpu.regs.rsp = returnAddress l := by
        change s.cpu.mem.readSize .q s.cpu.regs.rsp = _
        rwa [stackReg]
      obtain ⟨run, af⟩ := returnTail a base (returnAddress l) ci yes cl h.returnCanonical actualLink
        (codeAway h 144 (by decide +kernel)) (codeAway h 146 (by decide +kernel))
      rw [show a.cpu.regs.rsp = entry.cpu.regs.rsp from stackReg] at run
      have ran := scanHead h img live pc _ run
      simp only [hit, Bool.true_or, if_true, List.nil_append]
      exact ⟨{a with cpu := retired base (returnAddress l) a.cpu}, ran, rfl, rfl, rfl, rfl, live, frameTrans cf af⟩

private theorem trimMask (sz : Size) (x m : Val) (fits : m &&& sz.mask = m) :
    Value.trunc sz (Value.trunc sz x &&& Value.trunc sz m) = x &&& m := by
  unfold Value.trunc
  calc
    _ = (x &&& (sz.mask &&& m)) &&& (sz.mask &&& sz.mask) := by ac_rfl
    _ = x &&& m := by rw [BitVec.and_self, BitVec.and_comm sz.mask m, fits, BitVec.and_assoc, fits]

private theorem maskZero (sz : Size) (x m : Val) (b : Bool) (f : Flags) (fits : m &&& sz.mask = m) :
    (Flags.logic sz (x &&& m) b f).zf = ((x &&& m) == 0) := by
  simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, BitVec.and_assoc, fits]

private theorem testMasked (s : Cpu) (sz : Size) (r : GPR) (m : Val) (len : Nat)
    (live : s.ms = none) (fits : m &&& sz.mask = m) :
    X86.step ⟨.bin .test sz (.reg r) (.imm m), len⟩ s = {s.undefBit.2 with
      flags := Flags.logic sz (s.regs.get r &&& m) s.undefBit.1 s.flags
      rip := atOffset s.rip len} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, trimMask, fits, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, atOffset]

set_option maxHeartbeats 2500000 in
private theorem gateMask {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry s t : State}
    (h : Loaded os l entry) (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (test jump : Fin encodings.length) (sz : Size) (r : GPR) (mask delta : Val) (len : Nat)
    (hc : inst test = ⟨.bin .test sz (.reg r) (.imm mask), len⟩)
    (hj : inst jump = ⟨.jcc .ne delta, 2⟩)
    (maskFit : mask &&& sz.mask = mask)
    (consecutive : offset test + len = offset jump)
    (target : atOffset (atOffset l.actualEntry (offset jump)) 2 + delta = atOffset l.actualEntry 144)
    (pc : s.cpu.rip = atOffset l.actualEntry (offset test))
    (tr : List Observation)
    (rest : Steps l.actualEntry (returnAddress l)
      (let base := l.actualEntry
       let v := s.cpu.regs.get r &&& mask
       let tested := testFlags s base (offset jump) sz v
       withIP tested base (if v = 0 then offset jump+2 else 144)) tr t) :
    Steps l.actualEntry (returnAddress l) s
      (plain l.actualEntry (offset test) len :: plain l.actualEntry (offset jump) 2 :: tr) t := by
  let base := l.actualEntry
  let v := s.cpu.regs.get r &&& mask
  let a := testFlags s base (offset jump) sz v
  let b := withIP a base (if v = 0 then offset jump+2 else 144)
  have cmp : X86.step (inst test) s.cpu = a.cpu := by
    rw [hc, testMasked _ _ _ _ _ live maskFit, pc, sumOffset, consecutive]
    rfl
  have pcA : a.cpu.rip = atOffset base (offset jump) := rfl
  have canonA : canonical (atOffset a.cpu.rip 2 + delta) = true := by
    rw [pcA, target]
    exact h.canonicalCode 144 (by decide +kernel)
  have jmp : X86.step (inst jump) a.cpu = b.cpu := by
    have al : a.cpu.ms = none := live
    have bf : Cc.ne.eval a.cpu.flags = (!(v == 0)) := by
      change (!((Flags.logic sz v s.cpu.undefBit.1 s.cpu.flags).zf)) = (!(v == 0))
      rw [maskZero _ _ _ _ _ maskFit]
    rw [hj, branch a.cpu 2 .ne delta al canonA, pcA, target, sumOffset, bf]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, b, withIP]
    by_cases eq : v = 0#64 <;> simp [eq, base]
  have hl : offset test < image.length := offsetFits _
  have hJ : offset jump < image.length := offsetFits _
  have awayL : s.cpu.rip ≠ returnAddress l := by rw [pc]; exact codeAway h _ hl
  refine executeAt test img pc awayL live cmp rfl ?_ ?_
  · simp [hc, observe, plain, pc]
  · refine executeAt jump (show Image base a from img) rfl (codeAway h _ hJ) live jmp rfl ?_ rest
    simp [hj, observe, plain, a, testFlags, withIP, base]

private def flagsLoaded (s : State) (base : Val) : State :=
  let w := s.cpu.mem.readSize .q (atOffset s.cpu.regs.rsi flagsOffset)
  withIP {s with cpu := {s.cpu with regs := {s.cpu.regs with rcx := w}}} base 35

private theorem loadFlags {os : OS} {l : Quic.Put24.Contract.Load os.profile} {entry s t : State}
    (h : Loaded os l entry) (img : Image l.actualEntry s) (live : s.cpu.ms = none)
    (pc : s.cpu.rip = atOffset l.actualEntry 31)
    (tr : List Observation) (rest : Steps l.actualEntry (returnAddress l) (flagsLoaded s l.actualEntry) tr t) :
    Steps l.actualEntry (returnAddress l) s
      (readAt l.actualEntry 31 4 (atOffset s.cpu.regs.rsi flagsOffset) 8 :: tr) t := by
  let a := flagsLoaded s l.actualEntry
  have e : X86.step (inst ⟨9, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.writeView, Size.mask, qMask, Cpu.setRip, flagsLoaded, atOffset,
      withIP, a, pc, BitVec.add_assoc, flagsOffset]
  have away : s.cpu.rip ≠ returnAddress l := by rw [pc]; exact codeAway h 31 (by decide +kernel)
  refine executeAt ⟨9, by decide⟩ img pc away live e rfl ?_ rest
  simp [observe, inst, encodings, readAt, Ea.addr, Ea.offset, Regs.get, pc, atOffset, flagsOffset]

private def preOffset : Nat → Nat
  | 0 => 0
  | 1 => 12
  | 2 => 17
  | 3 => 24
  | 4 => 31
  | _ => 43

private def readWord (s : State) (p : Val) : Val := s.cpu.mem.readSize .q p

private def gateState (s : State) (base : Val) (i : Nat) : State :=
  match i with
  | 0 => let a := extentLoaded s base; testFlags a base 6 .q a.cpu.regs.rdx
  | 1 => testFlags s base 15 .b (s.cpu.regs.rdx &&& 3)
  | 2 => compareFlags s base 22 .q (readWord s (atOffset s.cpu.regs.rsi roleOffset)) 0
  | 3 => compareFlags s base 29 .q (readWord s (atOffset s.cpu.regs.rsi stateOffset)) 1
  | _ => let a := flagsLoaded s base; testFlags a base 41 .d (a.cpu.regs.rcx &&& 6144)

private def preState (s : State) (base : Val) : Nat → State
  | 0 => s
  | i+1 => withIP (gateState (preState s base i) base i) base (preOffset (i+1))

private def preReject (s : State) (base : Val) (i : Nat) : State :=
  withIP (gateState (preState s base i) base i) base 144

private def gateTrace (k : Public) (i : Nat) : List Observation :=
  match i with
  | 0 => [readAt k.entry 0 3 k.extent 8, plain k.entry 3 3, plain k.entry 6 6]
  | 1 => [plain k.entry 12 3, plain k.entry 15 2]
  | 2 => [readAt k.entry 17 5 (atOffset k.conn roleOffset) 8, plain k.entry 22 2]
  | 3 => [readAt k.entry 24 5 (atOffset k.conn stateOffset) 8, plain k.entry 29 2]
  | _ => [readAt k.entry 31 4 (atOffset k.conn flagsOffset) 8, plain k.entry 35 6, plain k.entry 41 2]

private def gateReject (k : Public) (i : Nat) : Prop :=
  match i with
  | 0 => k.bytes.length = 0
  | 1 => k.bytes.length % 4 ≠ 0
  | 2 => k.role ≠ 0
  | 3 => k.state ≠ 1
  | _ => k.gates ≠ 0

private instance (k : Public) (i : Nat) : Decidable (gateReject k i) :=
  match i with
  | 0 => inferInstanceAs (Decidable (k.bytes.length = 0))
  | 1 => inferInstanceAs (Decidable (k.bytes.length % 4 ≠ 0))
  | 2 => inferInstanceAs (Decidable (k.role ≠ 0))
  | 3 => inferInstanceAs (Decidable (k.state ≠ 1))
  | _+4 => inferInstanceAs (Decidable (k.gates ≠ 0))

private theorem low2 (v : Val) :
    v &&& (3 : Val) = 0 ↔ v.toNat % 4 = 0 := by
  have eq : (3 : Val) = (BitVec.allOnes 2).zeroExtend 64 := rfl
  rw [eq, lowWidth v 2 (by decide), ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth]
  have h : v.toNat % 2^2 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt h]
  rfl

private theorem inputLength {os : OS} (l : Quic.Put24.Contract.Load os.profile) (s : State) :
    (key l s).bytes.length = (readWord s s.cpu.regs.rdx).toNat := wireLength _ _ _

private theorem preStateFrame (s : State) (base : Val) (i : Nat) (hi : i ≤ 5) :
    frame s (preState s base i) ∧ (preState s base i).cpu.mem = s.cpu.mem ∧
      (preState s base i).cpu.ms = s.cpu.ms ∧ (preState s base i).cpu.regs.rdi = s.cpu.regs.rdi ∧
      (preState s base i).cpu.regs.rsi = s.cpu.regs.rsi ∧ (preState s base i).cpu.regs.rsp = s.cpu.regs.rsp ∧
      (preState s base i).executable = s.executable := by
  have rows : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨frameRefl s, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rejectStateFrame (s : State) (base : Val) (i : Nat) (hi : i < 5) :
    frame s (preReject s base i) ∧ (preReject s base i).cpu.mem = s.cpu.mem ∧
      (preReject s base i).cpu.ms = s.cpu.ms ∧ (preReject s base i).cpu.regs.rsp = s.cpu.regs.rsp ∧
      (preReject s base i).executable = s.executable := by
  have rows : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨frameRefl s, rfl, rfl, rfl, rfl⟩

private theorem preStatePC {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (h : Loaded os l s) (i : Nat) :
    (preState s l.actualEntry i).cpu.rip = atOffset l.actualEntry (preOffset i) := by
  cases i with
  | zero => simpa [preOffset, preState, atOffset] using h.pc
  | succ => rfl

private theorem preStateImage {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (h : Loaded os l s) (i : Nat) (hi : i ≤ 5) :
    Image l.actualEntry (preState s l.actualEntry i) := by
  obtain ⟨_, memory, _, _, _, _, exec⟩ := preStateFrame s l.actualEntry i hi
  intro j hj
  simpa only [memory, exec] using h.image j hj

private def afterGate {os : OS} (l : Quic.Put24.Contract.Load os.profile) (s : State) (i : Nat) : State :=
  if gateReject (key l s) i then preReject s l.actualEntry i else preState s l.actualEntry (i+1)

set_option maxHeartbeats 4000000 in
private theorem preStep {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s t : State}
    (entry : Loaded os l s) (i : Nat) (hi : i < 5) (tr : List Observation)
    (rest : Steps l.actualEntry (returnAddress l) (afterGate l s i) tr t) :
    Steps l.actualEntry (returnAddress l) (preState s l.actualEntry i)
      (gateTrace (key l s) i ++ tr) t := by
  let base := l.actualEntry
  let p := preState s base i
  have img : Image base p := preStateImage entry i (by omega)
  have live : p.cpu.ms = none := (preStateFrame s base i (by omega)).2.2.1.trans entry.live
  have pc : p.cpu.rip = atOffset base (preOffset i) := preStatePC entry i
  have rows : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl
  · apply loadExtentAndBranch entry tr
    have eq : (key l s).bytes.length = 0 ↔ (extentLoaded s base).cpu.regs.rdx = 0 := by
      rw [inputLength]
      change (readWord s s.cpu.regs.rdx).toNat = 0 ↔ readWord s s.cpu.regs.rdx = 0
      exact (BitVec.toNat_inj : (readWord s s.cpu.regs.rdx).toNat = (0 : Val).toNat ↔ _)
    change Steps base (returnAddress l)
      (withIP (gateState s base 0) base (if (extentLoaded s base).cpu.regs.rdx = 0 then 144 else 12)) tr t
    by_cases bad : (key l s).bytes.length = 0
    · have h := eq.mp bad
      rw [if_pos h]
      change Steps base (returnAddress l) (preReject s base 0) tr t
      simpa only [afterGate, gateReject, if_pos bad] using rest
    · have h : (extentLoaded s base).cpu.regs.rdx ≠ 0 := fun x => bad (eq.mpr x)
      rw [if_neg h]
      change Steps base (returnAddress l) (preState s base 1) tr t
      simpa only [afterGate, gateReject, if_neg bad] using rest
  · refine gateMask entry img live ⟨3, by decide⟩ ⟨4, by decide⟩ .b .rdx 3 127 3 rfl rfl rfl rfl ?_ pc tr ?_
    · simp [offset, offsets, atOffset, BitVec.add_assoc]
    · have eq : (preState s base 1).cpu.regs.rdx &&& (3 : Val) = 0 ↔ (key l s).bytes.length % 4 = 0 := by
        rw [inputLength]
        exact low2 _
      by_cases good : (key l s).bytes.length % 4 = 0
      · have x := eq.mpr good
        change Steps base (returnAddress l)
          (withIP (gateState (preState s base 1) base 1) base
            (if (preState s base 1).cpu.regs.rdx &&& (3 : Val) = 0 then 17 else 144)) tr t
        rw [if_pos x]
        simpa [afterGate, gateReject, good] using rest
      · have x := fun h => good (eq.mp h)
        change Steps base (returnAddress l)
          (withIP (gateState (preState s base 1) base 1) base
            (if (preState s base 1).cpu.regs.rdx &&& (3 : Val) = 0 then 17 else 144)) tr t
        rw [if_neg x]
        simpa only [afterGate, gateReject, if_pos good] using rest
  · refine gateCompare entry img live ⟨5, by decide⟩ ⟨6, by decide⟩ 16 0 120 rfl rfl rfl ?_ pc tr ?_
    · simp [offset, offsets, atOffset, BitVec.add_assoc]
    · change Steps base (returnAddress l)
        (withIP (gateState (preState s base 2) base 2) base (if (key l s).role = 0 then 24 else 144)) tr t
      by_cases yes : (key l s).role = 0
      · rw [if_pos yes]
        simpa [afterGate, gateReject, yes] using rest
      · rw [if_neg yes]
        simpa only [afterGate, gateReject, if_pos yes] using rest
  · refine gateCompare entry img live ⟨7, by decide⟩ ⟨8, by decide⟩ 8 1 113 rfl rfl rfl ?_ pc tr ?_
    · simp [offset, offsets, atOffset, BitVec.add_assoc]
    · change Steps base (returnAddress l)
        (withIP (gateState (preState s base 3) base 3) base (if (key l s).state = 1 then 31 else 144)) tr t
      by_cases yes : (key l s).state = 1
      · rw [if_pos yes]
        simpa [afterGate, gateReject, yes] using rest
      · rw [if_neg yes]
        simpa only [afterGate, gateReject, if_pos yes] using rest
  · refine loadFlags entry img live pc _ ?_
    let a := flagsLoaded (preState s base 4) base
    have im : Image base a := img
    refine gateMask entry im live ⟨10, by decide⟩ ⟨11, by decide⟩ .d .rcx 6144 101 6
      rfl rfl rfl rfl ?_ rfl tr ?_
    · simp [offset, offsets, atOffset, BitVec.add_assoc]
    · change Steps base (returnAddress l)
        (withIP (gateState (preState s base 4) base 4) base (if (key l s).gates = 0 then 43 else 144)) tr t
      by_cases yes : (key l s).gates = 0
      · rw [if_pos yes]
        simpa [afterGate, gateReject, yes] using rest
      · rw [if_neg yes]
        simpa only [afterGate, gateReject, if_pos yes] using rest

private def scanTrace (k : Public) : List Observation :=
  scanSchedule k.entry k.versions k.bytes ++
    if containsOne k.bytes then rejected k.entry k.stack else commitTrace k.entry k.conn k.stack

private def publicTraceAt (k : Public) (i : Nat) : List Observation :=
  if i < 5 then gateTrace k i ++
    (if gateReject k i then rejected k.entry k.stack else publicTraceAt k (i+1))
  else scanTrace k
termination_by 5-i

private def gatesPass (k : Public) (i : Nat) : Prop := ∀ j, i ≤ j → j < 5 → ¬gateReject k j

private theorem nextPass (k : Public) (i : Nat) (good : ¬gateReject k i) :
    gatesPass k i ↔ gatesPass k (i+1) := by
  constructor
  · intro h j lo hi
    exact h j (by omega) hi
  · intro h j lo hi
    by_cases eq : j = i
    · rwa [eq]
    · exact h j (by omega) hi

private theorem gatesPass_spec (k : Public) :
    gatesPass k 0 ↔ (k.bytes.length ≠ 0 ∧ k.bytes.length % 4 = 0 ∧
      k.role = 0 ∧ k.state = 1 ∧ k.gates = 0) := by
  constructor
  · intro h
    have h0 := h 0 (by omega) (by omega)
    have h1 := h 1 (by omega) (by omega)
    have h2 := h 2 (by omega) (by omega)
    have h3 := h 3 (by omega) (by omega)
    have h4 := h 4 (by omega) (by omega)
    change k.bytes.length ≠ 0 at h0
    change ¬k.bytes.length % 4 ≠ 0 at h1
    change ¬k.role ≠ 0 at h2
    change ¬k.state ≠ 1 at h3
    change ¬k.gates ≠ 0 at h4
    exact ⟨h0, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
  · rintro ⟨len, layout, role, state, gates⟩ j _ hj
    have branches : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases branches with rfl | rfl | rfl | rfl | rfl
    · exact len
    · exact fun h => h layout
    · exact fun h => h role
    · exact fun h => h state
    · exact fun h => h gates

private noncomputable def gateMemory {os : OS}
    (l : Quic.Put24.Contract.Load os.profile) (s : State) (i : Nat) : Mem := by
  classical
  let k := key l s
  exact if gatesPass k i ∧ containsOne k.bytes = false then
    applyWrites s (stoppedFields (readWord s (atOffset s.cpu.regs.rsi flagsOffset)))
  else s.cpu.mem

private theorem gateMemory_eq {os : OS} (l : Quic.Put24.Contract.Load os.profile) (s : State) :
    gateMemory l s 0 = (machine os).expectedMemory l s := by
  let k := key l s
  let c := readConnection (readWord s) k.conn
  have yes : abandons k.bytes c = true ↔ gatesPass k 0 ∧ containsOne k.bytes = false := by
    rw [gatesPass_spec]
    simp only [abandons, Bool.and_eq_true, properExtent, decide_eq_true_eq,
      eligible, beq_iff_eq, Bool.not_eq_true']
    change ((k.bytes.length ≠ 0 ∧ k.bytes.length % 4 = 0) ∧ (k.role = 0 ∧ k.state = 1) ∧
      k.gates = 0) ∧ containsOne k.bytes = false ↔ _
    constructor
    · rintro ⟨⟨⟨nz, mod4⟩, ⟨role, state⟩, gates⟩, no⟩
      exact ⟨⟨nz, mod4, role, state, gates⟩, no⟩
    · rintro ⟨⟨nz, mod4, role, state, gates⟩, no⟩
      exact ⟨⟨⟨nz, mod4⟩, ⟨role, state⟩, gates⟩, no⟩
  change gateMemory l s 0 = applyWrites s (referenceWrites k.bytes c)
  unfold gateMemory
  dsimp only
  rw [referenceWrites_eq]
  by_cases h : abandons k.bytes c = true
  · rw [if_pos h, if_pos (yes.mp h)]
    rfl
  · rw [if_neg h, if_neg (fun a => h (yes.mpr a))]
    rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem runSetup {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (entry : Loaded os l s) (i : Nat) (hi : i ≤ 5)
    (earlierPass : ∀ j, j < i → ¬gateReject (key l s) j) :
    ∃ t,
      Steps l.actualEntry (returnAddress l) (preState s l.actualEntry i) (publicTraceAt (key l s) i) t ∧
        t.cpu.mem = gateMemory l s i ∧ (machine os).returned l s t ∧ t.cpu.regs.rax = 0 := by
  generalize hFuel : 5-i = fuel
  induction fuel using Nat.strongRecOn generalizing i with
  | ind fuel ih =>
    classical
    let k := key l s
    let base := l.actualEntry
    let p := preState s base i
    have img : Image base p := preStateImage entry i hi
    obtain ⟨frameP, memP, running, _ptr, connP, stackP, _exec⟩ := preStateFrame s base i hi
    have live : p.cpu.ms = none := running.trans entry.live
    have linkP : p.cpu.mem.readSize .q s.cpu.regs.rsp = returnAddress l := by rw [memP]; exact entry.link
    rw [publicTraceAt]
    by_cases hasGate : i < 5
    · rw [if_pos hasGate]
      by_cases rejectGate : gateReject k i
      · rw [if_pos rejectGate]
        let q := preReject s base i
        obtain ⟨qFrame, qMem, qLive, qStack, qExec⟩ := rejectStateFrame s base i hasGate
        have imgQ : Image base q := by intro j hj; simpa only [q, qMem, qExec] using entry.image j hj
        have linkQ : q.cpu.mem.readSize .q q.cpu.regs.rsp = returnAddress l := by
          change (preReject s base i).cpu.mem.readSize .q (preReject s base i).cpu.regs.rsp = _
          rw [qMem, qStack]
          exact entry.link
        obtain ⟨ran, retFrame⟩ := returnTail q base (returnAddress l) imgQ rfl
          (qLive.trans entry.live) entry.returnCanonical linkQ (codeAway entry 144 (by decide +kernel))
          (codeAway entry 146 (by decide +kernel))
        let t : State := {q with cpu := retired base (returnAddress l) q.cpu}
        have rejectedRun : Steps base (returnAddress l) (afterGate l s i) (rejected base s.cpu.regs.rsp) t := by
          rw [afterGate, if_pos rejectGate]
          simpa only [rejected, q, qStack] using ran
        have result := preStep entry i hasGate _ rejectedRun
        refine ⟨t, result, ?_, ⟨rfl, ?_, qLive.trans entry.live, frameTrans qFrame retFrame⟩, rfl⟩
        · have no : ¬gatesPass k i := fun h => (h i (by omega) hasGate) rejectGate
          change (preReject s base i).cpu.mem = gateMemory l s i
          simp [gateMemory, k, no, qMem]
        · change atOffset (preReject s base i).cpu.regs.rsp 8 = _
          rw [qStack]
      · rw [if_neg rejectGate]
        have passes : ∀ j, j < i+1 → ¬gateReject k j := by
          intro j hj
          by_cases eq : j = i
          · rwa [eq]
          · exact earlierPass j (by omega)
        obtain ⟨t, ran, mem, abi, status⟩ := ih (5-(i+1)) (by omega) (i+1) (by omega) passes rfl
        have ran' : Steps base (returnAddress l) (afterGate l s i) (publicTraceAt k (i+1)) t := by
          rw [afterGate, if_neg rejectGate]
          exact ran
        refine ⟨t, preStep entry i hasGate _ ran', ?_, abi, status⟩
        simpa only [gateMemory, k, nextPass k i rejectGate] using mem
    · rw [if_neg hasGate]
      have eq : i = 5 := by omega
      subst i
      let n := (readWord s s.cpu.regs.rdx).toNat
      have len : k.bytes.length = n := inputLength l s
      have pos : 0 < n := by
        have h := earlierPass 0 (by omega)
        change k.bytes.length ≠ 0 at h
        omega
      have mod4 : n % 4 = 0 := by
        have h := earlierPass 1 (by omega)
        change ¬k.bytes.length % 4 ≠ 0 at h
        have layout : k.bytes.length % 4 = 0 := by simpa using h
        rwa [← len]
      have cap : n < 2^64 := (readWord s s.cpu.regs.rdx).isLt
      have count : p.cpu.regs.rdx = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        change n = (BitVec.ofNat 64 n).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt cap]
      obtain ⟨t, ran, mem, rip, rsp, status, running, ownFrame⟩ :=
        scan entry p n count pos mod4 cap (preStatePC entry 5) img live connP stackP linkP
      have input : scanWire p n = k.bytes := rfl
      rw [input] at ran mem
      have ret : (machine os).returned l s t := by
        exact ⟨rip, by simpa only [stackP] using rsp, running, frameTrans frameP ownFrame⟩
      refine ⟨t, ran, ?_, ret, status⟩
      have pass : gatesPass k 5 := by intro j lo hi; omega
      unfold gateMemory
      change t.cpu.mem =
        (if gatesPass k 5 ∧ containsOne k.bytes = false then
          applyWrites s (stoppedFields (readWord s (atOffset s.cpu.regs.rsi flagsOffset))) else s.cpu.mem)
      have eqMem : p.cpu.mem = s.cpu.mem := rfl
      have eqWrites : applyWrites p (stoppedFields p.cpu.regs.rcx) =
          applyWrites s (stoppedFields (readWord s (atOffset s.cpu.regs.rsi flagsOffset))) := rfl
      rw [eqMem, eqWrites] at mem
      cases hv : containsOne k.bytes <;> simpa [pass, hv] using mem

private theorem functional {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (entry : Loaded os l s) :
    ∃ t, Steps l.actualEntry (returnAddress l) s (publicTraceAt (key l s) 0) t ∧
      t.cpu.mem = (machine os).expectedMemory l s ∧ (machine os).returned l s t ∧ t.cpu.regs.rax = 0 := by
  obtain ⟨t, run, mem, abi, status⟩ := runSetup entry 0 (by decide) (by intro j hj; omega)
  exact ⟨t, run, mem.trans (gateMemory_eq l s), abi, status⟩

private theorem scanLength (base ptr : Val) (wire : List UInt8) :
    (scanSchedule base ptr wire).length ≤ 5 * (wire.length / 4) := by
  match wire with
  | [] | [_] | [_,_] | [_,_,_] => exact Nat.zero_le _
  | a :: b :: c :: d :: rest =>
    have ihBound := scanLength base (ptr+4) rest
    rw [scanSchedule.eq_1]
    split
    · simp only [List.length_cons, List.length_nil]; omega
    · simp only [List.length_cons, List.length_append, List.length_nil]; omega
termination_by wire.length

private theorem gateLength (k : Public) (i : Nat) : (gateTrace k i).length ≤ 3 := by
  match i with
  | 0 | 1 | 2 | 3 | _+4 => simp [gateTrace]

private theorem scanTraceLength (k : Public) : (scanTrace k).length ≤ 5 * (k.bytes.length / 4) + 12 := by
  unfold scanTrace
  rw [List.length_append]
  have h := scanLength k.entry k.versions k.bytes
  split
  · change _ + 2 ≤ _
    omega
  · change _ + 12 ≤ _
    omega

private theorem publicLength (k : Public) (i : Nat) :
    (publicTraceAt k i).length ≤ 3*(5-i) + 5*(k.bytes.length / 4) + 12 := by
  rw [publicTraceAt]
  by_cases gate : i < 5
  · rw [if_pos gate, List.length_append]
    have len := gateLength k i
    by_cases bad : gateReject k i
    · rw [if_pos bad]
      change _ + 2 ≤ _
      omega
    · rw [if_neg bad]
      have ihBound := publicLength k (i+1)
      omega
  · rw [if_neg gate]
    have len := scanTraceLength k
    omega
termination_by 5-i

private theorem inside {r : Region} (v : r.Valid) (i n : Nat) (positive : 0 < n)
    (bound : i+n ≤ r.size) (kind : Quic.Put24.Contract.Access) :
    Fits r ⟨kind, atOffset r.base i, n⟩ := by
  unfold Fits
  dsimp
  rw [offsetNat v (by omega)]
  omega

private theorem codeFits (os : OS) {k : Public} (g : Geometry os.profile k) (i n : Nat)
    (positive : 0 < n) (bound : i+n ≤ 147) :
    Fits (code os.profile k) ⟨.fetch, atOffset k.entry i, n⟩ := by
  have len : (code os.profile k).size = 147 := by cases os <;> rfl
  apply inside (g.valid _ (List.mem_cons_of_mem _ List.mem_cons_self)) i n positive
  rwa [len]

private theorem safePlain (os : OS) {k : Public} (g : Geometry os.profile k) (i n : Nat)
    (positive : 0 < n) (bound : i+n ≤ 147) : Safe os.profile k (plain k.entry i n) :=
  ⟨rfl, positive, codeFits os g i n positive bound, by simp [plain], by simp [plain]⟩

private theorem safeRead (os : OS) {k : Public} (g : Geometry os.profile k) (i n : Nat)
    (positive : 0 < n) (bound : i+n ≤ 147) (a : Val) (len : Nat)
    (region : Fits (versionsRegion k) ⟨.read, a, len⟩ ∨ Fits (conn k) ⟨.read, a, len⟩ ∨
      Fits (extent k) ⟨.read, a, len⟩ ∨ Fits (stack os.profile k) ⟨.read, a, len⟩) :
    Safe os.profile k (readAt k.entry i n a len) := by
  refine ⟨rfl, positive, codeFits os g i n positive bound, ?_, by simp [readAt]⟩
  intro p w hits
  simp only [readAt, Option.some.injEq, Prod.mk.injEq] at hits
  obtain ⟨rfl, rfl⟩ := hits
  exact region

private theorem safeWrite (os : OS) {k : Public} (g : Geometry os.profile k) (i n off : Nat)
    (positive : 0 < n) (bound : i+n ≤ 147) (field : off+8 ≤ connectionSize) :
    Safe os.profile k (writeAt k.entry i n (atOffset k.conn off) 8) := by
  refine ⟨rfl, positive, codeFits os g i n positive bound, by simp [writeAt], ?_⟩
  intro a w hits
  simp only [writeAt, Option.some.injEq, Prod.mk.injEq] at hits
  obtain ⟨rfl, rfl⟩ := hits
  exact inside (g.valid _ List.mem_cons_self) off 8 (by decide) field .write

private theorem fitsBase {r : Region} (v : r.Valid) (width : Nat) (pos : 0 < width) (bound : width ≤ r.size) :
    Fits r ⟨.read, r.base, width⟩ := by
  simpa [atOffset] using inside v 0 width pos (by simpa using bound) .read

private theorem safeReject (os : OS) {k : Public} (g : Geometry os.profile k) (e : Observation)
    (hit : e ∈ rejected k.entry k.stack) : Safe os.profile k e := by
  simp only [rejected, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact safePlain os g 144 2 (by decide) (by decide)
  · apply safeRead os g 146 1 (by decide) (by decide)
    right; right; right
    have val : (stack os.profile k).Valid := g.valid _
      (List.mem_cons_of_mem _ (by simp [sharedLoans]))
    apply fitsBase val 8 (by decide)
    cases os <;> exact (by decide : 8 ≤ 8)

private theorem safeCommit (os : OS) {k : Public} (g : Geometry os.profile k) (e : Observation)
    (hit : e ∈ commitTrace k.entry k.conn k.stack) : Safe os.profile k e := by
  unfold commitTrace at hit
  rcases List.mem_append.mp hit with tail | ret
  · rcases List.mem_append.mp tail with fixed | fields
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
      rcases fixed with rfl | rfl | rfl
      · exact safePlain os g 61 4 (by decide) (by decide)
      · exact safePlain os g 65 7 (by decide) (by decide)
      · exact safeWrite os g 72 4 flagsOffset (by decide) (by decide) (by decide)
    · unfold storePlan at fields
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp fields
      obtain ⟨bound, dec⟩ := goodStore row hr
      have span := tableBound row.loc
      rw [tableLengths, dec] at span
      exact safeWrite os g (offset row.loc) row.width row.off
        (by rw [show row.width = (inst row.loc).len by rw [dec]]; rw [dec]
            simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        span bound
  · exact safeReject os g e ret

private theorem safeConnRead (os : OS) {k : Public} (g : Geometry os.profile k) (pc len off : Nat)
    (hp : 0 < len) (hb : pc+len ≤ 147) (offFits : off+8 ≤ connectionSize) :
    Safe os.profile k (readAt k.entry pc len (atOffset k.conn off) 8) := by
  apply safeRead os g pc len hp hb
  exact Or.inr (Or.inl (inside (g.valid _ List.mem_cons_self) off 8 (by decide) offFits .read))

private theorem safeGate (os : OS) {k : Public} (g : Geometry os.profile k) (i : Nat)
    (hi : i < 5) (e : Observation) (hit : e ∈ gateTrace k i) : Safe os.profile k e := by
  have branches : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases branches with rfl | rfl | rfl | rfl | rfl <;>
    simp only [gateTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  · rcases hit with rfl | rfl | rfl
    · apply safeRead os g 0 3 (by decide) (by decide)
      right; right; left
      have val : (extent k).Valid := g.valid _ (List.mem_cons_of_mem _ (by simp [sharedLoans]))
      exact fitsBase val 8 (by decide) (by exact (by decide : 8 ≤ 8))
    · exact safePlain os g 3 3 (by decide) (by decide)
    · exact safePlain os g 6 6 (by decide) (by decide)
  · rcases hit with rfl | rfl
    · exact safePlain os g 12 3 (by decide) (by decide)
    · exact safePlain os g 15 2 (by decide) (by decide)
  · rcases hit with rfl | rfl
    · exact safeConnRead os g 17 5 roleOffset (by decide) (by decide) (by decide)
    · exact safePlain os g 22 2 (by decide) (by decide)
  · rcases hit with rfl | rfl
    · exact safeConnRead os g 24 5 stateOffset (by decide) (by decide) (by decide)
    · exact safePlain os g 29 2 (by decide) (by decide)
  · rcases hit with rfl | rfl | rfl
    · exact safeConnRead os g 31 4 flagsOffset (by decide) (by decide) (by decide)
    · exact safePlain os g 35 6 (by decide) (by decide)
    · exact safePlain os g 41 2 (by decide) (by decide)

private theorem safeScan (os : OS) {k : Public} (g : Geometry os.profile k) (wire : List UInt8) (off : Nat)
    (fits : off + wire.length ≤ k.bytes.length) (e : Observation)
    (hit : e ∈ scanSchedule k.entry (atOffset k.versions off) wire) :
    Safe os.profile k e := by
  match wire with
  | [] | [_] | [_,_] | [_,_,_] => exact False.elim (List.not_mem_nil hit)
  | a :: b :: c :: d :: rest =>
    rw [scanSchedule.eq_1] at hit
    rcases List.mem_cons.mp hit with rfl | ht
    · apply safeRead os g 43 6 (by decide) (by decide)
      left
      have val : (versionsRegion k).Valid := g.valid _ (List.mem_cons_of_mem _ (by simp [sharedLoans]))
      apply inside val off 4 (by decide)
      simp only [List.length_cons] at fits
      change off+4 ≤ k.bytes.length
      omega
    · rcases List.mem_cons.mp ht with rfl | hr
      · exact safePlain os g 49 2 (by decide) (by decide)
      · split at hr
        · exact False.elim (List.not_mem_nil hr)
        · rcases List.mem_append.mp hr with ctrl | tail
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ctrl
            rcases ctrl with rfl | rfl | rfl
            · exact safePlain os g 51 4 (by decide) (by decide)
            · exact safePlain os g 55 4 (by decide) (by decide)
            · exact safePlain os g 59 2 (by decide) (by decide)
          · have eq : atOffset k.versions off + (4 : Val) = atOffset k.versions (off+4) := sumOffset _ _ _
            rw [eq] at tail
            simp only [List.length_cons] at fits
            exact safeScan os g rest (off+4) (by omega) e tail
termination_by wire.length

private theorem safePublic (os : OS) {k : Public} (g : Geometry os.profile k) (i : Nat)
    (e : Observation) (hit : e ∈ publicTraceAt k i) : Safe os.profile k e := by
  rw [publicTraceAt] at hit
  by_cases hi : i < 5
  · rw [if_pos hi, List.mem_append] at hit
    rcases hit with setup | tail
    · exact safeGate os g i hi e setup
    · split at tail
      · exact safeReject os g e tail
      · exact safePublic os g (i+1) e tail
  · rw [if_neg hi, scanTrace, List.mem_append] at hit
    rcases hit with scan | tail
    · have eq : atOffset k.versions 0 = k.versions := by simp [atOffset]
      exact safeScan os g k.bytes 0 (by simp) e (by rwa [eq])
    · split at tail
      · exact safeReject os g e tail
      · exact safeCommit os g e tail
termination_by 5-i

private theorem allResults {os : OS} {l : Quic.Put24.Contract.Load os.profile} (h : Loaded os l s)
    (run : Steps l.actualEntry (returnAddress l) s ev t) :
    ev = publicTraceAt (key l s) 0 ∧ t.cpu.mem = (machine os).expectedMemory l s ∧
      (machine os).returned l s t ∧ t.cpu.regs.rax = 0 := by
  obtain ⟨_, checked, result⟩ := functional h
  obtain ⟨rfl, rfl⟩ := deterministic run checked
  exact ⟨rfl, result⟩

private theorem checkedBaseline (os : OS) : Baseline.Equal (machine os).Requirements := by
  let m := machine os
  have status : m.Results fun _ _ _ t => t.cpu.regs.rax = 0 :=
    fun _ _ _ _ h run => (allResults h run).2.2.2
  have refStatus : m.Results fun l s _ t => m.status t = (reference (m.key l s).bytes
      (readConnection (m.read s) (m.key l s).conn)).1 := status
  have capacity : m.Results fun _ _ _ t => m.status t ≠ 1 := by
    intro l s trace t h run
    have zero := status l s trace t h run
    change t.cpu.regs.rax ≠ 1
    rw [zero]
    decide
  have output : m.Results fun l s _ t => m.initialMemory t = m.expectedMemory l s :=
    fun _ _ _ _ h run => (allResults h run).2.1
  have rollback : m.Results fun _ s _ t => m.status t ≠ 0 → m.initialMemory t = m.initialMemory s :=
    fun l s ev t h run fail => (fail (status l s ev t h run)).elim
  have commits : m.Results fun l s _ t => m.status t = 0 ∧ m.initialMemory t = m.expectedMemory l s :=
    fun l s ev t h run => ⟨status l s ev t h run, output l s ev t h run⟩
  have safe : (m.Results fun l s ev _ => ∀ e ∈ ev, Safe os.profile (m.key l s) e) ∧
      (∀ l s, m.entry l s → Geometry os.profile (m.key l s) ∧ ∃ outside, Borrowed os.profile (m.key l s) outside) := by
    constructor
    · intro l s ev t h run
      rw [(allResults h run).1]
      exact safePublic os h.geometry 0
    · intro l s h
      exact ⟨h.geometry, h.loan⟩
  have abi : m.Results fun l s _ t => m.returned l s t := by
    intro l s ev t h run
    exact (allResults h run).2.2.1
  have loading : Quic.Put24.Contract.LoadPreserved os.profile := by
    intro l
    rw [l.callIdentity, l.entryIdentity, BitVec.add_assoc, BitVec.add_comm l.slide _, ← BitVec.add_assoc, l.linkedTarget]
  have bound : (∀ l s, m.entry l s → ∃ tr t, m.run l s tr t) ∧
      m.Results (fun l s tr _ => tr.length ≤ 40 + 12 * (m.key l s).bytes.length / 4) := by
    constructor
    · intro l s h
      obtain ⟨t,run,_⟩ := functional h
      exact ⟨_,t,run⟩
    · intro l s trace t h run
      rw [(allResults h run).1]
      have len := publicLength (key l s) 0
      change (publicTraceAt (key l s) 0).length ≤ 40 + 12 * (key l s).bytes.length / 4
      omega
  have same : m.Pairs Eq := by
    intro l s ev t l' s' ev' t' h h' run run' obs
    exact (allResults h run).1.trans ((congrArg (fun k => publicTraceAt k 0) obs).trans (allResults h' run').1.symm)
  have timing (cost : Observation → Nat) : m.Pairs fun x y => (x.map cost).sum = (y.map cost).sum :=
    fun l s tr t l' s' tr' t' h h' run run' obs =>
      congrArg (fun xs => (xs.map cost).sum) (same l s tr t l' s' tr' t' h h' run run' obs)
  have interaction : m.Results fun _ _ ev _ => m.normalEvents ev := by
    intro l s ev t h run e presence
    exact (safe.1 l s ev t h run e presence).1
  exact ⟨refStatus, capacity, output, output, rollback, commits, safe, ⟨safe, interaction⟩,
    ⟨bound, interaction⟩, interaction, interaction, interaction, interaction, interaction,
    ⟨loading, abi⟩, ⟨safe, interaction⟩, interaction, bound, ⟨bound, interaction⟩,
    commits, same, same, timing, commits, timing, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

theorem linux_equal : LinuxEqual := checkedBaseline .linux

theorem macos_equal : MacosEqual := checkedBaseline .macos

theorem windows_equal : WindowsEqual := checkedBaseline .windows

end Quic.OnVN.X86_64
