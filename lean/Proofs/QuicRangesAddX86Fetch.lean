import Expected.QuicRangesAddX86_64

namespace Quic.RangesAdd.X86_64

open X86
open Quic.Put24.Contract (Event)
open Quic.CrxTouches.Registered (Chain Obs)

/-- A linked instruction's fetch boundary and its explicit data observations. -/
def siteObservation (base : Val) (off len : Nat) (data : List Event := []) : Obs :=
  ⟨⟨.fetch, address base off, len⟩, data, []⟩

def returnTrace (base stack : Val) (off : Nat) : List Obs :=
  [siteObservation base off 5, siteObservation base (off+5) 1 [⟨.read, stack, 8⟩]]

def capacityTrace (base request capacity : Val) : List Obs :=
  [siteObservation base 0 4 [⟨.read, request+16, 8⟩],
    siteObservation base 4 4, siteObservation base 8 2] ++
    if capacity = 4 then [] else [siteObservation base 10 4, siteObservation base 14 6]

def validationTrace (base list request : Val) (badCount : Prop) [Decidable badCount] : List Obs :=
  [siteObservation base 20 3 [⟨.read, list, 1⟩], siteObservation base 23 3, siteObservation base 26 6] ++
    if badCount then [] else [siteObservation base 32 4 [⟨.read, request+8, 8⟩],
      siteObservation base 36 3 [⟨.read, request, 8⟩], siteObservation base 39 3, siteObservation base 42 6]

def invalidTrace (base list request stack capacity : Val) (count : Nat) : List Obs :=
  capacityTrace base request capacity ++
    (if capacity = 4 ∨ capacity = 6 then validationTrace base list request (capacity.toNat < count) else []) ++
    returnTrace base stack 286

def cursorTrace (base : Val) : List Obs :=
  [siteObservation base 48 4, siteObservation base 52 3, siteObservation base 55 4, siteObservation base 59 3]

def validEntryTrace (base list request capacity : Val) : List Obs :=
  capacityTrace base request capacity ++ validationTrace base list request False ++ cursorTrace base

def scanStopTrace (base cursor : Val) (exhausted : Bool) : List Obs :=
  [siteObservation base 62 3, siteObservation base 65 2] ++
    if exhausted then [] else [siteObservation base 67 4 [⟨.read, cursor+8, 8⟩], siteObservation base 71 2]

def scanSkipTrace (base cursor : Val) : List Obs :=
  scanStopTrace base cursor false ++ [siteObservation base 73 4, siteObservation base 77 2]

def scanPrefixTrace (base : Val) : Nat → Val → List Obs
  | 0, _ => []
  | count+1, cursor => scanSkipTrace base cursor ++ scanPrefixTrace base count (cursor+16)

def classifyTrace (base cursor : Val) : List Obs :=
  [siteObservation base 79 3 [⟨.read, cursor, 8⟩], siteObservation base 82 3, siteObservation base 85 2]

def scannedTrace (base list request capacity : Val) (index count : Nat) : List Obs :=
  let first := list + 8
  let cursor := first + BitVec.ofNat 64 (16*index)
  validEntryTrace base list request capacity ++ scanPrefixTrace base index first ++
    scanStopTrace base cursor (decide (index = count)) ++
    if index = count then [] else classifyTrace base cursor

def fullAckTailTrace (base stack : Val) : List Obs :=
  [siteObservation base 138 3, siteObservation base 141 2,
    siteObservation base 174 4, siteObservation base 178 2] ++ returnTrace base stack 292

def successTrace (base list slot stack : Val) : List Obs :=
  [siteObservation base 274 3 [⟨.write, slot, 8⟩], siteObservation base 277 4 [⟨.write, slot+8, 8⟩],
    siteObservation base 281 2 [⟨.write, list, 1⟩], siteObservation base 283 2,
    siteObservation base 285 1 [⟨.read, stack, 8⟩]]

def insertSetupTrace (base : Val) : List Obs :=
  [siteObservation base 138 3, siteObservation base 141 2,
    siteObservation base 143 2, siteObservation base 145 3]

def insertDoneTrace (base : Val) : List Obs :=
  [siteObservation base 148 3, siteObservation base 151 2]

def insertMoveTrace (base cursor : Val) : List Obs :=
  insertDoneTrace base ++ [siteObservation base 153 4 [⟨.read, cursor + (-16), 8⟩],
    siteObservation base 157 4 [⟨.read, cursor + (-8), 8⟩],
    siteObservation base 161 3 [⟨.write, cursor, 8⟩],
    siteObservation base 164 4 [⟨.write, cursor + 8, 8⟩],
    siteObservation base 168 4, siteObservation base 172 2]

theorem image_decodes :
    offsets.all (fun off => (decode (image.drop off)).isSome) = true := by
  decide +kernel

theorem fetch_at {base : Val} {s : Cpu} (loaded : HasImage base s.mem) (off : Nat)
    (pc : s.rip = address base off) (validOff : off ∈ offsets) :
    fetch base s = decode (image.drop off) := by
  have less : off < 298 := by
    have bound : offsets.all (· < 298) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp bound off validOff)
  have seen : (List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (address base i))) = image := by
    apply List.ext_getElem
    · simp
    · intro n hn hi
      simp [List.getElem_range, loaded n hi]
  unfold fetch
  rw [seen, pc]
  simp [address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]

theorem transition_deterministic {base cont : Val} {s t u : Cpu}
    {left right : Quic.CrxTouches.Registered.Obs}
    (first : transition base cont s left t) (second : transition base cont s right u) :
    left = right ∧ t = u := by
  obtain ⟨_, _, _, i, fetchI, obsI, runI⟩ := first
  obtain ⟨_, _, _, j, fetchJ, obsJ, runJ⟩ := second
  have eq := Option.some.inj (fetchI.symm.trans fetchJ)
  subst j
  exact ⟨obsI.trans obsJ.symm, runI.trans runJ.symm⟩

theorem return_instruction (s : Cpu) (live : s.ms = none)
    (targetCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, targetCanonical, Value.writeView]

theorem fetched_return {base cont : Val} {s : Cpu} {off : Nat}
    (isReturn : off = 285 ∨ off = 291 ∨ off = 297)
    (loaded : HasImage base s.mem) (pc : s.rip = address base off)
    (live : s.ms = none) (beforeReturn : s.rip ≠ cont)
    (saved : s.mem.readSize .q s.regs.rsp = cont)
    (targetCanonical : canonical cont = true) :
    ∃ t obs, transition base cont s obs t ∧
      obs.data = [⟨.read, s.regs.rsp, 8⟩] ∧
      obs = siteObservation base off 1 [⟨.read, s.regs.rsp, 8⟩] ∧ t.rip = cont ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
      t.regs.rax = s.regs.rax ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  have whereReturn : off ∈ offsets := by
    rcases isReturn with h | h | h <;> rw [h] <;> decide +kernel
  have decoded : decode (image.drop off) = some ⟨.ret, 1⟩ := by
    rcases isReturn with h | h | h <;> rw [h] <;> decide +kernel
  have fetched := (fetch_at loaded off pc whereReturn).trans decoded
  have atOff : (s.rip - base).toNat = off := by
    have bound : off < 2^64 := by rcases isReturn with h | h | h <;> omega
    rw [pc, address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound]
  let t := {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := cont}
  refine ⟨t, observe ⟨.ret, 1⟩ s, ?_, rfl, by simp [observe, pc, siteObservation], rfl, live, rfl, rfl, rfl, ?_⟩
  · refine ⟨beforeReturn, live, by rwa [atOff], ⟨.ret, 1⟩, fetched, rfl, ?_⟩
    rw [return_instruction s live (by rwa [saved]), saved]
  · intro r hr
    rcases hr with h | h | h | h | h | h <;> subst r <;> rfl

theorem at_step {base cont : Val} {s : Cpu} {off : Nat} {ins : Instr}
    (loaded : HasImage base s.mem) (pc : s.rip = address base off)
    (live : s.ms = none) (beforeReturn : s.rip ≠ cont) (valid : off ∈ offsets)
    (decoded : decode (image.drop off) = some ins) :
    transition base cont s (observe ins s) (step ins s) := by
  have each : offsets.all (· < 298) = true := by decide +kernel
  have bound : off < 298 := of_decide_eq_true (List.all_eq_true.mp each off valid)
  have atOff : (s.rip - base).toNat = off := by
    rw [pc, address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2^64)]
  exact ⟨beforeReturn, live, atOff.symm ▸ valid, ins,
    (fetch_at loaded off pc valid).trans decoded, rfl, rfl⟩

theorem address_next (base : Val) (off width : Nat) :
    address base off + BitVec.ofNat 64 width = address base (off + width) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem set_status (s : Cpu) (live : s.ms = none) (status : Val) :
    step ⟨.mov .d (.reg .rax) (.imm status), 5⟩ s =
      {s with regs := {s.regs with rax := status &&& 0xffffffff#64}, rip := s.rip + 5} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.set, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

/-- Both status-return blocks preserve the linked text, loan and return slot. -/
theorem fetched_rejection (base cont : Val) (s : Cpu) (off : Nat) (status : Val)
    (block : off = 286 ∧ status = 2 ∨ off = 292 ∧ status = 1)
    (loaded : HasImage base s.mem) (pc : s.rip = address base off) (live : s.ms = none)
    (apart : s.rip ≠ cont) (nextApart : address base (off + 5) ≠ cont)
    (saved : s.mem.readSize .q s.regs.rsp = cont) (targetCanonical : canonical cont = true) :
    ∃ t obs, Chain (transition base cont) s obs t ∧ obs.length = 2 ∧
      obs.flatMap (·.data) = [⟨.read, s.regs.rsp, 8⟩] ∧
      obs = returnTrace base s.regs.rsp off ∧ t.rip = cont ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
      t.regs.rax = status ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  let mov := (⟨.mov .d (.reg .rax) (.imm status), 5⟩ : Instr)
  let middle : Cpu := {s with regs := {s.regs with rax := status}, rip := address base (off + 5)}
  have decoded : decode (image.drop off) = some mov := by
    rcases block with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  have isOffset : off ∈ offsets := by
    rcases block with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel
  have isReturn : off + 5 = 285 ∨ off + 5 = 291 ∨ off + 5 = 297 := by
    rcases block with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have mask : status &&& 0xffffffff#64 = status := by
    rcases block with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have midEq : step mov s = middle := by
    change step ⟨.mov .d (.reg .rax) (.imm status), 5⟩ s = middle
    rw [set_status s live status, mask, pc]
    have next := address_next base off 5
    exact congrArg (fun a => {s with regs := {s.regs with rax := status}, rip := a}) next
  have first := at_step loaded pc live apart isOffset decoded
  rw [midEq] at first
  obtain ⟨t, obs, second, data, shape, exitPc, exitLive, exitSp, exitMem, exitStatus, exitRegs⟩ :=
    fetched_return (s := middle) isReturn loaded rfl live nextApart saved targetCanonical
  refine ⟨t, [observe mov s, obs], .next first (.next second (.nil t)),
    rfl, ?_, ?_, exitPc, exitLive, exitSp, exitMem, exitStatus, ?_⟩
  · simpa [observe, mov, operandAddress] using data
  · rw [shape]
    simp [observe, pc, mov, operandAddress, siteObservation, returnTrace, middle]
  · intro r h
    rw [exitRegs r h]
    rcases h with h | h | h | h | h | h <;> subst r <;> rfl

private theorem qmask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

theorem zf_sub (a b : Val) (f : Flags) : (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, qmask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

private def loadCapacity : Instr :=
  ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩

private def cmpCapacity (v : Val) : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm v), 4⟩
private def acceptFour : Instr := ⟨.jcc .e 10, 2⟩
private def rejectUnsupported : Instr := ⟨.jcc .ne 266, 6⟩

/-- An unsupported descriptor capacity produces the invalid status after one request read. -/
theorem unsupported_capacity_return (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = base) (live : s.ms = none)
    (apart : ∀ off ∈ ([0, 4, 8, 10, 14, 286, 291] : List Nat), address base off ≠ cont)
    (validTarget : canonical (address base 286) = true)
    (saved : s.mem.readSize .q s.regs.rsp = cont) (targetCanonical : canonical cont = true)
    (notFour : s.mem.readSize .q (s.regs.rsi + 16) ≠ 4)
    (notSix : s.mem.readSize .q (s.regs.rsi + 16) ≠ 6) :
    ∃ t obs, Chain (transition base cont) s obs t ∧ obs.length = 7 ∧
      obs.flatMap (·.data) = [⟨.read, s.regs.rsi + 16, 8⟩, ⟨.read, s.regs.rsp, 8⟩] ∧
      obs = capacityTrace base s.regs.rsi (s.mem.readSize .q (s.regs.rsi+16)) ++ returnTrace base s.regs.rsp 286 ∧
      t.rip = cont ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
      t.regs.rax = 2 ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  let cap := s.mem.readSize .q (s.regs.rsi + 16)
  let grabbed : Cpu := {s with regs := {s.regs with r9 := cap}, rip := address base 4}
  let checked4 := {grabbed with flags := Flags.sub .q cap 4 grabbed.flags, rip := address base 8}
  let skipped := {checked4 with rip := address base 10}
  let checked6 := {skipped with flags := Flags.sub .q cap 6 skipped.flags, rip := address base 14}
  let rejected := {checked6 with rip := address base 286}
  have loadEq : step loadCapacity s = grabbed := by
    simp [loadCapacity, grabbed, cap, address, step, Cpu.stopped, Op.lockIllegal, live,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg,
      Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, pc]
  have cmp4Eq : step (cmpCapacity 4) grabbed = checked4 := by
    simp [cmpCapacity, grabbed, checked4, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      Regs.get, qmask, address, BitVec.add_assoc]
  have noFour : Cc.e.eval checked4.flags = false := by
    have h : cap ≠ 4#64 := notFour
    simp [checked4, Cc.eval, zf_sub, h]
  have skipEq : step acceptFour checked4 = skipped := by
    have live4 : checked4.ms = none := live
    simp [acceptFour, step, Cpu.stopped, live4, Op.lockIllegal, Cpu.setRip, noFour]
    simp [checked4, skipped, grabbed, live, address, BitVec.add_assoc]
  have cmp6Eq : step (cmpCapacity 6) skipped = checked6 := by
    simp [cmpCapacity, grabbed, checked4, skipped, checked6, step, Cpu.stopped, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags,
      Cpu.setRip, Value.trunc, Size.mask, Regs.get, qmask, address, BitVec.add_assoc]
  have noSix : Cc.ne.eval checked6.flags = true := by
    have h : cap ≠ 6#64 := notSix
    simp [checked6, Cc.eval, zf_sub, h]
  have rejectEq : step rejectUnsupported checked6 = rejected := by
    have live6 : checked6.ms = none := live
    have destination : checked6.rip + 6#64 + 266#64 = address base 286 :=
      by
        change address base 14 + 6#64 + 266#64 = address base 286
        exact (congrArg (· + 266#64) (address_next base 14 6)).trans (address_next base 20 266)
    simp [rejectUnsupported, step, Cpu.stopped, live6, Op.lockIllegal,
      Cpu.setRipChecked, noSix, destination, validTarget, rejected]
  have step0 := at_step (off := 0) (ins := loadCapacity) loaded
    (show s.rip = address base 0 by simpa [address] using pc) live
    (by rw [pc]; simpa [address] using apart 0 (by decide)) (by decide +kernel) (by decide +kernel)
  rw [loadEq] at step0
  have step4 := at_step (off := 4) (ins := cmpCapacity 4) (s := grabbed) loaded
    rfl live (apart 4 (by decide)) (by decide +kernel) (by decide +kernel)
  rw [cmp4Eq] at step4
  have step8 := at_step (off := 8) (ins := acceptFour) (s := checked4) loaded
    rfl live (apart 8 (by decide)) (by decide +kernel) (by decide +kernel)
  rw [skipEq] at step8
  have step10 := at_step (off := 10) (ins := cmpCapacity 6) (s := skipped) loaded
    rfl live (apart 10 (by decide)) (by decide +kernel) (by decide +kernel)
  rw [cmp6Eq] at step10
  have step14 := at_step (off := 14) (ins := rejectUnsupported) (s := checked6) loaded
    rfl live (apart 14 (by decide)) (by decide +kernel) (by decide +kernel)
  rw [rejectEq] at step14
  obtain ⟨t, tail, rest, length, data, shape, exitPc, exitLive, exitSp, exitMem, exitStatus, exitRegs⟩ :=
    fetched_rejection base cont rejected 286 2 (.inl ⟨rfl, rfl⟩) loaded rfl live
      (apart 286 (by decide)) (apart 291 (by decide)) saved targetCanonical
  refine ⟨t, _, .next step0 (.next step4 (.next step8 (.next step10 (.next step14 rest)))),
    ?_, ?_, ?_, exitPc, exitLive, exitSp, exitMem, exitStatus, ?_⟩
  · simp [length]
  · simp [observe, loadCapacity, cmpCapacity, acceptFour, rejectUnsupported, operandAddress,
      Ea.addr, Ea.offset, Regs.get, data]
    rfl
  · rw [shape]
    simp only [capacityTrace, if_neg notFour, List.append_assoc]
    simp [observe, loadCapacity, cmpCapacity, acceptFour, rejectUnsupported, operandAddress,
      Ea.addr, Ea.offset, Regs.get, grabbed, checked4, skipped, checked6, rejected, pc, address, siteObservation]
  · intro r h
    rw [exitRegs r h]
    rcases h with h | h | h | h | h | h <;> subst r <;> rfl

theorem above_sub (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Flags.sub .q a b f).cf && !(Flags.sub .q a b f).zf) = _
  have less : (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]
  have same : a = b ↔ a.toNat = b.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [less, zf_sub]
  apply Bool.eq_iff_iff.mpr
  simp [same]
  omega

theorem branch_taken (s : Cpu) (live : s.ms = none) (c : Cc) (disp : Val)
    (len : Nat) (to : Val) (yes : c.eval s.flags = true)
    (target : s.rip + BitVec.ofNat 64 len + disp = to) (canon : canonical to = true) :
    step ⟨.jcc c disp, len⟩ s = {s with rip := to} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, yes, Cpu.setRipChecked, target, canon]

theorem branch_skipped (s : Cpu) (live : s.ms = none) (c : Cc) (disp : Val)
    (len : Nat) (to : Val) (no : c.eval s.flags = false)
    (target : s.rip + BitVec.ofNat 64 len = to) :
    step ⟨.jcc c disp, len⟩ s = {s with rip := to} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, no, Cpu.setRip, target]

/-- Both supported capacities enter the common validation block with the original readers intact. -/
theorem supported_capacity_entry (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = base) (live : s.ms = none)
    (apart : ∀ off ∈ ([0, 4, 8, 10, 14] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 20) = true)
    (supported : s.mem.readSize .q (s.regs.rsi + 16) = 4 ∨
      s.mem.readSize .q (s.regs.rsi + 16) = 6) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 5 ∧
      trace = capacityTrace base s.regs.rsi (s.mem.readSize .q (s.regs.rsi+16)) ∧
      t.rip = address base 20 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with r9 := s.mem.readSize .q (s.regs.rsi + 16)} := by
  let cap := s.mem.readSize .q (s.regs.rsi + 16)
  let grabbed : Cpu := {s with regs := {s.regs with r9 := cap}, rip := address base 4}
  let checked4 := {grabbed with flags := Flags.sub .q cap 4 grabbed.flags, rip := address base 8}
  let skipped := {checked4 with rip := address base 10}
  let checked6 := {skipped with flags := Flags.sub .q cap 6 skipped.flags, rip := address base 14}
  have loadEq : step loadCapacity s = grabbed := by
    simp [loadCapacity, grabbed, cap, address, step, Cpu.stopped, Op.lockIllegal, live,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg,
      Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, pc]
  have cmp4Eq : step (cmpCapacity 4) grabbed = checked4 := by
    simp [cmpCapacity, grabbed, checked4, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      Regs.get, qmask, address, BitVec.add_assoc]
  have step0 := at_step (off := 0) (ins := loadCapacity) loaded
    (show s.rip = address base 0 by simpa [address] using pc) live
    (by rw [pc]; simpa [address] using apart 0 (by decide)) (by decide +kernel) (by decide +kernel)
  rw [loadEq] at step0
  have step4 := at_step (off := 4) (ins := cmpCapacity 4) (s := grabbed) loaded
    rfl live (apart 4 (by decide)) (by decide +kernel) (by decide +kernel)
  rw [cmp4Eq] at step4
  have step8 := at_step (off := 8) (ins := acceptFour) (s := checked4) loaded
    rfl live (apart 8 (by decide)) (by decide +kernel) (by decide +kernel)
  by_cases four : cap = 4
  · have yes : Cc.eval .e checked4.flags = true := by simp [checked4, Cc.eval, zf_sub, show cap = 4#64 from four]
    have dest : checked4.rip + BitVec.ofNat 64 2 + 10 = address base 20 := by
      change address base 8 + BitVec.ofNat 64 2 + 10 = _
      rw [address_next base 8 2]
      exact address_next base 10 10
    rw [show step acceptFour checked4 = {checked4 with rip := address base 20} from
      branch_taken checked4 live .e 10 2 _ yes dest canon] at step8
    refine ⟨_, _, .next step0 (.next step4 (.next step8 (.nil _))), by change 3 ≤ 5; decide, ?_, rfl, live, rfl, rfl⟩
    simp [capacityTrace, cap] at four ⊢
    simp [four, observe, loadCapacity, cmpCapacity, acceptFour, operandAddress, Ea.addr, Ea.offset,
      Regs.get, grabbed, checked4, pc, address, siteObservation]
  · have six : cap = 6 := supported.resolve_left four
    have no : Cc.eval .e checked4.flags = false := by simp [checked4, Cc.eval, zf_sub, show cap ≠ 4#64 from four]
    rw [show step acceptFour checked4 = skipped from
      branch_skipped checked4 live .e 10 2 _ no (address_next base 8 2)] at step8
    have cmp6Eq : step (cmpCapacity 6) skipped = checked6 := by
      simp [cmpCapacity, grabbed, checked4, skipped, checked6, step, Cpu.stopped, live,
        Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags,
        Cpu.setRip, Value.trunc, Size.mask, Regs.get, qmask, address, BitVec.add_assoc]
    have step10 := at_step (off := 10) (ins := cmpCapacity 6) (s := skipped) loaded
      rfl live (apart 10 (by decide)) (by decide +kernel) (by decide +kernel)
    rw [cmp6Eq] at step10
    have step14 := at_step (off := 14) (ins := rejectUnsupported) (s := checked6) loaded
      rfl live (apart 14 (by decide)) (by decide +kernel) (by decide +kernel)
    have noBad : Cc.eval .ne checked6.flags = false := by simp [checked6, Cc.eval, zf_sub, show cap = 6#64 from six]
    rw [show step rejectUnsupported checked6 = {checked6 with rip := address base 20} from
      branch_skipped checked6 live .ne 266 6 _ noBad (address_next base 14 6)] at step14
    refine ⟨_, _, .next step0 (.next step4 (.next step8 (.next step10 (.next step14 (.nil _))))),
      by change 5 ≤ 5; decide, ?_, rfl, live, rfl, rfl⟩
    have bad : s.mem.readSize .q (s.regs.rsi+16) ≠ 4 := four
    unfold capacityTrace
    rw [if_neg bad]
    simp [observe, loadCapacity, cmpCapacity, acceptFour, rejectUnsupported,
      operandAddress, Ea.addr, Ea.offset, Regs.get, grabbed, checked4, skipped, checked6, pc, address, siteObservation]

private theorem byteMask (byte : BitVec 8) : byte.zeroExtend 64 &&& 0xff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt byte.isLt]

private theorem dwordMask (byte : BitVec 8) :
    byte.zeroExtend 64 &&& 0xffffffff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 32 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have h := byte.isLt; omega)]

private theorem loadCount (s : Cpu) (live : s.ms = none) :
    step ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩ s =
      {s with regs := {s.regs with rax := (s.mem.read s.regs.rdi).zeroExtend 64}, rip := s.rip + 3} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set, Value.zext,
    Value.trunc, Value.writeView, Size.mask, Size.bytes, byteMask, dwordMask]

theorem cmp_regs (s : Cpu) (live : s.ms = none) (a b : GPR)
    (width : Nat) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), width⟩ s =
      {
        s with
          flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags,
          rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, qmask]

theorem load_q (s : Cpu) (live : s.ms = none) (dst src : GPR)
    (disp : Val) (width : Nat) :
    step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := disp}), width⟩ s =
      {
        s with
          regs := s.regs.set dst (s.mem.readSize .q (s.regs.get src + disp)),
          rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr,
    Ea.offset, Value.writeView]

def entryCount (s : Cpu) : Val := (s.mem.read s.regs.rdi).zeroExtend 64

set_option maxHeartbeats 650000 in
/-- The common validation block reads only the original list count and request. -/
theorem validation_entry (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 20) (live : s.ms = none)
    (apart : ∀ off ∈ ([20, 23, 26, 32, 36, 39, 42] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 286) = true) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 7 ∧
      trace = validationTrace base s.regs.rdi s.regs.rsi (s.regs.r9.toNat < (entryCount s).toNat) ∧
      t.ms = none ∧ t.mem = s.mem ∧
      (∀ r, preserved r ∨ r = .rsp → t.regs.get r = s.regs.get r) ∧
      (if (s.regs.r9.toNat < (entryCount s).toNat) ∨
        ((s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat)
       then t.rip = address base 286
       else t.rip = address base 48 ∧ t.regs =
         {
           s.regs with
             rax := entryCount s, rdx := s.mem.readSize .q (s.regs.rsi + 8),
             rsi := s.mem.readSize .q s.regs.rsi}) := by
  let p23 := {s with regs := {s.regs with rax := entryCount s}, rip := address base 23}
  let p26 := {
    p23 with
      flags := Flags.sub .q p23.regs.rax p23.regs.r9 p23.flags,
      rip := address base 26}
  let badCount := {p26 with rip := address base 286}
  let p32 := {p26 with rip := address base 32}
  let p36 := {
    p32 with
      regs := {p32.regs with rdx := s.mem.readSize .q (s.regs.rsi + 8)},
      rip := address base 36}
  let p39 := {
    p36 with
      regs := {p36.regs with rsi := s.mem.readSize .q s.regs.rsi},
      rip := address base 39}
  let p42 := {
    p39 with
      flags := Flags.sub .q p39.regs.rsi p39.regs.rdx p39.flags,
      rip := address base 42}
  have p26Keep (r : GPR) (keep : preserved r ∨ r = .rsp) : p26.regs.get r = s.regs.get r := by
    rcases keep with (h | h | h | h | h | h) | h <;> subst r <;> rfl
  have p42Keep (r : GPR) (keep : preserved r ∨ r = .rsp) : p42.regs.get r = s.regs.get r := by
    rcases keep with (h | h | h | h | h | h) | h <;> subst r <;> rfl
  have decoded20 : decode (image.drop 20) =
      some ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩ := by decide +kernel
  have step20 := at_step loaded pc live (by rw [pc]; exact apart 20 (by decide))
    (by decide +kernel) decoded20
  rw [loadCount s live, pc, show address base 20 + 3 = address base 23 from address_next base 20 3] at step20
  change transition base cont s _ p23 at step20
  have cmp23 := cmp_regs p23 live .rax .r9 3
  rw [show p23.rip = address base 23 from rfl, address_next base 23 3] at cmp23
  have step23 := at_step (off := 23) (s := p23) loaded rfl live (apart 23 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 23) = some ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩)
  rw [cmp23] at step23
  change transition base cont p23 _ p26 at step23
  have step26 := at_step (off := 26) (s := p26) loaded rfl live (apart 26 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 26) = some ⟨.jcc .a 254, 6⟩)
  have countTest : Cc.eval .a p26.flags = decide (s.regs.r9.toNat < (entryCount s).toNat) :=
    above_sub _ _ _
  by_cases hc : s.regs.r9.toNat < (entryCount s).toNat
  · have dst : p26.rip + BitVec.ofNat 64 6 + 254 = address base 286 := by
      change address base 26 + BitVec.ofNat 64 6 + 254 = _
      rw [address_next base 26 6]
      exact address_next base 32 254
    rw [branch_taken p26 live .a 254 6 _ (by simp [countTest, hc]) dst canon] at step26
    change transition base cont p26 _ badCount at step26
    refine ⟨badCount, _, .next step20 (.next step23 (.next step26 (.nil _))),
      by change 3 ≤ 7; decide, ?_, live, rfl, p26Keep, by simp [hc, badCount]⟩
    simp [validationTrace, hc, observe, operandAddress, Ea.addr, Ea.offset, Regs.get, pc, p23, p26, siteObservation, Size.bytes]
  rw [branch_skipped p26 live .a 254 6 _ (by simp [countTest, hc])
    (address_next base 26 6)] at step26
  change transition base cont p26 _ p32 at step26
  have step32 := at_step (off := 32) (s := p32) loaded rfl live (apart 32 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 32) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩)
  rw [load_q p32 live .rdx .rsi 8 4, show p32.rip = address base 32 from rfl,
    address_next base 32 4] at step32
  change transition base cont p32 _ p36 at step32
  have step36 := at_step (off := 36) (s := p36) loaded rfl live (apart 36 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 36) = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩)
  rw [load_q p36 live .rsi .rsi 0 3, show p36.rip = address base 36 from rfl,
    address_next base 36 3,
    show p36.regs.get .rsi + (0 : Val) = p36.regs.get .rsi from BitVec.add_zero _] at step36
  change transition base cont p36 _ p39 at step36
  have step39 := at_step (off := 39) (s := p39) loaded rfl live (apart 39 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 39) = some ⟨.bin .cmp .q (.reg .rsi) (.reg .rdx), 3⟩)
  rw [cmp_regs p39 live .rsi .rdx 3, show p39.rip = address base 39 from rfl,
    address_next base 39 3] at step39
  change transition base cont p39 _ p42 at step39
  have step42 := at_step (off := 42) (s := p42) loaded rfl live (apart 42 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 42) = some ⟨.jcc .a 238, 6⟩)
  have endTest : Cc.eval .a p42.flags =
      decide ((s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat) :=
    above_sub _ _ _
  let badEnd := {p42 with rip := address base 286}
  let good := {p42 with rip := address base 48}
  by_cases he : (s.mem.readSize .q (s.regs.rsi + 8)).toNat <
      (s.mem.readSize .q s.regs.rsi).toNat
  · have dst : p42.rip + BitVec.ofNat 64 6 + 238 = address base 286 := by
      change address base 42 + BitVec.ofNat 64 6 + 238 = _
      rw [address_next base 42 6]
      exact address_next base 48 238
    rw [branch_taken p42 live .a 238 6 _ (endTest.trans (decide_eq_true he)) dst canon] at step42
    change transition base cont p42 _ badEnd at step42
    refine ⟨badEnd, _, .next step20 (.next step23 (.next step26 (.next step32
      (.next step36 (.next step39 (.next step42 (.nil _))))))),
      by change 7 ≤ 7; decide, ?_, live, rfl, p42Keep, by rw [if_pos (Or.inr he)]⟩
    simp [validationTrace, hc, observe, operandAddress, Ea.addr, Ea.offset, Regs.get, pc,
      p23, p26, p32, p36, p39, p42, siteObservation, Size.bytes]
  · rw [branch_skipped p42 live .a 238 6 _ (endTest.trans (decide_eq_false he))
      (address_next base 42 6)] at step42
    change transition base cont p42 _ good at step42
    refine ⟨good, _, .next step20 (.next step23 (.next step26 (.next step32
      (.next step36 (.next step39 (.next step42 (.nil _))))))),
      by change 7 ≤ 7; decide, ?_, live, rfl, p42Keep, ?_⟩
    · simp [validationTrace, hc, observe, operandAddress, Ea.addr, Ea.offset, Regs.get, pc,
        p23, p26, p32, p36, p39, p42, siteObservation, Size.bytes]
    · rw [if_neg (by exact fun bad => bad.elim hc he)]
      exact ⟨rfl, rfl⟩

/-- The fetched cursor setup computes the first and one-past-last slot. -/
theorem scan_entry (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 48) (live : s.ms = none)
    (apart : ∀ off ∈ ([48, 52, 55, 59] : List Nat), address base off ≠ cont) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 4 ∧ trace = cursorTrace base ∧
      t.rip = address base 62 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rcx := s.regs.rdi + 8
        r8 := (s.regs.rax <<< 4) + (s.regs.rdi + 8)} := by
  let p52 := {s with regs := {s.regs with rcx := s.regs.rdi + 8}, rip := address base 52}
  let p55 := {p52 with regs := {p52.regs with r8 := s.regs.rax}, rip := address base 55}
  let stepShift : Instr := ⟨.shift .shl .q (.reg .r8) (.imm8 4), 4⟩
  let p59 :=
    let (cf, u) := p55.undefBit
    let (ofl, v) := u.undefBit
    let (af, w) := v.undefBit
    {w with
      regs := {p55.regs with r8 := s.regs.rax <<< (4 : Nat)}
      flags := Flags.shiftFlags .shl .q p55.regs.r8 (s.regs.rax <<< (4 : Nat)) 4 cf ofl af w.flags
      rip := address base 59}
  let p62 := {p59 with
    regs := {p59.regs with r8 := (s.regs.rax <<< 4) + (s.regs.rdi + 8)}
    flags := Flags.add .q p59.regs.r8 p59.regs.rcx p59.flags
    rip := address base 62}
  have eq48 : step ⟨.lea .q .rcx {base := some .rdi, disp := 8}, 4⟩ s = p52 := by
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip, Regs.set,
      Ea.offset, Regs.get, Value.writeView, p52, pc, address, BitVec.add_assoc]
  have step48 := at_step loaded pc live (pc ▸ apart 48 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 48) =
      some ⟨.lea .q .rcx {base := some .rdi, disp := 8}, 4⟩)
  rw [eq48] at step48
  have eq52 : step ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ p52 = p55 := by
    simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set,
      Value.writeView, Cpu.getReg, Regs.get, Value.trunc, Size.mask, qmask, live, p52, p55, address, BitVec.add_assoc]
  have step52 := at_step (off := 52) (s := p52) loaded rfl live (apart 52 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 52) = some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩)
  rw [eq52] at step52
  have eq55 : step stepShift p55 = p59 := by
    simp [stepShift, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, qmask, Flags.shiftCount,
      p55, p52, p59, address, BitVec.add_assoc]
  have live59 : p59.ms = none := by simpa [p59, p55, p52, Cpu.undefBit] using live
  have mem59 : p59.mem = s.mem := by simp [p59, p55, p52, Cpu.undefBit]
  have step55 := at_step (off := 55) (s := p55) loaded rfl live (apart 55 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 55) = some stepShift)
  rw [eq55] at step55
  have eq59 : step ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩ p59 = p62 := by
    simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qmask, Flags.addResult,
      p62, p59, p55, p52, address, BitVec.add_assoc, Cpu.undefBit, live]
  have step59 := at_step (off := 59) (s := p59)
    (mem59.symm ▸ loaded) rfl live59 (apart 59 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 59) = some ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩)
  rw [eq59] at step59
  refine ⟨p62, _, .next step48 (.next step52 (.next step55 (.next step59 (.nil _)))),
    rfl, ?_, rfl, live59, mem59, rfl⟩
  simp [cursorTrace, siteObservation, observe, pc, p52, p55, p59, stepShift, operandAddress]

private theorem cmp_slot_end (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rcx, disp := 8}) (.reg .rsi), 4⟩ s =
      {s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rsi s.flags
        rip := s.rip + 4} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, qmask]

private theorem add_cursor (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.imm 16), 4⟩ s =
      {s with
        regs := {s.regs with rcx := s.regs.rcx + 16}
        flags := Flags.add .q s.regs.rcx 16 s.flags
        rip := s.rip + 4} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qmask, Flags.addResult]

/-- A strictly earlier interval advances the cursor by one slot using fetched instructions. -/
theorem scan_skip (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 62) (live : s.ms = none)
    (apart : ∀ off ∈ ([62, 65, 67, 71, 73, 77] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 62) = true)
    (inList : s.regs.rcx ≠ s.regs.r8)
    (before : (s.mem.readSize .q (s.regs.rcx + 8)).toNat < s.regs.rsi.toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 6 ∧ trace = scanSkipTrace base s.regs.rcx ∧
      t.rip = s.rip ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rcx := s.regs.rcx + 16} ∧
      trace.flatMap (·.data) = [⟨.read, s.regs.rcx + 8, 8⟩] := by
  let p65 := {s with
    flags := Flags.sub .q s.regs.rcx s.regs.r8 s.flags
    rip := address base 65}
  let p67 := {p65 with rip := address base 67}
  let p71 := {p67 with
    flags := Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rsi p67.flags
    rip := address base 71}
  let p73 := {p71 with rip := address base 73}
  let p77 := {p73 with
    flags := Flags.add .q s.regs.rcx 16 p73.flags
    regs := {s.regs with rcx := s.regs.rcx + 16}
    rip := address base 77}
  let t := {p77 with rip := address base 62}
  have step62 := at_step loaded pc live (pc ▸ apart 62 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 62) = some ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩)
  rw [cmp_regs s live .rcx .r8 3, pc, address_next base 62 3] at step62
  change transition base cont s _ p65 at step62
  have step65 := at_step (off := 65) (s := p65) loaded rfl live (apart 65 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 65) = some ⟨.jcc .e 71, 2⟩)
  have notEnd : Cc.eval .e p65.flags = false := by simp [p65, Cc.eval, zf_sub, inList]
  rw [branch_skipped p65 live .e 71 2 _ notEnd (address_next base 65 2)] at step65
  change transition base cont p65 _ p67 at step65
  have step67 := at_step (off := 67) (s := p67) loaded rfl live (apart 67 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 67) =
      some ⟨.bin .cmp .q (.mem {base := some .rcx, disp := 8}) (.reg .rsi), 4⟩)
  rw [cmp_slot_end p67 live, show p67.rip = address base 67 from rfl,
    show address base 67 + 4 = address base 71 from address_next base 67 4] at step67
  change transition base cont p67 _ p71 at step67
  have step71 := at_step (off := 71) (s := p71) loaded rfl live (apart 71 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 71) = some ⟨.jcc .ae 6, 2⟩)
  have earlier : Cc.eval .ae p71.flags = false := by
    change (!(Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rsi p67.flags).cf) = false
    have carry : (Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rsi p67.flags).cf =
        decide ((s.mem.readSize .q (s.regs.rcx + 8)).toNat < s.regs.rsi.toNat) := by
      simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]
    rw [carry, decide_eq_true before]
    rfl
  rw [branch_skipped p71 live .ae 6 2 _ earlier (address_next base 71 2)] at step71
  change transition base cont p71 _ p73 at step71
  have step73 := at_step (off := 73) (s := p73) loaded rfl live (apart 73 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 73) = some ⟨.bin .add .q (.reg .rcx) (.imm 16), 4⟩)
  rw [add_cursor p73 live, show p73.rip = address base 73 from rfl,
    show address base 73 + 4 = address base 77 from address_next base 73 4] at step73
  change transition base cont p73 _ p77 at step73
  have step77 := at_step (off := 77) (s := p77) loaded rfl live (apart 77 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 77) = some ⟨.jmp (.rel (-17)), 2⟩)
  have target : p77.rip + 2#64 + 18446744073709551599#64 = address base 62 := by
    change (base + 77#64) + 2#64 + (-17) = base + 62#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have jump : step ⟨.jmp (.rel (-17)), 2⟩ p77 = t := by
    simp [step, Cpu.stopped, show p77.ms = none from live, Op.lockIllegal, Cpu.setRipChecked,
      target, canon, t]
  rw [jump] at step77
  refine ⟨t, _, .next step62 (.next step65 (.next step67 (.next step71
    (.next step73 (.next step77 (.nil _)))))), rfl, ?_, pc.symm, live, rfl, rfl, ?_⟩
  · simp [scanSkipTrace, scanStopTrace, siteObservation, observe, operandAddress, Ea.addr, Ea.offset,
      Regs.get, pc, p65, p67, p71, p73, p77, Size.bytes]
  · simp [observe, operandAddress, Ea.addr, Ea.offset, Regs.get, p67, p65, Size.bytes]

/-- The fetched prefix scan stops before inserting or coalescing. -/
theorem scan_stop (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 62) (live : s.ms = none)
    (apart : ∀ off ∈ ([62, 65, 67, 71] : List Nat), address base off ≠ cont)
    (canon : ∀ off ∈ ([79, 138] : List Nat), canonical (address base off) = true)
    (stop : s.regs.rcx = s.regs.r8 ∨
      s.regs.rsi.toNat ≤ (s.mem.readSize .q (s.regs.rcx + 8)).toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 4 ∧
      trace = scanStopTrace base s.regs.rcx (decide (s.regs.rcx = s.regs.r8)) ∧
      t.rip = address base (if s.regs.rcx = s.regs.r8 then 138 else 79) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  let p65 := {s with
    flags := Flags.sub .q s.regs.rcx s.regs.r8 s.flags
    rip := address base 65}
  let p67 := {p65 with rip := address base 67}
  let p71 := {p67 with
    flags := Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rsi p67.flags
    rip := address base 71}
  have step62 := at_step loaded pc live (pc ▸ apart 62 (by decide))
    (by decide +kernel) (by decide +kernel :
      decode (image.drop 62) = some ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩)
  rw [cmp_regs s live .rcx .r8 3, pc, address_next base 62 3] at step62
  change transition base cont s _ p65 at step62
  have step65 := at_step (off := 65) (s := p65) loaded rfl live (apart 65 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 65) = some ⟨.jcc .e 71, 2⟩)
  by_cases exhausted : s.regs.rcx = s.regs.r8
  · have yes : Cc.eval .e p65.flags = true := by simp [p65, Cc.eval, zf_sub, exhausted]
    have dst : p65.rip + BitVec.ofNat 64 2 + 71 = address base 138 := by
      change address base 65 + BitVec.ofNat 64 2 + 71 = _
      rw [address_next base 65 2]
      exact address_next base 67 71
    rw [branch_taken p65 live .e 71 2 _ yes dst (canon 138 (by decide))] at step65
    refine ⟨_, _, .next step62 (.next step65 (.nil _)), by change 2 ≤ 4; decide,
      ?_, by rw [if_pos exhausted], live, rfl, rfl⟩
    simp [scanStopTrace, exhausted, siteObservation, observe, pc, p65, operandAddress]
  have no : Cc.eval .e p65.flags = false := by simp [p65, Cc.eval, zf_sub, exhausted]
  rw [branch_skipped p65 live .e 71 2 _ no (address_next base 65 2)] at step65
  change transition base cont p65 _ p67 at step65
  have step67 := at_step (off := 67) (s := p67) loaded rfl live (apart 67 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 67) =
      some ⟨.bin .cmp .q (.mem {base := some .rcx, disp := 8}) (.reg .rsi), 4⟩)
  rw [cmp_slot_end p67 live, show p67.rip = address base 67 from rfl,
    show address base 67 + 4 = address base 71 from address_next base 67 4] at step67
  change transition base cont p67 _ p71 at step67
  have step71 := at_step (off := 71) (s := p71) loaded rfl live (apart 71 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 71) = some ⟨.jcc .ae 6, 2⟩)
  have yes : Cc.eval .ae p71.flags = true := by
    change (!(Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rsi p67.flags).cf) = true
    have carry : (Flags.sub .q (s.mem.readSize .q (s.regs.rcx + 8)) s.regs.rsi p67.flags).cf =
        decide ((s.mem.readSize .q (s.regs.rcx + 8)).toNat < s.regs.rsi.toNat) := by
      simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]
    rw [carry, decide_eq_false (Nat.not_lt_of_ge (stop.resolve_left exhausted))]
    rfl
  have dst : p71.rip + BitVec.ofNat 64 2 + 6 = address base 79 := by
    change address base 71 + BitVec.ofNat 64 2 + 6 = _
    rw [address_next base 71 2]
    exact address_next base 73 6
  rw [branch_taken p71 live .ae 6 2 _ yes dst (canon 79 (by decide))] at step71
  refine ⟨_, _, .next step62 (.next step65 (.next step67 (.next step71 (.nil _)))),
    by change 4 ≤ 4; decide, ?_, by rw [if_neg exhausted], live, rfl, rfl⟩
  simp [scanStopTrace, exhausted, siteObservation, observe, pc, p65, p67, p71,
    operandAddress, Ea.addr, Ea.offset, Regs.get, Size.bytes]

/-- The first candidate's unsigned start decides insertion versus coalescing. -/
theorem classify_candidate (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 79) (live : s.ms = none)
    (apart : ∀ off ∈ ([79, 82, 85] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 138) = true) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 3 ∧ trace = classifyTrace base s.regs.rcx ∧
      t.rip = address base (if s.regs.rdx.toNat <
        (s.mem.readSize .q s.regs.rcx).toNat then 138 else 87) ∧
      t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with r10 := s.mem.readSize .q s.regs.rcx} := by
  let candidate := s.mem.readSize .q s.regs.rcx
  let p82 := {s with regs := {s.regs with r10 := candidate}, rip := address base 82}
  let p85 := {p82 with
    flags := Flags.sub .q candidate s.regs.rdx s.flags
    rip := address base 85}
  have step79 := at_step loaded pc live (pc ▸ apart 79 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 79) =
      some ⟨.mov .q (.reg .r10) (.mem {base := some .rcx}), 3⟩)
  rw [load_q s live .r10 .rcx 0 3, pc, address_next base 79 3,
    show s.regs.get .rcx + (0 : Val) = s.regs.get .rcx from BitVec.add_zero _] at step79
  change transition base cont s _ p82 at step79
  have step82 := at_step (off := 82) (s := p82) loaded rfl live (apart 82 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 82) =
      some ⟨.bin .cmp .q (.reg .r10) (.reg .rdx), 3⟩)
  rw [cmp_regs p82 live .r10 .rdx 3, show p82.rip = address base 82 from rfl,
    address_next base 82 3] at step82
  change transition base cont p82 _ p85 at step82
  have step85 := at_step (off := 85) (s := p85) loaded rfl live (apart 85 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 85) = some ⟨.jcc .a 51, 2⟩)
  have test : Cc.eval .a p85.flags = decide (s.regs.rdx.toNat < candidate.toNat) :=
    above_sub _ _ _
  by_cases disjoint : s.regs.rdx.toNat < candidate.toNat
  · have dst : p85.rip + BitVec.ofNat 64 2 + 51 = address base 138 := by
      change address base 85 + BitVec.ofNat 64 2 + 51 = _
      rw [address_next base 85 2]
      exact address_next base 87 51
    rw [branch_taken p85 live .a 51 2 _ (test.trans (decide_eq_true disjoint)) dst canon] at step85
    refine ⟨_, _, .next step79 (.next step82 (.next step85 (.nil _))), rfl,
      ?_, by rw [if_pos disjoint], live, rfl, rfl⟩
    simp [classifyTrace, siteObservation, observe, pc, p82, p85, operandAddress, Ea.addr, Ea.offset, Regs.get, Size.bytes]
  · rw [branch_skipped p85 live .a 51 2 _ (test.trans (decide_eq_false disjoint))
      (address_next base 85 2)] at step85
    refine ⟨_, _, .next step79 (.next step82 (.next step85 (.nil _))), rfl,
      ?_, by rw [if_neg disjoint], live, rfl, rfl⟩
    simp [classifyTrace, siteObservation, observe, pc, p82, p85, operandAddress, Ea.addr, Ea.offset, Regs.get, Size.bytes]

/-- The full disjoint ACK path retires a status-1 return without writing list bytes. -/
theorem reject_full_ack (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 138) (live : s.ms = none)
    (apart : ∀ off ∈ ([138, 141, 174, 178, 292, 297] : List Nat), address base off ≠ cont)
    (canon : ∀ off ∈ ([174, 292] : List Nat), canonical (address base off) = true)
    (count : s.regs.rax = 6) (capacity : s.regs.r9 = 6)
    (saved : s.mem.readSize .q s.regs.rsp = cont) (targetCanonical : canonical cont = true) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 6 ∧ trace = fullAckTailTrace base s.regs.rsp ∧
      t.rip = cont ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
      t.regs.rax = 1 ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  let p141 := {s with
    flags := Flags.sub .q s.regs.rax s.regs.r9 s.flags
    rip := address base 141}
  let p174 := {p141 with rip := address base 174}
  let p178 := {p174 with
    flags := Flags.sub .q s.regs.r9 4 p174.flags
    rip := address base 178}
  let p292 := {p178 with rip := address base 292}
  have step138 := at_step loaded pc live (pc ▸ apart 138 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 138) =
      some ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩)
  rw [cmp_regs s live .rax .r9 3, pc, address_next base 138 3] at step138
  change transition base cont s _ p141 at step138
  have step141 := at_step (off := 141) (s := p141) loaded rfl live (apart 141 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 141) = some ⟨.jcc .e 31, 2⟩)
  have full : Cc.eval .e p141.flags = true := by simp [p141, Cc.eval, zf_sub, count, capacity]
  have target174 : p141.rip + BitVec.ofNat 64 2 + 31 = address base 174 := by
    change address base 141 + BitVec.ofNat 64 2 + 31 = _
    rw [address_next base 141 2]
    exact address_next base 143 31
  rw [branch_taken p141 live .e 31 2 _ full target174 (canon 174 (by decide))] at step141
  change transition base cont p141 _ p174 at step141
  have step174 := at_step (off := 174) (s := p174) loaded rfl live (apart 174 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 174) = some (cmpCapacity 4))
  have eq174 : step (cmpCapacity 4) p174 = p178 := by
    simp [cmpCapacity, step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, qmask,
      Regs.get, p174, p141, p178, address, live, BitVec.add_assoc]
  rw [eq174] at step174
  have step178 := at_step (off := 178) (s := p178) loaded rfl live (apart 178 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 178) = some ⟨.jcc .ne 112, 2⟩)
  have isAck : Cc.eval .ne p178.flags = true := by
    simp [p178, Cc.eval, zf_sub, show s.regs.r9 = 6#64 from capacity]
  have target292 : p178.rip + BitVec.ofNat 64 2 + 112 = address base 292 := by
    change address base 178 + BitVec.ofNat 64 2 + 112 = _
    rw [address_next base 178 2]
    exact address_next base 180 112
  rw [branch_taken p178 live .ne 112 2 _ isAck target292 (canon 292 (by decide))] at step178
  change transition base cont p178 _ p292 at step178
  obtain ⟨t, tail, exits, tailLen, _, shape, tPc, tLive, tSp, tMem, tStatus, tPreserved⟩ :=
    fetched_rejection base cont p292 292 1 (.inr ⟨rfl, rfl⟩) loaded rfl live
      (apart 292 (by decide)) (apart 297 (by decide)) saved targetCanonical
  refine ⟨t, _, .next step138 (.next step141 (.next step174 (.next step178 exits))),
    ?_, ?_, tPc, tLive, tSp, tMem, tStatus, tPreserved⟩
  · simp [tailLen]
  · rw [shape]
    simp [fullAckTailTrace, observe, pc, p141, p174, p178, p292, cmpCapacity,
      siteObservation, operandAddress]

theorem chain_join {base cont : Val} {s t u : Cpu} {left right : List Obs}
    (first : Chain (transition base cont) s left t)
    (second : Chain (transition base cont) t right u) :
    Chain (transition base cont) s (left ++ right) u := by
  induction first with
  | nil => exact second
  | next head _ ih => exact .next head (ih second)

private theorem slot_next (ptr : Val) (n : Nat) :
    ptr + 16 + BitVec.ofNat 64 (16 * n) = ptr + BitVec.ofNat 64 (16 * (n + 1)) := by
  rw [BitVec.add_assoc]
  change ptr + (BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * n)) = _
  rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm 16]

/-- An arbitrary prefix of strictly earlier slots leaves every other register unchanged. -/
theorem scan_prefix (base cont : Val) (s : Cpu) (length : Nat)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 62) (live : s.ms = none)
    (apart : ∀ off ∈ ([62, 65, 67, 71, 73, 77] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 62) = true)
    (active : ∀ i < length, s.regs.rcx + BitVec.ofNat 64 (16 * i) ≠ s.regs.r8)
    (earlier : ∀ i < length,
      (s.mem.readSize .q (s.regs.rcx + BitVec.ofNat 64 (16 * i) + 8)).toNat < s.regs.rsi.toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 6 * length ∧ trace = scanPrefixTrace base length s.regs.rcx ∧
      t.rip = s.rip ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rcx := s.regs.rcx + BitVec.ofNat 64 (16 * length)} := by
  induction length generalizing s with
  | zero =>
    refine ⟨s, [], .nil _, rfl, rfl, rfl, live, rfl, ?_⟩
    change s.regs = {s.regs with rcx := s.regs.rcx + 0#64}
    simp
  | succ n ih =>
    have firstActive : s.regs.rcx ≠ s.regs.r8 := by
      have h := active 0 (by omega)
      change s.regs.rcx + 0#64 ≠ s.regs.r8 at h
      simpa using h
    have firstEarlier : (s.mem.readSize .q (s.regs.rcx + 8)).toNat < s.regs.rsi.toNat := by
      have h := earlier 0 (by omega)
      change (s.mem.readSize .q (s.regs.rcx + 0#64 + 8)).toNat < s.regs.rsi.toNat at h
      simpa only [BitVec.add_zero] using h
    obtain ⟨mid, seen, first, firstLen, firstShape, midPc, midLive, midMem, midRegs, _⟩ :=
      scan_skip base cont s loaded pc live apart canon firstActive firstEarlier
    have restActive : ∀ i < n, mid.regs.rcx + BitVec.ofNat 64 (16 * i) ≠ mid.regs.r8 := by
      intro i hi
      rw [midRegs]
      change s.regs.rcx + 16 + BitVec.ofNat 64 (16 * i) ≠ s.regs.r8
      rw [slot_next]
      exact active (i + 1) (by omega)
    have restEarlier : ∀ i < n,
        (mid.mem.readSize .q (mid.regs.rcx + BitVec.ofNat 64 (16 * i) + 8)).toNat <
          mid.regs.rsi.toNat := by
      intro i hi
      rw [midMem, midRegs]
      change (s.mem.readSize .q (s.regs.rcx + 16 + BitVec.ofNat 64 (16 * i) + 8)).toNat <
        s.regs.rsi.toNat
      rw [slot_next]
      exact earlier (i + 1) (by omega)
    obtain ⟨t, suffix, rest, restLen, restShape, tPc, tLive, tMem, tRegs⟩ :=
      ih mid (midMem.symm ▸ loaded) (midPc.trans pc) midLive restActive restEarlier
    refine ⟨t, seen ++ suffix, chain_join first rest, ?_, ?_,
      tPc.trans midPc, tLive, tMem.trans midMem, ?_⟩
    · rw [List.length_append, firstLen, restLen]
      omega
    · rw [firstShape, restShape, scanPrefixTrace, midRegs]
    · rw [tRegs, midRegs]
      change {s.regs with rcx := s.regs.rcx + 16 + BitVec.ofNat 64 (16 * n)} = _
      rw [slot_next]

/-- Every invalid request reaches the fetched status-2 return with no writes. -/
theorem run_invalid (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = base) (live : s.ms = none)
    (apart : ∀ off < 298, address base off ≠ cont)
    (canon : ∀ off ∈ offsets, canonical (address base off) = true)
    (saved : s.mem.readSize .q s.regs.rsp = cont) (targetCanonical : canonical cont = true)
    (invalid : let capacity := s.mem.readSize .q (s.regs.rsi + 16)
      (capacity ≠ 4 ∧ capacity ≠ 6) ∨ capacity.toNat < (entryCount s).toNat ∨
        (s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 14 ∧
      trace = invalidTrace base s.regs.rdi s.regs.rsi s.regs.rsp
        (s.mem.readSize .q (s.regs.rsi+16)) (entryCount s).toNat ∧
      t.rip = cont ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
      t.regs.rax = 2 ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  let cap := s.mem.readSize .q (s.regs.rsi + 16)
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address base off ≠ cont :=
    fun off member => apart off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  by_cases supported : cap = 4 ∨ cap = 6
  · obtain ⟨u, head, enter, hlen, hobs, uPc, uLive, uMem, uRegs⟩ :=
      supported_capacity_entry base cont s loaded pc live (bound _ (by decide +kernel))
        (canon 20 (by decide +kernel)) supported
    obtain ⟨v, checks, validate, clen, cobs, vLive, vMem, validation_preserves, validity⟩ :=
      validation_entry base cont u (uMem.symm ▸ loaded) uPc uLive (bound _ (by decide +kernel))
        (canon 286 (by decide +kernel))
    have reason : u.regs.r9.toNat < (entryCount u).toNat ∨
        (u.mem.readSize .q (u.regs.rsi + 8)).toNat < (u.mem.readSize .q u.regs.rsi).toNat := by
      unfold entryCount
      rw [uRegs, uMem]
      exact invalid.resolve_left (fun h => supported.elim h.1 h.2)
    rw [if_pos reason] at validity
    have vMem' := vMem.trans uMem
    have rsp : v.regs.rsp = s.regs.rsp := by
      exact (validation_preserves .rsp (.inr rfl)).trans (by rw [uRegs]; rfl)
    have consistent : v.mem.readSize .q v.regs.rsp = cont := by rwa [vMem', rsp]
    obtain ⟨t, tail, exits, tlen, _, tobs, tPc, tLive, tSp, tMem, status, tRegs⟩ :=
      fetched_rejection base cont v 286 2 (.inl ⟨rfl, rfl⟩) (vMem'.symm ▸ loaded)
        validity vLive (by rw [validity]; exact apart 286 (by decide))
        (apart 291 (by decide)) consistent targetCanonical
    refine ⟨t, head ++ checks ++ tail, chain_join (chain_join enter validate) exits, ?_, ?_,
      tPc, tLive, by rwa [rsp] at tSp, tMem.trans vMem', status, ?_⟩
    · simp only [List.length_append]
      omega
    · rw [hobs, cobs, tobs, rsp]
      unfold entryCount
      rw [uRegs, uMem]
      unfold invalidTrace
      have ok : s.mem.readSize .q (s.regs.rsi + 16) = 4 ∨ s.mem.readSize .q (s.regs.rsi + 16) = 6 := supported
      rw [if_pos ok]
    · intro r hold
      rw [tRegs r hold, validation_preserves r (.inl hold), uRegs]
      rcases hold with h | h | h | h | h | h <;> subst r <;> rfl
  · obtain ⟨t, trace, run, length, _, shape, tPc, tLive, sp, mem, status, regs⟩ :=
      unsupported_capacity_return base cont s loaded pc live (bound _ (by decide +kernel))
        (canon 286 (by decide +kernel)) saved targetCanonical (fun h => supported (.inl h))
        (fun h => supported (.inr h))
    refine ⟨t, trace, run, by omega, ?_, tPc, tLive, sp, mem, status, regs⟩
    rw [shape]
    unfold invalidTrace
    have bad : ¬ (s.mem.readSize .q (s.regs.rsi + 16) = 4 ∨ s.mem.readSize .q (s.regs.rsi + 16) = 6) := supported
    rw [if_neg bad, List.append_nil]

/-- Scalar setup preserves the original list, request and return-slot memory. -/
theorem enter_valid (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = base) (live : s.ms = none)
    (apart : ∀ off < 298, address base off ≠ cont)
    (canon : ∀ off ∈ offsets, canonical (address base off) = true)
    (supported : let cap := s.mem.readSize .q (s.regs.rsi + 16); cap = 4 ∨ cap = 6)
    (fits : (entryCount s).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 16)).toNat)
    (order : (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 8)).toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 16 ∧
      trace = validEntryTrace base s.regs.rdi s.regs.rsi (s.mem.readSize .q (s.regs.rsi+16)) ∧
      t.rip = address base 62 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rax := entryCount s
        r9 := s.mem.readSize .q (s.regs.rsi + 16)
        rdx := s.mem.readSize .q (s.regs.rsi + 8)
        rsi := s.mem.readSize .q s.regs.rsi
        rcx := s.regs.rdi + 8
        r8 := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * (entryCount s).toNat)} := by
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address base off ≠ cont :=
    fun off member => apart off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  obtain ⟨u, head, enter, hlen, hShape, uPc, uLive, uMem, uRegs⟩ :=
    supported_capacity_entry base cont s loaded pc live (bound _ (by decide +kernel))
      (canon 20 (by decide +kernel)) supported
  have uCount : entryCount u = entryCount s := by simp [entryCount, uMem, uRegs]
  obtain ⟨v, checks, validate, clen, cShape, vLive, vMem, _, validity⟩ :=
    validation_entry base cont u (uMem.symm ▸ loaded) uPc uLive (bound _ (by decide +kernel))
      (canon 286 (by decide +kernel))
  have good : ¬ (u.regs.r9.toNat < (entryCount u).toNat ∨
      (u.mem.readSize .q (u.regs.rsi + 8)).toNat < (u.mem.readSize .q u.regs.rsi).toNat) := by
    rw [uCount, uMem, uRegs]
    exact fun h => h.elim (Nat.not_lt_of_ge fits) (Nat.not_lt_of_ge order)
  rw [if_neg good] at validity
  obtain ⟨vPc, vRegs⟩ := validity
  have vMem' := vMem.trans uMem
  obtain ⟨w, cursors, setup, wlen, wShape, wPc, wLive, wMem, wRegs⟩ :=
    scan_entry base cont v (vMem'.symm ▸ loaded) vPc vLive (bound _ (by decide +kernel))
  refine ⟨w, head ++ checks ++ cursors, chain_join (chain_join enter validate) setup,
    ?_, ?_, wPc, wLive, wMem.trans vMem', ?_⟩
  · simp only [List.length_append]
    omega
  · rw [hShape, cShape, wShape, uCount, uRegs]
    unfold validEntryTrace validationTrace
    rw [if_neg (Nat.not_lt_of_ge fits)]
    rfl
  · rw [wRegs, vRegs, uCount, uMem, uRegs]
    have scaled : entryCount s <<< (4 : Nat) = BitVec.ofNat 64 (16 * (entryCount s).toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    change {s.regs with
      rax := entryCount s
      r9 := s.mem.readSize .q (s.regs.rsi + 16)
      rdx := s.mem.readSize .q (s.regs.rsi + 8)
      rsi := s.mem.readSize .q s.regs.rsi
      rcx := s.regs.rdi + 8
      r8 := (entryCount s <<< (4 : Nat)) + (s.regs.rdi + 8)} = _
    rw [scaled, BitVec.add_comm _ (s.regs.rdi + 8)]

set_option maxHeartbeats 2000000 in
/-- For a full, disjoint ACK insertion the machine path runs from entry through RET. -/
theorem run_full_ack (base cont : Val) (s : Cpu) (n : Nat)
    (loaded : HasImage base s.mem) (pc : s.rip = base) (live : s.ms = none)
    (apart : ∀ off < 298, address base off ≠ cont)
    (canon : ∀ off ∈ offsets, canonical (address base off) = true)
    (saved : s.mem.readSize .q s.regs.rsp = cont) (targetCanonical : canonical cont = true)
    (capacity : s.mem.readSize .q (s.regs.rsi + 16) = 6)
    (count : entryCount s = 6)
    (order : (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 8)).toNat)
    (nFits : n ≤ 6)
    (earlier : ∀ i < n, let a := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
      (s.mem.readSize .q (a + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat)
    (gap : n < 6 → let a := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * n)
      (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (a + 8)).toNat ∧
      (s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q a).toNat) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 65 ∧
      trace = scannedTrace base s.regs.rdi s.regs.rsi 6 n 6 ++ fullAckTailTrace base s.regs.rsp ∧
      t.rip = cont ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
      t.regs.rax = 1 ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address base off ≠ cont :=
    fun off member => apart off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have branches (xs : List Nat) (checked : xs.all (· ∈ offsets) = true) :
      ∀ off ∈ xs, canonical (address base off) = true :=
    fun off member => canon off (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have countFits : (entryCount s).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 16)).toNat := by
    rw [count, capacity]
    exact Nat.le_refl _
  obtain ⟨w, cursors, setup, wlen, wShape, wPc, wLive, wMem', wRegs⟩ :=
    enter_valid base cont s loaded pc live apart canon (Or.inr capacity) countFits order
  have wRegs' : w.regs = {s.regs with
      rax := 6
      r9 := 6
      rdx := s.mem.readSize .q (s.regs.rsi + 8)
      rsi := s.mem.readSize .q s.regs.rsi
      rcx := s.regs.rdi + 8
      r8 := s.regs.rdi + 104} := by
    rw [wRegs, capacity, count]
    change {s.regs with
      rax := 6
      r9 := 6
      rdx := s.mem.readSize .q (s.regs.rsi + 8)
      rsi := s.mem.readSize .q s.regs.rsi
      rcx := s.regs.rdi + 8
      r8 := s.regs.rdi + 8 + 96#64} = _
    rw [BitVec.add_assoc]
    rfl
  have pointer (i : Nat) (hi : i ≤ 6) :
      w.regs.rcx + BitVec.ofNat 64 (16 * i) = w.regs.r8 ↔ i = 6 := by
    rw [wRegs']
    change (s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i) = s.regs.rdi + 104) ↔ i = 6
    constructor
    · intro eq
      rw [BitVec.add_assoc] at eq
      have offsetEq : 8#64 + BitVec.ofNat 64 (16 * i) = 104#64 := by bv_omega
      have nh := congrArg BitVec.toNat offsetEq
      change (8#64 + BitVec.ofNat 64 (16 * i)).toNat = 104 at nh
      rw [show BitVec.ofNat 64 8 + BitVec.ofNat 64 (16 * i) =
          BitVec.ofNat 64 (8 + 16 * i) from (BitVec.ofNat_add _ _).symm,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + 16 * i < 2^64)] at nh
      omega
    · rintro rfl
      rw [BitVec.add_assoc]
      rfl
  have active (i : Nat) (hi : i < n) :
      w.regs.rcx + BitVec.ofNat 64 (16 * i) ≠ w.regs.r8 :=
    fun equal => by have := (pointer i (by omega)).mp equal; omega
  have earlier' (i : Nat) (hi : i < n) :
      (w.mem.readSize .q (w.regs.rcx + BitVec.ofNat 64 (16 * i) + 8)).toNat <
        w.regs.rsi.toNat := by
    rw [wMem', wRegs']
    exact earlier i hi
  obtain ⟨x, scanned, advance, xlen, xShape, xPc, xLive, xMem, xRegs⟩ :=
    scan_prefix base cont w n (wMem'.symm ▸ loaded) wPc wLive (bound _ (by decide +kernel))
      (canon 62 (by decide +kernel)) active earlier'
  have xMem' := xMem.trans wMem'
  have atEnd : x.regs.rcx = x.regs.r8 ↔ n = 6 := by
    rw [xRegs]
    exact pointer n nFits
  have stops : x.regs.rcx = x.regs.r8 ∨
      x.regs.rsi.toNat ≤ (x.mem.readSize .q (x.regs.rcx + 8)).toNat := by
    by_cases last : n = 6
    · exact Or.inl (atEnd.mpr last)
    · right
      rw [xMem', xRegs, wRegs']
      exact (gap (by omega)).1
  obtain ⟨y, selected, select, ylen, yShape, yPc, yLive, yMem, yRegs⟩ :=
    scan_stop base cont x (xMem'.symm ▸ loaded) (xPc.trans wPc) xLive
      (bound _ (by decide +kernel)) (branches _ (by decide +kernel)) stops
  have yMem' := yMem.trans xMem'
  have headRun := chain_join (chain_join setup advance) select
  have headBound : (cursors ++ scanned ++ selected).length ≤ 56 := by
    simp only [List.length_append]
    omega
  have eqEnd : decide (x.regs.rcx = x.regs.r8) = decide (n = 6) := by
    by_cases h : n = 6
    · simp [h, atEnd.mpr h]
    · have ne : x.regs.rcx ≠ x.regs.r8 := fun q => h (atEnd.mp q)
      simp [h, ne]
  have headShape : cursors ++ scanned ++ selected =
      validEntryTrace base s.regs.rdi s.regs.rsi 6 ++ scanPrefixTrace base n (s.regs.rdi+8) ++
        scanStopTrace base (s.regs.rdi+8+BitVec.ofNat 64 (16*n)) (decide (n=6)) := by
    rw [wShape, xShape, yShape, capacity, eqEnd, xRegs, wRegs']
  have finish {z : Cpu} {used : List Obs}
      (run : Chain (transition base cont) s used z) (len : used.length ≤ 59)
      (shape : used = scannedTrace base s.regs.rdi s.regs.rsi 6 n 6)
      (zPc : z.rip = address base 138) (zLive : z.ms = none) (zMem : z.mem = s.mem)
      (zRegs : ∃ regs : Regs, z.regs = {regs with
        rax := w.regs.rax
        r9 := w.regs.r9
        rsp := w.regs.rsp
        rbx := w.regs.rbx
        rbp := w.regs.rbp
        r12 := w.regs.r12
        r13 := w.regs.r13
        r14 := w.regs.r14
        r15 := w.regs.r15}) :
      ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length ≤ 65 ∧
      trace = scannedTrace base s.regs.rdi s.regs.rsi 6 n 6 ++ fullAckTailTrace base s.regs.rsp ∧
        t.rip = cont ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
        t.regs.rax = 1 ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
    obtain ⟨regs, zRegs⟩ := zRegs
    have zSaved : z.mem.readSize .q z.regs.rsp = cont := by
      rw [zMem, zRegs, wRegs']
      exact saved
    obtain ⟨t, returned, reject, rlen, rShape, tPc, tLive, tSp, tMem, status, preservedRegs⟩ :=
      reject_full_ack base cont z (zMem.symm ▸ loaded) zPc zLive (bound _ (by decide +kernel))
        (branches _ (by decide +kernel)) (by rw [zRegs, wRegs']) (by rw [zRegs, wRegs'])
        zSaved targetCanonical
    refine ⟨t, used ++ returned, chain_join run reject, ?_, ?_, tPc, tLive, ?_,
      tMem.trans zMem, status, ?_⟩
    · rw [List.length_append, rlen]
      omega
    · rw [shape, rShape, zRegs, wRegs']
    · rw [tSp, zRegs, wRegs']
    · intro r h
      rw [preservedRegs r h, zRegs, wRegs']
      rcases h with h | h | h | h | h | h <;> subst r <;> rfl
  by_cases last : n = 6
  · have yPc' : y.rip = address base 138 := by rwa [if_pos (atEnd.mpr last)] at yPc
    have shape : cursors ++ scanned ++ selected = scannedTrace base s.regs.rdi s.regs.rsi 6 n 6 := by
      rw [headShape]
      simp [scannedTrace, last]
    exact finish headRun (by omega) shape yPc' yLive yMem' ⟨y.regs, by rw [yRegs, xRegs]⟩
  · have yPc' : y.rip = address base 79 := by
      rwa [if_neg (fun equal => last (atEnd.mp equal))] at yPc
    obtain ⟨z, matched, classify, zlen, zShape, zPc, zLive, zMem, zRegs⟩ :=
      classify_candidate base cont y (yMem'.symm ▸ loaded) yPc' yLive
        (bound _ (by decide +kernel)) (canon 138 (by decide +kernel))
    have disjoint : y.regs.rdx.toNat < (y.mem.readSize .q y.regs.rcx).toNat := by
      rw [yMem', yRegs, xRegs, wRegs']
      exact (gap (by omega)).2
    rw [if_pos disjoint] at zPc
    have shape : cursors ++ scanned ++ selected ++ matched = scannedTrace base s.regs.rdi s.regs.rsi 6 n 6 := by
      rw [headShape, zShape, yRegs, xRegs, wRegs']
      simp [scannedTrace, last]
    refine finish (chain_join headRun classify) ?_ shape zPc zLive (zMem.trans yMem') ⟨z.regs, ?_⟩
    · rw [List.length_append, zlen]
      omega
    · rw [zRegs, yRegs, xRegs]

theorem store_q (s : Cpu) (live : s.ms = none) (dst src : GPR)
    (disp : Val) (width : Nat) :
    step ⟨.mov .q (.mem {base := some dst, disp := disp}) (.reg src), width⟩ s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get dst + disp) (s.regs.get src)
        rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.trunc, Size.mask, qmask]

private theorem store_count (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩ s =
      {s with
        mem := s.mem.writeSize .b s.regs.rdi s.regs.rax
        rip := s.rip + 2} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.trunc, Size.mask, Regs.get, Mem.writeSize, Mem.writeN, Size.bytes]
  change s.mem.write s.regs.rdi (s.regs.rax.setWidth 8 &&& BitVec.allOnes 8) = _
  rw [BitVec.and_allOnes]

/-- The success epilogue writes the selected pair and low count byte, then returns zero. -/
theorem finalize_success (base cont : Val) (s : Cpu)
    (pc : s.rip = address base 274) (live : s.ms = none)
    (apart : ∀ off ∈ ([274, 277, 281, 283, 285] : List Nat), address base off ≠ cont)
    (targetCanonical : canonical cont = true) :
    let m1 := s.mem.writeSize .q s.regs.rcx s.regs.rsi
    let m2 := m1.writeSize .q (s.regs.rcx + 8) s.regs.rdx
    let m3 := m2.writeSize .b s.regs.rdi s.regs.rax
    HasImage base s.mem → HasImage base m1 → HasImage base m2 → HasImage base m3 →
    m3.readSize .q s.regs.rsp = cont →
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 5 ∧ trace = successTrace base s.regs.rdi s.regs.rcx s.regs.rsp ∧
      t.rip = cont ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = m3 ∧
      t.regs.rax = 0 ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  dsimp only
  intro original firstWritten secondWritten countWritten saved
  let p277 := {s with
    mem := s.mem.writeSize .q s.regs.rcx s.regs.rsi
    rip := address base 277}
  let p281 := {p277 with
    mem := p277.mem.writeSize .q (s.regs.rcx + 8) s.regs.rdx
    rip := address base 281}
  let p283 := {p281 with
    mem := p281.mem.writeSize .b s.regs.rdi s.regs.rax
    rip := address base 283}
  let p285 :=
    let (af, u) := p283.undefBit
    {u with
      regs := {s.regs with rax := 0}
      flags := Flags.logic .d 0 af s.flags
      rip := address base 285}
  have step274 := at_step original pc live (pc ▸ apart 274 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 274) =
      some ⟨.mov .q (.mem {base := some .rcx}) (.reg .rsi), 3⟩)
  rw [store_q s live .rcx .rsi 0 3, pc, address_next base 274 3,
    show s.regs.get .rcx + (0 : Val) = s.regs.get .rcx from BitVec.add_zero _] at step274
  change transition base cont s _ p277 at step274
  have step277 := at_step (off := 277) (s := p277) firstWritten rfl live (apart 277 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 277) =
      some ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .rdx), 4⟩)
  rw [store_q p277 live .rcx .rdx 8 4, show p277.rip = address base 277 from rfl,
    address_next base 277 4] at step277
  change transition base cont p277 _ p281 at step277
  have step281 := at_step (off := 281) (s := p281) secondWritten rfl live (apart 281 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 281) =
      some ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩)
  rw [store_count p281 live, show p281.rip = address base 281 from rfl,
    show address base 281 + 2 = address base 283 from address_next base 281 2] at step281
  change transition base cont p281 _ p283 at step281
  have step283 := at_step (off := 283) (s := p283) countWritten rfl live (apart 283 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 283) =
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
  have eq283 : step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ p283 = p285 := by
    simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, live, p283, p281, p277, p285, address,
      BitVec.add_assoc, Cpu.undefBit]
  rw [eq283] at step283
  obtain ⟨t, out, returns, _, shape, tPc, tLive, tSp, tMem, status, preservedRegs⟩ :=
    fetched_return (.inl rfl) countWritten (show p285.rip = address base 285 from rfl)
      (show p285.ms = none from live) (apart 285 (by decide)) saved targetCanonical
  refine ⟨t, _, .next step274 (.next step277 (.next step281 (.next step283 (.next returns (.nil _))))),
    rfl, ?_, tPc, tLive, tSp, tMem, status, ?_⟩
  · rw [shape]
    simp [successTrace, observe, pc, p277, p281, p283, p285, siteObservation,
      operandAddress, Ea.addr, Ea.offset, Regs.get, Size.bytes]
  · intro r h
    rw [preservedRegs r h]
    rcases h with h | h | h | h | h | h <;> subst r <;> rfl

/-- A disjoint insertion with room prepares a backward move of the suffix. -/
theorem prepare_insert (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 138) (live : s.ms = none)
    (apart : ∀ off ∈ ([138, 141, 143, 145] : List Nat), address base off ≠ cont)
    (room : s.regs.rax ≠ s.regs.r9) (small : s.regs.rax.toNat < 6) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 4 ∧ trace = insertSetupTrace base ∧
      t.rip = address base 148 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rax := s.regs.rax + 1
        r9 := s.regs.r8} := by
  let p141 := {s with
    flags := Flags.sub .q s.regs.rax s.regs.r9 s.flags
    rip := address base 141}
  let p143 := {p141 with rip := address base 143}
  let p145 := {step ⟨.un .inc .d (.reg .rax), 2⟩ p143 with
    regs := {s.regs with rax := s.regs.rax + 1}
    rip := address base 145}
  let p148 := {p145 with
    regs := {p145.regs with r9 := s.regs.r8}
    rip := address base 148}
  have step138 := at_step loaded pc live (pc ▸ apart 138 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 138) =
      some ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩)
  rw [cmp_regs s live .rax .r9 3, pc, address_next base 138 3] at step138
  change transition base cont s _ p141 at step138
  have step141 := at_step (off := 141) (s := p141) loaded rfl live (apart 141 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 141) = some ⟨.jcc .e 31, 2⟩)
  have notFull : Cc.eval .e p141.flags = false := by simp [p141, Cc.eval, zf_sub, room]
  rw [branch_skipped p141 live .e 31 2 _ notFull (address_next base 141 2)] at step141
  change transition base cont p141 _ p143 at step141
  have step143 := at_step (off := 143) (s := p143) loaded rfl live (apart 143 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 143) = some ⟨.un .inc .d (.reg .rax), 2⟩)
  have eq143 : step ⟨.un .inc .d (.reg .rax), 2⟩ p143 = p145 := by
    simp [step, Cpu.stopped, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView,
      Size.mask, Flags.addResult, live, p143, p141, p145, address,
      BitVec.add_assoc]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, BitVec.toNat_add]
    have dmask (x : Nat) : x &&& 4294967295 = x % 4294967296 :=
      Nat.and_two_pow_sub_one_eq_mod x 32
    rw [dmask s.regs.rax.toNat, Nat.mod_eq_of_lt (by omega : s.regs.rax.toNat < 4294967296)]
    simp only [dmask, Nat.mod_eq_of_lt (by omega : s.regs.rax.toNat + 1 < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : s.regs.rax.toNat + 1 < 4294967296)]
  rw [eq143] at step143
  have live145 : p145.ms = none := by
    simp [p145, p143, p141, step, Cpu.stopped, Op.lockIllegal, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, live]
  have mem145 : p145.mem = s.mem := by
    simp [p145, p143, p141, step, Cpu.stopped, Op.lockIllegal, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, live]
  have step145 := at_step (off := 145) (s := p145) (mem145.symm ▸ loaded) rfl live145
    (apart 145 (by decide)) (by decide +kernel) (by decide +kernel :
      decode (image.drop 145) = some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩)
  have eq145 : step ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ p145 = p148 := by
    simp only [step, Cpu.stopped, live145, Option.isSome, Bool.false_eq_true, if_false]
    simp [Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Regs.set, Cpu.getReg, Regs.get, Value.trunc, Value.writeView,
      Size.mask, qmask, p145, p148, address, BitVec.add_assoc]
  rw [eq145] at step145
  refine ⟨p148, _, .next step138 (.next step141 (.next step143 (.next step145 (.nil _)))),
    rfl, ?_, rfl, live145, mem145, rfl⟩
  simp [insertSetupTrace, siteObservation, observe, operandAddress, pc, p141, p143, p145]

/-- The backward move finishes when the destination reaches the insertion slot. -/
theorem finish_insert (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 148) (live : s.ms = none)
    (apart148 : address base 148 ≠ cont) (apart151 : address base 151 ≠ cont)
    (canon : canonical (address base 274) = true) (finished : s.regs.r9 = s.regs.rcx) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 2 ∧ trace = insertDoneTrace base ∧
      t.rip = address base 274 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  let p151 := {s with
    flags := Flags.sub .q s.regs.r9 s.regs.rcx s.flags
    rip := address base 151}
  have step148 := at_step loaded pc live (pc ▸ apart148) (by decide +kernel) (by decide +kernel :
    decode (image.drop 148) = some ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩)
  rw [cmp_regs s live .r9 .rcx 3, pc, address_next base 148 3] at step148
  change transition base cont s _ p151 at step148
  have step151 := at_step (off := 151) (s := p151) loaded rfl live apart151
    (by decide +kernel) (by decide +kernel : decode (image.drop 151) = some ⟨.jcc .e 121, 2⟩)
  have direct : Cc.eval .e p151.flags = true := by simp [p151, Cc.eval, zf_sub, finished]
  have dst : p151.rip + BitVec.ofNat 64 2 + 121 = address base 274 := by
    change address base 151 + BitVec.ofNat 64 2 + 121 = _
    rw [address_next base 151 2]
    exact address_next base 153 121
  rw [branch_taken p151 live .e 121 2 _ direct dst canon] at step151
  refine ⟨_, _, .next step148 (.next step151 (.nil _)), rfl, ?_, rfl, live, rfl, rfl⟩
  simp [insertDoneTrace, siteObservation, observe, operandAddress, pc, p151]

/-- When the prefix exhausts a non-full list, insertion skips the move loop. -/
theorem append_without_shift (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 138) (live : s.ms = none)
    (apart : ∀ off ∈ ([138, 141, 143, 145, 148, 151] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 274) = true)
    (room : s.regs.rax ≠ s.regs.r9) (small : s.regs.rax.toNat < 6)
    (endOfList : s.regs.rcx = s.regs.r8) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 6 ∧
      t.rip = address base 274 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rax := s.regs.rax + 1
        r9 := s.regs.r8} := by
  have within : ∀ off ∈ ([138, 141, 143, 145] : List Nat), address base off ≠ cont := by
    intro off member
    apply apart
    simp at member ⊢
    omega
  obtain ⟨u, first, setup, firstLen, _, uPc, uLive, uMem, uRegs⟩ :=
    prepare_insert base cont s loaded pc live within room small
  have uFinish : u.regs.r9 = u.regs.rcx := by
    rw [uRegs]
    exact endOfList.symm
  obtain ⟨t, last, exit, lastLen, _, tPc, tLive, tMem, tRegs⟩ :=
    finish_insert base cont u (uMem.symm ▸ loaded) uPc uLive (apart 148 (by decide))
      (apart 151 (by decide)) canon uFinish
  refine ⟨t, first ++ last, chain_join setup exit, ?_, tPc, tLive,
    tMem.trans uMem, tRegs.trans uRegs⟩
  rw [List.length_append, firstLen, lastLen]

set_option maxHeartbeats 1500000 in
/-- One backward move copies an adjacent pair before decrementing the destination. -/
theorem insert_move (base cont : Val) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 148) (live : s.ms = none)
    (apart : ∀ off ∈ ([148, 151, 153, 157, 161, 164, 168, 172] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 148) = true)
    (unfinished : s.regs.r9 ≠ s.regs.rcx) :
    let lo := s.mem.readSize .q (s.regs.r9 + (-16 : Val))
    let hi := s.mem.readSize .q (s.regs.r9 + (-8 : Val))
    let m1 := s.mem.writeSize .q s.regs.r9 lo
    let m2 := m1.writeSize .q (s.regs.r9 + 8) hi
    HasImage base m1 → HasImage base m2 →
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 8 ∧ trace = insertMoveTrace base s.regs.r9 ∧
      t.rip = address base 148 ∧ t.ms = none ∧ t.mem = m2 ∧
      t.regs = {s.regs with
        r9 := s.regs.r9 - 16
        r10 := lo
        r11 := hi} := by
  dsimp only
  intro written1 written2
  let lo := s.mem.readSize .q (s.regs.r9 + (-16 : Val))
  let hi := s.mem.readSize .q (s.regs.r9 + (-8 : Val))
  let p151 := {s with
    flags := Flags.sub .q s.regs.r9 s.regs.rcx s.flags
    rip := address base 151}
  let p153 := {p151 with rip := address base 153}
  let p157 := {p153 with regs := {s.regs with r10 := lo}, rip := address base 157}
  let p161 := {p157 with regs := {p157.regs with r11 := hi}, rip := address base 161}
  let p164 := {p161 with
    mem := s.mem.writeSize .q s.regs.r9 lo
    rip := address base 164}
  let p168 := {p164 with
    mem := p164.mem.writeSize .q (s.regs.r9 + 8) hi
    rip := address base 168}
  let p172 := {p168 with
    flags := Flags.sub .q s.regs.r9 16 p168.flags
    regs := {p168.regs with r9 := s.regs.r9 - 16}
    rip := address base 172}
  let t := {p172 with rip := address base 148}
  have step148 := at_step loaded pc live (pc ▸ apart 148 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 148) =
      some ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩)
  rw [cmp_regs s live .r9 .rcx 3, pc, address_next base 148 3] at step148
  change transition base cont s _ p151 at step148
  have step151 := at_step (off := 151) (s := p151) loaded rfl live (apart 151 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 151) = some ⟨.jcc .e 121, 2⟩)
  have again : Cc.eval .e p151.flags = false := by simp [p151, Cc.eval, zf_sub, unfinished]
  rw [branch_skipped p151 live .e 121 2 _ again (address_next base 151 2)] at step151
  change transition base cont p151 _ p153 at step151
  have step153 := at_step (off := 153) (s := p153) loaded rfl live (apart 153 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 153) =
      some ⟨.mov .q (.reg .r10) (.mem {base := some .r9, disp := -16}), 4⟩)
  rw [load_q p153 live .r10 .r9 (-16) 4, show p153.rip = address base 153 from rfl,
    address_next base 153 4] at step153
  change transition base cont p153 _ p157 at step153
  have step157 := at_step (off := 157) (s := p157) loaded rfl live (apart 157 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 157) =
      some ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := -8}), 4⟩)
  rw [load_q p157 live .r11 .r9 (-8) 4, show p157.rip = address base 157 from rfl,
    address_next base 157 4] at step157
  change transition base cont p157 _ p161 at step157
  have step161 := at_step (off := 161) (s := p161) loaded rfl live (apart 161 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 161) =
      some ⟨.mov .q (.mem {base := some .r9}) (.reg .r10), 3⟩)
  rw [store_q p161 live .r9 .r10 0 3, show p161.rip = address base 161 from rfl,
    address_next base 161 3,
    show p161.regs.get .r9 + (0 : Val) = p161.regs.get .r9 from BitVec.add_zero _] at step161
  change transition base cont p161 _ p164 at step161
  have step164 := at_step (off := 164) (s := p164) written1 rfl live (apart 164 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 164) =
      some ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.reg .r11), 4⟩)
  rw [store_q p164 live .r9 .r11 8 4, show p164.rip = address base 164 from rfl,
    address_next base 164 4] at step164
  change transition base cont p164 _ p168 at step164
  have step168 := at_step (off := 168) (s := p168) written2 rfl live (apart 168 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 168) =
      some ⟨.bin .sub .q (.reg .r9) (.imm 16), 4⟩)
  have subEq : step ⟨.bin .sub .q (.reg .r9) (.imm 16), 4⟩ p168 = p172 := by
    simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, qmask, Flags.subResult, live,
      p172, p168, p164, p161, p157, p153, p151, address, BitVec.add_assoc]
  rw [subEq] at step168
  have step172 := at_step (off := 172) (s := p172) written2 rfl live (apart 172 (by decide))
    (by decide +kernel) (by decide +kernel : decode (image.drop 172) = some ⟨.jmp (.rel (-26)), 2⟩)
  have target : p172.rip + 2#64 + 18446744073709551590#64 = address base 148 := by
    change (base + 172#64) + 2#64 + _ = base + 148#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have jump : step ⟨.jmp (.rel (-26)), 2⟩ p172 = t := by
    simp [step, Cpu.stopped, show p172.ms = none from live, Op.lockIllegal, Cpu.setRipChecked,
      target, canon, t]
  rw [jump] at step172
  refine ⟨t, _, .next step148 (.next step151 (.next step153 (.next step157 (.next step161
    (.next step164 (.next step168 (.next step172 (.nil _)))))))), rfl, ?_, rfl, live, rfl, rfl⟩
  simp [insertMoveTrace, insertDoneTrace, siteObservation, observe, operandAddress,
    Ea.addr, Ea.offset, Regs.get, Size.bytes, pc, p151, p153, p157, p161, p164, p168, p172]

theorem cmp_mem_reg (s : Cpu) (live : s.ms = none) (src rhs : GPR)
    (disp : Val) (width : Nat) :
    step ⟨.bin .cmp .q (.mem {base := some src, disp := disp}) (.reg rhs), width⟩ s =
      {s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get src + disp)) (s.regs.get rhs) s.flags
        rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Value.trunc, Size.mask, qmask]

theorem cmov_reg (s : Cpu) (live : s.ms = none) (cc : Cc) (dst src : GPR)
    (width : Nat) :
    step ⟨.cmov cc .q dst (.reg src), width⟩ s =
      {s with
        regs := if cc.eval s.flags then s.regs.set dst (s.regs.get src) else s.regs
        rip := s.rip + BitVec.ofNat 64 width} := by
  cases decision : cc.eval s.flags <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Value.writeView, Value.trunc, Size.mask, qmask, decision]
  cases dst <;> rfl

theorem lea_offset (s : Cpu) (live : s.ms = none) (dst src : GPR)
    (disp : Val) (width : Nat) :
    step ⟨.lea .q dst {base := some src, disp := disp}, width⟩ s =
      {s with
        regs := s.regs.set dst (s.regs.get src + disp)
        rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.offset, Value.writeView]

theorem add_imm (s : Cpu) (live : s.ms = none) (dst : GPR) (value : Val)
    (width : Nat) :
    step ⟨.bin .add .q (.reg dst) (.imm value), width⟩ s =
      {s with
        regs := s.regs.set dst (s.regs.get dst + value)
        flags := Flags.add .q (s.regs.get dst) value s.flags
        rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, qmask, Flags.addResult]

theorem sub_imm (s : Cpu) (live : s.ms = none) (dst : GPR) (value : Val)
    (width : Nat) :
    step ⟨.bin .sub .q (.reg dst) (.imm value), width⟩ s =
      {s with
        regs := s.regs.set dst (s.regs.get dst - value)
        flags := Flags.sub .q (s.regs.get dst) value s.flags
        rip := s.rip + BitVec.ofNat 64 width} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask, qmask, Flags.subResult]

theorem jump_rel (s : Cpu) (live : s.ms = none) (disp : Val) (length : Nat) (target : Val)
    (addr : s.rip + BitVec.ofNat 64 length + disp = target) (canon : canonical target = true) :
    step ⟨.jmp (.rel disp), length⟩ s = {s with rip := target} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked]
  change (if canonical (s.rip + BitVec.ofNat 64 length + disp) then _ else _) = _
  rw [addr, if_pos canon]

theorem transition_terminal {base cont : Val} {s t : Cpu} {o : Obs}
    (done : s.rip = cont) : ¬ transition base cont s o t := fun step => step.1 done

theorem fetched_effects_empty {base cont : Val} {s t : Cpu} {trace : List Obs}
    (run : Chain (transition base cont) s trace t) : trace.flatMap Obs.effects = [] := by
  induction run with
  | nil => rfl
  | next head _ ih =>
    obtain ⟨_, _, _, _, _, observations, _⟩ := head
    simp [observations, observe, ih]

end Quic.RangesAdd.X86_64
