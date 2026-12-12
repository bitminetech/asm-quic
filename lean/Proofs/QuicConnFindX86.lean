import Expected.QuicConnFindX86
import Proofs.QuicConnFindContract
import Proofs.QuicRd8X86_64

namespace Quic.ConnFind.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1048576
set_option maxHeartbeats 7000000

theorem image_matches (os : OS) : rows.flatMap (fun (_, bytes, _) => bytes) = image os.profile := by
  cases os <;> decide +kernel

theorem bytes_cover_sites (os : OS) :
    rows.map (fun (off, bytes, _) => (off, bytes.length)) = sites os.profile := by
  cases os <;> decide +kernel

private theorem loadedByte {base : Word} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86) (i : Nat) (hi : i < 70) :
    UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)) = (image .linuxX86)[i]! := by
  have h := congrArg (fun l : List UInt8 => l[i]!) loaded
  have atRange : (List.range 70)[i]? = some i := by
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range]
  simpa [memoryImage, List.getElem!_eq_getElem?_getD, atRange] using h

private theorem fetchedAt {base target : Word} {s t u : Cpu}
    {events : List Registered.TraceEvent} {i : Instr} {event : Registered.TraceEvent}
    (n : Nat) (bytes : List UInt8) (bounded : n + bytes.length ≤ 70) (siteBounded : n < 70)
    (loaded : memoryImage base s.mem = image .linuxX86)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 n)
    (notReturn : base + BitVec.ofNat 64 n ≠ target)
    (select : rows.find? (fun row => row.1 == n) = some (n, bytes, i))
    (same : ∀ j, j < bytes.length → (image .linuxX86)[n+j]! = bytes[j]!)
    (seen : observe s i = event)
    (next : step i s = t) (tail : Fetched base target t events u) :
    Fetched base target s (event :: events) u := by
  rw [← seen]
  apply Fetched.next running (by simpa [pc] using notReturn)
  · unfold fetch
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega), select, Option.bind_some]
    have actual : (List.range bytes.length).map
        (fun j => UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 n + BitVec.ofNat 64 j))) = bytes := by
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, loadedByte loaded _ (by omega), same j h2]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp [BitVec.add_comm (BitVec.ofNat 64 n) base, actual]
  · rw [next]
    exact tail

private theorem stableImage {base output value : Val} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86)
    (apart : ∀ i j, i < 70 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q output value) = image .linuxX86 := by
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m output _ value (fun j hj => apart i j (List.mem_range.mp hi) hj))

private theorem wordByte (m : Mem) (p w : Val) (i : Nat) (hi : i < 8) :
    (m.writeSize .q p w).read (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Mem.writeSize, Mem.writeN, Mem.write, Mem.read, BitVec.add_assoc, ← BitVec.shiftRight_add]

private theorem unique {base target : Word} {s a b : Cpu} {left right : List Registered.TraceEvent}
    (ha : Fetched base target s left a) (hb : Fetched base target s right b) :
    a = b ∧ left = right := by
  induction ha generalizing right b with
  | done s pc => cases hb with
    | done => exact ⟨rfl, rfl⟩
    | next _ separate => exact (separate pc).elim
  | next _ separate instruction _ ih =>
    cases hb with
    | done _ pc => exact (separate pc).elim
    | next _ _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining
      exact ⟨rfl, rfl⟩

private def scale (factor : Val) : Instr := ⟨.imulr .q .rax (.reg .rax) (some factor), 7⟩

private def scaled (factor : Val) (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.rax factor
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * factor}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem signed_qword (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem scale_low (word factor : Val) : (Value.imulPair .q word factor).1 = word * factor := by
  unfold Value.imulPair
  rw [signed_qword, signed_qword]
  let product := word.toInt * factor.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * factor
  have nonnegative := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := nonnegative) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have bound : (product % 2 ^ 64).toNat < 2 ^ 64 := by
    have positive : 0 < (2 : Int) ^ 64 := by decide
    have smaller := Int.emod_lt_of_pos product positive
    omega
  have word_eq : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt bound]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [word_eq]
  rw [show product = word.toInt * factor.toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem scale_effect (factor : Val) (s : Cpu) (live : s.ms = none) :
    step (scale factor) s = scaled factor s := by
  simp [scale, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      show (Size.q != Size.b) = true by decide]
  rw [show s.regs.rax &&& 18446744073709551615#64 = s.regs.rax by exact BitVec.and_allOnes]
  rw [show factor &&& 18446744073709551615#64 = factor by exact BitVec.and_allOnes, scale_low]
  exact ⟨rfl, rfl⟩

private theorem qwordZero (a b : BitVec 64) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

private theorem region_member (r : Region) (valid : r.Valid) (i : Nat) (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fits := offset_fits r.base r.size i 1 (kind := .read) valid (by omega) (by decide)
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 i).toNat ∧
    (r.base + BitVec.ofNat 64 i).toNat + 1 ≤ r.base.toNat + r.size at fits
  exact ⟨fits.1, by omega⟩

theorem replay_wrong_length (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s)
    (wrong : (input s).length ≠ 8#64) :
    ∃ t, (registered os).fetched load s (trace os.profile (key load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  let b := load.actualEntry
  let target := load.actualCall + 5
  let n := s.mem.readSize .q s.regs.rsi
  have wrong' : n ≠ 8#64 := wrong
  let q1 := {s with flags := Flags.sub .q n 8 s.flags, rip := b + 4}
  let q2 := {q1 with rip := b + 62}
  let q3 := cleared q2
  let q4 := {q3 with mem := s.mem.writeSize .q s.regs.rcx 0, rip := b + 67}
  let q5 := cleared q4
  let final := {q5 with regs := {q5.regs with rsp := s.regs.rsp + 8}, rip := target}
  have img : memoryImage b s.mem = image .linuxX86 := by cases os <;> exact e.code
  have separates (n : Nat) (hn : n < 70) : b + BitVec.ofNat 64 n ≠ target :=
    (e.returnSeparate n hn).symm
  have outputAt (j : Nat) (hj : j < 8) :=
    region_member ⟨s.regs.rcx, 8⟩ e.layout.outputExtent j hj
  have imageApart (i j : Nat) (hi : i < 70) (hj : j < 8) :
      b + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j := by
    intro eq
    have valid : (Region.mk b 70).Valid := by cases os <;> exact e.layout.codeExtent
    apply e.layout.outputCode _ (outputAt j hj)
    rw [← eq]
    cases os <;> exact region_member ⟨b, 70⟩ valid i hi
  have stackApart (i j : Nat) (hi : i < 8) (hj : j < 8) :
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j := by
    intro eq
    have valid : (Region.mk s.regs.rsp 8).Valid := by cases os <;> exact e.layout.stackExtent
    apply e.layout.outputStack _ (outputAt j hj)
    rw [← eq]
    cases os <;> exact region_member ⟨s.regs.rsp, 8⟩ valid i hi
  have imgOut := stableImage (value := 0) img imageApart
  have kept := output_preserves_return s.mem s.regs.rcx s.regs.rsp 0 stackApart
  have h0 : step ((rows[0]).2.2) s = q1 := by
    simp [q1, n, rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
      Value.trunc, Size.mask, allOnes, e.pc, b]
  have h1 : step ((rows[1]).2.2) q1 = q2 := by
    have canon : canonical (b + 62#64) = true := e.codeCanonical 62 (by decide)
    simp [q1, q2, rows, step, Cpu.stopped, e.running, Op.lockIllegal, Cc.eval, qwordZero, wrong',
      Cpu.setRipChecked, canon, BitVec.add_assoc]
  have h3 : step ((rows[16]).2.2) q2 = q3 := clearRax q2 e.running
  have h4 : step ((rows[17]).2.2) q3 = q4 := by
    simp [q1, q2, q3, q4, cleared, rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, allOnes, BitVec.add_assoc]
  have h5 : step ((rows[18]).2.2) q4 = q5 := clearRax q4 e.running
  have h6 : step ((rows[19]).2.2) q5 = final := by
    have canonicalReturn : canonical (q5.mem.readSize .q q5.regs.rsp) = true := by
      change canonical ((s.mem.writeSize .q s.regs.rcx 0).readSize .q s.regs.rsp) = true
      rw [kept]
      exact e.returnCanonical
    change step Quic.Rd8.X86_64.returnInstruction q5 = final
    rw [ret q5 e.running canonicalReturn]
    change ({q5 with
      regs := {q5.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.rcx 0).readSize .q s.regs.rsp} : Cpu) = final
    rw [kept, e.link]
  have schedule :
      reached os.profile (key load s) = [(0,4),(4,2),(62,2),(64,3),(67,2),(69,1)] := by
    have h : (key load s).lengthValue ≠ 8#64 := wrong
    cases os <;> simp [reached, sites, missAt, path, OS.profile, h]
  have answer : (input s).answer = 0 := by rw [answer_eq]; simp [wrong]
  refine ⟨final, ?_, ?_, ⟨rfl, rfl, e.running, rfl, rfl⟩, rfl⟩
  · change Fetched b target s (trace os.profile (key load s)) final
    simp only [trace, schedule, List.map_cons, List.map_nil]
    refine fetchedAt 0 (rows[0]).2.1 (by decide) (by decide) img e.running ?_ (separates 0 (by decide))
      (by decide +kernel) (by decide +kernel) ?_ h0 ?_
    · simpa [b] using e.pc
    · cases os <;> simp [e.pc, observe, rows, data, OS.profile, key, publicView, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 4 (rows[1]).2.1 (by decide) (by decide) img e.running rfl (separates 4 (by decide))
      (by decide +kernel) (by decide +kernel) ?_ h1 ?_
    · cases os <;> rfl
    refine fetchedAt 62 (rows[16]).2.1 (by decide) (by decide) img e.running rfl (separates 62 (by decide))
      (by decide +kernel) (by decide +kernel) ?_ h3 ?_
    · cases os <;> rfl
    refine fetchedAt 64 (rows[17]).2.1 (by decide) (by decide) img e.running ?_ (separates 64 (by decide))
      (by decide +kernel) (by decide +kernel) ?_ h4 ?_
    · simp [q1, q2, q3, cleared, BitVec.add_assoc]
    · cases os <;> simp [b, q1, q2, q3, cleared, observe, rows, data, OS.profile, key, publicView,
        Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc]
    refine fetchedAt 67 (rows[18]).2.1 (by decide) (by decide) imgOut e.running rfl (separates 67 (by decide))
      (by decide +kernel) (by decide +kernel) ?_ h5 ?_
    · cases os <;> rfl
    refine fetchedAt 69 (rows[19]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 69 (by decide))
      (by decide +kernel) (by decide +kernel) ?_ h6 (.done _ rfl)
    · simp [q5, q4, cleared, BitVec.add_assoc]
    · cases os <;> simp [b, q5, q4, q3, q2, q1, cleared, observe, rows, data, OS.profile, key, publicView,
        BitVec.add_assoc]
  · simp only [Machine.Output, registered]
    rw [answer]
    exact ⟨rfl, fun a apart => writeOutput_frame s.mem s.regs.rcx a 0 apart,
      fun i hi => congrArg some (wordByte s.mem s.regs.rcx 0 i hi)⟩

private theorem zero32 (a : Word) (f : Flags) :
    (Flags.sub .d a 0 f).zf = ((a.setWidth 32) == 0#32) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    BitVec.and_assoc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  change (a.toNat &&& (2^32 - 1) = 0) ↔ a.toNat % 2^32 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem movzxWord (w : Word) :
    Value.zext .w (w &&& 65535#64) &&& 4294967295#64 = (w.setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.zext, Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  change ((w.toNat &&& (2^16 - 1)) &&& (2^16 - 1)) &&& (2^32 - 1) =
    (w.toNat % 2^16) % 2^64
  rw [Nat.and_assoc, show ((2^16-1) &&& (2^32-1) : Nat) = 2^16-1 by decide]
  repeat rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

set_option maxHeartbeats 35000000 in
private theorem validLength (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s)
    (len8 : (input s).length = 8#64) :
    ∃ t, (registered os).fetched load s (trace os.profile (key load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  let b := load.actualEntry
  let target := load.actualCall + 5
  let n := s.mem.readSize .q s.regs.rsi
  let wire := s.mem.readSize .q s.regs.rdi
  let idx := (wire.setWidth 16).setWidth 64
  let count := s.mem.readSize .q (s.regs.rdx + 920#64)
  let table := s.mem.readSize .q (s.regs.rdx + 912#64)
  let off := idx * 2520#64 + table
  let slot := s.regs.rdx + off
  let used := (s.mem.readSize .d (slot + 4#64)).setWidth 32
  let cidSlot := s.mem.readSize .q (slot + 96#64)
  let phase := s.mem.readSize .q (slot + 8#64)
  have lengthEq : n = 8#64 := len8
  have lengthView : (input s).length = n := rfl
  have countView : (input s).count = count := rfl
  have cidView : (input s).cid = wire := by
    change (if n = 8#64 then wire else 0) = wire
    simp [lengthEq]
  have indexView : (input s).index = idx.toNat := by
    rw [Inputs.index, cidView, index_eq]
    have small : wire.toNat % 65536 < 18446744073709551616 := by omega
    simp [idx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
  have offView : (input s).offset = off := by
    simp [Inputs.offset, indexView, off, ConnAt.slotOffset, ConnAt.stride, BitVec.ofNat_add,
      BitVec.ofNat_mul, BitVec.add_comm]
    rfl
  have selected (inside : idx.toNat < count.toNat) :
      (input s).slot = ⟨used, cidBytes cidSlot, phase⟩ := by
    unfold Inputs.slot
    rw [indexView]
    have offDef : BitVec.ofNat 64 (ConnAt.slotOffset table.toNat idx.toNat) = off := by
      rw [← offView, Inputs.offset, indexView]
      rfl
    simp only [input]
    have insideRaw : idx.toNat < (s.mem.readSize .q (s.regs.rdx + 920)).toNat := inside
    rw [if_pos insideRaw]
    change ((⟨(s.mem.readSize .d (s.regs.rdx +
      BitVec.ofNat 64 (ConnAt.slotOffset table.toNat idx.toNat) + 4#64)).setWidth 32,
      cidBytes (s.mem.readSize .q (s.regs.rdx +
        BitVec.ofNat 64 (ConnAt.slotOffset table.toNat idx.toNat) + 96#64)),
      s.mem.readSize .q (s.regs.rdx +
        BitVec.ofNat 64 (ConnAt.slotOffset table.toNat idx.toNat) + 8#64)⟩ : Slot)) = _
    rw [offDef]
  have sameCid : cidBytes cidSlot = cidBytes wire ↔ cidSlot = wire :=
    ⟨fun h => cidBytes_injective h, congrArg _⟩
  let q1 := {s with flags := Flags.sub .q n 8 s.flags, rip := b + 4#64}
  let q2 := {q1 with rip := b + 6#64}
  let q3 := {q2 with regs := {q2.regs with r8 := wire}, rip := b + 9#64}
  let q4 := {q3 with regs := {q3.regs with rax := idx}, rip := b + 13#64}
  let q5 := {q4 with flags := Flags.sub .q idx count q4.flags, rip := b + 20#64}
  let q6 := {q5 with rip := b + 22#64}
  let q7 := scaled 2520 q6
  let q8 := {q7 with
    regs := {q7.regs with rax := off}
    flags := Flags.add .q (idx * 2520#64) table q7.flags
    rip := b + 36#64}
  let q9 := {q8 with regs := {q8.regs with r9 := slot}, rip := b + 40#64}
  let q10 := {q9 with flags := Flags.sub .d (s.mem.readSize .d (slot + 4#64)) 0 q9.flags, rip := b + 45#64}
  let q11 := {q10 with rip := b + 47#64}
  let q12 := {q11 with flags := Flags.sub .q wire cidSlot q11.flags, rip := b + 51#64}
  let q13 := {q12 with rip := b + 53#64}
  let q14 := {q13 with flags := Flags.sub .q phase 5 q13.flags, rip := b + 58#64}
  let q15 := {q14 with rip := b + 60#64}
  let q16 := {q15 with rip := b + 64#64}
  have img : memoryImage b s.mem = image .linuxX86 := by cases os <;> exact e.code
  have separates (n : Nat) (hn : n < 70) : b + BitVec.ofNat 64 n ≠ target :=
    (e.returnSeparate n hn).symm
  have outputAt (j : Nat) (hj : j < 8) :=
    region_member ⟨s.regs.rcx, 8⟩ e.layout.outputExtent j hj
  have imageApart (i j : Nat) (hi : i < 70) (hj : j < 8) :
      b + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j := by
    intro eq
    have valid : (Region.mk b 70).Valid := by cases os <;> exact e.layout.codeExtent
    apply e.layout.outputCode _ (outputAt j hj)
    rw [← eq]
    cases os <;> exact region_member ⟨b, 70⟩ valid i hi
  have stackApart (i j : Nat) (hi : i < 8) (hj : j < 8) :
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j := by
    intro eq
    have valid : (Region.mk s.regs.rsp 8).Valid := by cases os <;> exact e.layout.stackExtent
    apply e.layout.outputStack _ (outputAt j hj)
    rw [← eq]
    cases os <;> exact region_member ⟨s.regs.rsp, 8⟩ valid i hi
  have canon62 : canonical (b + 62#64) = true := e.codeCanonical 62 (by decide)
  have canon64 : canonical (b + 64#64) = true := e.codeCanonical 64 (by decide)
  have h0 : step (rows[0]).2.2 s = q1 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, n, e.pc, b]
  have h1 : step (rows[1]).2.2 q1 = q2 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, lengthEq]
  have h2 : step (rows[2]).2.2 q2 = q3 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, wire]
  have h3 : step (rows[3]).2.2 q3 = q4 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, idx]
  have h4 : step (rows[4]).2.2 q4 = q5 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, count]
  have h5 (inside : idx.toNat < count.toNat) : step (rows[5]).2.2 q5 = q6 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, inside]
  have h6 : step (rows[6]).2.2 q6 = q7 := scale_effect 2520 q6 e.running
  have h7 : step (rows[7]).2.2 q7 = q8 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, table, off]
  have h8 : step (rows[8]).2.2 q8 = q9 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, slot]
  have h9 : step (rows[9]).2.2 q9 = q10 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, used]
  have h10 (nonzero : used ≠ 0#32) : step (rows[10]).2.2 q10 = q11 := by
    have zf : q10.flags.zf = false := by
      change (Flags.sub .d (s.mem.readSize .d (slot + 4#64)) 0 q9.flags).zf = false
      rw [zero32]
      change (used == 0#32) = false
      simpa using nonzero
    simp [rows, step, Cpu.stopped, show q10.ms = none from e.running, Op.lockIllegal,
      Cc.eval, zf, Cpu.setRip, q11]
    simp [q10, BitVec.add_assoc]
  have h11 : step (rows[11]).2.2 q11 = q12 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, cidSlot]
  have h12 (matchCid : cidSlot = wire) : step (rows[12]).2.2 q12 = q13 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, matchCid]
  have h13 : step (rows[13]).2.2 q13 = q14 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, phase]
  have h14 (live : phase ≠ 5#64) : step (rows[14]).2.2 q14 = q15 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, live]
  have h15 : step (rows[15]).2.2 q15 = q16 := by
    simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, canon64]
  by_cases inside : idx.toNat < count.toNat
  · have countLT : ¬count.toNat ≤ idx.toNat := Nat.not_le.mpr inside
    by_cases nonzero : used ≠ 0#32
    · by_cases matchCid : cidSlot = wire
      · by_cases live : phase ≠ 5#64
        · let val : Val := off
          have result : (input s).answer = val := by
            rw [answer_eq]
            simp [val, offView, lengthView, lengthEq, indexView, countView, cidView, selected, sameCid, doneState, inside, nonzero, matchCid, live]
          let atStore := q16
          let afterStore := {atStore with mem := s.mem.writeSize .q s.regs.rcx val, rip := b + 67#64}
          let clear := cleared afterStore
          let final := {clear with regs := {clear.regs with rsp := s.regs.rsp + 8}, rip := target}
          have write : step (rows[17]).2.2 atStore = afterStore := by
            simp [rows, atStore, afterStore, val, cleared, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          have imgOut := stableImage (value := val) img imageApart
          have kept := output_preserves_return s.mem s.regs.rcx s.regs.rsp val stackApart
          have clearStatus : step (rows[18]).2.2 afterStore = clear := clearRax afterStore e.running
          have returnStep : step (rows[19]).2.2 clear = final := by
            have canonicalReturn : canonical (clear.mem.readSize .q clear.regs.rsp) = true := by
              change canonical ((s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp) = true
              rw [kept]
              exact e.returnCanonical
            change step Quic.Rd8.X86_64.returnInstruction clear = final
            rw [ret clear e.running canonicalReturn]
            change ({clear with
              regs := {clear.regs with rsp := s.regs.rsp + 8}
              rip := (s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp} : Cpu) = final
            rw [kept, e.link]
          have schedule : reached os.profile (key load s) = [(0, 4), (4, 2), (6, 3), (9, 4), (13, 7), (20, 2), (22, 7), (29, 7), (36, 4), (40, 5), (45, 2), (47, 4), (51, 2), (53, 5), (58, 2), (60, 2), (64, 3), (67, 2), (69, 1)] := by
            cases os <;> simp [reached, sites, missAt, path, key, publicView, OS.profile, countView, indexView, lengthView, lengthEq, cidView, selected, sameCid, doneState, inside, nonzero, matchCid, live, countLT]
          refine ⟨final, ?_, ?_, ⟨rfl, rfl, e.running, rfl, rfl⟩, rfl⟩
          · change Fetched b target s (trace os.profile (key load s)) final
            simp only [trace, schedule, List.map_cons, List.map_nil]
            refine fetchedAt 0 (rows[0]).2.1 (by decide) (by decide) img e.running ?_ (separates 0 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h0 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 4 (rows[1]).2.1 (by decide) (by decide) img e.running ?_ (separates 4 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h1 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 6 (rows[2]).2.1 (by decide) (by decide) img e.running ?_ (separates 6 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h2 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 9 (rows[3]).2.1 (by decide) (by decide) img e.running ?_ (separates 9 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h3 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 13 (rows[4]).2.1 (by decide) (by decide) img e.running ?_ (separates 13 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h4 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 20 (rows[5]).2.1 (by decide) (by decide) img e.running ?_ (separates 20 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ (h5 inside) ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 22 (rows[6]).2.1 (by decide) (by decide) img e.running ?_ (separates 22 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h6 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 29 (rows[7]).2.1 (by decide) (by decide) img e.running ?_ (separates 29 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h7 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 36 (rows[8]).2.1 (by decide) (by decide) img e.running ?_ (separates 36 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h8 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 40 (rows[9]).2.1 (by decide) (by decide) img e.running ?_ (separates 40 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h9 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 45 (rows[10]).2.1 (by decide) (by decide) img e.running ?_ (separates 45 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ (h10 nonzero) ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 47 (rows[11]).2.1 (by decide) (by decide) img e.running ?_ (separates 47 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h11 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 51 (rows[12]).2.1 (by decide) (by decide) img e.running ?_ (separates 51 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ (h12 matchCid) ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 53 (rows[13]).2.1 (by decide) (by decide) img e.running ?_ (separates 53 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h13 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 58 (rows[14]).2.1 (by decide) (by decide) img e.running ?_ (separates 58 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ (h14 live) ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 60 (rows[15]).2.1 (by decide) (by decide) img e.running ?_ (separates 60 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h15 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 64 (rows[17]).2.1 (by decide) (by decide) img e.running ?_ (separates 64 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ write ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 67 (rows[18]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 67 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ clearStatus ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 69 (rows[19]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 69 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ returnStep (.done _ rfl)
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · simp only [Machine.Output, registered]
            rw [result]
            exact ⟨rfl, fun a apart => writeOutput_frame s.mem s.regs.rcx a val apart,
              fun i hi => congrArg some (wordByte s.mem s.regs.rcx val i hi)⟩
        · have phaseDone : phase = 5#64 := by simpa using live
          let val : Val := 0
          have result : (input s).answer = val := by
            rw [answer_eq]
            simp [val, offView, lengthView, lengthEq, indexView, countView, cidView, selected, sameCid, doneState, inside, nonzero, matchCid, live]
          let miss := {q14 with rip := b + 62#64}
          let atStore := cleared miss
          have branch : step (rows[14]).2.2 q14 = miss := by
            simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, miss, canon62, inside, nonzero, matchCid, live]
          have clearMiss : step (rows[16]).2.2 miss = atStore := clearRax miss e.running
          let afterStore := {atStore with mem := s.mem.writeSize .q s.regs.rcx val, rip := b + 67#64}
          let clear := cleared afterStore
          let final := {clear with regs := {clear.regs with rsp := s.regs.rsp + 8}, rip := target}
          have write : step (rows[17]).2.2 atStore = afterStore := by
            simp [rows, atStore, afterStore, val, cleared, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, miss]
          have imgOut := stableImage (value := val) img imageApart
          have kept := output_preserves_return s.mem s.regs.rcx s.regs.rsp val stackApart
          have clearStatus : step (rows[18]).2.2 afterStore = clear := clearRax afterStore e.running
          have returnStep : step (rows[19]).2.2 clear = final := by
            have canonicalReturn : canonical (clear.mem.readSize .q clear.regs.rsp) = true := by
              change canonical ((s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp) = true
              rw [kept]
              exact e.returnCanonical
            change step Quic.Rd8.X86_64.returnInstruction clear = final
            rw [ret clear e.running canonicalReturn]
            change ({clear with
              regs := {clear.regs with rsp := s.regs.rsp + 8}
              rip := (s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp} : Cpu) = final
            rw [kept, e.link]
          have schedule : reached os.profile (key load s) = [(0, 4), (4, 2), (6, 3), (9, 4), (13, 7), (20, 2), (22, 7), (29, 7), (36, 4), (40, 5), (45, 2), (47, 4), (51, 2), (53, 5), (58, 2), (62, 2), (64, 3), (67, 2), (69, 1)] := by
            cases os <;> simp [reached, sites, missAt, path, key, publicView, OS.profile, countView, indexView, lengthView, lengthEq, cidView, selected, sameCid, doneState, inside, nonzero, matchCid, live, countLT, phaseDone]
          refine ⟨final, ?_, ?_, ⟨rfl, rfl, e.running, rfl, rfl⟩, rfl⟩
          · change Fetched b target s (trace os.profile (key load s)) final
            simp only [trace, schedule, List.map_cons, List.map_nil]
            refine fetchedAt 0 (rows[0]).2.1 (by decide) (by decide) img e.running ?_ (separates 0 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h0 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 4 (rows[1]).2.1 (by decide) (by decide) img e.running ?_ (separates 4 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h1 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 6 (rows[2]).2.1 (by decide) (by decide) img e.running ?_ (separates 6 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h2 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 9 (rows[3]).2.1 (by decide) (by decide) img e.running ?_ (separates 9 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h3 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 13 (rows[4]).2.1 (by decide) (by decide) img e.running ?_ (separates 13 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h4 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 20 (rows[5]).2.1 (by decide) (by decide) img e.running ?_ (separates 20 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ (h5 inside) ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 22 (rows[6]).2.1 (by decide) (by decide) img e.running ?_ (separates 22 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h6 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 29 (rows[7]).2.1 (by decide) (by decide) img e.running ?_ (separates 29 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h7 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 36 (rows[8]).2.1 (by decide) (by decide) img e.running ?_ (separates 36 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h8 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 40 (rows[9]).2.1 (by decide) (by decide) img e.running ?_ (separates 40 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h9 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 45 (rows[10]).2.1 (by decide) (by decide) img e.running ?_ (separates 45 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ (h10 nonzero) ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 47 (rows[11]).2.1 (by decide) (by decide) img e.running ?_ (separates 47 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h11 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 51 (rows[12]).2.1 (by decide) (by decide) img e.running ?_ (separates 51 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ (h12 matchCid) ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 53 (rows[13]).2.1 (by decide) (by decide) img e.running ?_ (separates 53 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ h13 ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 58 (rows[14]).2.1 (by decide) (by decide) img e.running ?_ (separates 58 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ branch ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 62 (rows[16]).2.1 (by decide) (by decide) img e.running ?_ (separates 62 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ clearMiss ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 64 (rows[17]).2.1 (by decide) (by decide) img e.running ?_ (separates 64 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ write ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 67 (rows[18]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 67 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ clearStatus ?_
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            refine fetchedAt 69 (rows[19]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 69 (by decide))
              (by decide +kernel) (by decide +kernel) ?_ returnStep (.done _ rfl)
            · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · simp only [Machine.Output, registered]
            rw [result]
            exact ⟨rfl, fun a apart => writeOutput_frame s.mem s.regs.rcx a val apart,
              fun i hi => congrArg some (wordByte s.mem s.regs.rcx val i hi)⟩
      · let val : Val := 0
        have result : (input s).answer = val := by
          rw [answer_eq]
          simp [val, offView, lengthView, lengthEq, indexView, countView, cidView, selected, sameCid, doneState, inside, nonzero, matchCid, Ne.symm matchCid]
        let miss := {q12 with rip := b + 62#64}
        let atStore := cleared miss
        have branch : step (rows[12]).2.2 q12 = miss := by
          simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, miss, canon62, inside, nonzero, matchCid, Ne.symm matchCid]
        have clearMiss : step (rows[16]).2.2 miss = atStore := clearRax miss e.running
        let afterStore := {atStore with mem := s.mem.writeSize .q s.regs.rcx val, rip := b + 67#64}
        let clear := cleared afterStore
        let final := {clear with regs := {clear.regs with rsp := s.regs.rsp + 8}, rip := target}
        have write : step (rows[17]).2.2 atStore = afterStore := by
          simp [rows, atStore, afterStore, val, cleared, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, miss]
        have imgOut := stableImage (value := val) img imageApart
        have kept := output_preserves_return s.mem s.regs.rcx s.regs.rsp val stackApart
        have clearStatus : step (rows[18]).2.2 afterStore = clear := clearRax afterStore e.running
        have returnStep : step (rows[19]).2.2 clear = final := by
          have canonicalReturn : canonical (clear.mem.readSize .q clear.regs.rsp) = true := by
            change canonical ((s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp) = true
            rw [kept]
            exact e.returnCanonical
          change step Quic.Rd8.X86_64.returnInstruction clear = final
          rw [ret clear e.running canonicalReturn]
          change ({clear with
            regs := {clear.regs with rsp := s.regs.rsp + 8}
            rip := (s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp} : Cpu) = final
          rw [kept, e.link]
        have schedule : reached os.profile (key load s) = [(0, 4), (4, 2), (6, 3), (9, 4), (13, 7), (20, 2), (22, 7), (29, 7), (36, 4), (40, 5), (45, 2), (47, 4), (51, 2), (62, 2), (64, 3), (67, 2), (69, 1)] := by
          cases os <;> simp [reached, sites, missAt, path, key, publicView, OS.profile, countView, indexView, lengthView, lengthEq, cidView, selected, sameCid, doneState, inside, nonzero, matchCid, Ne.symm matchCid, countLT]
        refine ⟨final, ?_, ?_, ⟨rfl, rfl, e.running, rfl, rfl⟩, rfl⟩
        · change Fetched b target s (trace os.profile (key load s)) final
          simp only [trace, schedule, List.map_cons, List.map_nil]
          refine fetchedAt 0 (rows[0]).2.1 (by decide) (by decide) img e.running ?_ (separates 0 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h0 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 4 (rows[1]).2.1 (by decide) (by decide) img e.running ?_ (separates 4 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h1 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 6 (rows[2]).2.1 (by decide) (by decide) img e.running ?_ (separates 6 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h2 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 9 (rows[3]).2.1 (by decide) (by decide) img e.running ?_ (separates 9 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h3 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 13 (rows[4]).2.1 (by decide) (by decide) img e.running ?_ (separates 13 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h4 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 20 (rows[5]).2.1 (by decide) (by decide) img e.running ?_ (separates 20 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ (h5 inside) ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 22 (rows[6]).2.1 (by decide) (by decide) img e.running ?_ (separates 22 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h6 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 29 (rows[7]).2.1 (by decide) (by decide) img e.running ?_ (separates 29 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h7 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 36 (rows[8]).2.1 (by decide) (by decide) img e.running ?_ (separates 36 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h8 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 40 (rows[9]).2.1 (by decide) (by decide) img e.running ?_ (separates 40 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h9 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 45 (rows[10]).2.1 (by decide) (by decide) img e.running ?_ (separates 45 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ (h10 nonzero) ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 47 (rows[11]).2.1 (by decide) (by decide) img e.running ?_ (separates 47 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ h11 ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 51 (rows[12]).2.1 (by decide) (by decide) img e.running ?_ (separates 51 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ branch ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 62 (rows[16]).2.1 (by decide) (by decide) img e.running ?_ (separates 62 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ clearMiss ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 64 (rows[17]).2.1 (by decide) (by decide) img e.running ?_ (separates 64 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ write ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 67 (rows[18]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 67 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ clearStatus ?_
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          refine fetchedAt 69 (rows[19]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 69 (by decide))
            (by decide +kernel) (by decide +kernel) ?_ returnStep (.done _ rfl)
          · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · simp only [Machine.Output, registered]
          rw [result]
          exact ⟨rfl, fun a apart => writeOutput_frame s.mem s.regs.rcx a val apart,
            fun i hi => congrArg some (wordByte s.mem s.regs.rcx val i hi)⟩
    · have unused : used = 0#32 := by simpa using nonzero
      let val : Val := 0
      have result : (input s).answer = val := by
        rw [answer_eq]
        simp [val, offView, lengthView, lengthEq, indexView, countView, cidView, selected, sameCid, doneState, inside, nonzero]
      let miss := {q10 with rip := b + 62#64}
      let atStore := cleared miss
      have branch : step (rows[10]).2.2 q10 = miss := by
        have zf : q10.flags.zf = true := by
          change (Flags.sub .d (s.mem.readSize .d (slot + 4#64)) 0 q9.flags).zf = true
          rw [zero32]
          change (used == 0#32) = true
          simpa using unused
        simp [rows, step, Cpu.stopped, show q10.ms = none from e.running, Op.lockIllegal,
          Cc.eval, zf, Cpu.setRipChecked, miss]
        change (if canonical (b + 45#64 + 2#64 + 15#64) then _ else _) = _
        simp [q10, BitVec.add_assoc, canon62]
      have clearMiss : step (rows[16]).2.2 miss = atStore := clearRax miss e.running
      let afterStore := {atStore with mem := s.mem.writeSize .q s.regs.rcx val, rip := b + 67#64}
      let clear := cleared afterStore
      let final := {clear with regs := {clear.regs with rsp := s.regs.rsp + 8}, rip := target}
      have write : step (rows[17]).2.2 atStore = afterStore := by
        simp [rows, atStore, afterStore, val, cleared, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, miss]
      have imgOut := stableImage (value := val) img imageApart
      have kept := output_preserves_return s.mem s.regs.rcx s.regs.rsp val stackApart
      have clearStatus : step (rows[18]).2.2 afterStore = clear := clearRax afterStore e.running
      have returnStep : step (rows[19]).2.2 clear = final := by
        have canonicalReturn : canonical (clear.mem.readSize .q clear.regs.rsp) = true := by
          change canonical ((s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp) = true
          rw [kept]
          exact e.returnCanonical
        change step Quic.Rd8.X86_64.returnInstruction clear = final
        rw [ret clear e.running canonicalReturn]
        change ({clear with
          regs := {clear.regs with rsp := s.regs.rsp + 8}
          rip := (s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp} : Cpu) = final
        rw [kept, e.link]
      have schedule : reached os.profile (key load s) = [(0, 4), (4, 2), (6, 3), (9, 4), (13, 7), (20, 2), (22, 7), (29, 7), (36, 4), (40, 5), (45, 2), (62, 2), (64, 3), (67, 2), (69, 1)] := by
        cases os <;> simp [reached, sites, missAt, path, key, publicView, OS.profile, countView, indexView, lengthView, lengthEq, cidView, selected, sameCid, doneState, inside, nonzero, countLT, unused]
      refine ⟨final, ?_, ?_, ⟨rfl, rfl, e.running, rfl, rfl⟩, rfl⟩
      · change Fetched b target s (trace os.profile (key load s)) final
        simp only [trace, schedule, List.map_cons, List.map_nil]
        refine fetchedAt 0 (rows[0]).2.1 (by decide) (by decide) img e.running ?_ (separates 0 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h0 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 4 (rows[1]).2.1 (by decide) (by decide) img e.running ?_ (separates 4 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h1 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 6 (rows[2]).2.1 (by decide) (by decide) img e.running ?_ (separates 6 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h2 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 9 (rows[3]).2.1 (by decide) (by decide) img e.running ?_ (separates 9 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h3 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 13 (rows[4]).2.1 (by decide) (by decide) img e.running ?_ (separates 13 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h4 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 20 (rows[5]).2.1 (by decide) (by decide) img e.running ?_ (separates 20 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ (h5 inside) ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 22 (rows[6]).2.1 (by decide) (by decide) img e.running ?_ (separates 22 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h6 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 29 (rows[7]).2.1 (by decide) (by decide) img e.running ?_ (separates 29 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h7 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 36 (rows[8]).2.1 (by decide) (by decide) img e.running ?_ (separates 36 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h8 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 40 (rows[9]).2.1 (by decide) (by decide) img e.running ?_ (separates 40 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ h9 ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 45 (rows[10]).2.1 (by decide) (by decide) img e.running ?_ (separates 45 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ branch ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 62 (rows[16]).2.1 (by decide) (by decide) img e.running ?_ (separates 62 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ clearMiss ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 64 (rows[17]).2.1 (by decide) (by decide) img e.running ?_ (separates 64 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ write ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 67 (rows[18]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 67 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ clearStatus ?_
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        refine fetchedAt 69 (rows[19]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 69 (by decide))
          (by decide +kernel) (by decide +kernel) ?_ returnStep (.done _ rfl)
        · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
        · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · simp only [Machine.Output, registered]
        rw [result]
        exact ⟨rfl, fun a apart => writeOutput_frame s.mem s.regs.rcx a val apart,
          fun i hi => congrArg some (wordByte s.mem s.regs.rcx val i hi)⟩
  · have countGE : count.toNat ≤ idx.toNat := Nat.le_of_not_gt inside
    let val : Val := 0
    have result : (input s).answer = val := by
      rw [answer_eq]
      simp [val, offView, lengthView, lengthEq, indexView, countView, cidView, selected, sameCid, doneState, inside]
    let miss := {q5 with rip := b + 62#64}
    let atStore := cleared miss
    have branch : step (rows[5]).2.2 q5 = miss := by
      simp [rows, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, miss, canon62, inside]
    have clearMiss : step (rows[16]).2.2 miss = atStore := clearRax miss e.running
    let afterStore := {atStore with mem := s.mem.writeSize .q s.regs.rcx val, rip := b + 67#64}
    let clear := cleared afterStore
    let final := {clear with regs := {clear.regs with rsp := s.regs.rsp + 8}, rip := target}
    have write : step (rows[17]).2.2 atStore = afterStore := by
      simp [rows, atStore, afterStore, val, cleared, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Cc.eval, qwordZero, zero32, movzxWord, Scale.toVal, Quic.Rd8.X86_64.carry, Flags.addResult, BitVec.add_assoc, scaled, Cpu.undefBit, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, miss]
    have imgOut := stableImage (value := val) img imageApart
    have kept := output_preserves_return s.mem s.regs.rcx s.regs.rsp val stackApart
    have clearStatus : step (rows[18]).2.2 afterStore = clear := clearRax afterStore e.running
    have returnStep : step (rows[19]).2.2 clear = final := by
      have canonicalReturn : canonical (clear.mem.readSize .q clear.regs.rsp) = true := by
        change canonical ((s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp) = true
        rw [kept]
        exact e.returnCanonical
      change step Quic.Rd8.X86_64.returnInstruction clear = final
      rw [ret clear e.running canonicalReturn]
      change ({clear with
        regs := {clear.regs with rsp := s.regs.rsp + 8}
        rip := (s.mem.writeSize .q s.regs.rcx val).readSize .q s.regs.rsp} : Cpu) = final
      rw [kept, e.link]
    have schedule : reached os.profile (key load s) = [(0, 4), (4, 2), (6, 3), (9, 4), (13, 7), (20, 2), (62, 2), (64, 3), (67, 2), (69, 1)] := by
      cases os <;> simp [reached, sites, missAt, path, key, publicView, OS.profile, countView, indexView, lengthView, lengthEq, cidView, selected, sameCid, doneState, inside, countGE]
    refine ⟨final, ?_, ?_, ⟨rfl, rfl, e.running, rfl, rfl⟩, rfl⟩
    · change Fetched b target s (trace os.profile (key load s)) final
      simp only [trace, schedule, List.map_cons, List.map_nil]
      refine fetchedAt 0 (rows[0]).2.1 (by decide) (by decide) img e.running ?_ (separates 0 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ h0 ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 4 (rows[1]).2.1 (by decide) (by decide) img e.running ?_ (separates 4 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ h1 ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 6 (rows[2]).2.1 (by decide) (by decide) img e.running ?_ (separates 6 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ h2 ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 9 (rows[3]).2.1 (by decide) (by decide) img e.running ?_ (separates 9 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ h3 ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 13 (rows[4]).2.1 (by decide) (by decide) img e.running ?_ (separates 13 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ h4 ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 20 (rows[5]).2.1 (by decide) (by decide) img e.running ?_ (separates 20 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ branch ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 62 (rows[16]).2.1 (by decide) (by decide) img e.running ?_ (separates 62 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ clearMiss ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 64 (rows[17]).2.1 (by decide) (by decide) img e.running ?_ (separates 64 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ write ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 67 (rows[18]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 67 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ clearStatus ?_
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      refine fetchedAt 69 (rows[19]).2.1 (by decide) (by decide) imgOut e.running ?_ (separates 69 (by decide))
        (by decide +kernel) (by decide +kernel) ?_ returnStep (.done _ rfl)
      · simp [b, e.pc, BitVec.add_assoc, scaled, Cpu.undefBit, cleared, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      · cases os <;> simp [b, e.pc, observe, rows, data, OS.profile, key, publicView, offView, Ea.addr, Ea.offset, Regs.get, scaled, Cpu.undefBit, cleared, BitVec.add_assoc, slot, miss, atStore, afterStore, clear, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
    · simp only [Machine.Output, registered]
      rw [result]
      exact ⟨rfl, fun a apart => writeOutput_frame s.mem s.regs.rcx a val apart,
        fun i hi => congrArg some (wordByte s.mem s.regs.rcx val i hi)⟩

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s admitted
    obtain ⟨e⟩ := admitted
    by_cases len8 : (input s).length = 8#64
    · exact validLength os load s e len8
    · exact replay_wrong_length os load s e len8
  · intro load s _ _ _ _ ha hb
    exact unique ha hb
  · intro load s admitted
    obtain ⟨e⟩ := admitted
    apply footprint_from_layout _ _ e.layout
    exact offset_from_table _ e.tablePosition

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

#print axioms linux_equal
#print axioms windows_equal
#print axioms macos_equal

end Quic.ConnFind.X86_64
