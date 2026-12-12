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

private theorem zero (a b : BitVec 64) (f : Flags) :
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
    simp [q1, q2, rows, step, Cpu.stopped, e.running, Op.lockIllegal, Cc.eval, zero, wrong',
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

end Quic.ConnFind.X86_64
