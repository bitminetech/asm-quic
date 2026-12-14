import Expected.QuicSetLossTimerRFCX86_64Schedule
import Proofs.QuicSetLossTimerRFCX86_64Prologue

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event apart)
open Quic.CloseTimer.X86_64 (writeN_outside storeStep subApart)

set_option maxRecDepth 4096

theorem setup_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 10 → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp + 16) 8 →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base + 10, none, none), (base + 13, none, some (s.regs.rsp + 16, 8)),
        (base + 18, none, none), (base + 25, none, none)] ∧
      t.rip = base + 27 ∧ t.ms = none ∧
      t.regs = {s.regs with rbx := s.regs.rdi, rbp := 0, r12 := -1} ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp + 16) s.regs.rsi ∧ memoryImage base t.mem = image ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img distinct
  let m := s.mem.writeSize .q (s.regs.rsp + 16) s.regs.rsi
  have imageM : memoryImage base m = image := by
    rw [← img]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (writeN_outside _ _ _ _ _ (distinct i (List.mem_range.mp hi)))
  let a : Cpu := {s with rip := base + 13, regs := {s.regs with rbx := s.regs.rdi}}
  let b : Cpu := {a with rip := base + 18, mem := m}
  let c : Cpu := {b with rip := base + 25, regs := {b.regs with r12 := -1}}
  let d : Cpu := {c with
    rip := base + 27
    regs := {c.regs with rbp := 0}
    flags := Flags.logic .d 0 c.undefBit.1 c.flags
    oracle := c.undefBit.2.oracle }
  let i0 : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  let i1 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩
  let i2 : Instr := ⟨.mov .q (.reg .r12) (.imm (-1)), 7⟩
  let i3 : Instr := ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
  have ha : step i0 s = a := by
    simp [i0, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, BitVec.add_assoc]
  have hb : step i1 a = b := by
    refine (show _ = _ from storeStep a _ _ .rsp (16 : Int) 5 live (Or.inr ⟨.rsi, rfl, rfl⟩)).trans ?_
    simp only [a, b, m, Regs.get, BitVec.add_assoc]
    rfl
  have hc : step i2 b = c := by
    simp [i2, b, c, a, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
      Value.trunc, Size.mask, BitVec.add_assoc]
  have hd : step i3 c = d := by
    simp [i3, c, b, a, d, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Cpu.undefBit, BitVec.add_assoc]
  have fetchAt (u : Cpu) (k : Nat) (hi : k < 2^64) (loc : u.rip = base + BitVec.ofNat 64 k)
      (imageRead : memoryImage base u.mem = image) (i : Instr)
      (decodeAt : decode (image.drop k) = some i) : fetch base u = some i := by
    unfold fetch
    rw [imageRead, loc]
    have cancel : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by bv_omega
    rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  have f0 := fetchAt s 10 (by decide) pc img i0 (by decide)
  have f1 := fetchAt a 13 (by decide) rfl img i1 (by decide)
  have f2 := fetchAt b 18 (by decide) rfl imageM i2 (by decide)
  have f3 := fetchAt c 25 (by decide) rfl imageM i3 (by decide)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev d) :
      Fetched base u (observe i u :: ev) d :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have run := one s a i0 live f0 ha <| one a b i1 live f1 hb <| one b c i2 live f2 hc <|
    one c d i3 live f3 hd (.done d)
  refine ⟨_, d, run, ?_, rfl, live, rfl, rfl, imageM, rfl⟩
  simp [observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get,
    i0, i1, i2, i3, a, b, c, pc]

theorem setup_equal : SetupExpected := by
  intro base s live pc img outside
  obtain ⟨trace, t, run, obs, loc, alive, regs, mem, loaded, _⟩ := setup_with_ambient base s live pc img outside
  exact ⟨trace, t, run, obs, loc, alive, regs, mem, loaded⟩

private theorem append {base : Val} {s u t : Cpu} {a b : List Event}
    (first : Fetched base s a u) (last : Fetched base u b t) : Fetched base s (a ++ b) t := by
  induction first with
  | done => exact last
  | next live fetch _ ih => exact .next live fetch (ih last)

theorem enter_loss_scan_with_schedule :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp - 56) 56 →
    ∃ t : Cpu, Fetched base s (startSchedule base s.regs.rsp) t ∧
      t.rip = base + 27 ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp - 56, rbx := s.regs.rdi, rbp := 0, r12 := -1} ∧
      t.mem = ((prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem).writeSize .q
        (s.regs.rsp - 56 + 16) s.regs.rsi ∧ memoryImage base t.mem = image ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img outside
  have spillAddr : s.regs.rsp - 56 + BitVec.ofNat 64 24 = s.regs.rsp - 32 := by bv_omega
  have spillSeparate : apart base image.length (s.regs.rsp - 32) 32 := by
    simpa only [BitVec.add_zero, spillAddr] using subApart outside (i := 0) (j := 24)
      (m := image.length) (n := 32) (by omega) (by decide)
  obtain ⟨first, u, exec, trace, loc, alive, regs, mem, imageU, firstAmbient⟩ :=
    prologue_with_ambient base s live pc img spillSeparate
  have clockSeparate : apart base image.length (u.regs.rsp + 16) 8 := by
    rw [regs]
    simpa only [BitVec.add_zero] using subApart outside (i := 0) (j := 16)
      (m := image.length) (n := 8) (by omega) (by decide)
  obtain ⟨last, t, exec', trace', loc', alive', regs', mem', imageT, lastAmbient⟩ :=
    setup_with_ambient base u alive loc imageU clockSeparate
  have eq : first ++ last = startSchedule base s.regs.rsp := by
    rw [trace, trace', regs]
    rfl
  refine ⟨t, eq ▸ append exec exec', loc', alive', ?_, ?_, imageT, lastAmbient.trans firstAmbient⟩
  · rw [regs', regs]
  · rw [mem', mem, regs]

theorem enter_loss_scan_equal : EnterLossScanExpected := by
  intro base s live pc img outside
  obtain ⟨t, run, loc, alive, regs, mem, loaded, _⟩ := enter_loss_scan_with_schedule base s live pc img outside
  exact ⟨_, t, run, rfl, loc, alive, regs, mem, loaded⟩

end Quic.SetLossTimer.RFC9002.X86_64
