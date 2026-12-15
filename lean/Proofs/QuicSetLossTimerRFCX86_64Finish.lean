import Expected.QuicSetLossTimerRFCX86_64Finish
import Proofs.QuicCloseTimerX86_64Prefix

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.SetLossTimer.X86_64 (observe)
open Quic.CloseTimer.X86_64 (writeN_outside read_word_unchanged storeStep)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem fetchAt (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (hi : off < 2^64) (pc : s.rip = base + BitVec.ofNat 64 off)
    (himg : memoryImage base s.mem = image)
    (hd : decode (image.drop off) = some i) : fetch base s = some i := by
  unfold fetch
  rw [himg, pc]
  have cancel : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem finish_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 422 → memoryImage base s.mem = image →
    (∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rbx + 2304 + BitVec.ofNat 64 j) →
    (∀ i < 40, ∀ j < 8, s.regs.rsp + 24 + BitVec.ofNat 64 i ≠ s.regs.rbx + 2304 + BitVec.ofNat 64 j) →
    canonical (s.mem.readSize .q (s.regs.rsp + 56)) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base + 422, none, some (s.regs.rbx + 2304, 8)), (base + 429, none, none),
        (base + 431, none, none), (base + 435, some (s.regs.rsp + 24, 8), none),
        (base + 437, some (s.regs.rsp + 32, 8), none), (base + 439, some (s.regs.rsp + 40, 8), none),
        (base + 440, some (s.regs.rsp + 48, 8), none), (base + 441, some (s.regs.rsp + 56, 8), none)] ∧
      t.mem = s.mem.writeSize .q (s.regs.rbx + 2304) s.regs.r12 ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 56) ∧ t.ms = none ∧
      t.regs = { s.regs with
        rax := 0, rsp := s.regs.rsp + 64,
        r13 := s.mem.readSize .q (s.regs.rsp + 24), r12 := s.mem.readSize .q (s.regs.rsp + 32),
        rbp := s.mem.readSize .q (s.regs.rsp + 40), rbx := s.mem.readSize .q (s.regs.rsp + 48) } ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img codeFrame stackFrame target
  let addr := s.regs.rbx + 2304
  let stack := s.regs.rsp
  let mem := s.mem.writeSize .q addr s.regs.r12
  have img' : memoryImage base mem = image := by
    rw [← img]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (writeN_outside _ _ _ _ _ (codeFrame i (List.mem_range.mp hi)))
  have saved (offset : Nat) (bound : offset ≤ 32) :
      mem.readSize .q (stack + 24 + BitVec.ofNat 64 offset) =
        s.mem.readSize .q (stack + 24 + BitVec.ofNat 64 offset) := by
    apply read_word_unchanged
    intro i hi
    apply writeN_outside
    intro j hj
    rw [BitVec.add_assoc (stack + 24), ← BitVec.ofNat_add]
    exact stackFrame _ (by omega) _ hj
  have save24 : mem.readSize .q (stack + 24) = s.mem.readSize .q (stack + 24) := by
    simpa using saved 0 (by decide)
  have save32 : mem.readSize .q (stack + 32) = s.mem.readSize .q (stack + 32) := by
    simpa only [BitVec.add_assoc] using saved 8 (by decide)
  have save40 : mem.readSize .q (stack + 40) = s.mem.readSize .q (stack + 40) := by
    simpa only [BitVec.add_assoc] using saved 16 (by decide)
  have save48 : mem.readSize .q (stack + 48) = s.mem.readSize .q (stack + 48) := by
    simpa only [BitVec.add_assoc] using saved 24 (by decide)
  have save56 : mem.readSize .q (stack + 56) = s.mem.readSize .q (stack + 56) := by
    simpa only [BitVec.add_assoc] using saved 32 (by decide)
  let a := {s with mem, rip := base + 429}
  let b := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ a
  let c := step ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ b
  let d := step ⟨.pop .q (.reg .r13), 2⟩ c
  let e := step ⟨.pop .q (.reg .r12), 2⟩ d
  let f := step ⟨.pop .q (.reg .rbp), 1⟩ e
  let g := step ⟨.pop .q (.reg .rbx), 1⟩ f
  let t := step ⟨.ret, 1⟩ g
  have ha : step ⟨.mov .q (.mem {base := some .rbx, disp := 2304}) (.reg .r12), 7⟩ s = a := by
    refine (show _ = _ from storeStep s _ _ .rbx (2304 : Int) 7 live (Or.inr ⟨.r12, rfl, rfl⟩)).trans ?_
    simp only [a, mem, addr, Regs.get, pc, BitVec.add_assoc]
    rfl
  have hb : b = { a with
      regs := {s.regs with rax := 0},
      oracle := a.undefBit.2.oracle,
      flags := Flags.logic .d 0 a.undefBit.1 a.flags, rip := base + 431 } := by
    simp [b, a, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Cpu.undefBit, BitVec.add_assoc]
  have hc : c = { b with
      regs := {s.regs with rax := 0, rsp := stack + 24},
      flags := Flags.add .q stack 24 b.flags, rip := base + 435 } := by
    simp [c, hb, a, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Flags.addResult, Size.mask,
      show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes, stack, BitVec.add_assoc]
  have hd : d = { c with regs := {c.regs with r13 := s.mem.readSize .q (stack + 24), rsp := stack + 32}, rip := base + 437 } := by
    simp [d, hc, hb, a, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
      Cpu.readMem, Cpu.popValue, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView, BitVec.add_assoc]
    exact save24
  have he : e = { d with regs := {d.regs with r12 := s.mem.readSize .q (stack + 32), rsp := stack + 40}, rip := base + 439 } := by
    simp [e, hd, hc, hb, a, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
      Cpu.readMem, Cpu.popValue, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView, BitVec.add_assoc]
    exact save32
  have hf : f = { e with regs := {e.regs with rbp := s.mem.readSize .q (stack + 40), rsp := stack + 48}, rip := base + 440 } := by
    simp [f, he, hd, hc, hb, a, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
      Cpu.readMem, Cpu.popValue, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView, BitVec.add_assoc]
    exact save40
  have hg : g = { f with regs := {f.regs with rbx := s.mem.readSize .q (stack + 48), rsp := stack + 56}, rip := base + 441 } := by
    simp [g, hf, he, hd, hc, hb, a, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
      Cpu.readMem, Cpu.popValue, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView, BitVec.add_assoc]
    exact save48
  have saveReturn : mem.readSize .q (s.regs.rsp + 56) = s.mem.readSize .q (s.regs.rsp + 56) := save56
  have ht : t = {g with regs := {g.regs with rsp := stack + 64}, rip := s.mem.readSize .q (stack + 56) } := by
    simp [t, hg, hf, he, hd, hc, hb, a, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg,
      Cpu.readMem, Regs.get, Regs.set, Value.writeView, stack, BitVec.add_assoc]
    have same : mem.readSize .q (s.regs.rsp + 56#64) = s.mem.readSize .q (s.regs.rsp + 56#64) := saveReturn
    have good : canonical (s.mem.readSize .q (s.regs.rsp + 56#64)) = true := target
    rw [same, if_pos good]
  let i0 : Instr := ⟨.mov .q (.mem {base := some .rbx, disp := 2304}) (.reg .r12), 7⟩
  let i1 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  let i2 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
  let i3 : Instr := ⟨.pop .q (.reg .r13), 2⟩
  let i4 : Instr := ⟨.pop .q (.reg .r12), 2⟩
  let i5 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
  let i6 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
  let i7 : Instr := ⟨.ret, 1⟩
  have fa : fetch base s = some i0 := fetchAt base s 422 i0 (by decide) pc img (by decide)
  have fb : fetch base a = some i1 := fetchAt base a 429 i1 (by decide) rfl img' (by decide)
  have fc : fetch base b = some i2 := fetchAt base b 431 i2 (by decide)
    (by rw [hb]; rfl) (by rw [hb]; exact img') (by decide)
  have fd : fetch base c = some i3 := fetchAt base c 435 i3 (by decide)
    (by rw [hc]; rfl) (by rw [hc, hb]; exact img') (by decide)
  have fe : fetch base d = some i4 := fetchAt base d 437 i4 (by decide)
    (by rw [hd]; rfl) (by rw [hd, hc, hb]; exact img') (by decide)
  have ff : fetch base e = some i5 := fetchAt base e 439 i5 (by decide)
    (by rw [he]; rfl) (by rw [he, hd, hc, hb]; exact img') (by decide)
  have fg : fetch base f = some i6 := fetchAt base f 440 i6 (by decide)
    (by rw [hf]; rfl) (by rw [hf, he, hd, hc, hb]; exact img') (by decide)
  have fr : fetch base g = some i7 := fetchAt base g 441 i7 (by decide)
    (by rw [hg]; rfl) (by rw [hg, hf, he, hd, hc, hb]; exact img') (by decide)
  have last : Fetched base g [observe i7 g] t :=
    .next (by rw [hg, hf, he, hd, hc, hb]; exact live) fr (.done _)
  have fromF := Fetched.next (by rw [hf, he, hd, hc, hb]; exact live) fg last
  have fromE := Fetched.next (by rw [he, hd, hc, hb]; exact live) ff fromF
  have fromD := Fetched.next (by rw [hd, hc, hb]; exact live) fe fromE
  have fromC := Fetched.next (by rw [hc, hb]; exact live) fd fromD
  have fromB := Fetched.next (by rw [hb]; exact live) fc fromC
  have fromA : Fetched base a _ t := Fetched.next live fb fromB
  have run : Fetched base s (observe i0 s :: [observe i1 a, observe i2 b, observe i3 c, observe i4 d, observe i5 e, observe i6 f, observe i7 g]) t := by
    apply Fetched.next live fa
    change Fetched base (step i0 s) _ t
    change step i0 s = a at ha
    rw [ha]
    exact fromA
  refine ⟨_, t, run, ?_, ?_⟩
  · simp [i0, i1, i2, i3, i4, i5, i6, i7, hg, hf, he, hd, hc, hb, a,
      observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get, stack, pc]
  · rw [ht, hg, hf, he, hd, hc, hb]
    exact ⟨rfl, rfl, live, rfl, rfl⟩

theorem finish_equal : FinishExpected := by
  intro base s live pc img code frame ret
  obtain ⟨trace, t, run, obs, mem, returnPC, alive, regs, _⟩ := finish_with_ambient base s live pc img code frame ret
  exact ⟨trace, t, run, obs, mem, returnPC, alive, regs⟩

end Quic.SetLossTimer.RFC9002.X86_64
