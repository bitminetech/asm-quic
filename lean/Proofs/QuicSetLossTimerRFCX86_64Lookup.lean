import Expected.QuicSetLossTimerRFCX86_64Lookup
import Proofs.QuicCloseTimerX86_64Prefix

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event apart)
open Quic.CloseTimer.X86_64 (writeN_outside subApart storeStep call_effect)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem imageAfterWord (base p v : Val) (mem : Mem)
    (img : memoryImage base mem = image) (outside : apart base image.length p 8) :
    memoryImage base (mem.writeSize .q p v) = image := by
  rw [← img]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeN_outside _ _ _ _ _ (outside i (List.mem_range.mp hi)))

private theorem nextAddr (base : Val) (probe : Bool) (a b : Nat) :
    lookupAt base probe a + BitVec.ofNat 64 b = lookupAt base probe (a + b) := by
  simp only [lookupAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

private def displacement (probe : Bool) : Val := if probe then -5771 else -5632

private theorem callTarget (base : Val) (probe : Bool) :
    lookupAt base probe 21 + displacement probe = spaceBase base := by
  cases probe <;>
    simp only [lookupAt, lookupStart, displacement, spaceBase, BitVec.add_assoc] <;> rfl

theorem lookup_call_with_ambient :
  ∀ (base : Val) (probe : Bool) (s : Cpu),
    s.ms = none → s.rip = lookupAt base probe 0 → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp - 8) 16 →
    canonical (spaceBase base) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(lookupAt base probe 0, none, none), (lookupAt base probe 3, none, some (s.regs.rsp, 8)),
        (lookupAt base probe 7, none, none), (lookupAt base probe 11, none, none),
        (lookupAt base probe 16, none, some (s.regs.rsp - 8, 8))] ∧
      t.rip = spaceBase base ∧ t.ms = none ∧ t.regs = {s.regs with
        rsp := s.regs.rsp - 8, rdi := s.regs.rsp, rsi := s.regs.rsp + 8} ∧
      t.mem = (s.mem.writeSize .q s.regs.rsp s.regs.rbp).writeSize .q
        (s.regs.rsp - 8) (lookupAt base probe 21) ∧ memoryImage base t.mem = image ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base probe s live pc img distinct target
  have zero : s.regs.rsp - 8 + BitVec.ofNat 64 8 = s.regs.rsp := by bv_omega
  have indexApart : apart base image.length s.regs.rsp 8 := by
    simpa only [BitVec.add_zero, zero] using
      subApart distinct (i := 0) (j := 8) (m := image.length) (n := 8) (by omega) (by decide)
  have linkApart : apart base image.length (s.regs.rsp - 8) 8 := by
    simpa only [BitVec.add_zero] using
      subApart distinct (i := 0) (j := 0) (m := image.length) (n := 8) (by omega) (by decide)
  let m := s.mem.writeSize .q s.regs.rsp s.regs.rbp
  let n := m.writeSize .q (s.regs.rsp - 8) (lookupAt base probe 21)
  have hm := imageAfterWord base s.regs.rsp s.regs.rbp s.mem img indexApart
  have hn := imageAfterWord base (s.regs.rsp - 8) (lookupAt base probe 21) m hm linkApart
  let a : Cpu := {s with rip := lookupAt base probe 3, regs := {s.regs with rsi := s.regs.rbp}}
  let b : Cpu := {a with rip := lookupAt base probe 7, mem := m}
  let c : Cpu := {b with rip := lookupAt base probe 11, regs := {b.regs with rdi := s.regs.rsp}}
  let d : Cpu := {c with rip := lookupAt base probe 16, regs := {c.regs with rsi := s.regs.rsp + 8}}
  let t : Cpu := {d with rip := spaceBase base, mem := n, regs := {d.regs with rsp := s.regs.rsp - 8}}
  let i0 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  let i1 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩
  let i2 : Instr := ⟨.lea .q .rdi {base := some .rsp}, 4⟩
  let i3 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
  let i4 : Instr := ⟨.call (.rel (displacement probe)), 5⟩
  have ha : step i0 s = a := by
    simp [i0, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView]
    exact nextAddr base probe 0 3
  have hb : step i1 a = b := by
    refine (show _ = _ from storeStep a _ _ .rsp (0 : Int) 4 live (Or.inr ⟨.rsi, rfl, rfl⟩)).trans ?_
    simp only [a, b, m, Regs.get, nextAddr, show ((0 : Int) : Val) = 0#64 from rfl, BitVec.add_zero]
  have hc : step i2 b = c := by
    simp [i2, b, a, c, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.offset]
    exact nextAddr base probe 7 4
  have hd : step i3 c = d := by
    simp [i3, c, b, a, d, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.offset]
    exact nextAddr base probe 11 5
  have fallthrough : d.rip + 5#64 = lookupAt base probe 21 := nextAddr base probe 16 5
  have ip : d.rip + 5#64 + displacement probe = spaceBase base :=
    (congrArg (· + displacement probe) fallthrough).trans (callTarget base probe)
  have ht : step i4 d = t := by
    refine (call_effect d (displacement probe) live (by rw [ip]; exact target)).trans ?_
    rw [ip, fallthrough]
    rfl
  have fetchAt (u : Cpu) (k : Nat) (hi : lookupStart probe + k < 2^64) (loc : u.rip = lookupAt base probe k)
      (imageRead : memoryImage base u.mem = image) (i : Instr)
      (decodeAt : decode (image.drop (lookupStart probe + k)) = some i) : fetch base u = some i := by
    unfold fetch
    rw [imageRead, loc]
    have cancel : lookupAt base probe k - base = BitVec.ofNat 64 (lookupStart probe + k) := by
      unfold lookupAt
      bv_omega
    rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  have bound (k : Nat) (small : k ≤ 16) : lookupStart probe + k < 2^64 := by
    cases probe <;> simp [lookupStart] <;> omega
  have f0 := fetchAt s 0 (bound _ (by decide)) pc img i0 (by cases probe <;> decide)
  have f1 := fetchAt a 3 (bound _ (by decide)) rfl img i1 (by cases probe <;> decide)
  have f2 := fetchAt b 7 (bound _ (by decide)) rfl hm i2 (by cases probe <;> decide)
  have f3 := fetchAt c 11 (bound _ (by decide)) rfl hm i3 (by cases probe <;> decide)
  have f4 := fetchAt d 16 (bound _ (by decide)) rfl hm i4 (by cases probe <;> decide)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have run := one s a i0 live f0 ha <| one a b i1 live f1 hb <| one b c i2 live f2 hc <|
    one c d i3 live f3 hd <| one d t i4 live f4 ht (.done t)
  refine ⟨_, t, run, ?_, rfl, live, rfl, rfl, hn, rfl⟩
  simp [observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get,
    i0, i1, i2, i3, i4, a, b, c, d, pc]

theorem lookup_call_equal : LookupCallExpected := by
  intro base probe s live pc img distinct target
  obtain ⟨trace, t, run, observed, pc, alive, regs, mem, loaded, _⟩ := lookup_call_with_ambient base probe s live pc img distinct target
  exact ⟨trace, t, run, observed, pc, alive, regs, mem, loaded⟩

end Quic.SetLossTimer.RFC9002.X86_64
