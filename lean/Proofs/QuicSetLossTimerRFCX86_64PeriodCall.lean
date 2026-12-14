import Expected.QuicSetLossTimerRFCX86_64PeriodCall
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

private theorem nextAddr (base : Val) (anti : Bool) (a b : Nat) :
    periodAt base anti a + BitVec.ofNat 64 b = periodAt base anti (a + b) := by
  simp only [periodAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

private def displacement (anti : Bool) : Val := if anti then -5641 else -5513

private theorem callTarget (base : Val) (anti : Bool) :
    periodContinuation base anti + displacement anti = ptoBase base := by
  cases anti <;>
    simp only [periodAt, periodStart, periodContinuation, periodStore, displacement, ptoBase, BitVec.add_assoc] <;> rfl

theorem period_call_with_ambient :
    ∀ (base : Val) (anti : Bool) (s : Cpu),
      s.ms = none → s.rip = periodAt base anti 0 → memoryImage base s.mem = image →
      apart base image.length (s.regs.rsp - 8) 16 →
      canonical (ptoBase base) = true →
      ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
        trace = [(periodAt base anti 0, none, none), (periodAt base anti 3, none, none),
          (periodAt base anti (periodStore anti), none, some (s.regs.rsp, 8)),
          (periodAt base anti (periodStore anti + 4), none, none),
          (periodAt base anti (periodStore anti + 8), none, none),
          (periodAt base anti (periodStore anti + 13), none, some (s.regs.rsp - 8, 8))] ∧
        t.rip = ptoBase base ∧ t.ms = none ∧ t.regs = {s.regs with
          rsp := s.regs.rsp - 8
          rdi := s.regs.rbx
          rsi := s.regs.rsp
          rdx := s.regs.rsp + 8} ∧
        t.mem = (s.mem.writeSize .q s.regs.rsp (callIndex anti s)).writeSize .q
          (s.regs.rsp - 8) (periodContinuation base anti) ∧ memoryImage base t.mem = image ∧
        Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base anti s live pc img distinct target
  have zero : s.regs.rsp - 8 + BitVec.ofNat 64 8 = s.regs.rsp := by bv_omega
  have indexApart : apart base image.length s.regs.rsp 8 := by
    simpa only [BitVec.add_zero, zero] using
      subApart distinct (i := 0) (j := 8) (m := image.length) (n := 8) (by omega) (by decide)
  have linkApart : apart base image.length (s.regs.rsp - 8) 8 := by
    simpa only [BitVec.add_zero] using
      subApart distinct (i := 0) (j := 0) (m := image.length) (n := 8) (by omega) (by decide)
  let k := periodStore anti
  let m := s.mem.writeSize .q s.regs.rsp (callIndex anti s)
  let n := m.writeSize .q (s.regs.rsp - 8) (periodContinuation base anti)
  have hm := imageAfterWord base s.regs.rsp (callIndex anti s) s.mem img indexApart
  have hn := imageAfterWord base (s.regs.rsp - 8) (periodContinuation base anti) m hm linkApart
  let a : Cpu := {s with rip := periodAt base anti 3, regs := {s.regs with rdi := s.regs.rbx}}
  let b : Cpu := {a with rip := periodAt base anti k, regs := {a.regs with rsi := callIndex anti s}}
  let c : Cpu := {b with rip := periodAt base anti (k+4), mem := m}
  let d : Cpu := {c with rip := periodAt base anti (k+8), regs := {c.regs with rsi := s.regs.rsp}}
  let e : Cpu := {d with rip := periodAt base anti (k+13), regs := {d.regs with rdx := s.regs.rsp + 8}}
  let t : Cpu := {e with rip := ptoBase base, mem := n, regs := {e.regs with rsp := s.regs.rsp - 8}}
  let i0 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  let i1 : Instr := if anti then ⟨.mov .d (.reg .rsi) (.imm 0), 5⟩
    else ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  let i2 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩
  let i3 : Instr := ⟨.lea .q .rsi {base := some .rsp}, 4⟩
  let i4 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  let i5 : Instr := ⟨.call (.rel (displacement anti)), 5⟩
  have ha : step i0 s = a := by
    simp [i0, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView]
    exact nextAddr base anti 0 3
  have hb : step i1 a = b := by
    cases anti <;>
      simp [i1, a, b, k, periodStore, callIndex, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get,
        Regs.set, Value.writeView, Value.trunc, Size.mask, nextAddr,
        show ∀ v : Val, v &&& 0xffffffffffffffff#64 = v from fun _ => BitVec.and_allOnes]
  have hc : step i2 b = c := by
    refine (show _ = _ from storeStep b _ _ .rsp (0 : Int) 4 live (Or.inr ⟨.rsi, rfl, rfl⟩)).trans ?_
    simp only [a, b, c, m, Regs.get, nextAddr, show ((0 : Int) : Val) = 0#64 from rfl, BitVec.add_zero]
  have hd : step i3 c = d := by
    simp [i3, b, a, c, d, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.offset, nextAddr, Nat.add_assoc]
  have he : step i4 d = e := by
    simp [i4, c, b, a, d, e, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.offset, nextAddr, Nat.add_assoc]
  have fallthrough : e.rip + 5#64 = periodContinuation base anti := nextAddr base anti (k+13) 5
  have ip : e.rip + 5#64 + displacement anti = ptoBase base :=
    (congrArg (· + displacement anti) fallthrough).trans (callTarget base anti)
  have ht : step i5 e = t := by
    refine (call_effect e (displacement anti) live (by rw [ip]; exact target)).trans ?_
    rw [ip, fallthrough]
    rfl
  have fetchAt (u : Cpu) (k : Nat) (hi : periodStart anti + k < 2^64) (loc : u.rip = periodAt base anti k)
      (imageRead : memoryImage base u.mem = image) (i : Instr)
      (decodeAt : decode (image.drop (periodStart anti + k)) = some i) : fetch base u = some i := by
    unfold fetch
    rw [imageRead, loc]
    have cancel : periodAt base anti k - base = BitVec.ofNat 64 (periodStart anti + k) := by
      unfold periodAt
      bv_omega
    rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  have bound (k : Nat) (small : k ≤ 21) : periodStart anti + k < 2^64 := by
    cases anti <;> simp [periodStart] <;> omega
  have ksmall : k ≤ 8 := by cases anti <;> decide
  have f0 := fetchAt s 0 (bound _ (by omega)) pc img i0 (by cases anti <;> decide)
  have f1 := fetchAt a 3 (bound _ (by omega)) rfl img i1 (by cases anti <;> decide)
  have f2 := fetchAt b k (bound _ (by omega)) rfl img i2 (by cases anti <;> decide)
  have f3 := fetchAt c (k+4) (bound _ (by omega)) rfl hm i3 (by cases anti <;> decide)
  have f4 := fetchAt d (k+8) (bound _ (by omega)) rfl hm i4 (by cases anti <;> decide)
  have f5 := fetchAt e (k+13) (bound _ (by omega)) rfl hm i5 (by cases anti <;> decide)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have run := one s a i0 live f0 ha <| one a b i1 live f1 hb <| one b c i2 live f2 hc <|
    one c d i3 live f3 hd <| one d e i4 live f4 he <| one e t i5 live f5 ht (.done t)
  refine ⟨_, t, run, ?_, rfl, live, rfl, rfl, hn, rfl⟩
  cases anti <;>
    simp [observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get,
      i0, i1, i2, i3, i4, i5, a, b, c, d, e, k, pc]

theorem period_call_equal : PeriodCallExpected := by
  intro base anti s live pc img distinct target
  obtain ⟨trace, t, run, observe, ip, alive, regs, mem, code, _⟩ :=
    period_call_with_ambient base anti s live pc img distinct target
  exact ⟨trace, t, run, observe, ip, alive, regs, mem, code⟩

end Quic.SetLossTimer.RFC9002.X86_64
