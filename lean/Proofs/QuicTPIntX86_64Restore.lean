import Expected.QuicTPIntX86_64Restore
import Proofs.QuicTPIntX86_64Bridge
import Expected.QuicTPIntX86_64RestoreTrace

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem advance (base : Val) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem popReg (s : Cpu) (g : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg g),n⟩ s =
      ((s.setReg .q .rsp (s.regs.rsp+8#64)).setReg .q g (s.mem.readSize .q s.regs.rsp)).setRip
        (s.rip + BitVec.ofNat 64 n) := by
  have sz : BitVec.ofNat 64 Size.q.bytes = 8#64 := rfl
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.popValue, Cpu.getReg, Cpu.writeOperand, Cpu.readMem,
    Cpu.setRip, Regs.get, sz]

private theorem restore_runs :
  ∀ (base : Val) (s : Cpu) (continuation : Val),
    s.rip = address base 303 → s.ms = none → memoryImage base s.mem = bytes →
    s.mem.readSize .q (s.regs.rsp+152) = continuation → canonical continuation = true →
    ∃ t, Fetched base s (restorePCs base) t ∧ AddressFetched base s (restoreEvents base s.regs.rsp continuation) t ∧
      t.rip = continuation ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = restoredRegisters s ∧ t.flags.df = s.flags.df := by
  intro base s continuation pc live image link canon
  let r := restoredRegisters s
  let a := {s with
    regs := {s.regs with rsp := s.regs.rsp+104}
    rip := address base 307
    flags := Flags.add .q s.regs.rsp 104 s.flags}
  let b := {a with regs := {a.regs with rsp := s.regs.rsp+112, r15 := r.r15}, rip := address base 309}
  let c := {b with regs := {b.regs with rsp := s.regs.rsp+120, r14 := r.r14}, rip := address base 311}
  let d := {c with regs := {c.regs with rsp := s.regs.rsp+128, r13 := r.r13}, rip := address base 313}
  let e := {d with regs := {d.regs with rsp := s.regs.rsp+136, r12 := r.r12}, rip := address base 315}
  let f := {e with regs := {e.regs with rsp := s.regs.rsp+144, rbp := r.rbp}, rip := address base 316}
  let g := {f with regs := {f.regs with rsp := s.regs.rsp+152, rbx := r.rbx}, rip := address base 317}
  let t := {g with regs := r, rip := continuation}
  have mask (v : Val) : v &&& Size.mask .q = v := BitVec.and_allOnes
  have ex0 : step ⟨.bin .add .q (.reg .rsp) (.imm 104),4⟩ s = a := by
    have k : s.rip+4#64 = address base 307 := pc ▸ advance base 303 4
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Flags.addResult, a, mask, k]
  have ex1 : step ⟨.pop .q (.reg .r15),2⟩ a = b := by
    rw [popReg a .r15 2 live]
    have addr : a.regs.rsp+8#64 = s.regs.rsp+112 := by
      change (s.regs.rsp+104)+8 = _
      bv_omega
    have nextPC : a.rip+2#64 = address base 309 := advance base 307 2
    rw [addr,nextPC]
    rfl
  have ex2 : step ⟨.pop .q (.reg .r14),2⟩ b = c := by
    rw [popReg b .r14 2 live]
    have addr : b.regs.rsp+8#64 = s.regs.rsp+120 := by
      change (s.regs.rsp+112)+8 = _
      bv_omega
    have nextPC : b.rip+2#64 = address base 311 := advance base 309 2
    rw [addr,nextPC]
    rfl
  have ex3 : step ⟨.pop .q (.reg .r13),2⟩ c = d := by
    rw [popReg c .r13 2 live]
    have addr : c.regs.rsp+8#64 = s.regs.rsp+128 := by
      change (s.regs.rsp+120)+8 = _
      bv_omega
    have nextPC : c.rip+2#64 = address base 313 := advance base 311 2
    rw [addr,nextPC]
    rfl
  have ex4 : step ⟨.pop .q (.reg .r12),2⟩ d = e := by
    rw [popReg d .r12 2 live]
    have addr : d.regs.rsp+8#64 = s.regs.rsp+136 := by
      change (s.regs.rsp+128)+8 = _
      bv_omega
    have nextPC : d.rip+2#64 = address base 315 := advance base 313 2
    rw [addr,nextPC]
    rfl
  have ex5 : step ⟨.pop .q (.reg .rbp),1⟩ e = f := by
    rw [popReg e .rbp 1 live]
    have addr : e.regs.rsp+8#64 = s.regs.rsp+144 := by
      change (s.regs.rsp+136)+8 = _
      bv_omega
    have nextPC : e.rip+1#64 = address base 316 := advance base 315 1
    rw [addr,nextPC]
    rfl
  have ex6 : step ⟨.pop .q (.reg .rbx),1⟩ f = g := by
    rw [popReg f .rbx 1 live]
    have addr : f.regs.rsp+8#64 = s.regs.rsp+152 := by
      change (s.regs.rsp+144)+8 = _
      bv_omega
    have nextPC : f.rip+1#64 = address base 317 := advance base 316 1
    rw [addr,nextPC]
    rfl
  have ex7 : step ⟨.ret,1⟩ g = t := by
    have addr : g.regs.rsp+8#64 = s.regs.rsp+160 := by change (s.regs.rsp+152)+8 = _; bv_omega
    have mem : g.mem.readSize .q g.regs.rsp = continuation := link
    have gLive : g.ms = none := live
    simp [step, Cpu.stopped, gLive, Op.lockIllegal, Cpu.setReg, Cpu.readMem, Regs.get,
      Regs.set, Value.writeView, addr, mem, canon, t]
    rfl
  have walk := observed_next base s a t _ 303 live pc image (by decide) (by decide +kernel) ex0 <|
    observed_next base a b t _ 307 live rfl image (by decide) (by decide +kernel) ex1 <|
    observed_next base b c t _ 309 live rfl image (by decide) (by decide +kernel) ex2 <|
    observed_next base c d t _ 311 live rfl image (by decide) (by decide +kernel) ex3 <|
    observed_next base d e t _ 313 live rfl image (by decide) (by decide +kernel) ex4 <|
    observed_next base e f t _ 315 live rfl image (by decide) (by decide +kernel) ex5 <|
    observed_next base f g t _ 316 live rfl image (by decide) (by decide +kernel) ex6 <|
    observed_next base g t t _ 317 live rfl image (by decide) (by decide +kernel) ex7 ⟨.done t,.done t⟩

  refine ⟨t,walk.1,?_,rfl,live,rfl,rfl,rfl⟩
  rw [← link]
  simpa [observeWrapper,restoreEvents,pc,a,b,c,d,e,f,g] using walk.2

theorem restore_equal : RestoreExpected := by
  intro base s continuation pc live image link canon
  obtain ⟨t,run,_,facts⟩ := restore_runs base s continuation pc live image link canon
  exact ⟨t,run,facts⟩

theorem restore_trace_equal : RestoreTraceExpected := by
  intro base s continuation pc live image link canon
  obtain ⟨t,run,events,_⟩ := restore_runs base s continuation pc live image link canon
  exact ⟨t,run,events⟩

end Quic.TPInt.X86_64
