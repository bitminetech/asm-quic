import Expected.QuicSetLossTimerX86_64CallerReturn

namespace Quic.SetLossTimer.X86_64
open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.Linked (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem effectJump (s : Cpu) (live : s.ms = none)
    (good : canonical (s.rip + 5#64 + 324#64) = true) :
    step ⟨.jmp (.rel 324), 5⟩ s = s.setRip (s.rip + 5#64 + 324#64) := by
  simp [step, Cpu.stopped, live, Cpu.setRipChecked, Cpu.setRip, good]

private theorem effectAdd (s : Cpu) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm value), len⟩ s =
      {s with
        regs := {s.regs with rsp := s.regs.rsp + value}
        flags := Flags.add .q s.regs.rsp value s.flags
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Flags.addResult, Size.mask,
    show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]

private theorem effectPop (s : Cpu) (dst : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg dst), len⟩ s =
      {s with
        regs := ({s.regs with rsp := s.regs.rsp + 8}).set dst (s.mem.readSize .q s.regs.rsp)
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Cpu.readMem, Cpu.popValue, Cpu.writeOperand, Value.writeView, Regs.get, Regs.set]

private theorem effectReturn (s : Cpu) (live : s.ms = none)
    (good : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Cpu.popValue, Cpu.readMem, Cpu.setReg, Cpu.setRipChecked,
    Cpu.setRip, Regs.get, Regs.set, Value.writeView, good]

private theorem decodeAdjust (p : Profile) (site : Site)
    (profile : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86)
    (member : site ∈ Relinked.incoming p) :
    let adjust := callerAdjustment site
    tailDecode adjust.1 = some ⟨.bin .add .q (.reg .rsp) (.imm adjust.2), adjust.1.length⟩ := by
  rcases profile with rfl | rfl | rfl
  all_goals
    simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem branchDecode (site : Site) (join : callerJoins site = true) :
    tailDecode site.continuation = some ⟨.jmp (.rel 324), 5⟩ := by
  have eq : site.continuation = [0xe9, 0x44, 0x01, 0, 0] := by
    simpa [callerJoins] using join
  rw [eq]
  decide +kernel

private theorem joinEffects (s : Cpu) (link : Val) (site : Site)
    (pc : s.rip = link) (live : s.ms = none) (code : LoadedTail s link site)
    (good : canonical (restorePC link site) = true) :
    ∃ events a, CallerReturned s events a ∧ events.length ≤ 1 ∧
      a.rip = restorePC link site ∧ a.ms = none ∧ a.regs = s.regs ∧ a.mem = s.mem := by
  cases h : callerJoins site
  · exact ⟨[], s, .done, by decide, by simpa [restorePC, h] using pc, live, rfl, rfl⟩
  · let i : Instr := ⟨.jmp (.rel 324), 5⟩
    have target : s.rip + 5#64 + 324#64 = restorePC link site := by
      simp [restorePC, h, pc, BitVec.add_assoc]
    have exec := effectJump s live (target ▸ good)
    have fetched : tailDecode (callerLoad s s.rip i.len) = some i := by
      rw [pc, show i.len = 5 from rfl, code.1 h]
      exact branchDecode site h
    refine ⟨[observe i s], step i s, .next live fetched .done, by simp, ?_⟩
    rw [show step i s = _ from exec, target]
    exact ⟨rfl, live, rfl, rfl⟩

private theorem CallerReturned.append (a : CallerReturned s xs t) (b : CallerReturned t ys u) :
    CallerReturned s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | next live decoded rest ih => exact .next live decoded (ih b)

private def popBlock (s : Cpu) (dst : GPR) (len : Nat) : Cpu :=
  {s with
    regs := ({s.regs with rsp := s.regs.rsp + 8}).set dst (s.mem.readSize .q s.regs.rsp)
    rip := s.rip + BitVec.ofNat 64 len}

private theorem trailing (s : Cpu) (live : s.ms = none)
    (bytes : ∀ k : Fin 7,
      let pos := s.rip + BitVec.ofNat 64 (((restoreCode.take k).map (fun item => item.1.length)).sum)
      let enc := restoreCode[k.val]'(by exact k.isLt)
      callerLoad s pos enc.1.length = enc.1)
    (target : canonical (s.mem.readSize .q (s.regs.rsp + 48)) = true) :
    ∃ events t, CallerReturned s events t ∧ events.length = 7 ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 48) ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 56 ∧ t.regs.rax = s.regs.rax ∧ t.mem = s.mem := by
  let a := popBlock s .r15 2
  let b := popBlock a .r14 2
  let c := popBlock b .r13 2
  let d := popBlock c .r12 2
  let e := popBlock d .rbp 1
  let f := popBlock e .rbx 1
  let g := step ⟨.ret, 1⟩ f
  let i0 : Instr := ⟨.pop .q (.reg .r15), 2⟩
  let i1 : Instr := ⟨.pop .q (.reg .r14), 2⟩
  let i2 : Instr := ⟨.pop .q (.reg .r13), 2⟩
  let i3 : Instr := ⟨.pop .q (.reg .r12), 2⟩
  let i4 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
  let i5 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
  let i6 : Instr := ⟨.ret, 1⟩
  have good : canonical (f.mem.readSize .q f.regs.rsp) = true := by
    simpa [f, e, d, c, b, a, popBlock, Regs.set, BitVec.add_assoc] using target
  have fr : CallerReturned f [observe i6 f] g := by
    refine .next (show f.ms = none from live) (i := i6) ?_ .done
    rw [show callerLoad f f.rip 1 = [0xc3] from by
      simpa [f, e, d, c, b, a, popBlock, BitVec.add_assoc] using bytes 6]
    decide +kernel
  have er : CallerReturned e [observe i5 e, observe i6 f] g := by
    refine .next (show e.ms = none from live) (i := i5) ?_ ?_
    · rw [show callerLoad e e.rip 1 = [0x5b] from by
        simpa [e, d, c, b, a, popBlock, BitVec.add_assoc] using bytes 5]
      decide +kernel
    · rw [show step i5 e = f from effectPop e .rbx 1 live]
      exact fr
  have dr : CallerReturned d [observe i4 d, observe i5 e, observe i6 f] g := by
    refine .next (show d.ms = none from live) (i := i4) ?_ ?_
    · rw [show callerLoad d d.rip 1 = [0x5d] from by
        simpa [d, c, b, a, popBlock, BitVec.add_assoc] using bytes 4]
      decide +kernel
    · rw [show step i4 d = e from effectPop d .rbp 1 live]
      exact er
  have cr : CallerReturned c [observe i3 c, observe i4 d, observe i5 e, observe i6 f] g := by
    refine .next (show c.ms = none from live) (i := i3) ?_ ?_
    · rw [show callerLoad c c.rip 2 = [0x41, 0x5c] from by
        simpa [c, b, a, popBlock, BitVec.add_assoc] using bytes 3]
      decide +kernel
    · rw [show step i3 c = d from effectPop c .r12 2 live]
      exact dr
  have br : CallerReturned b [observe i2 b, observe i3 c, observe i4 d, observe i5 e, observe i6 f] g := by
    refine .next (show b.ms = none from live) (i := i2) ?_ ?_
    · rw [show callerLoad b b.rip 2 = [0x41, 0x5d] from by
        simpa [b, a, popBlock, BitVec.add_assoc] using bytes 2]
      decide +kernel
    · rw [show step i2 b = c from effectPop b .r13 2 live]
      exact cr
  have ar : CallerReturned a [observe i1 a, observe i2 b, observe i3 c, observe i4 d, observe i5 e, observe i6 f] g := by
    refine .next (show a.ms = none from live) (i := i1) ?_ ?_
    · rw [show callerLoad a a.rip 2 = [0x41, 0x5e] from by
        simpa [a, popBlock, BitVec.add_assoc] using bytes 1]
      decide +kernel
    · rw [show step i1 a = b from effectPop a .r14 2 live]
      exact br
  refine ⟨[observe i0 s, observe i1 a, observe i2 b, observe i3 c, observe i4 d,
    observe i5 e, observe i6 f], g, .next live (i := i0) ?_ ?_, rfl, ?_⟩
  · rw [show callerLoad s s.rip 2 = [0x41, 0x5f] from by simpa using bytes 0]
    decide +kernel
  · rw [show step i0 s = a from effectPop s .r15 2 live]
    exact ar
  · rw [show g = _ from effectReturn f live good]
    simp [f, e, d, c, b, a, popBlock, Regs.set, live, BitVec.add_assoc]

theorem caller_return_equal : CallerReturnExpected := by
  intro p s slide site profile member link spill ip live code target returnTarget
  obtain ⟨prefixRun, a, entered, joinLen, aPC, aLive, aRegs, aMem⟩ := joinEffects s link site ip live code target
  let adjust := callerAdjustment site
  let i : Instr := ⟨.bin .add .q (.reg .rsp) (.imm adjust.2), adjust.1.length⟩
  let b := {a with
    regs := {a.regs with rsp := a.regs.rsp + adjust.2}
    flags := Flags.add .q a.regs.rsp adjust.2 a.flags
    rip := a.rip + BitVec.ofNat 64 adjust.1.length}
  have adjusted : step i a = b := effectAdd a adjust.2 adjust.1.length aLive
  have bPC : b.rip = restorePC link site + BitVec.ofNat 64 adjust.1.length := by simp [b, aPC]
  have bMem : b.mem = s.mem := aMem
  have bLive : b.ms = none := aLive
  have bSP : b.regs.rsp = spill := by simp [b, aRegs, spill, adjust]
  have decoded : tailDecode (callerLoad a a.rip i.len) = some i := by
    rw [show callerLoad a a.rip i.len = adjust.1 from by
      simpa [callerLoad, aMem, aPC, tailBytes, i, adjust] using code.2 ⟨0, by simp [tailBytes]⟩]
    exact decodeAdjust p site profile member
  have later : ∀ k : Fin 7,
      let pos := b.rip + BitVec.ofNat 64 (((restoreCode.take k).map (fun item => item.1.length)).sum)
      let enc := restoreCode[k.val]'(by exact k.isLt)
      callerLoad b pos enc.1.length = enc.1 := by
    intro k
    let index : Fin (tailBytes site).length := ⟨k.val + 1, by simp [tailBytes, restoreCode]; omega⟩
    simpa [index, tailBytes, callerLoad, bPC, bMem, adjust, BitVec.ofNat_add, BitVec.add_assoc]
      using code.2 index
  obtain ⟨suffix, t, returned, len, pc, normal, sp, status, mem⟩ :=
    trailing b bLive later (by rwa [bSP, bMem])
  refine ⟨_, t, entered.append (.next aLive decoded (adjusted.symm ▸ returned)), ?_, normal, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, len]
    omega
  · rwa [bMem, bSP] at pc
  · rwa [bSP] at sp
  · simpa [b, aRegs] using status
  · exact mem.trans bMem

end Quic.SetLossTimer.X86_64
