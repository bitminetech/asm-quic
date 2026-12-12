import Expected.QuicIdleResetX86_64Return
import Proofs.QuicIdleResetX86_64Ping
import Proofs.QuicIdleResetX86_64Entry

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (apart)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

private theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      move (s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)) .rax 0 (s.rip + 2#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, move,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Size.mask]

private theorem addStack (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ s =
      move (s.setFlags (Flags.add .q s.regs.rsp 56 s.flags)) .rsp
        (s.regs.rsp + 56) (s.rip + 4#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Value.writeView, Value.trunc_q, Regs.get, Flags.addResult]

private theorem ret (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem imageStore (base loc val : Word) (m : Mem) (h : memoryImage base m = byteImage)
    (d : apart base byteImage.length loc 8) :
    memoryImage base (m.writeSize .q loc val) = byteImage := by
  exact imageStable base m [(loc,val)] h (by
    intro q hq
    have eq : q = (loc,val) := List.mem_singleton.mp hq
    cases eq
    exact d)

theorem return_equal : ReturnExpected := by
  intro base s initial r w x e ip live sp image readConn readClock readKeep clockValue keepValue retValue
  let f := frameBase initial
  let conn := initial.regs.rdi
  let clock := initial.regs.rsi
  let keep := initial.regs.rdx
  let idle := s.regs.rax
  let q187 := move s .rdi conn (address base 187)
  let m := s.mem.writeSize .q (conn+idleOffset) idle
  let q194 := {q187 with mem := m, rip := address base 194}
  let q199 := move q194 .rdx keep (address base 199)
  let q202 := move q199 .rax (inputs initial).keepAliveMs (address base 202)
  have stackOff (off : Nat) :
      (f+8) + BitVec.ofNat 64 off = f+BitVec.ofNat 64 (off+8) := by
    change (f+BitVec.ofNat 64 8) + BitVec.ofNat 64 off = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have sepStack (off field : Nat) (localBounds : off+8 ≤ 72)
      (connBounds : field+8 ≤ Quic.PTOPeriodUncapped.connectionSize) :
      apart (f+BitVec.ofNat 64 off) 8 (conn+BitVec.ofNat 64 field) 8 :=
    subApart (apartSymm e.connStack) (i := off) (j := field) localBounds connBounds
  have sepClock : apart clock 8 (conn+idleOffset) 8 := by
    simpa only [BitVec.add_zero] using
      subApart (apartSymm e.connClock) (i := 0) (j := 2312) (m := 8) (n := 8) (by decide) (by decide)
  have sepKeep : apart keep 8 (conn+idleOffset) 8 := by
    simpa only [BitVec.add_zero] using
      subApart (apartSymm e.connKeep) (i := 0) (j := 2312) (m := 8) (n := 8) (by decide) (by decide)
  have readMClockSlot : m.readSize .q (f+16) = clock :=
    (stableWord s.mem (f+16) (conn+idleOffset) idle (sepStack 16 2312 (by decide) (by decide))).trans readClock
  have readMKeepSlot : m.readSize .q (f+24) = keep :=
    (stableWord s.mem (f+24) (conn+idleOffset) idle (sepStack 24 2312 (by decide) (by decide))).trans readKeep
  have readMClock : m.readSize .q clock = (inputs initial).clockUs :=
    (stableWord s.mem clock (conn+idleOffset) idle sepClock).trans clockValue
  have readMKeep : m.readSize .q keep = (inputs initial).keepAliveMs :=
    (stableWord s.mem keep (conn+idleOffset) idle sepKeep).trans keepValue
  have imageM : memoryImage base m = byteImage := imageStore base (conn+idleOffset) idle s.mem image (by
    simpa only [BitVec.add_zero] using subApart e.codeConn (i := 0) (j := 2312)
      (m := byteImage.length) (n := 8) (by omega) (by decide))
  have e183 : Fetched base s [(address base 183, some (f+8,8), none)] q187 := by
    have h := fetchedLoad base s .rdi .rsp 0 4 183 live ip image rfl (by decide)
    change Fetched base s [(address base 183, some (s.regs.rsp+0#64,8), none)]
      (move s .rdi (s.mem.readSize .q (s.regs.rsp+0#64)) (address base 187)) at h
    rw [BitVec.add_zero, sp, readConn] at h
    exact h
  have e187 : Fetched base q187 [(address base 187, none, some (conn+idleOffset,8))] q194 :=
    fetchedStore base q187 .rdi .rax 2312 7 187 live rfl image rfl (by decide)
  have e194 : Fetched base q194 [(address base 194, some (f+24,8), none)] q199 := by
    have h := fetchedLoad base q194 .rdx .rsp 16 5 194 live rfl imageM rfl (by decide)
    change Fetched base q194 [(address base 194, some (s.regs.rsp+BitVec.ofNat 64 16,8), none)]
      (move q194 .rdx (m.readSize .q (s.regs.rsp+BitVec.ofNat 64 16)) (address base 199)) at h
    rw [sp, stackOff, show BitVec.ofNat 64 (16+8) = (24 : Word) from rfl, readMKeepSlot] at h
    exact h
  have e199 : Fetched base q199 [(address base 199, some (keep,8), none)] q202 := by
    have h := fetchedLoad base q199 .rax .rdx 0 3 199 live rfl imageM rfl (by decide)
    change Fetched base q199 [(address base 199, some (keep+0#64,8), none)]
      (move q199 .rax (m.readSize .q (keep+0#64)) (address base 202)) at h
    rw [BitVec.add_zero, readMKeep] at h
    exact h
  have saved : q202.mem.readSize .q (q202.regs.rsp+8) = clock := by
    change m.readSize .q (s.regs.rsp+BitVec.ofNat 64 8) = clock
    rw [sp, stackOff, show BitVec.ofNat 64 (8+8) = (16 : Word) from rfl]
    exact readMClockSlot
  obtain ⟨q, pingRun, pingPC, pingValue, preserved⟩ :=
    ping_equal base q202 clock rfl live imageM e.codeCanonical saved
  have qMem : q.mem = m := congrArg Prod.fst preserved
  have qLive : q.ms = none := (congrArg (fun f => f.2.1) preserved).trans live
  have qStack : q.regs.rsp = f+8 := (congrArg (fun f => f.2.2.1) preserved).trans sp
  have qConn : q.regs.rdi = conn := congrArg (fun f => f.2.2.2.1) preserved
  change q.regs.rax = checkedPing (m.readSize .q clock) (inputs initial).keepAliveMs at pingValue
  rw [readMClock] at pingValue
  change Fetched base q202
    (pingTrace base s.regs.rsp clock (m.readSize .q clock) (inputs initial).keepAliveMs) q at pingRun
  rw [sp, readMClock] at pingRun
  let result := writeDeadlines s.mem conn idle (checkedPing (inputs initial).clockUs (inputs initial).keepAliveMs)
  let q268 := {q with mem := result, rip := address base 268}
  let q270 := move (q268.undefBit.2.setFlags (Flags.logic .d 0 q268.undefBit.1 q268.flags)) .rax 0 (address base 270)
  let q274 := move (q270.setFlags (Flags.add .q q270.regs.rsp 56 q270.flags)) .rsp initial.regs.rsp (address base 274)
  let t := {q274 with
    regs := {q274.regs with rsp := initial.regs.rsp+8}
    rip := initial.mem.readSize .q initial.regs.rsp}
  have imageQ : memoryImage base q.mem = byteImage := (congrArg (memoryImage base) qMem).trans imageM
  have e261 : Fetched base q [(address base 261, none, some (conn+pingOffset,8))] q268 := by
    have h := fetchedStore base q .rdi .rax 2344 7 261 qLive pingPC imageQ rfl (by decide)
    change Fetched base q [(address base 261, none, some (q.regs.rdi+pingOffset,8))]
      {q with mem := q.mem.writeSize .q (q.regs.rdi+pingOffset) q.regs.rax, rip := address base 268} at h
    rw [qConn, qMem, pingValue] at h
    exact h
  have imageFinal : memoryImage base result = byteImage :=
    imageStore base (conn+pingOffset) _ m imageM (by
      simpa only [BitVec.add_zero] using subApart e.codeConn (i := 0) (j := 2344)
        (m := byteImage.length) (n := 8) (by omega) (by decide))
  have e268 : Fetched base q268 [plain base 268] q270 := by
    refine fetched base 268 q268 q270 ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ _
      imageFinal qLive rfl rfl (by decide) rfl ?_
    exact (clearStatus q268 qLive).trans (congrArg
      (move (q268.undefBit.2.setFlags (Flags.logic .d 0 q268.undefBit.1 q268.flags)) .rax 0)
      (sumAddr base 268 2))
  have restore : q270.regs.rsp+56 = initial.regs.rsp := by
    change q.regs.rsp+56 = _
    rw [qStack]
    unfold f frameBase
    bv_omega
  have e270 : Fetched base q270 [plain base 270] q274 := by
    refine fetched base 270 q270 q274 ⟨.bin .add .q (.reg .rsp) (.imm 56),4⟩ _
      imageFinal qLive rfl rfl (by decide) rfl ?_
    refine (addStack q270 qLive).trans ?_
    change move _ .rsp (q270.regs.rsp+56) (address base 270+BitVec.ofNat 64 4) = _
    rw [restore, sumAddr]
  have retAddr : f+64 = initial.regs.rsp := by unfold f frameBase; bv_omega
  have addrReturn : result.readSize .q initial.regs.rsp = initial.mem.readSize .q initial.regs.rsp := by
    have i := sepStack 64 2312 (by decide) (by decide)
    have j := sepStack 64 2344 (by decide) (by decide)
    change apart (f+64) 8 (conn+idleOffset) 8 at i
    change apart (f+64) 8 (conn+pingOffset) 8 at j
    rw [retAddr] at i j
    exact (stableWord m _ _ _ j).trans ((stableWord s.mem _ _ _ i).trans retValue)
  have safeReturn : canonical (q274.mem.readSize .q q274.regs.rsp) = true := addrReturn.symm ▸ e.returnCanonical
  have e274 : Fetched base q274 [(address base 274, some (f+64,8), none)] t := by
    refine fetched base 274 q274 t ⟨.ret,1⟩ _ imageFinal qLive rfl rfl (by decide) ?_ ?_
    · change (address base 274, some (initial.regs.rsp,8), none) = _
      rw [retAddr]
    · refine (ret q274 qLive safeReturn).trans ?_
      change {q274 with
        regs := {q274.regs with rsp := initial.regs.rsp+8}
        rip := result.readSize .q initial.regs.rsp} = _
      rw [addrReturn]
  have path := append e183 (append e187 (append e194 (append e199
    (append pingRun (append e261 (append e268 (append e270 e274)))))))
  exact ⟨t, by
    unfold returnTrace
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using path,
    rfl, rfl, rfl, rfl, qLive, congrArg (fun f => f.2.2.2.2.2.1) preserved,
    congrArg (fun f => f.2.2.2.2.2.2) preserved⟩

end Quic.IdleReset.X86_64
