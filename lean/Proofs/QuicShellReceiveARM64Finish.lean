import Proofs.QuicShellReceiveARM64Head

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem restored (s t : State)
    (r18 : reg t 18 = reg s 18)
    (r19 : reg t 19 = reg s 19)
    (r20 : reg t 20 = reg s 20)
    (r21 : reg t 21 = reg s 21)
    (r22 : reg t 22 = reg s 22)
    (r23 : reg t 23 = reg s 23)
    (r24 : reg t 24 = reg s 24)
    (r25 : reg t 25 = reg s 25)
    (r26 : reg t 26 = reg s 26)
    (r27 : reg t 27 = reg s 27)
    (r28 : reg t 28 = reg s 28)
    (r29 : reg t 29 = reg s 29)
    (j : BitVec 5) (lo : 18 ≤ j.toNat) (hi : j.toNat < 30) :
    reg t j = reg s j := by
  have vals : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 := by bv_omega
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem finish_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (stable : Stable .linux p s u) (atExit : u.pc = plus p.entry 216) :
    ∃ t, Segment (engine .linux p env) p.ret u ((Receive.finishPlan p .linuxArm).drop 1) t ∧
      t.pc = p.ret ∧ ABI s t ∧ reg t 0 = reg u 0 ∧
      t.mem = u.mem := by
  have g := e.geometry
  have sp : u.sp = p.sp-144 := stable.sp
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [stable.sp];exact alignedFrame g)
  have pc0 : u.pc = plus p.entry 216 := atExit
  have sp0 : u.sp = p.sp-144 := sp
  have addr10 : u.sp+80 = cell .linux p 10 := by
    rw [sp0]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant10 : u.mem.canRead (u.sp+80) 8 = true :=
    by
      rw [addr10]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 10) (by decide)))
  have restore10 : u.mem.read64 (u.sp+80) = reg s 27 := by
    rw [addr10];exact stable.stored 10 (by decide)
  have addr11 : u.sp+80+8 = cell .linux p 11 := by
    rw [sp0]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant11 : u.mem.canRead (u.sp+80+8) 8 = true :=
    by
      rw [addr11]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 11) (by decide)))
  have restore11 : u.mem.read64 (u.sp+80+8) = reg s 28 := by
    rw [addr11];exact stable.stored 11 (by decide)
  let t1 : State := {u with regs := (u.regs.write 27 (reg s 27)).write 28 (reg s 28), pc := u.pc+4}
  have step0 : opa94573fb u = t1 := by
    rw [opa94573fb,restore10,restore11] <;> rfl
  have ev0 : observe u (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 216,4,Operand.data .receive .linuxArm p (.frame .read 80 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,sp0,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc1 : t1.pc = plus p.entry 220 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have sp1 : t1.sp = p.sp-144 := sp
  have addr8 : t1.sp+64 = cell .linux p 8 := by
    rw [sp1]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant8 : t1.mem.canRead (t1.sp+64) 8 = true :=
    by
      rw [addr8]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 8) (by decide)))
  have restore8 : t1.mem.read64 (t1.sp+64) = reg s 25 := by
    rw [addr8];exact stable.stored 8 (by decide)
  have addr9 : t1.sp+64+8 = cell .linux p 9 := by
    rw [sp1]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant9 : t1.mem.canRead (t1.sp+64+8) 8 = true :=
    by
      rw [addr9]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 9) (by decide)))
  have restore9 : t1.mem.read64 (t1.sp+64+8) = reg s 26 := by
    rw [addr9];exact stable.stored 9 (by decide)
  let t2 : State := {u with regs := (t1.regs.write 25 (reg s 25)).write 26 (reg s 26), pc := t1.pc+4}
  have step1 : opa9446bf9 t1 = t2 := by
    rw [opa9446bf9,restore8,restore9] <;> rfl
  have ev1 : observe t1 (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 220,4,Operand.data .receive .linuxArm p (.frame .read 64 16)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,sp1,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc2 : t2.pc = plus p.entry 224 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.sp = p.sp-144 := sp
  have addr6 : t2.sp+48 = cell .linux p 6 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant6 : t2.mem.canRead (t2.sp+48) 8 = true :=
    by
      rw [addr6]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 6) (by decide)))
  have restore6 : t2.mem.read64 (t2.sp+48) = reg s 23 := by
    rw [addr6];exact stable.stored 6 (by decide)
  have addr7 : t2.sp+48+8 = cell .linux p 7 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant7 : t2.mem.canRead (t2.sp+48+8) 8 = true :=
    by
      rw [addr7]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 7) (by decide)))
  have restore7 : t2.mem.read64 (t2.sp+48+8) = reg s 24 := by
    rw [addr7];exact stable.stored 7 (by decide)
  let t3 : State := {u with regs := (t2.regs.write 23 (reg s 23)).write 24 (reg s 24), pc := t2.pc+4}
  have step2 : opa94363f7 t2 = t3 := by
    rw [opa94363f7,restore6,restore7] <;> rfl
  have ev2 : observe t2 (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 224,4,Operand.data .receive .linuxArm p (.frame .read 48 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,sp2,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc3 : t3.pc = plus p.entry 228 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.sp = p.sp-144 := sp
  have addr4 : t3.sp+32 = cell .linux p 4 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant4 : t3.mem.canRead (t3.sp+32) 8 = true :=
    by
      rw [addr4]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 4) (by decide)))
  have restore4 : t3.mem.read64 (t3.sp+32) = reg s 21 := by
    rw [addr4];exact stable.stored 4 (by decide)
  have addr5 : t3.sp+32+8 = cell .linux p 5 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant5 : t3.mem.canRead (t3.sp+32+8) 8 = true :=
    by
      rw [addr5]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 5) (by decide)))
  have restore5 : t3.mem.read64 (t3.sp+32+8) = reg s 22 := by
    rw [addr5];exact stable.stored 5 (by decide)
  let t4 : State := {u with regs := (t3.regs.write 21 (reg s 21)).write 22 (reg s 22), pc := t3.pc+4}
  have step3 : opa9425bf5 t3 = t4 := by
    rw [opa9425bf5,restore4,restore5] <;> rfl
  have ev3 : observe t3 (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 228,4,Operand.data .receive .linuxArm p (.frame .read 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,sp3,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc4 : t4.pc = plus p.entry 232 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.sp = p.sp-144 := sp
  have addr2 : t4.sp+16 = cell .linux p 2 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant2 : t4.mem.canRead (t4.sp+16) 8 = true :=
    by
      rw [addr2]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 2) (by decide)))
  have restore2 : t4.mem.read64 (t4.sp+16) = reg s 19 := by
    rw [addr2];exact stable.stored 2 (by decide)
  have addr3 : t4.sp+16+8 = cell .linux p 3 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant3 : t4.mem.canRead (t4.sp+16+8) 8 = true :=
    by
      rw [addr3]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 3) (by decide)))
  have restore3 : t4.mem.read64 (t4.sp+16+8) = reg s 20 := by
    rw [addr3];exact stable.stored 3 (by decide)
  let t5 : State := {u with regs := (t4.regs.write 19 (reg s 19)).write 20 (reg s 20), pc := t4.pc+4}
  have step4 : opa94153f3 t4 = t5 := by
    rw [opa94153f3,restore2,restore3] <;> rfl
  have ev4 : observe t4 (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 232,4,Operand.data .receive .linuxArm p (.frame .read 16 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,sp4,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc5 : t5.pc = plus p.entry 236 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.sp = p.sp-144 := sp
  have addr0 : t5.sp = cell .linux p 0 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant0 : t5.mem.canRead (t5.sp) 8 = true :=
    by
      rw [addr0]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 0) (by decide)))
  have restore0 : t5.mem.read64 (t5.sp) = reg s 29 := by
    rw [addr0];exact stable.stored 0 (by decide)
  have addr1 : t5.sp+8 = cell .linux p 1 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant1 : t5.mem.canRead (t5.sp+8) 8 = true :=
    by
      rw [addr1]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 1) (by decide)))
  have restore1 : t5.mem.read64 (t5.sp+8) = reg s 30 := by
    rw [addr1];exact stable.stored 1 (by decide)
  let t6 : State := {u with regs := (t5.regs.write 29 (reg s 29)).write 30 (reg s 30), pc := t5.pc+4, sp := u.sp+144}
  have step5 : opa8c97bfd t5 = t6 := by
    rw [opa8c97bfd,restore0,restore1] <;> rfl
  have ev5 : observe t5 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) = ⟨plus p.entry 236,4,Operand.data .receive .linuxArm p (.frame .read 0 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,sp5,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc6 : t6.pc = plus p.entry 240 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t7 : State := {u with regs := t6.regs, pc := reg t6 30, sp := u.sp+144}
  have step6 : opd65f03c0 t6 = t7 := by
    rw [opd65f03c0] <;> rfl
  have ev6 : observe t6 (.ret (.gpr 30)) = ⟨plus p.entry 240,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  refine ⟨t7,?_,?_⟩
  rotate_left
  · have back : t7.pc = p.ret := e.ret
    have top : t7.sp = s.sp := by
      change u.sp+144 = _
      rw [sp,e.sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have keep : Preserved s t7 :=
      ⟨restored _ _ stable.x18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,stable.vec,stable.tp⟩
    exact ⟨back,⟨stable.live,back.trans e.ret.symm,top,
      funext stable.broad.perm,keep⟩,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e stable.broad ⟨54,by decide⟩
    (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc0 stable.live (by intro h;cases h) ?_) ev0
  rw [opa94573fb_eq _ u align grant10 grant11,step0]
  refine congrStep (bodyStep (t := t1) e stable.broad ⟨55,by decide⟩
    (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc1 stable.live (by intro h;cases h) ?_) ev1
  rw [opa9446bf9_eq _ t1 align grant8 grant9,step1]
  refine congrStep (bodyStep (t := t2) e stable.broad ⟨56,by decide⟩
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc2 stable.live (by intro h;cases h) ?_) ev2
  rw [opa94363f7_eq _ t2 align grant6 grant7,step2]
  refine congrStep (bodyStep (t := t3) e stable.broad ⟨57,by decide⟩
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 stable.live (by intro h;cases h) ?_) ev3
  rw [opa9425bf5_eq _ t3 align grant4 grant5,step3]
  refine congrStep (bodyStep (t := t4) e stable.broad ⟨58,by decide⟩
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc4 stable.live (by intro h;cases h) ?_) ev4
  rw [opa94153f3_eq _ t4 align grant2 grant3,step4]
  refine congrStep (bodyStep (t := t5) e stable.broad ⟨59,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) (by rfl) pc5 stable.live (by intro h;cases h) ?_) ev5
  rw [opa8c97bfd_eq _ t5 align grant0 grant1,step5]
  refine congrStep (bodyStep (t := t6) e stable.broad ⟨60,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc6 stable.live (by intro h;cases h) ?_) ev6
  rw [opd65f03c0_eq _ t6,step6]
  exact .nil _

theorem finish_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (stable : Stable .macos p s u) (atExit : u.pc = plus p.entry 208) :
    ∃ t, Segment (engine .macos p env) p.ret u ((Receive.finishPlan p .macosArm).drop 1) t ∧
      t.pc = p.ret ∧ ABI s t ∧ reg t 0 = reg u 0 ∧
      t.mem = u.mem := by
  have g := e.geometry
  have sp : u.sp = p.sp-144 := stable.sp
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [stable.sp];exact alignedFrame g)
  have pc0 : u.pc = plus p.entry 208 := atExit
  have sp0 : u.sp = p.sp-144 := sp
  have addr10 : u.sp+80 = cell .macos p 10 := by
    rw [sp0]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant10 : u.mem.canRead (u.sp+80) 8 = true :=
    by
      rw [addr10]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 10) (by decide)))
  have restore10 : u.mem.read64 (u.sp+80) = reg s 27 := by
    rw [addr10];exact stable.stored 10 (by decide)
  have addr11 : u.sp+80+8 = cell .macos p 11 := by
    rw [sp0]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant11 : u.mem.canRead (u.sp+80+8) 8 = true :=
    by
      rw [addr11]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 11) (by decide)))
  have restore11 : u.mem.read64 (u.sp+80+8) = reg s 28 := by
    rw [addr11];exact stable.stored 11 (by decide)
  let t1 : State := {u with regs := (u.regs.write 27 (reg s 27)).write 28 (reg s 28), pc := u.pc+4}
  have step0 : opa94573fb u = t1 := by
    rw [opa94573fb,restore10,restore11] <;> rfl
  have ev0 : observe u (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 208,4,Operand.data .receive .macosArm p (.frame .read 80 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,sp0,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc1 : t1.pc = plus p.entry 212 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have sp1 : t1.sp = p.sp-144 := sp
  have addr8 : t1.sp+64 = cell .macos p 8 := by
    rw [sp1]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant8 : t1.mem.canRead (t1.sp+64) 8 = true :=
    by
      rw [addr8]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 8) (by decide)))
  have restore8 : t1.mem.read64 (t1.sp+64) = reg s 25 := by
    rw [addr8];exact stable.stored 8 (by decide)
  have addr9 : t1.sp+64+8 = cell .macos p 9 := by
    rw [sp1]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant9 : t1.mem.canRead (t1.sp+64+8) 8 = true :=
    by
      rw [addr9]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 9) (by decide)))
  have restore9 : t1.mem.read64 (t1.sp+64+8) = reg s 26 := by
    rw [addr9];exact stable.stored 9 (by decide)
  let t2 : State := {u with regs := (t1.regs.write 25 (reg s 25)).write 26 (reg s 26), pc := t1.pc+4}
  have step1 : opa9446bf9 t1 = t2 := by
    rw [opa9446bf9,restore8,restore9] <;> rfl
  have ev1 : observe t1 (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 212,4,Operand.data .receive .macosArm p (.frame .read 64 16)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,sp1,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc2 : t2.pc = plus p.entry 216 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.sp = p.sp-144 := sp
  have addr6 : t2.sp+48 = cell .macos p 6 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant6 : t2.mem.canRead (t2.sp+48) 8 = true :=
    by
      rw [addr6]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 6) (by decide)))
  have restore6 : t2.mem.read64 (t2.sp+48) = reg s 23 := by
    rw [addr6];exact stable.stored 6 (by decide)
  have addr7 : t2.sp+48+8 = cell .macos p 7 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant7 : t2.mem.canRead (t2.sp+48+8) 8 = true :=
    by
      rw [addr7]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 7) (by decide)))
  have restore7 : t2.mem.read64 (t2.sp+48+8) = reg s 24 := by
    rw [addr7];exact stable.stored 7 (by decide)
  let t3 : State := {u with regs := (t2.regs.write 23 (reg s 23)).write 24 (reg s 24), pc := t2.pc+4}
  have step2 : opa94363f7 t2 = t3 := by
    rw [opa94363f7,restore6,restore7] <;> rfl
  have ev2 : observe t2 (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 216,4,Operand.data .receive .macosArm p (.frame .read 48 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,sp2,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc3 : t3.pc = plus p.entry 220 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.sp = p.sp-144 := sp
  have addr4 : t3.sp+32 = cell .macos p 4 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant4 : t3.mem.canRead (t3.sp+32) 8 = true :=
    by
      rw [addr4]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 4) (by decide)))
  have restore4 : t3.mem.read64 (t3.sp+32) = reg s 21 := by
    rw [addr4];exact stable.stored 4 (by decide)
  have addr5 : t3.sp+32+8 = cell .macos p 5 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant5 : t3.mem.canRead (t3.sp+32+8) 8 = true :=
    by
      rw [addr5]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 5) (by decide)))
  have restore5 : t3.mem.read64 (t3.sp+32+8) = reg s 22 := by
    rw [addr5];exact stable.stored 5 (by decide)
  let t4 : State := {u with regs := (t3.regs.write 21 (reg s 21)).write 22 (reg s 22), pc := t3.pc+4}
  have step3 : opa9425bf5 t3 = t4 := by
    rw [opa9425bf5,restore4,restore5] <;> rfl
  have ev3 : observe t3 (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 220,4,Operand.data .receive .macosArm p (.frame .read 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,sp3,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc4 : t4.pc = plus p.entry 224 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.sp = p.sp-144 := sp
  have addr2 : t4.sp+16 = cell .macos p 2 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant2 : t4.mem.canRead (t4.sp+16) 8 = true :=
    by
      rw [addr2]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 2) (by decide)))
  have restore2 : t4.mem.read64 (t4.sp+16) = reg s 19 := by
    rw [addr2];exact stable.stored 2 (by decide)
  have addr3 : t4.sp+16+8 = cell .macos p 3 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant3 : t4.mem.canRead (t4.sp+16+8) 8 = true :=
    by
      rw [addr3]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 3) (by decide)))
  have restore3 : t4.mem.read64 (t4.sp+16+8) = reg s 20 := by
    rw [addr3];exact stable.stored 3 (by decide)
  let t5 : State := {u with regs := (t4.regs.write 19 (reg s 19)).write 20 (reg s 20), pc := t4.pc+4}
  have step4 : opa94153f3 t4 = t5 := by
    rw [opa94153f3,restore2,restore3] <;> rfl
  have ev4 : observe t4 (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 224,4,Operand.data .receive .macosArm p (.frame .read 16 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,sp4,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc5 : t5.pc = plus p.entry 228 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.sp = p.sp-144 := sp
  have addr0 : t5.sp = cell .macos p 0 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant0 : t5.mem.canRead (t5.sp) 8 = true :=
    by
      rw [addr0]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 0) (by decide)))
  have restore0 : t5.mem.read64 (t5.sp) = reg s 29 := by
    rw [addr0];exact stable.stored 0 (by decide)
  have addr1 : t5.sp+8 = cell .macos p 1 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant1 : t5.mem.canRead (t5.sp+8) 8 = true :=
    by
      rw [addr1]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 1) (by decide)))
  have restore1 : t5.mem.read64 (t5.sp+8) = reg s 30 := by
    rw [addr1];exact stable.stored 1 (by decide)
  let t6 : State := {u with regs := (t5.regs.write 29 (reg s 29)).write 30 (reg s 30), pc := t5.pc+4, sp := u.sp+144}
  have step5 : opa8c97bfd t5 = t6 := by
    rw [opa8c97bfd,restore0,restore1] <;> rfl
  have ev5 : observe t5 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) = ⟨plus p.entry 228,4,Operand.data .receive .macosArm p (.frame .read 0 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,sp5,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc6 : t6.pc = plus p.entry 232 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t7 : State := {u with regs := t6.regs, pc := reg t6 30, sp := u.sp+144}
  have step6 : opd65f03c0 t6 = t7 := by
    rw [opd65f03c0] <;> rfl
  have ev6 : observe t6 (.ret (.gpr 30)) = ⟨plus p.entry 232,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  refine ⟨t7,?_,?_⟩
  rotate_left
  · have back : t7.pc = p.ret := e.ret
    have top : t7.sp = s.sp := by
      change u.sp+144 = _
      rw [sp,e.sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have keep : Preserved s t7 :=
      ⟨restored _ _ stable.x18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,stable.vec,stable.tp⟩
    exact ⟨back,⟨stable.live,back.trans e.ret.symm,top,
      funext stable.broad.perm,keep⟩,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e stable.broad ⟨52,by decide⟩
    (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc0 stable.live (by intro h;cases h) ?_) ev0
  rw [opa94573fb_eq _ u align grant10 grant11,step0]
  refine congrStep (bodyStep (t := t1) e stable.broad ⟨53,by decide⟩
    (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc1 stable.live (by intro h;cases h) ?_) ev1
  rw [opa9446bf9_eq _ t1 align grant8 grant9,step1]
  refine congrStep (bodyStep (t := t2) e stable.broad ⟨54,by decide⟩
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc2 stable.live (by intro h;cases h) ?_) ev2
  rw [opa94363f7_eq _ t2 align grant6 grant7,step2]
  refine congrStep (bodyStep (t := t3) e stable.broad ⟨55,by decide⟩
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 stable.live (by intro h;cases h) ?_) ev3
  rw [opa9425bf5_eq _ t3 align grant4 grant5,step3]
  refine congrStep (bodyStep (t := t4) e stable.broad ⟨56,by decide⟩
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc4 stable.live (by intro h;cases h) ?_) ev4
  rw [opa94153f3_eq _ t4 align grant2 grant3,step4]
  refine congrStep (bodyStep (t := t5) e stable.broad ⟨57,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) (by rfl) pc5 stable.live (by intro h;cases h) ?_) ev5
  rw [opa8c97bfd_eq _ t5 align grant0 grant1,step5]
  refine congrStep (bodyStep (t := t6) e stable.broad ⟨58,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc6 stable.live (by intro h;cases h) ?_) ev6
  rw [opd65f03c0_eq _ t6,step6]
  exact .nil _

theorem finish_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (stable : Stable .windows p s u) (atExit : u.pc = plus p.entry 216) :
    ∃ t, Segment (engine .windows p env) p.ret u ((Receive.finishPlan p .windowsArm).drop 1) t ∧
      t.pc = p.ret ∧ ABI s t ∧ reg t 0 = reg u 0 ∧
      t.mem = u.mem := by
  have g := e.geometry
  have sp : u.sp = p.sp-144 := stable.sp
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [stable.sp];exact alignedFrame g)
  have pc0 : u.pc = plus p.entry 216 := atExit
  have sp0 : u.sp = p.sp-144 := sp
  have addr10 : u.sp+80 = cell .windows p 10 := by
    rw [sp0]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant10 : u.mem.canRead (u.sp+80) 8 = true :=
    by
      rw [addr10]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 10) (by decide)))
  have restore10 : u.mem.read64 (u.sp+80) = reg s 27 := by
    rw [addr10];exact stable.stored 10 (by decide)
  have addr11 : u.sp+80+8 = cell .windows p 11 := by
    rw [sp0]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant11 : u.mem.canRead (u.sp+80+8) 8 = true :=
    by
      rw [addr11]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 11) (by decide)))
  have restore11 : u.mem.read64 (u.sp+80+8) = reg s 28 := by
    rw [addr11];exact stable.stored 11 (by decide)
  let t1 : State := {u with regs := (u.regs.write 27 (reg s 27)).write 28 (reg s 28), pc := u.pc+4}
  have step0 : opa94573fb u = t1 := by
    rw [opa94573fb,restore10,restore11] <;> rfl
  have ev0 : observe u (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 216,4,Operand.data .receive .windowsArm p (.frame .read 80 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,sp0,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc1 : t1.pc = plus p.entry 220 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have sp1 : t1.sp = p.sp-144 := sp
  have addr8 : t1.sp+64 = cell .windows p 8 := by
    rw [sp1]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant8 : t1.mem.canRead (t1.sp+64) 8 = true :=
    by
      rw [addr8]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 8) (by decide)))
  have restore8 : t1.mem.read64 (t1.sp+64) = reg s 25 := by
    rw [addr8];exact stable.stored 8 (by decide)
  have addr9 : t1.sp+64+8 = cell .windows p 9 := by
    rw [sp1]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant9 : t1.mem.canRead (t1.sp+64+8) 8 = true :=
    by
      rw [addr9]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 9) (by decide)))
  have restore9 : t1.mem.read64 (t1.sp+64+8) = reg s 26 := by
    rw [addr9];exact stable.stored 9 (by decide)
  let t2 : State := {u with regs := (t1.regs.write 25 (reg s 25)).write 26 (reg s 26), pc := t1.pc+4}
  have step1 : opa9446bf9 t1 = t2 := by
    rw [opa9446bf9,restore8,restore9] <;> rfl
  have ev1 : observe t1 (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 220,4,Operand.data .receive .windowsArm p (.frame .read 64 16)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,sp1,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc2 : t2.pc = plus p.entry 224 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.sp = p.sp-144 := sp
  have addr6 : t2.sp+48 = cell .windows p 6 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant6 : t2.mem.canRead (t2.sp+48) 8 = true :=
    by
      rw [addr6]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 6) (by decide)))
  have restore6 : t2.mem.read64 (t2.sp+48) = reg s 23 := by
    rw [addr6];exact stable.stored 6 (by decide)
  have addr7 : t2.sp+48+8 = cell .windows p 7 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant7 : t2.mem.canRead (t2.sp+48+8) 8 = true :=
    by
      rw [addr7]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 7) (by decide)))
  have restore7 : t2.mem.read64 (t2.sp+48+8) = reg s 24 := by
    rw [addr7];exact stable.stored 7 (by decide)
  let t3 : State := {u with regs := (t2.regs.write 23 (reg s 23)).write 24 (reg s 24), pc := t2.pc+4}
  have step2 : opa94363f7 t2 = t3 := by
    rw [opa94363f7,restore6,restore7] <;> rfl
  have ev2 : observe t2 (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 224,4,Operand.data .receive .windowsArm p (.frame .read 48 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,sp2,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc3 : t3.pc = plus p.entry 228 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.sp = p.sp-144 := sp
  have addr4 : t3.sp+32 = cell .windows p 4 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant4 : t3.mem.canRead (t3.sp+32) 8 = true :=
    by
      rw [addr4]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 4) (by decide)))
  have restore4 : t3.mem.read64 (t3.sp+32) = reg s 21 := by
    rw [addr4];exact stable.stored 4 (by decide)
  have addr5 : t3.sp+32+8 = cell .windows p 5 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant5 : t3.mem.canRead (t3.sp+32+8) 8 = true :=
    by
      rw [addr5]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 5) (by decide)))
  have restore5 : t3.mem.read64 (t3.sp+32+8) = reg s 22 := by
    rw [addr5];exact stable.stored 5 (by decide)
  let t4 : State := {u with regs := (t3.regs.write 21 (reg s 21)).write 22 (reg s 22), pc := t3.pc+4}
  have step3 : opa9425bf5 t3 = t4 := by
    rw [opa9425bf5,restore4,restore5] <;> rfl
  have ev3 : observe t3 (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 228,4,Operand.data .receive .windowsArm p (.frame .read 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,sp3,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc4 : t4.pc = plus p.entry 232 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.sp = p.sp-144 := sp
  have addr2 : t4.sp+16 = cell .windows p 2 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant2 : t4.mem.canRead (t4.sp+16) 8 = true :=
    by
      rw [addr2]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 2) (by decide)))
  have restore2 : t4.mem.read64 (t4.sp+16) = reg s 19 := by
    rw [addr2];exact stable.stored 2 (by decide)
  have addr3 : t4.sp+16+8 = cell .windows p 3 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant3 : t4.mem.canRead (t4.sp+16+8) 8 = true :=
    by
      rw [addr3]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 3) (by decide)))
  have restore3 : t4.mem.read64 (t4.sp+16+8) = reg s 20 := by
    rw [addr3];exact stable.stored 3 (by decide)
  let t5 : State := {u with regs := (t4.regs.write 19 (reg s 19)).write 20 (reg s 20), pc := t4.pc+4}
  have step4 : opa94153f3 t4 = t5 := by
    rw [opa94153f3,restore2,restore3] <;> rfl
  have ev4 : observe t4 (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 232,4,Operand.data .receive .windowsArm p (.frame .read 16 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,sp4,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc5 : t5.pc = plus p.entry 236 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.sp = p.sp-144 := sp
  have addr0 : t5.sp = cell .windows p 0 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant0 : t5.mem.canRead (t5.sp) 8 = true :=
    by
      rw [addr0]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 0) (by decide)))
  have restore0 : t5.mem.read64 (t5.sp) = reg s 29 := by
    rw [addr0];exact stable.stored 0 (by decide)
  have addr1 : t5.sp+8 = cell .windows p 1 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,image,profile,Quic.ShellAddress.ARM64.profile,plus,BitVec.add_assoc]
  have grant1 : t5.mem.canRead (t5.sp+8) 8 = true :=
    by
      rw [addr1]
      exact stable.broad.readable _ _ (e.stackRead _ _ (cellRoom g (i := 1) (by decide)))
  have restore1 : t5.mem.read64 (t5.sp+8) = reg s 30 := by
    rw [addr1];exact stable.stored 1 (by decide)
  let t6 : State := {u with regs := (t5.regs.write 29 (reg s 29)).write 30 (reg s 30), pc := t5.pc+4, sp := u.sp+144}
  have step5 : opa8c97bfd t5 = t6 := by
    rw [opa8c97bfd,restore0,restore1] <;> rfl
  have ev5 : observe t5 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) = ⟨plus p.entry 236,4,Operand.data .receive .windowsArm p (.frame .read 0 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,sp5,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have pc6 : t6.pc = plus p.entry 240 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t7 : State := {u with regs := t6.regs, pc := reg t6 30, sp := u.sp+144}
  have step6 : opd65f03c0 t6 = t7 := by
    rw [opd65f03c0] <;> rfl
  have ev6 : observe t6 (.ret (.gpr 30)) = ⟨plus p.entry 240,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  refine ⟨t7,?_,?_⟩
  rotate_left
  · have back : t7.pc = p.ret := e.ret
    have top : t7.sp = s.sp := by
      change u.sp+144 = _
      rw [sp,e.sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have keep : Preserved s t7 :=
      ⟨restored _ _ stable.x18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,stable.vec,stable.tp⟩
    exact ⟨back,⟨stable.live,back.trans e.ret.symm,top,
      funext stable.broad.perm,keep⟩,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e stable.broad ⟨54,by decide⟩
    (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc0 stable.live (by intro h;cases h) ?_) ev0
  rw [opa94573fb_eq _ u align grant10 grant11,step0]
  refine congrStep (bodyStep (t := t1) e stable.broad ⟨55,by decide⟩
    (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc1 stable.live (by intro h;cases h) ?_) ev1
  rw [opa9446bf9_eq _ t1 align grant8 grant9,step1]
  refine congrStep (bodyStep (t := t2) e stable.broad ⟨56,by decide⟩
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc2 stable.live (by intro h;cases h) ?_) ev2
  rw [opa94363f7_eq _ t2 align grant6 grant7,step2]
  refine congrStep (bodyStep (t := t3) e stable.broad ⟨57,by decide⟩
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 stable.live (by intro h;cases h) ?_) ev3
  rw [opa9425bf5_eq _ t3 align grant4 grant5,step3]
  refine congrStep (bodyStep (t := t4) e stable.broad ⟨58,by decide⟩
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc4 stable.live (by intro h;cases h) ?_) ev4
  rw [opa94153f3_eq _ t4 align grant2 grant3,step4]
  refine congrStep (bodyStep (t := t5) e stable.broad ⟨59,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) (by rfl) pc5 stable.live (by intro h;cases h) ?_) ev5
  rw [opa8c97bfd_eq _ t5 align grant0 grant1,step5]
  refine congrStep (bodyStep (t := t6) e stable.broad ⟨60,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc6 stable.live (by intro h;cases h) ?_) ev6
  rw [opd65f03c0_eq _ t6,step6]
  exact .nil _

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
