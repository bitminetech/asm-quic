import Proofs.QuicShellReceiveARM64Status
import Proofs.QuicShellReceiveJournal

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

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

structure Payload (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (loc : Nat) (t : State) : Prop
    extends LoopState os p s w past i off loc t where
  hit : w.sockets[i]? = some fd
  handle : reg t 22 = fd
  ptr : reg t 23 = plus p.list off
  room : off+2112 ≤ p.extent
  result : outcome os p off fd (.received d) t

theorem failed_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (h : Responded .linux p s w past i off fd .error u) :
    ∃ t, Segment (engine .linux p env) p.ret u (resultPlan p .linuxArm ++ failedPlan p .linuxArm) t ∧
      Cursor .linux p s w (extended past i off fd .error) (i+1) off true t := by
  have g := e.geometry
  have answer : 2^64-4095 ≤ (reg u 0).toNat := h.result
  let t1 := opb13ffc1f u
  have pc0 : u.pc = plus p.entry 140 := h.pc
  have ev0 : observe u (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) = ⟨plus p.entry 140,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 144 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 140 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨35,by decide⟩
      (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb13ffc1f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 0) 4095 false).2 = true
    rw [linuxTest]
    exact decide_eq_true answer
  let jump : State := {t1 with pc := plus p.entry 204}
  have moved : op540001e2 t1 = jump := by
    unfold op540001e2
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxArm p 144 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 60) = ⟨plus p.entry 144,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨36,by decide⟩
      (.bCond .CS 60) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540001e2_eq _ t1,moved]
    exact .nil _
  have next : LoopState .linux p s w past i off 204 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  obtain ⟨t,tail,atLoop⟩ := next_linux (env := env) e fd next
  exact ⟨t,(run.append edge).append tail,atLoop⟩

theorem payload_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s) {d : Datagram}
    (h : Responded .linux p s w past i off fd (.received d) u) :
    ∃ t, Segment (engine .linux p env) p.ret u (resultPlan p .linuxArm) t ∧
      Payload .linux p s w past i off fd d 148 t := by
  have g := e.geometry
  have answer : (reg u 0) = BitVec.ofNat 64 d.payload.length := h.result.1
  have size := d.fits
  let t1 := opb13ffc1f u
  have pc0 : u.pc = plus p.entry 140 := h.pc
  have ev0 : observe u (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) = ⟨plus p.entry 140,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 144 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 140 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨35,by decide⟩
      (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb13ffc1f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 0) 4095 false).2 = false
    rw [linuxTest]
    rw [answer]
    simp
    <;> omega
  let jump : State := {t1 with pc := plus p.entry 148}
  have moved : op540001e2 t1 = jump := by
    unfold op540001e2
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxArm p 144 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 60) = ⟨plus p.entry 144,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨36,by decide⟩
      (.bCond .CS 60) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540001e2_eq _ t1,moved]
    exact .nil _
  have next : LoopState .linux p s w past i off 148 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  exact ⟨jump,(run.append edge),⟨next,h.hit,h.handle,h.ptr,h.room,h.result⟩⟩


theorem failed_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (h : Responded .macos p s w past i off fd .error u) :
    ∃ t, Segment (engine .macos p env) p.ret u (resultPlan p .macosArm ++ failedPlan p .macosArm) t ∧
      Cursor .macos p s w (extended past i off fd .error) (i+1) off true t := by
  have g := e.geometry
  have answer : (reg u 0) = -1 := h.result
  have loc : u.pc = plus p.entry 136 := h.pc
  have test : (reg u 0).getLsbD 63 = true := by
    change (reg u 0).getLsbD 63 = true
    rw [macTest]
    rw [answer];decide
  let jump : State := {u with pc := plus p.entry 196}
  have moved : opb7f801e0 u = jump := by
    unfold opb7f801e0
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 136 4 .none] jump := by
    have ev : observe u (.tbz .W64 true (.gpr 0) 63 60) = ⟨plus p.entry 136,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨34,by decide⟩
      (.tbz .W64 true (.gpr 0) 63 60) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [opb7f801e0_eq _ u,moved]
    exact .nil _
  have next : LoopState .macos p s w past i off 196 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  obtain ⟨t,tail,atLoop⟩ := next_macos (env := env) e fd next
  exact ⟨t,edge.append tail,atLoop⟩

theorem payload_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s) {d : Datagram}
    (h : Responded .macos p s w past i off fd (.received d) u) :
    ∃ t, Segment (engine .macos p env) p.ret u (resultPlan p .macosArm) t ∧
      Payload .macos p s w past i off fd d 140 t := by
  have g := e.geometry
  have answer : (reg u 0) = BitVec.ofNat 64 d.payload.length := h.result.1
  have size := d.fits
  have loc : u.pc = plus p.entry 136 := h.pc
  have test : (reg u 0).getLsbD 63 = false := by
    change (reg u 0).getLsbD 63 = false
    rw [macTest]
    rw [answer]
    simp
    <;> omega
  let jump : State := {u with pc := plus p.entry 140}
  have moved : opb7f801e0 u = jump := by
    unfold opb7f801e0
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 136 4 .none] jump := by
    have ev : observe u (.tbz .W64 true (.gpr 0) 63 60) = ⟨plus p.entry 136,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨34,by decide⟩
      (.tbz .W64 true (.gpr 0) 63 60) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [opb7f801e0_eq _ u,moved]
    exact .nil _
  have next : LoopState .macos p s w past i off 140 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  exact ⟨jump,edge,⟨next,h.hit,h.handle,h.ptr,h.room,h.result⟩⟩


theorem failed_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (h : Responded .windows p s w past i off fd .error u) :
    ∃ t, Segment (engine .windows p env) p.ret u (resultPlan p .windowsArm ++ failedPlan p .windowsArm) t ∧
      Cursor .windows p s w (extended past i off fd .error) (i+1) off true t := by
  have g := e.geometry
  have answer : (reg u 0).setWidth 32 = -1 := h.result
  let t1 := op3100041f u
  have pc0 : u.pc = plus p.entry 136 := h.pc
  have ev0 : observe u (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) = ⟨plus p.entry 136,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 140 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 136 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨34,by decide⟩
      (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op3100041f_eq _ u]
    exact .nil _
  have test : ConditionHolds .EQ t1.pstate = true := by
    change ConditionHolds .EQ (AddWithCarry32 ((reg u 0).setWidth 32) 1 false).2 = true
    rw [winTest]
    rw [answer];decide
  let jump : State := {t1 with pc := plus p.entry 204}
  have moved : op54000200 t1 = jump := by
    unfold op54000200
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsArm p 140 4 .none] jump := by
    have ev : observe t1 (.bCond .EQ 64) = ⟨plus p.entry 140,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨35,by decide⟩
      (.bCond .EQ 64) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000200_eq _ t1,moved]
    exact .nil _
  have next : LoopState .windows p s w past i off 204 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  obtain ⟨t,tail,atLoop⟩ := next_windows (env := env) e fd next
  exact ⟨t,(run.append edge).append tail,atLoop⟩

theorem payload_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s) {d : Datagram}
    (h : Responded .windows p s w past i off fd (.received d) u) :
    ∃ t, Segment (engine .windows p env) p.ret u (resultPlan p .windowsArm) t ∧
      Payload .windows p s w past i off fd d 144 t := by
  have g := e.geometry
  have answer : (reg u 0).setWidth 32 = BitVec.ofNat 32 d.payload.length := h.result.1
  have size := d.fits
  let t1 := op3100041f u
  have pc0 : u.pc = plus p.entry 136 := h.pc
  have ev0 : observe u (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) = ⟨plus p.entry 136,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 140 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 136 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨34,by decide⟩
      (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op3100041f_eq _ u]
    exact .nil _
  have test : ConditionHolds .EQ t1.pstate = false := by
    change ConditionHolds .EQ (AddWithCarry32 ((reg u 0).setWidth 32) 1 false).2 = false
    rw [winTest]
    rw [answer,decide_eq_false_iff_not]
    intro eq
    have bad := congrArg BitVec.toNat eq
    change (BitVec.ofNat 32 d.payload.length).toNat = 4294967295 at bad
    rw [BitVec.toNat_ofNat] at bad
    omega
  let jump : State := {t1 with pc := plus p.entry 144}
  have moved : op54000200 t1 = jump := by
    unfold op54000200
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsArm p 140 4 .none] jump := by
    have ev : observe t1 (.bCond .EQ 64) = ⟨plus p.entry 140,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨35,by decide⟩
      (.bCond .EQ 64) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000200_eq _ t1,moved]
    exact .nil _
  have next : LoopState .windows p s w past i off 144 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  exact ⟨jump,(run.append edge),⟨next,h.hit,h.handle,h.ptr,h.room,h.result⟩⟩


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
