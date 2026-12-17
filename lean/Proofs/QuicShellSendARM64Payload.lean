import Proofs.QuicShellSendArguments
import Proofs.QuicShellSendARM64Return
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.ARM64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

open Quic.ShellSockaddr (nativeLength)
open Quic.ShellSend (request)
variable {off next : Nat} {d : Packet} {fd : Word}

structure Prepared (os : OS) (p : Key) (s : State) (w : Input) (next pos : Nat)
    (port : Port) (q : Query) (t : State) : Prop extends LoopState os p s w next pos t where
  params : Send.Arguments (profile os) p port (args t) t.mem.read8 q
  destRead : t.mem.canRead (args t).dest (args t).size.toNat = true
  dataRead : t.mem.canRead (args t).data (args t).length.toNat = true

theorem prepare_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (h : Encoded .linux p s w off next fd d u) (small : d.payload.length < 2^31)
    (fits : off+64+d.payload.length ≤ p.extent)
    (pk : Send.PacketAt ((model .linux).reader s) (plus p.list off) d)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.payloadPlan p off .linuxArm) t ∧
      Prepared .linux p s w next 152 .kernel (.sendto off (request .linux fd d)) t := by
  have g := e.geometry
  have sp := h.sp
  have row := h.row
  have pos : u.pc = plus p.entry 124 := h.pc
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod u (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canRead (u.sp+128) 8 = true := by
    rw [sp]
    exact h.broad.readable _ _ (e.stackRead _ _ (g.room 128 8 (by decide) (by decide)))
  have body : u.mem.canRead (reg u 22+56) 8 = true := by
    rw [row]
    apply h.broad.readable
    apply e.listRead
    change inside p.part (plus p.list off+BitVec.ofNat 64 56) 8
    rw [Send.plus_add]
    exact inside_offset g.part (d := off+56) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
  let t1 := opf94043e5 u
  have pc0 : u.pc = plus p.entry 124 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 128)) = ⟨plus p.entry 124,4,Operand.data .send .linuxArm p (.frame .read 128 8)⟩ := by
    change (⟨u.pc,4,[(.read,u.sp+128,8)]⟩ : Event) = _
    rw [pc0]
    simp only [Operand.data]
    rw [sp];rfl
  let t2 := opaa1803e0 t1
  have pc1 : t1.pc = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) = ⟨plus p.entry 128,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910102c1 t2
  have pc2 : t2.pc = plus p.entry 132 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 64 false) = ⟨plus p.entry 132,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9401ec2 t3
  have pc3 : t3.pc = plus p.entry 136 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 22) 56)) = ⟨plus p.entry 136,4,Operand.data .send .linuxArm p (.part (off+56) 8)⟩ := by
    change (⟨t3.pc,4,[(.read,reg u 22+56,8)]⟩ : Event) = _
    rw [pc3]
    simp only [Operand.data]
    rw [row];simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t5 := opd2800803 t4
  have pc4 : t4.pc = plus p.entry 140 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 3) 64 0) = ⟨plus p.entry 140,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910183e4 t5
  have pc5 : t5.pc = plus p.entry 144 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) = ⟨plus p.entry 144,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := opd28019c8 t6
  have pc6 : t6.pc = plus p.entry 148 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.moveWide .W64 .MOVZ (.gpr 8) 206 0) = ⟨plus p.entry 148,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have loc : t7.pc = plus p.entry 152 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 124 4 (.frame .read 128 8),cpu .send .linuxArm p 128 4 .none,cpu .send .linuxArm p 132 4 .none,cpu .send .linuxArm p 136 4 (.part (off+56) 8),cpu .send .linuxArm p 140 4 .none,cpu .send .linuxArm p 144 4 .none,cpu .send .linuxArm p 148 4 .none] t7 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨31,by decide⟩
      (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 128)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94043e5_eq _ u al grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨32,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1803e0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨33,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 64 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910102c1_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨34,by decide⟩
      (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 22) 56)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9401ec2_eq _ t3 body]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨35,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 3) 64 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd2800803_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨36,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910183e4_eq _ t5]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨37,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 206 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opd28019c8_eq _ t6]
    exact .nil _
  have count : u.mem.read64 (reg u 22+56) = BitVec.ofNat 64 d.payload.length := by
    have eq := partWord g h.broad (d := off+56) (by omega)
    rw [← Send.plus_add] at eq
    rw [row]
    exact eq.trans (Option.some.inj pk.count)
  have stable : Stable .linux p s t7 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  refine ⟨t7,run,⟨⟨stable,loc,h.ctx,h.here,h.limit,h.aligned⟩,?_,?_,?_⟩⟩
  · refine Send.arguments g (args t7) _ small fits pk (partByte g stable.broad) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact h.dest
    · exact ⟨rfl,rfl⟩
    · exact h.descriptor
    · exact congrArg (fun x : Word => x+64) row
    · exact count
    · rfl
    · exact congrArg (fun x : Word => x+96) sp
    · change u.mem.read64 (u.sp+128) = _
      rw [sp];exact h.size
  · change u.mem.canRead (u.sp+96) (u.mem.read64 (u.sp+128)).toNat = true
    rw [sp]
    have sz : u.mem.read64 (p.frame .send (profile .linux)+128) = BitVec.ofNat 64 (nativeLength d.peer.family) := h.size
    rw [sz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases d.peer.family <;> decide)]
    exact h.broad.readable _ _ (e.stackRead _ _ (Send.destRoom g off d))
  · change u.mem.canRead (reg u 22+64) (u.mem.read64 (reg u 22+56)).toNat = true
    rw [count,row,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact h.broad.readable _ _ (e.listRead _ _ (Send.payloadRoom g fits))


theorem prepare_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (h : Encoded .macos p s w off next fd d u) (small : d.payload.length < 2^31)
    (fits : off+64+d.payload.length ≤ p.extent)
    (pk : Send.PacketAt ((model .macos).reader s) (plus p.list off) d)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.payloadPlan p off .macosArm) t ∧
      Prepared .macos p s w next 148 .first (.sendto off (request .macos fd d)) t := by
  have g := e.geometry
  have sp := h.sp
  have row := h.row
  have pos : u.pc = plus p.entry 124 := h.pc
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod u (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canRead (u.sp+128) 8 = true := by
    rw [sp]
    exact h.broad.readable _ _ (e.stackRead _ _ (g.room 128 8 (by decide) (by decide)))
  have body : u.mem.canRead (reg u 22+56) 8 = true := by
    rw [row]
    apply h.broad.readable
    apply e.listRead
    change inside p.part (plus p.list off+BitVec.ofNat 64 56) 8
    rw [Send.plus_add]
    exact inside_offset g.part (d := off+56) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
  let t1 := opf94043e5 u
  have pc0 : u.pc = plus p.entry 124 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 128)) = ⟨plus p.entry 124,4,Operand.data .send .macosArm p (.frame .read 128 8)⟩ := by
    change (⟨u.pc,4,[(.read,u.sp+128,8)]⟩ : Event) = _
    rw [pc0]
    simp only [Operand.data]
    rw [sp];rfl
  let t2 := opaa1803e0 t1
  have pc1 : t1.pc = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) = ⟨plus p.entry 128,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910102c1 t2
  have pc2 : t2.pc = plus p.entry 132 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 64 false) = ⟨plus p.entry 132,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9401ec2 t3
  have pc3 : t3.pc = plus p.entry 136 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 22) 56)) = ⟨plus p.entry 136,4,Operand.data .send .macosArm p (.part (off+56) 8)⟩ := by
    change (⟨t3.pc,4,[(.read,reg u 22+56,8)]⟩ : Event) = _
    rw [pc3]
    simp only [Operand.data]
    rw [row];simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t5 := op52801003 t4
  have pc4 : t4.pc = plus p.entry 140 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 3) 128 0) = ⟨plus p.entry 140,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910183e4 t5
  have pc5 : t5.pc = plus p.entry 144 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) = ⟨plus p.entry 144,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 148 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 124 4 (.frame .read 128 8),cpu .send .macosArm p 128 4 .none,cpu .send .macosArm p 132 4 .none,cpu .send .macosArm p 136 4 (.part (off+56) 8),cpu .send .macosArm p 140 4 .none,cpu .send .macosArm p 144 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨31,by decide⟩
      (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 128)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94043e5_eq _ u al grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨32,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1803e0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨33,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 64 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910102c1_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨34,by decide⟩
      (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 22) 56)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9401ec2_eq _ t3 body]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨35,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 3) 128 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52801003_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨36,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910183e4_eq _ t5]
    exact .nil _
  have count : u.mem.read64 (reg u 22+56) = BitVec.ofNat 64 d.payload.length := by
    have eq := partWord g h.broad (d := off+56) (by omega)
    rw [← Send.plus_add] at eq
    rw [row]
    exact eq.trans (Option.some.inj pk.count)
  have stable : Stable .macos p s t6 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  refine ⟨t6,run,⟨⟨stable,loc,h.ctx,h.here,h.limit,h.aligned⟩,?_,?_,?_⟩⟩
  · refine Send.arguments g (args t6) _ small fits pk (partByte g stable.broad) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact h.dest
    · rfl
    · exact h.descriptor
    · exact congrArg (fun x : Word => x+64) row
    · exact count
    · rfl
    · exact congrArg (fun x : Word => x+96) sp
    · change u.mem.read64 (u.sp+128) = _
      rw [sp];exact h.size
  · change u.mem.canRead (u.sp+96) (u.mem.read64 (u.sp+128)).toNat = true
    rw [sp]
    have sz : u.mem.read64 (p.frame .send (profile .macos)+128) = BitVec.ofNat 64 (nativeLength d.peer.family) := h.size
    rw [sz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases d.peer.family <;> decide)]
    exact h.broad.readable _ _ (e.stackRead _ _ (Send.destRoom g off d))
  · change u.mem.canRead (reg u 22+64) (u.mem.read64 (reg u 22+56)).toNat = true
    rw [count,row,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact h.broad.readable _ _ (e.listRead _ _ (Send.payloadRoom g fits))


theorem prepare_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (h : Encoded .windows p s w off next fd d u) (small : d.payload.length < 2^31)
    (fits : off+64+d.payload.length ≤ p.extent)
    (pk : Send.PacketAt ((model .windows).reader s) (plus p.list off) d)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.payloadPlan p off .windowsArm) t ∧
      Prepared .windows p s w next 148 .first (.sendto off (request .windows fd d)) t := by
  have g := e.geometry
  have sp := h.sp
  have row := h.row
  have pos : u.pc = plus p.entry 124 := h.pc
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod u (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canRead (u.sp+128) 8 = true := by
    rw [sp]
    exact h.broad.readable _ _ (e.stackRead _ _ (g.room 128 8 (by decide) (by decide)))
  have body : u.mem.canRead (reg u 22+56) 8 = true := by
    rw [row]
    apply h.broad.readable
    apply e.listRead
    change inside p.part (plus p.list off+BitVec.ofNat 64 56) 8
    rw [Send.plus_add]
    exact inside_offset g.part (d := off+56) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
  let t1 := opf94043e5 u
  have pc0 : u.pc = plus p.entry 124 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 128)) = ⟨plus p.entry 124,4,Operand.data .send .windowsArm p (.frame .read 128 8)⟩ := by
    change (⟨u.pc,4,[(.read,u.sp+128,8)]⟩ : Event) = _
    rw [pc0]
    simp only [Operand.data]
    rw [sp];rfl
  let t2 := opaa1803e0 t1
  have pc1 : t1.pc = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) = ⟨plus p.entry 128,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910102c1 t2
  have pc2 : t2.pc = plus p.entry 132 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 64 false) = ⟨plus p.entry 132,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9401ec2 t3
  have pc3 : t3.pc = plus p.entry 136 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 22) 56)) = ⟨plus p.entry 136,4,Operand.data .send .windowsArm p (.part (off+56) 8)⟩ := by
    change (⟨t3.pc,4,[(.read,reg u 22+56,8)]⟩ : Event) = _
    rw [pc3]
    simp only [Operand.data]
    rw [row];simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t5 := op52800003 t4
  have pc4 : t4.pc = plus p.entry 140 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 3) 0 0) = ⟨plus p.entry 140,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910183e4 t5
  have pc5 : t5.pc = plus p.entry 144 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) = ⟨plus p.entry 144,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 148 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 124 4 (.frame .read 128 8),cpu .send .windowsArm p 128 4 .none,cpu .send .windowsArm p 132 4 .none,cpu .send .windowsArm p 136 4 (.part (off+56) 8),cpu .send .windowsArm p 140 4 .none,cpu .send .windowsArm p 144 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨31,by decide⟩
      (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 128)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94043e5_eq _ u al grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨32,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1803e0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨33,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 64 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910102c1_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨34,by decide⟩
      (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 22) 56)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9401ec2_eq _ t3 body]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨35,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 3) 0 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52800003_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨36,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910183e4_eq _ t5]
    exact .nil _
  have count : u.mem.read64 (reg u 22+56) = BitVec.ofNat 64 d.payload.length := by
    have eq := partWord g h.broad (d := off+56) (by omega)
    rw [← Send.plus_add] at eq
    rw [row]
    exact eq.trans (Option.some.inj pk.count)
  have stable : Stable .windows p s t6 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  refine ⟨t6,run,⟨⟨stable,loc,h.ctx,h.here,h.limit,h.aligned⟩,?_,?_,?_⟩⟩
  · refine Send.arguments g (args t6) _ small fits pk (partByte g stable.broad) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact h.dest
    · rfl
    · exact h.descriptor
    · exact congrArg (fun x : Word => x+64) row
    · exact count
    · rfl
    · exact congrArg (fun x : Word => x+96) sp
    · change u.mem.read64 (u.sp+128) = _
      rw [sp];exact h.size
  · change u.mem.canRead (u.sp+96) (u.mem.read64 (u.sp+128)).toNat = true
    rw [sp]
    have sz : u.mem.read64 (p.frame .send (profile .windows)+128) = BitVec.ofNat 64 (nativeLength d.peer.family) := h.size
    rw [sz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases d.peer.family <;> decide)]
    exact h.broad.readable _ _ (e.stackRead _ _ (Send.destRoom g off d))
  · change u.mem.canRead (reg u 22+64) (u.mem.read64 (reg u 22+56)).toNat = true
    rw [count,row,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact h.broad.readable _ _ (e.listRead _ _ (Send.payloadRoom g fits))

end Quic.ShellUDP.ARM64.SendProof
