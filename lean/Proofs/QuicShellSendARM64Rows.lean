import Proofs.QuicShellSendARM64Branches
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

theorem header_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (off : Nat) (r : Row) (v : State) (cur : Cursor .linux p s w off v)
    (fits : off+r.size ≤ Send.stop w) (ok : r.Valid)
    (mem : Send.RowAt ((model .linux).reader s) (plus p.list off) r) :
    ∃ t, Segment (engine .linux p) p.ret v (Send.testPlan p .linuxArm ++ Send.headerPlan p off .linuxArm) t ∧
      match r.body with
      | .other _ => Cursor .linux p s w (off+r.size) t
      | .send _ => Picked .linux p s w off (off+r.size) 80 t := by
  have lo := ok.1
  have align := ok.2.1
  obtain ⟨u,pre,h⟩ := more_linux e cur (input.before e.geometry (by omega))
  have nextAligned : (off+r.size)%8 = 0 := by have := h.aligned;omega
  have addr := h.here
  have g := e.geometry
  have room := input.bound
  have read0 : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 r.size := by
    rw [addr]
    have same := partWord g h.broad (d := off+0) (by omega)
    rw [← Send.plus_add] at same
    simp at same ⊢
    exact same.trans (Option.some.inj mem.size)
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+0) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+0)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have read8 : u.mem.read64 (reg u 20+8) = r.body.kind := by
    rw [addr]
    have same := partWord g h.broad (d := off+8) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.read64 (plus p.list off+8) = _
    exact same.trans (Option.some.inj mem.kind)
  have can8 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+8) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+8)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have pos := h.pc
  have addrS := addr
  simp [reg,RegFile.read,plus] at addrS
  let t1 := opaa1403f6 u
  have pc0 : u.pc = plus p.entry 56 := pos
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 56,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf94002c9 t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) = ⟨plus p.entry 60,4,Operand.data .send .linuxArm p (.part off 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS,t1,opaa1403f6]
  let t3 := op8b090294 t2
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) = ⟨plus p.entry 64,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf94006c9 t3
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8)) = ⟨plus p.entry 68,4,Operand.data .send .linuxArm p (.part (off+8) 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS,t1,opaa1403f6,t2,opf94002c9,t3,op8b090294]
  let t5 := opf100053f t4
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) = ⟨plus p.entry 72,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 56 4 .none,cpu .send .linuxArm p 60 4 (.part off 8),cpu .send .linuxArm p 64 4 .none,cpu .send .linuxArm p 68 4 (.part (off+8) 8),cpu .send .linuxArm p 72 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨14,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403f6_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨15,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf94002c9_eq _ t1 can0]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨16,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op8b090294_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf94006c9_eq _ t3 can8]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨18,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf100053f_eq _ t4]
    exact .nil _
  have adv : reg t5 20 = plus p.list (off+r.size) := by
    change reg u 20 + u.mem.read64 (reg u 20+0) = _
    rw [read0,addr,Send.plus_add]
  cases body : r.body with
  | other k =>
    have test : ConditionHolds .NE t5.pstate = true := by
      change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+8)) (~~~(1#64)) true).2 = true
      rw [testNE,read8,body]
      have neq := ok.2.2
      rw [body] at neq
      exact decide_eq_true neq
    let jump : State := {t5 with pc := plus p.entry 48}
    have moved : op54ffff21 t5 = jump := by
      unfold op54ffff21
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .linux p) p.ret t5 [cpu .send .linuxArm p 76 4 .none] jump := by
      have ev : observe t5 (.bCond .NE (-28)) = ⟨plus p.entry 76,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t5) e h.broad ⟨19,by decide⟩
        (.bCond .NE (-28)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54ffff21_eq _ t5,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩⟩
  | send d =>
    have test : ConditionHolds .NE t5.pstate = false := by
      change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+8)) (~~~(1#64)) true).2 = false
      rw [testNE,read8,body]
      rfl
    let jump : State := {t5 with pc := plus p.entry 80}
    have moved : op54ffff21 t5 = jump := by
      unfold op54ffff21
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .linux p) p.ret t5 [cpu .send .linuxArm p 76 4 .none] jump := by
      have ev : observe t5 (.bCond .NE (-28)) = ⟨plus p.entry 76,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t5) e h.broad ⟨19,by decide⟩
        (.bCond .NE (-28)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54ffff21_eq _ t5,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩,addr,h.aligned⟩⟩

theorem socket_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (off next : Nat) (d : Packet) (u : State) (h : Picked .linux p s w off next 80 u)
    (size : off+64+d.payload.length ≤ next) (fits : next ≤ Send.stop w)
    (mem : Send.PacketAt ((model .linux).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.socketPlan p off .linuxArm) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => Cursor .linux p s w next t
      | some fd => Found .linux p s w off next d.socket fd t := by
  have addr := h.row
  have base := h.ctx
  have g := e.geometry
  have room := input.bound
  have read16 : u.mem.read64 (reg u 22+16) = d.socket := by
    rw [addr]
    have same := partWord g h.broad (d := off+16) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.read64 (plus p.list off+16) = _
    exact same.trans (Option.some.inj mem.socket)
  have can16 : u.mem.canRead (reg u 22+16) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+16) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+16)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have read8 : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [base]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have can8 : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [base]
    apply h.broad.readable
    exact e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide))
  have pos := h.pc
  have addrS := addr
  simp [reg,RegFile.read,plus] at addrS
  have baseS := base
  simp [reg,RegFile.read,plus] at baseS
  let t1 := opf9400ac9 u
  have pc0 : u.pc = plus p.entry 80 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)) = ⟨plus p.entry 80,4,Operand.data .send .linuxArm p (.part (off+16) 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS]
  let t2 := opf940066a t1
  have pc1 : t1.pc = plus p.entry 84 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 84,4,Operand.data .send .linuxArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,baseS,t1,opf9400ac9]
  let t3 := opeb0a013f t2
  have pc2 : t2.pc = plus p.entry 88 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 88,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 92 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 80 4 (.part (off+16) 8),cpu .send .linuxArm p 84 4 (.buffer .read 8 8),cpu .send .linuxArm p 88 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨20,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400ac9_eq _ u can16]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨21,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf940066a_eq _ t1 can8]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨22,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opeb0a013f_eq _ t2]
    exact .nil _
  cases hit : w.sockets[d.socket.toNat]? with
  | none =>
    have test : ConditionHolds .CS t3.pstate = true := by
      change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 22+16)) (~~~(u.mem.read64 (reg u 19+8))) true).2 = true
      rw [subCs,read16,read8]
      have hno := List.getElem?_eq_none_iff.mp hit
      apply decide_eq_true
      exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge hno ((input.present d).mp lt))
    let jump : State := {t3 with pc := plus p.entry 48}
    have moved : op54fffea2 t3 = jump := by
      unfold op54fffea2
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .linux p) p.ret t3 [cpu .send .linuxArm p 92 4 .none] jump := by
      have ev : observe t3 (.bCond .CS (-44)) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
        (.bCond .CS (-44)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54fffea2_eq _ t3,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩
  | some fd =>
    have test : ConditionHolds .CS t3.pstate = false := by
      change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 22+16)) (~~~(u.mem.read64 (reg u 19+8))) true).2 = false
      rw [subCs,read16,read8]
      apply decide_eq_false
      exact Nat.not_le_of_lt ((input.present d).mpr (List.getElem?_eq_some_iff.mp hit).choose)
    let jump : State := {t3 with pc := plus p.entry 96}
    have moved : op54fffea2 t3 = jump := by
      unfold op54fffea2
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .linux p) p.ret t3 [cpu .send .linuxArm p 92 4 .none] jump := by
      have ev : observe t3 (.bCond .CS (-44)) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
        (.bCond .CS (-44)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54fffea2_eq _ t3,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩,addr,h.startAligned⟩,read16⟩⟩

theorem header_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (off : Nat) (r : Row) (v : State) (cur : Cursor .macos p s w off v)
    (fits : off+r.size ≤ Send.stop w) (ok : r.Valid)
    (mem : Send.RowAt ((model .macos).reader s) (plus p.list off) r) :
    ∃ t, Segment (engine .macos p) p.ret v (Send.testPlan p .macosArm ++ Send.headerPlan p off .macosArm) t ∧
      match r.body with
      | .other _ => Cursor .macos p s w (off+r.size) t
      | .send _ => Picked .macos p s w off (off+r.size) 80 t := by
  have lo := ok.1
  have align := ok.2.1
  obtain ⟨u,pre,h⟩ := more_macos e cur (input.before e.geometry (by omega))
  have nextAligned : (off+r.size)%8 = 0 := by have := h.aligned;omega
  have addr := h.here
  have g := e.geometry
  have room := input.bound
  have read0 : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 r.size := by
    rw [addr]
    have same := partWord g h.broad (d := off+0) (by omega)
    rw [← Send.plus_add] at same
    simp at same ⊢
    exact same.trans (Option.some.inj mem.size)
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+0) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+0)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have read8 : u.mem.read64 (reg u 20+8) = r.body.kind := by
    rw [addr]
    have same := partWord g h.broad (d := off+8) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.read64 (plus p.list off+8) = _
    exact same.trans (Option.some.inj mem.kind)
  have can8 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+8) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+8)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have pos := h.pc
  have addrS := addr
  simp [reg,RegFile.read,plus] at addrS
  let t1 := opaa1403f6 u
  have pc0 : u.pc = plus p.entry 56 := pos
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 56,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf94002c9 t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) = ⟨plus p.entry 60,4,Operand.data .send .macosArm p (.part off 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS,t1,opaa1403f6]
  let t3 := op8b090294 t2
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) = ⟨plus p.entry 64,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf94006c9 t3
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8)) = ⟨plus p.entry 68,4,Operand.data .send .macosArm p (.part (off+8) 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS,t1,opaa1403f6,t2,opf94002c9,t3,op8b090294]
  let t5 := opf100053f t4
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) = ⟨plus p.entry 72,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 56 4 .none,cpu .send .macosArm p 60 4 (.part off 8),cpu .send .macosArm p 64 4 .none,cpu .send .macosArm p 68 4 (.part (off+8) 8),cpu .send .macosArm p 72 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨14,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403f6_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨15,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf94002c9_eq _ t1 can0]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨16,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op8b090294_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf94006c9_eq _ t3 can8]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨18,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf100053f_eq _ t4]
    exact .nil _
  have adv : reg t5 20 = plus p.list (off+r.size) := by
    change reg u 20 + u.mem.read64 (reg u 20+0) = _
    rw [read0,addr,Send.plus_add]
  cases body : r.body with
  | other k =>
    have test : ConditionHolds .NE t5.pstate = true := by
      change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+8)) (~~~(1#64)) true).2 = true
      rw [testNE,read8,body]
      have neq := ok.2.2
      rw [body] at neq
      exact decide_eq_true neq
    let jump : State := {t5 with pc := plus p.entry 48}
    have moved : op54ffff21 t5 = jump := by
      unfold op54ffff21
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .macos p) p.ret t5 [cpu .send .macosArm p 76 4 .none] jump := by
      have ev : observe t5 (.bCond .NE (-28)) = ⟨plus p.entry 76,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t5) e h.broad ⟨19,by decide⟩
        (.bCond .NE (-28)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54ffff21_eq _ t5,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩⟩
  | send d =>
    have test : ConditionHolds .NE t5.pstate = false := by
      change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+8)) (~~~(1#64)) true).2 = false
      rw [testNE,read8,body]
      rfl
    let jump : State := {t5 with pc := plus p.entry 80}
    have moved : op54ffff21 t5 = jump := by
      unfold op54ffff21
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .macos p) p.ret t5 [cpu .send .macosArm p 76 4 .none] jump := by
      have ev : observe t5 (.bCond .NE (-28)) = ⟨plus p.entry 76,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t5) e h.broad ⟨19,by decide⟩
        (.bCond .NE (-28)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54ffff21_eq _ t5,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩,addr,h.aligned⟩⟩

theorem socket_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (off next : Nat) (d : Packet) (u : State) (h : Picked .macos p s w off next 80 u)
    (size : off+64+d.payload.length ≤ next) (fits : next ≤ Send.stop w)
    (mem : Send.PacketAt ((model .macos).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.socketPlan p off .macosArm) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => Cursor .macos p s w next t
      | some fd => Found .macos p s w off next d.socket fd t := by
  have addr := h.row
  have base := h.ctx
  have g := e.geometry
  have room := input.bound
  have read16 : u.mem.read64 (reg u 22+16) = d.socket := by
    rw [addr]
    have same := partWord g h.broad (d := off+16) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.read64 (plus p.list off+16) = _
    exact same.trans (Option.some.inj mem.socket)
  have can16 : u.mem.canRead (reg u 22+16) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+16) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+16)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have read8 : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [base]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have can8 : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [base]
    apply h.broad.readable
    exact e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide))
  have pos := h.pc
  have addrS := addr
  simp [reg,RegFile.read,plus] at addrS
  have baseS := base
  simp [reg,RegFile.read,plus] at baseS
  let t1 := opf9400ac9 u
  have pc0 : u.pc = plus p.entry 80 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)) = ⟨plus p.entry 80,4,Operand.data .send .macosArm p (.part (off+16) 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS]
  let t2 := opf940066a t1
  have pc1 : t1.pc = plus p.entry 84 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 84,4,Operand.data .send .macosArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,baseS,t1,opf9400ac9]
  let t3 := opeb0a013f t2
  have pc2 : t2.pc = plus p.entry 88 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 88,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 92 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 80 4 (.part (off+16) 8),cpu .send .macosArm p 84 4 (.buffer .read 8 8),cpu .send .macosArm p 88 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨20,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400ac9_eq _ u can16]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨21,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf940066a_eq _ t1 can8]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨22,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opeb0a013f_eq _ t2]
    exact .nil _
  cases hit : w.sockets[d.socket.toNat]? with
  | none =>
    have test : ConditionHolds .CS t3.pstate = true := by
      change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 22+16)) (~~~(u.mem.read64 (reg u 19+8))) true).2 = true
      rw [subCs,read16,read8]
      have hno := List.getElem?_eq_none_iff.mp hit
      apply decide_eq_true
      exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge hno ((input.present d).mp lt))
    let jump : State := {t3 with pc := plus p.entry 48}
    have moved : op54fffea2 t3 = jump := by
      unfold op54fffea2
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .macos p) p.ret t3 [cpu .send .macosArm p 92 4 .none] jump := by
      have ev : observe t3 (.bCond .CS (-44)) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
        (.bCond .CS (-44)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54fffea2_eq _ t3,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩
  | some fd =>
    have test : ConditionHolds .CS t3.pstate = false := by
      change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 22+16)) (~~~(u.mem.read64 (reg u 19+8))) true).2 = false
      rw [subCs,read16,read8]
      apply decide_eq_false
      exact Nat.not_le_of_lt ((input.present d).mpr (List.getElem?_eq_some_iff.mp hit).choose)
    let jump : State := {t3 with pc := plus p.entry 96}
    have moved : op54fffea2 t3 = jump := by
      unfold op54fffea2
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .macos p) p.ret t3 [cpu .send .macosArm p 92 4 .none] jump := by
      have ev : observe t3 (.bCond .CS (-44)) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
        (.bCond .CS (-44)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54fffea2_eq _ t3,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩,addr,h.startAligned⟩,read16⟩⟩

theorem header_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (off : Nat) (r : Row) (v : State) (cur : Cursor .windows p s w off v)
    (fits : off+r.size ≤ Send.stop w) (ok : r.Valid)
    (mem : Send.RowAt ((model .windows).reader s) (plus p.list off) r) :
    ∃ t, Segment (engine .windows p) p.ret v (Send.testPlan p .windowsArm ++ Send.headerPlan p off .windowsArm) t ∧
      match r.body with
      | .other _ => Cursor .windows p s w (off+r.size) t
      | .send _ => Picked .windows p s w off (off+r.size) 80 t := by
  have lo := ok.1
  have align := ok.2.1
  obtain ⟨u,pre,h⟩ := more_windows e cur (input.before e.geometry (by omega))
  have nextAligned : (off+r.size)%8 = 0 := by have := h.aligned;omega
  have addr := h.here
  have g := e.geometry
  have room := input.bound
  have read0 : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 r.size := by
    rw [addr]
    have same := partWord g h.broad (d := off+0) (by omega)
    rw [← Send.plus_add] at same
    simp at same ⊢
    exact same.trans (Option.some.inj mem.size)
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+0) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+0)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have read8 : u.mem.read64 (reg u 20+8) = r.body.kind := by
    rw [addr]
    have same := partWord g h.broad (d := off+8) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.read64 (plus p.list off+8) = _
    exact same.trans (Option.some.inj mem.kind)
  have can8 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+8) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+8)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have pos := h.pc
  have addrS := addr
  simp [reg,RegFile.read,plus] at addrS
  let t1 := opaa1403f6 u
  have pc0 : u.pc = plus p.entry 56 := pos
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 56,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf94002c9 t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) = ⟨plus p.entry 60,4,Operand.data .send .windowsArm p (.part off 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS,t1,opaa1403f6]
  let t3 := op8b090294 t2
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) = ⟨plus p.entry 64,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf94006c9 t3
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8)) = ⟨plus p.entry 68,4,Operand.data .send .windowsArm p (.part (off+8) 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS,t1,opaa1403f6,t2,opf94002c9,t3,op8b090294]
  let t5 := opf100053f t4
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) = ⟨plus p.entry 72,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 56 4 .none,cpu .send .windowsArm p 60 4 (.part off 8),cpu .send .windowsArm p 64 4 .none,cpu .send .windowsArm p 68 4 (.part (off+8) 8),cpu .send .windowsArm p 72 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨14,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403f6_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨15,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf94002c9_eq _ t1 can0]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨16,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op8b090294_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf94006c9_eq _ t3 can8]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨18,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf100053f_eq _ t4]
    exact .nil _
  have adv : reg t5 20 = plus p.list (off+r.size) := by
    change reg u 20 + u.mem.read64 (reg u 20+0) = _
    rw [read0,addr,Send.plus_add]
  cases body : r.body with
  | other k =>
    have test : ConditionHolds .NE t5.pstate = true := by
      change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+8)) (~~~(1#64)) true).2 = true
      rw [testNE,read8,body]
      have neq := ok.2.2
      rw [body] at neq
      exact decide_eq_true neq
    let jump : State := {t5 with pc := plus p.entry 48}
    have moved : op54ffff21 t5 = jump := by
      unfold op54ffff21
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .windows p) p.ret t5 [cpu .send .windowsArm p 76 4 .none] jump := by
      have ev : observe t5 (.bCond .NE (-28)) = ⟨plus p.entry 76,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t5) e h.broad ⟨19,by decide⟩
        (.bCond .NE (-28)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54ffff21_eq _ t5,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩⟩
  | send d =>
    have test : ConditionHolds .NE t5.pstate = false := by
      change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+8)) (~~~(1#64)) true).2 = false
      rw [testNE,read8,body]
      rfl
    let jump : State := {t5 with pc := plus p.entry 80}
    have moved : op54ffff21 t5 = jump := by
      unfold op54ffff21
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .windows p) p.ret t5 [cpu .send .windowsArm p 76 4 .none] jump := by
      have ev : observe t5 (.bCond .NE (-28)) = ⟨plus p.entry 76,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t5) e h.broad ⟨19,by decide⟩
        (.bCond .NE (-28)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54ffff21_eq _ t5,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩,addr,h.aligned⟩⟩

theorem socket_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (off next : Nat) (d : Packet) (u : State) (h : Picked .windows p s w off next 80 u)
    (size : off+64+d.payload.length ≤ next) (fits : next ≤ Send.stop w)
    (mem : Send.PacketAt ((model .windows).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.socketPlan p off .windowsArm) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => Cursor .windows p s w next t
      | some fd => Found .windows p s w off next d.socket fd t := by
  have addr := h.row
  have base := h.ctx
  have g := e.geometry
  have room := input.bound
  have read16 : u.mem.read64 (reg u 22+16) = d.socket := by
    rw [addr]
    have same := partWord g h.broad (d := off+16) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.read64 (plus p.list off+16) = _
    exact same.trans (Option.some.inj mem.socket)
  have can16 : u.mem.canRead (reg u 22+16) 8 = true := by
    rw [addr]
    apply h.broad.readable
    have inside := inside_offset g.part (d := off+16) (w := 8) (by change _ ≤ p.extent;omega) (by decide)
    change Quic.HeapFree.Registered.inside p.part (plus p.list (off+16)) 8 at inside
    rw [← Send.plus_add] at inside
    exact e.listRead _ _ inside
  have read8 : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [base]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have can8 : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [base]
    apply h.broad.readable
    exact e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide))
  have pos := h.pc
  have addrS := addr
  simp [reg,RegFile.read,plus] at addrS
  have baseS := base
  simp [reg,RegFile.read,plus] at baseS
  let t1 := opf9400ac9 u
  have pc0 : u.pc = plus p.entry 80 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)) = ⟨plus p.entry 80,4,Operand.data .send .windowsArm p (.part (off+16) 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,addrS]
  let t2 := opf940066a t1
  have pc1 : t1.pc = plus p.entry 84 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 84,4,Operand.data .send .windowsArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,reg,RegFile.write,RegFile.read,baseS,t1,opf9400ac9]
  let t3 := opeb0a013f t2
  have pc2 : t2.pc = plus p.entry 88 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 88,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 92 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 80 4 (.part (off+16) 8),cpu .send .windowsArm p 84 4 (.buffer .read 8 8),cpu .send .windowsArm p 88 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨20,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 16)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400ac9_eq _ u can16]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨21,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf940066a_eq _ t1 can8]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨22,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opeb0a013f_eq _ t2]
    exact .nil _
  cases hit : w.sockets[d.socket.toNat]? with
  | none =>
    have test : ConditionHolds .CS t3.pstate = true := by
      change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 22+16)) (~~~(u.mem.read64 (reg u 19+8))) true).2 = true
      rw [subCs,read16,read8]
      have hno := List.getElem?_eq_none_iff.mp hit
      apply decide_eq_true
      exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge hno ((input.present d).mp lt))
    let jump : State := {t3 with pc := plus p.entry 48}
    have moved : op54fffea2 t3 = jump := by
      unfold op54fffea2
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .windows p) p.ret t3 [cpu .send .windowsArm p 92 4 .none] jump := by
      have ev : observe t3 (.bCond .CS (-44)) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
        (.bCond .CS (-44)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54fffea2_eq _ t3,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩
  | some fd =>
    have test : ConditionHolds .CS t3.pstate = false := by
      change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 22+16)) (~~~(u.mem.read64 (reg u 19+8))) true).2 = false
      rw [subCs,read16,read8]
      apply decide_eq_false
      exact Nat.not_le_of_lt ((input.present d).mpr (List.getElem?_eq_some_iff.mp hit).choose)
    let jump : State := {t3 with pc := plus p.entry 96}
    have moved : op54fffea2 t3 = jump := by
      unfold op54fffea2
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .windows p) p.ret t3 [cpu .send .windowsArm p 92 4 .none] jump := by
      have ev : observe t3 (.bCond .CS (-44)) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
        (.bCond .CS (-44)) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
      rw [op54fffea2_eq _ t3,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩,addr,h.startAligned⟩,read16⟩⟩

end Quic.ShellUDP.ARM64.SendProof
