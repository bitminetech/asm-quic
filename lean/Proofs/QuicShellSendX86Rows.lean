import Proofs.QuicShellSendX86Branches
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.X86_64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

theorem header_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (off : Nat) (r : Row) (v : Cpu) (cur : Cursor .linux p s w off v)
    (fits : off+r.size ≤ Send.stop w) (ok : r.Valid)
    (mem : Send.RowAt ((model .linux).reader s) (plus p.list off) r) :
    ∃ t, Segment (engine .linux p) p.ret v (Send.testPlan p .linuxX86 ++ Send.headerPlan p off .linuxX86) t ∧
      match r.body with
      | .other _ => Cursor .linux p s w (off+r.size) t
      | .send _ => Picked .linux p s w off (off+r.size) 50 t := by
  have lo := ok.1
  have align := ok.2.1
  obtain ⟨u,pre,h⟩ := more_linux e cur (input.before e.geometry (by omega))
  have nextAligned : (off+r.size)%8 = 0 := by have := h.aligned;omega
  have addr := h.here
  have g := e.geometry
  have room := input.bound
  have read0 : u.mem.readSize .q (u.regs.rbp) = BitVec.ofNat 64 r.size := by
    rw [addr]
    have same := partWord g h.broad (d := off+0) (by omega)
    rw [← Send.plus_add] at same
    simp at same ⊢
    exact same.trans (Option.some.inj mem.size)
  have read8 : u.mem.readSize .q (u.regs.rbp+8) = r.body.kind := by
    rw [addr]
    have same := partWord g h.broad (d := off+8) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.readSize .q (plus p.list off+8) = _
    exact same.trans (Option.some.inj mem.kind)
  have pos := h.pc
  have addrS := addr
  simp [plus] at addrS
  let t1 := op4989ed u
  have pc0 : u.rip = plus p.entry 36 := pos
  have ev0 : observe u ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ = ⟨plus p.entry 36,3,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op49036d00 t1
  have pc1 : t1.rip = plus p.entry 39 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r13}), 4⟩ = ⟨plus p.entry 39,4,Operand.data .send .linuxX86 p (.part off 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS,t1,op4989ed]
  let t3 := op49837d0801 t2
  have pc2 : t2.rip = plus p.entry 43 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .cmp .q (.mem {base := some .r13, disp := 8}) (.imm 1), 5⟩ = ⟨plus p.entry 43,5,Operand.data .send .linuxX86 p (.part (off+8) 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS,t1,op4989ed,t2,op49036d00]
  have loc : t3.rip = plus p.entry 48 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 36 3 .none,cpu .send .linuxX86 p 39 4 (.part off 8),cpu .send .linuxX86 p 43 5 (.part (off+8) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 36 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4989ed_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 39 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r13}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op49036d00_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 43 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .r13, disp := 8}) (.imm 1), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op49837d0801_eq t2 h.live]
    exact .nil _
  have adv : t3.regs.rbp = plus p.list (off+r.size) := by
    change u.regs.rbp + u.mem.readSize .q (u.regs.rbp) = _
    rw [read0,addr,Send.plus_add]
  cases body : r.body with
  | other k =>
    have test : Cc.ne.eval t3.flags = true := by
      change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+8)) (1) u.flags) = true
      rw [testNE,read8,body]
      have neq := ok.2.2
      rw [body] at neq
      exact decide_eq_true neq
    let jump : Cpu := {t3 with rip := plus p.entry 31}
    have moved : op75ed t3 = jump := by
      unfold op75ed
      rw [test,loc]
      have valid : canonical (plus p.entry 31) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
          (by change _ ≤ (image .send .linuxX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 48+2+(-19) = plus p.entry 31 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
    have edge : Segment (engine .linux p) p.ret t3 [cpu .send .linuxX86 p 48 2 .none] jump := by
      have ev : observe t3 ⟨.jcc .ne (-19), 2⟩ = ⟨plus p.entry 48,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad 48 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ne (-19), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op75ed_eq t3 h.live,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩⟩
  | send d =>
    have test : Cc.ne.eval t3.flags = false := by
      change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+8)) (1) u.flags) = false
      rw [testNE,read8,body]
      rfl
    let jump : Cpu := {t3 with rip := plus p.entry 50}
    have moved : op75ed t3 = jump := by
      unfold op75ed
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .linux p) p.ret t3 [cpu .send .linuxX86 p 48 2 .none] jump := by
      have ev : observe t3 ⟨.jcc .ne (-19), 2⟩ = ⟨plus p.entry 48,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad 48 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ne (-19), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op75ed_eq t3 h.live,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩,addr,h.aligned⟩⟩

theorem socket_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (off next : Nat) (d : Packet) (u : Cpu) (h : Picked .linux p s w off next 50 u)
    (size : off+64+d.payload.length ≤ next) (fits : next ≤ Send.stop w)
    (mem : Send.PacketAt ((model .linux).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.socketPlan p off .linuxX86) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => Cursor .linux p s w next t
      | some fd => Found .linux p s w off next d.socket fd t := by
  have addr := h.row
  have base := h.ctx
  have g := e.geometry
  have room := input.bound
  have read16 : u.mem.readSize .q (u.regs.r13+16) = d.socket := by
    rw [addr]
    have same := partWord g h.broad (d := off+16) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.readSize .q (plus p.list off+16) = _
    exact same.trans (Option.some.inj mem.socket)
  have read8 : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [base]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have pos := h.pc
  have addrS := addr
  simp [plus] at addrS
  have baseS := base
  simp [plus] at baseS
  let t1 := op498b4510 u
  have pc0 : u.rip = plus p.entry 50 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .send .linuxX86 p (.part (off+16) 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS]
  let t2 := op483b4308 t1
  have pc1 : t1.rip = plus p.entry 54 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 54,4,Operand.data .send .linuxX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,baseS,t1,op498b4510]
  have loc : t2.rip = plus p.entry 58 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 50 4 (.part (off+16) 8),cpu .send .linuxX86 p 54 4 (.buffer .read 8 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498b4510_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 54 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op483b4308_eq t1 h.live]
    exact .nil _
  cases hit : w.sockets[d.socket.toNat]? with
  | none =>
    have test : Cc.ae.eval t2.flags = true := by
      change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.r13+16)) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = true
      rw [testAE,read16,read8]
      have hno := List.getElem?_eq_none_iff.mp hit
      apply decide_eq_true
      exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge hno ((input.present d).mp lt))
    let jump : Cpu := {t2 with rip := plus p.entry 31}
    have moved : op73e3 t2 = jump := by
      unfold op73e3
      rw [test,loc]
      have valid : canonical (plus p.entry 31) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
          (by change _ ≤ (image .send .linuxX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 58+2+(-29) = plus p.entry 31 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
    have edge : Segment (engine .linux p) p.ret t2 [cpu .send .linuxX86 p 58 2 .none] jump := by
      have ev : observe t2 ⟨.jcc .ae (-29), 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t2) e h.broad 58 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae (-29), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op73e3_eq t2 h.live,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩
  | some fd =>
    have test : Cc.ae.eval t2.flags = false := by
      change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.r13+16)) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = false
      rw [testAE,read16,read8]
      apply decide_eq_false
      exact Nat.not_le_of_lt ((input.present d).mpr (List.getElem?_eq_some_iff.mp hit).choose)
    let jump : Cpu := {t2 with rip := plus p.entry 60}
    have moved : op73e3 t2 = jump := by
      unfold op73e3
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .linux p) p.ret t2 [cpu .send .linuxX86 p 58 2 .none] jump := by
      have ev : observe t2 ⟨.jcc .ae (-29), 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t2) e h.broad 58 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae (-29), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op73e3_eq t2 h.live,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩,addr,h.startAligned⟩,read16⟩⟩

theorem header_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (off : Nat) (r : Row) (v : Cpu) (cur : Cursor .macos p s w off v)
    (fits : off+r.size ≤ Send.stop w) (ok : r.Valid)
    (mem : Send.RowAt ((model .macos).reader s) (plus p.list off) r) :
    ∃ t, Segment (engine .macos p) p.ret v (Send.testPlan p .macosX86 ++ Send.headerPlan p off .macosX86) t ∧
      match r.body with
      | .other _ => Cursor .macos p s w (off+r.size) t
      | .send _ => Picked .macos p s w off (off+r.size) 50 t := by
  have lo := ok.1
  have align := ok.2.1
  obtain ⟨u,pre,h⟩ := more_macos e cur (input.before e.geometry (by omega))
  have nextAligned : (off+r.size)%8 = 0 := by have := h.aligned;omega
  have addr := h.here
  have g := e.geometry
  have room := input.bound
  have read0 : u.mem.readSize .q (u.regs.rbp) = BitVec.ofNat 64 r.size := by
    rw [addr]
    have same := partWord g h.broad (d := off+0) (by omega)
    rw [← Send.plus_add] at same
    simp at same ⊢
    exact same.trans (Option.some.inj mem.size)
  have read8 : u.mem.readSize .q (u.regs.rbp+8) = r.body.kind := by
    rw [addr]
    have same := partWord g h.broad (d := off+8) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.readSize .q (plus p.list off+8) = _
    exact same.trans (Option.some.inj mem.kind)
  have pos := h.pc
  have addrS := addr
  simp [plus] at addrS
  let t1 := op4989ed u
  have pc0 : u.rip = plus p.entry 36 := pos
  have ev0 : observe u ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ = ⟨plus p.entry 36,3,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op49036d00 t1
  have pc1 : t1.rip = plus p.entry 39 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r13}), 4⟩ = ⟨plus p.entry 39,4,Operand.data .send .macosX86 p (.part off 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS,t1,op4989ed]
  let t3 := op49837d0801 t2
  have pc2 : t2.rip = plus p.entry 43 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .cmp .q (.mem {base := some .r13, disp := 8}) (.imm 1), 5⟩ = ⟨plus p.entry 43,5,Operand.data .send .macosX86 p (.part (off+8) 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS,t1,op4989ed,t2,op49036d00]
  have loc : t3.rip = plus p.entry 48 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 36 3 .none,cpu .send .macosX86 p 39 4 (.part off 8),cpu .send .macosX86 p 43 5 (.part (off+8) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 36 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4989ed_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 39 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r13}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op49036d00_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 43 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .r13, disp := 8}) (.imm 1), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op49837d0801_eq t2 h.live]
    exact .nil _
  have adv : t3.regs.rbp = plus p.list (off+r.size) := by
    change u.regs.rbp + u.mem.readSize .q (u.regs.rbp) = _
    rw [read0,addr,Send.plus_add]
  cases body : r.body with
  | other k =>
    have test : Cc.ne.eval t3.flags = true := by
      change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+8)) (1) u.flags) = true
      rw [testNE,read8,body]
      have neq := ok.2.2
      rw [body] at neq
      exact decide_eq_true neq
    let jump : Cpu := {t3 with rip := plus p.entry 31}
    have moved : op75ed t3 = jump := by
      unfold op75ed
      rw [test,loc]
      have valid : canonical (plus p.entry 31) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
          (by change _ ≤ (image .send .macosX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 48+2+(-19) = plus p.entry 31 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
    have edge : Segment (engine .macos p) p.ret t3 [cpu .send .macosX86 p 48 2 .none] jump := by
      have ev : observe t3 ⟨.jcc .ne (-19), 2⟩ = ⟨plus p.entry 48,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad 48 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ne (-19), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op75ed_eq t3 h.live,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩⟩
  | send d =>
    have test : Cc.ne.eval t3.flags = false := by
      change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+8)) (1) u.flags) = false
      rw [testNE,read8,body]
      rfl
    let jump : Cpu := {t3 with rip := plus p.entry 50}
    have moved : op75ed t3 = jump := by
      unfold op75ed
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .macos p) p.ret t3 [cpu .send .macosX86 p 48 2 .none] jump := by
      have ev : observe t3 ⟨.jcc .ne (-19), 2⟩ = ⟨plus p.entry 48,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad 48 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ne (-19), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op75ed_eq t3 h.live,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩,addr,h.aligned⟩⟩

theorem socket_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (off next : Nat) (d : Packet) (u : Cpu) (h : Picked .macos p s w off next 50 u)
    (size : off+64+d.payload.length ≤ next) (fits : next ≤ Send.stop w)
    (mem : Send.PacketAt ((model .macos).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.socketPlan p off .macosX86) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => Cursor .macos p s w next t
      | some fd => Found .macos p s w off next d.socket fd t := by
  have addr := h.row
  have base := h.ctx
  have g := e.geometry
  have room := input.bound
  have read16 : u.mem.readSize .q (u.regs.r13+16) = d.socket := by
    rw [addr]
    have same := partWord g h.broad (d := off+16) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.readSize .q (plus p.list off+16) = _
    exact same.trans (Option.some.inj mem.socket)
  have read8 : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [base]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have pos := h.pc
  have addrS := addr
  simp [plus] at addrS
  have baseS := base
  simp [plus] at baseS
  let t1 := op498b4510 u
  have pc0 : u.rip = plus p.entry 50 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .send .macosX86 p (.part (off+16) 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS]
  let t2 := op483b4308 t1
  have pc1 : t1.rip = plus p.entry 54 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 54,4,Operand.data .send .macosX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,baseS,t1,op498b4510]
  have loc : t2.rip = plus p.entry 58 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 50 4 (.part (off+16) 8),cpu .send .macosX86 p 54 4 (.buffer .read 8 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498b4510_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 54 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op483b4308_eq t1 h.live]
    exact .nil _
  cases hit : w.sockets[d.socket.toNat]? with
  | none =>
    have test : Cc.ae.eval t2.flags = true := by
      change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.r13+16)) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = true
      rw [testAE,read16,read8]
      have hno := List.getElem?_eq_none_iff.mp hit
      apply decide_eq_true
      exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge hno ((input.present d).mp lt))
    let jump : Cpu := {t2 with rip := plus p.entry 31}
    have moved : op73e3 t2 = jump := by
      unfold op73e3
      rw [test,loc]
      have valid : canonical (plus p.entry 31) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
          (by change _ ≤ (image .send .macosX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 58+2+(-29) = plus p.entry 31 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
    have edge : Segment (engine .macos p) p.ret t2 [cpu .send .macosX86 p 58 2 .none] jump := by
      have ev : observe t2 ⟨.jcc .ae (-29), 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t2) e h.broad 58 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae (-29), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op73e3_eq t2 h.live,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩
  | some fd =>
    have test : Cc.ae.eval t2.flags = false := by
      change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.r13+16)) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = false
      rw [testAE,read16,read8]
      apply decide_eq_false
      exact Nat.not_le_of_lt ((input.present d).mpr (List.getElem?_eq_some_iff.mp hit).choose)
    let jump : Cpu := {t2 with rip := plus p.entry 60}
    have moved : op73e3 t2 = jump := by
      unfold op73e3
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .macos p) p.ret t2 [cpu .send .macosX86 p 58 2 .none] jump := by
      have ev : observe t2 ⟨.jcc .ae (-29), 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t2) e h.broad 58 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae (-29), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op73e3_eq t2 h.live,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩,addr,h.startAligned⟩,read16⟩⟩

theorem header_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (off : Nat) (r : Row) (v : Cpu) (cur : Cursor .windows p s w off v)
    (fits : off+r.size ≤ Send.stop w) (ok : r.Valid)
    (mem : Send.RowAt ((model .windows).reader s) (plus p.list off) r) :
    ∃ t, Segment (engine .windows p) p.ret v (Send.testPlan p .windowsX86 ++ Send.headerPlan p off .windowsX86) t ∧
      match r.body with
      | .other _ => Cursor .windows p s w (off+r.size) t
      | .send _ => Picked .windows p s w off (off+r.size) 50 t := by
  have lo := ok.1
  have align := ok.2.1
  obtain ⟨u,pre,h⟩ := more_windows e cur (input.before e.geometry (by omega))
  have nextAligned : (off+r.size)%8 = 0 := by have := h.aligned;omega
  have addr := h.here
  have g := e.geometry
  have room := input.bound
  have read0 : u.mem.readSize .q (u.regs.rbp) = BitVec.ofNat 64 r.size := by
    rw [addr]
    have same := partWord g h.broad (d := off+0) (by omega)
    rw [← Send.plus_add] at same
    simp at same ⊢
    exact same.trans (Option.some.inj mem.size)
  have read8 : u.mem.readSize .q (u.regs.rbp+8) = r.body.kind := by
    rw [addr]
    have same := partWord g h.broad (d := off+8) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.readSize .q (plus p.list off+8) = _
    exact same.trans (Option.some.inj mem.kind)
  have pos := h.pc
  have addrS := addr
  simp [plus] at addrS
  let t1 := op4989ed u
  have pc0 : u.rip = plus p.entry 36 := pos
  have ev0 : observe u ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ = ⟨plus p.entry 36,3,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op49036d00 t1
  have pc1 : t1.rip = plus p.entry 39 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r13}), 4⟩ = ⟨plus p.entry 39,4,Operand.data .send .windowsX86 p (.part off 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS,t1,op4989ed]
  let t3 := op49837d0801 t2
  have pc2 : t2.rip = plus p.entry 43 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .cmp .q (.mem {base := some .r13, disp := 8}) (.imm 1), 5⟩ = ⟨plus p.entry 43,5,Operand.data .send .windowsX86 p (.part (off+8) 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS,t1,op4989ed,t2,op49036d00]
  have loc : t3.rip = plus p.entry 48 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 36 3 .none,cpu .send .windowsX86 p 39 4 (.part off 8),cpu .send .windowsX86 p 43 5 (.part (off+8) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 36 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4989ed_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 39 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r13}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op49036d00_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 43 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .r13, disp := 8}) (.imm 1), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op49837d0801_eq t2 h.live]
    exact .nil _
  have adv : t3.regs.rbp = plus p.list (off+r.size) := by
    change u.regs.rbp + u.mem.readSize .q (u.regs.rbp) = _
    rw [read0,addr,Send.plus_add]
  cases body : r.body with
  | other k =>
    have test : Cc.ne.eval t3.flags = true := by
      change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+8)) (1) u.flags) = true
      rw [testNE,read8,body]
      have neq := ok.2.2
      rw [body] at neq
      exact decide_eq_true neq
    let jump : Cpu := {t3 with rip := plus p.entry 31}
    have moved : op75ed t3 = jump := by
      unfold op75ed
      rw [test,loc]
      have valid : canonical (plus p.entry 31) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
          (by change _ ≤ (image .send .windowsX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 48+2+(-19) = plus p.entry 31 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
    have edge : Segment (engine .windows p) p.ret t3 [cpu .send .windowsX86 p 48 2 .none] jump := by
      have ev : observe t3 ⟨.jcc .ne (-19), 2⟩ = ⟨plus p.entry 48,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad 48 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ne (-19), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op75ed_eq t3 h.live,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩⟩
  | send d =>
    have test : Cc.ne.eval t3.flags = false := by
      change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+8)) (1) u.flags) = false
      rw [testNE,read8,body]
      rfl
    let jump : Cpu := {t3 with rip := plus p.entry 50}
    have moved : op75ed t3 = jump := by
      unfold op75ed
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .windows p) p.ret t3 [cpu .send .windowsX86 p 48 2 .none] jump := by
      have ev : observe t3 ⟨.jcc .ne (-19), 2⟩ = ⟨plus p.entry 48,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t3) e h.broad 48 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ne (-19), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op75ed_eq t3 h.live,moved]
      exact .nil _
    exact ⟨jump,pre.append (run.append edge),⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,adv,h.limit,nextAligned⟩,addr,h.aligned⟩⟩

theorem socket_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (off next : Nat) (d : Packet) (u : Cpu) (h : Picked .windows p s w off next 50 u)
    (size : off+64+d.payload.length ≤ next) (fits : next ≤ Send.stop w)
    (mem : Send.PacketAt ((model .windows).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.socketPlan p off .windowsX86) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => Cursor .windows p s w next t
      | some fd => Found .windows p s w off next d.socket fd t := by
  have addr := h.row
  have base := h.ctx
  have g := e.geometry
  have room := input.bound
  have read16 : u.mem.readSize .q (u.regs.r13+16) = d.socket := by
    rw [addr]
    have same := partWord g h.broad (d := off+16) (by omega)
    rw [← Send.plus_add] at same
    change u.mem.readSize .q (plus p.list off+16) = _
    exact same.trans (Option.some.inj mem.socket)
  have read8 : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [base]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have pos := h.pc
  have addrS := addr
  simp [plus] at addrS
  have baseS := base
  simp [plus] at baseS
  let t1 := op498b4510 u
  have pc0 : u.rip = plus p.entry 50 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .send .windowsX86 p (.part (off+16) 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,addrS]
  let t2 := op483b4308 t1
  have pc1 : t1.rip = plus p.entry 54 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 54,4,Operand.data .send .windowsX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,pos,baseS,t1,op498b4510]
  have loc : t2.rip = plus p.entry 58 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 50 4 (.part (off+16) 8),cpu .send .windowsX86 p 54 4 (.buffer .read 8 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498b4510_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 54 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op483b4308_eq t1 h.live]
    exact .nil _
  cases hit : w.sockets[d.socket.toNat]? with
  | none =>
    have test : Cc.ae.eval t2.flags = true := by
      change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.r13+16)) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = true
      rw [testAE,read16,read8]
      have hno := List.getElem?_eq_none_iff.mp hit
      apply decide_eq_true
      exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge hno ((input.present d).mp lt))
    let jump : Cpu := {t2 with rip := plus p.entry 31}
    have moved : op73e3 t2 = jump := by
      unfold op73e3
      rw [test,loc]
      have valid : canonical (plus p.entry 31) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
          (by change _ ≤ (image .send .windowsX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 58+2+(-29) = plus p.entry 31 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
    have edge : Segment (engine .windows p) p.ret t2 [cpu .send .windowsX86 p 58 2 .none] jump := by
      have ev : observe t2 ⟨.jcc .ae (-29), 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t2) e h.broad 58 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae (-29), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op73e3_eq t2 h.live,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩
  | some fd =>
    have test : Cc.ae.eval t2.flags = false := by
      change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.r13+16)) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = false
      rw [testAE,read16,read8]
      apply decide_eq_false
      exact Nat.not_le_of_lt ((input.present d).mpr (List.getElem?_eq_some_iff.mp hit).choose)
    let jump : Cpu := {t2 with rip := plus p.entry 60}
    have moved : op73e3 t2 = jump := by
      unfold op73e3
      rw [test,loc]
      simp [jump,plus,BitVec.add_assoc]
    have edge : Segment (engine .windows p) p.ret t2 [cpu .send .windowsX86 p 58 2 .none] jump := by
      have ev : observe t2 ⟨.jcc .ae (-29), 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,loc]
      refine congrStep (bodyStep (t := t2) e h.broad 58 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae (-29), 2⟩ (by rfl) loc h.live ?_) ev
      rw [op73e3_eq t2 h.live,moved]
      exact .nil _
    exact ⟨jump,run.append edge,⟨⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩,addr,h.startAligned⟩,read16⟩⟩

end Quic.ShellUDP.X86_64.SendProof
