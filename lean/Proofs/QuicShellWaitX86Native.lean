import Proofs.QuicShellWaitX86Sample



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def Permitted (os : OS) (p : Key) (u : Cpu) (port : Port) :=
  ∀ d ∈ [array os u port,interval os u],
    d.Valid ∧ ∀ v, d.Contains v → canonical v = true

structure TransferOK (os : OS) (p : Key) (w : Resources) (s u t : Cpu) (port : Port) (q : Query) : Prop where
  early : (engine os p).pc t ≠ some p.ret
  gate : (engine os p).step t = some (.native none port)
  call : Calling os p w s t port q
  frame : MemoryFrame (area os p) u.mem t.mem
  params : args os t = args os u
  delay : t.regs.r14 = u.regs.r14


theorem transfer_macos_0 {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (atPC : u.rip = plus p.entry 25) (q : Query)
    (resumePC : Wait.resume .macosX86 q = 30)
    (params : ∀ m, MemoryFrame (area .macos p) u.mem m → Wait.Arguments .macosX86 p .first (args .macos u)
      (m.readSize .q) (fun v => (m.readSize .d v).setWidth 32) q)
    (allowed : Permitted .macos p u .first) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .wait .macosX86 p 25 5 .pushReturn,bridge p ⟨0x10001ea56,[0xff,0x25,0x0c,0x76,0x00,0x00],0x100026068⟩ 0 6 true] t ∧ TransferOK .macos p w s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001ea56,[0xff,0x25,0x0c,0x76,0x00,0x00],0x100026068⟩
  have mem : b ∈ (image .wait (profile .macos)).imports := .head _
  have destEq : plus p.entry 25+5+41480 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014830#64+l.slide)+25+5+41480 = 0x10001ea56#64+l.slide
    bv_omega
  let t1 := ope808a20000 u
  have pc0 : u.rip = plus p.entry 25 := atPC
  have ev0 : observe u ⟨.call (.rel 41480), 5⟩ = ⟨plus p.entry 25,5,Operand.data .wait .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41480 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41480) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .wait (profile .macos) := h.sp
  have scratch : MemoryFrame (area .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .wait (profile .macos)-8) = plus p.entry 30 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30220 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001ea56#64+p.slide+6+30220 = 0x100026068#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30220) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30220)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff250c760000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30220})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .macos p).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .wait .macosX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .macos p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .wait (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .wait (profile .macos)-8) =
        plus p.entry (Wait.resume .macosX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun h => by cases h),allowed,params _ scratch⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.deadline,h.fs,h.gs,h.csr⟩,
    scratch,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 25 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41480), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope808a20000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30220})), 6⟩ decode_ff250c760000 destPC h.live ?_) veneer
  rw [opff250c760000_eq t1 h.live canJump]
  exact .nil _


theorem transfer_macos_1 {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (atPC : u.rip = plus p.entry 138) (q : Query)
    (resumePC : Wait.resume .macosX86 q = 143)
    (params : ∀ m, MemoryFrame (area .macos p) u.mem m → Wait.Arguments .macosX86 p .second (args .macos u)
      (m.readSize .q) (fun v => (m.readSize .d v).setWidth 32) q)
    (allowed : Permitted .macos p u .second) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .wait .macosX86 p 138 5 .pushReturn,bridge p ⟨0x10001ea5c,[0xff,0x25,0x0e,0x76,0x00,0x00],0x100026070⟩ 0 6 true] t ∧ TransferOK .macos p w s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001ea5c,[0xff,0x25,0x0e,0x76,0x00,0x00],0x100026070⟩
  have mem : b ∈ (image .wait (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 138+5+41373 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014830#64+l.slide)+138+5+41373 = 0x10001ea5c#64+l.slide
    bv_omega
  let t1 := ope89da10000 u
  have pc0 : u.rip = plus p.entry 138 := atPC
  have ev0 : observe u ⟨.call (.rel 41373), 5⟩ = ⟨plus p.entry 138,5,Operand.data .wait .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41373 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41373) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .wait (profile .macos) := h.sp
  have scratch : MemoryFrame (area .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .wait (profile .macos)-8) = plus p.entry 143 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30222 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001ea5c#64+p.slide+6+30222 = 0x100026070#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30222) = p.api 1 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 1 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30222)) = true := by
    rw [value];exact (e.slots 1 (by decide)).2
  let t2 := opff250e760000 t1
  have api : t2.rip = p.api 1 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30222})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .macos p).step t2 = some (.native none .second) := by
    have live : t2.ms = none := h.live
    change advance .wait .macosX86 p t2 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff] <;> rfl
  have early : (engine .macos p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t2 .second q := by
    have sp : t2.regs.rsp = p.frame .wait (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .wait (profile .macos)-8) =
        plus p.entry (Wait.resume .macosX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun h => by cases h),allowed,params _ scratch⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.deadline,h.fs,h.gs,h.csr⟩,
    scratch,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 138 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41373), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope89da10000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30222})), 6⟩ decode_ff250e760000 destPC h.live ?_) veneer
  rw [opff250e760000_eq t1 h.live canJump]
  exact .nil _


theorem transfer_windows_1 {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.rip = plus p.entry 138) (q : Query)
    (resumePC : Wait.resume .windowsX86 q = 143)
    (params : ∀ m, MemoryFrame (area .windows p) u.mem m → Wait.Arguments .windowsX86 p .first (args .windows u)
      (m.readSize .q) (fun v => (m.readSize .d v).setWidth 32) q)
    (allowed : Permitted .windows p u .first) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .wait .windowsX86 p 138 5 .pushReturn,bridge p ⟨0x140020680,[0xff,0x25,0x12,0x15,0x00,0x00],0x140021b98⟩ 0 6 true] t ∧ TransferOK .windows p w s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x140020680,[0xff,0x25,0x12,0x15,0x00,0x00],0x140021b98⟩
  have mem : b ∈ (image .wait (profile .windows)).imports := .head _
  have destEq : plus p.entry 138+5+3089 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f9e0#64+l.slide)+138+5+3089 = 0x140020680#64+l.slide
    bv_omega
  let t1 := ope8110c0000 u
  have pc0 : u.rip = plus p.entry 138 := atPC
  have ev0 : observe u ⟨.call (.rel 3089), 5⟩ = ⟨plus p.entry 138,5,Operand.data .wait .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3089 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3089) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .wait (profile .windows) := h.sp
  have scratch : MemoryFrame (area .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .wait (profile .windows)-8) = plus p.entry 143 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5394 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020680#64+p.slide+6+5394 = 0x140021b98#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5394) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5394)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff2512150000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5394})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .windows p).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .wait .windowsX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .windows p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .wait (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .wait (profile .windows)-8) =
        plus p.entry (Wait.resume .windowsX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun _ => by simpa [plus] using g.room 0 32 (by decide) (by decide)),allowed,params _ scratch⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.deadline,h.fs,h.gs,h.csr⟩,
    scratch,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 138 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3089), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8110c0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5394})), 6⟩ decode_ff2512150000 destPC h.live ?_) veneer
  rw [opff2512150000_eq t1 h.live canJump]
  exact .nil _


theorem transfer_windows_2 {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.rip = plus p.entry 151) (q : Query)
    (resumePC : Wait.resume .windowsX86 q = 156)
    (params : ∀ m, MemoryFrame (area .windows p) u.mem m → Wait.Arguments .windowsX86 p .second (args .windows u)
      (m.readSize .q) (fun v => (m.readSize .d v).setWidth 32) q)
    (allowed : Permitted .windows p u .second) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .wait .windowsX86 p 151 5 .pushReturn,bridge p ⟨0x1400205a0,[0xff,0x25,0xc2,0x15,0x00,0x00],0x140021b68⟩ 0 6 true] t ∧ TransferOK .windows p w s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x1400205a0,[0xff,0x25,0xc2,0x15,0x00,0x00],0x140021b68⟩
  have mem : b ∈ (image .wait (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 151+5+2852 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f9e0#64+l.slide)+151+5+2852 = 0x1400205a0#64+l.slide
    bv_omega
  let t1 := ope8240b0000 u
  have pc0 : u.rip = plus p.entry 151 := atPC
  have ev0 : observe u ⟨.call (.rel 2852), 5⟩ = ⟨plus p.entry 151,5,Operand.data .wait .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+2852 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+2852) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .wait (profile .windows) := h.sp
  have scratch : MemoryFrame (area .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .wait (profile .windows)-8) = plus p.entry 156 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5570 = b.slot+p.slide := by
    rw [destPC]
    change 0x1400205a0#64+p.slide+6+5570 = 0x140021b68#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5570) = p.api 1 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 1 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5570)) = true := by
    rw [value];exact (e.slots 1 (by decide)).2
  let t2 := opff25c2150000 t1
  have api : t2.rip = p.api 1 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5570})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .windows p).step t2 = some (.native none .second) := by
    have live : t2.ms = none := h.live
    change advance .wait .windowsX86 p t2 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff] <;> rfl
  have early : (engine .windows p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t2 .second q := by
    have sp : t2.regs.rsp = p.frame .wait (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .wait (profile .windows)-8) =
        plus p.entry (Wait.resume .windowsX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun _ => by simpa [plus] using g.room 0 32 (by decide) (by decide)),allowed,params _ scratch⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.deadline,h.fs,h.gs,h.csr⟩,
    scratch,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 151 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 2852), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8240b0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5570})), 6⟩ decode_ff25c2150000 destPC h.live ?_) veneer
  rw [opff25c2150000_eq t1 h.live canJump]
  exact .nil _


end Quic.ShellTime.X86_64.WaitProof
