import Proofs.QuicShellClockX86Output

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model Reply area Ready destination)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 640000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem callWrite (g : Geometry .clock (profile os) p) (foreign : os ≠ .linux)
    (m : Mem) (v : Word) :
    MemoryFrame (area os p) m (m.writeSize .q (p.frame .clock (profile os)-8) v) := by
  apply MemoryFrame.word
  intro j hj
  have stack : (profile os).stack = 8 := by cases os <;> rfl
  refine ⟨foreign,offset_in g.stackValid (g.callSlot stack) hj,?_⟩
  have low := g.low
  have fn := g.frame_nat
  have sub := sub_fit (p.frame .clock (profile os)) (d := 8) (by omega)
  change (p.frame .clock (profile os) - 8).toNat = _ at sub
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega


def Permitted (os : OS) (p : Key) (u : Cpu) (port : Port) :=
  let d := destination os u port
  d.Valid ∧ ∀ v, d.Contains v → canonical v = true

structure TransferOK (os : OS) (p : Key) (s u t : Cpu) (port : Port) (q : Query) : Prop where
  early : (engine os p).pc t ≠ some p.ret
  gate : (engine os p).step t = some (.native none port)
  call : Calling os p s t port q
  frame : MemoryFrame (area os p) u.mem t.mem
  dst : destination os t port = destination os u port


theorem transfer_macos_0 {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 22) (q : Query)
    (resumePC : Clock.resume .macosX86 q = 27)
    (params : Clock.Arguments .macosX86 p .first (args .macos u) q)
    (allowed : Permitted .macos p u .first) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .clock .macosX86 p 22 5 .pushReturn,bridge p ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩ 0 6 true] t ∧ TransferOK .macos p s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩
  have mem : b ∈ (image .clock (profile .macos)).imports := .head _
  have destEq : plus p.entry 22+5+41323 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014910#64+l.slide)+22+5+41323 = 0x10001ea96#64+l.slide
    bv_omega
  let t1 := ope86ba10000 u
  have pc0 : u.rip = plus p.entry 22 := atPC
  have ev0 : observe u ⟨.call (.rel 41323), 5⟩ = ⟨plus p.entry 22,5,Operand.data .clock .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41323 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41323) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .clock (profile .macos) := h.sp
  have scratch : MemoryFrame (area .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .clock (profile .macos)-8) = plus p.entry 27 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30156 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001ea96#64+p.slide+6+30156 = 0x100026068#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30156) = p.api 0 := by
    rw [slotAddr]
    exact e.slotValue (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30156)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff25cc750000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30156})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .macos p).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .clock .macosX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .macos p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .clock (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .clock (profile .macos)-8) =
        plus p.entry (Clock.resume .macosX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun h => by cases h),allowed.1,allowed.2,params⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.fs,h.gs,h.csr⟩,
    scratch,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 22 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41323), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope86ba10000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30156})), 6⟩ decode_ff25cc750000 destPC h.live ?_) veneer
  rw [opff25cc750000_eq t1 h.live canJump]
  exact .nil _


theorem transfer_macos_1 {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 50) (q : Query)
    (resumePC : Clock.resume .macosX86 q = 55)
    (params : Clock.Arguments .macosX86 p .first (args .macos u) q)
    (allowed : Permitted .macos p u .first) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .clock .macosX86 p 50 5 .pushReturn,bridge p ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩ 0 6 true] t ∧ TransferOK .macos p s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩
  have mem : b ∈ (image .clock (profile .macos)).imports := .head _
  have destEq : plus p.entry 50+5+41295 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014910#64+l.slide)+50+5+41295 = 0x10001ea96#64+l.slide
    bv_omega
  let t1 := ope84fa10000 u
  have pc0 : u.rip = plus p.entry 50 := atPC
  have ev0 : observe u ⟨.call (.rel 41295), 5⟩ = ⟨plus p.entry 50,5,Operand.data .clock .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41295 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41295) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .clock (profile .macos) := h.sp
  have scratch : MemoryFrame (area .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .clock (profile .macos)-8) = plus p.entry 55 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30156 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001ea96#64+p.slide+6+30156 = 0x100026068#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30156) = p.api 0 := by
    rw [slotAddr]
    exact e.slotValue (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30156)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff25cc750000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30156})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .macos p).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .clock .macosX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .macos p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .clock (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .clock (profile .macos)-8) =
        plus p.entry (Clock.resume .macosX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun h => by cases h),allowed.1,allowed.2,params⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.fs,h.gs,h.csr⟩,
    scratch,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 50 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41295), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope84fa10000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30156})), 6⟩ decode_ff25cc750000 destPC h.live ?_) veneer
  rw [opff25cc750000_eq t1 h.live canJump]
  exact .nil _


theorem transfer_macos_2 {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 83) (q : Query)
    (resumePC : Clock.resume .macosX86 q = 88)
    (params : Clock.Arguments .macosX86 p .second (args .macos u) q)
    (allowed : Permitted .macos p u .second) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .clock .macosX86 p 83 5 .pushReturn,bridge p ⟨0x10001ea90,[0xff,0x25,0xca,0x75,0x00,0x00],0x100026060⟩ 0 6 true] t ∧ TransferOK .macos p s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001ea90,[0xff,0x25,0xca,0x75,0x00,0x00],0x100026060⟩
  have mem : b ∈ (image .clock (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 83+5+41256 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014910#64+l.slide)+83+5+41256 = 0x10001ea90#64+l.slide
    bv_omega
  let t1 := ope828a10000 u
  have pc0 : u.rip = plus p.entry 83 := atPC
  have ev0 : observe u ⟨.call (.rel 41256), 5⟩ = ⟨plus p.entry 83,5,Operand.data .clock .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41256 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41256) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .clock (profile .macos) := h.sp
  have scratch : MemoryFrame (area .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .clock (profile .macos)-8) = plus p.entry 88 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30154 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001ea90#64+p.slide+6+30154 = 0x100026060#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30154) = p.api 1 := by
    rw [slotAddr]
    exact e.slotValue (t := t1) bridgeFrame 1 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30154)) = true := by
    rw [value];exact (e.slots 1 (by decide)).2
  let t2 := opff25ca750000 t1
  have api : t2.rip = p.api 1 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30154})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .macos p).step t2 = some (.native none .second) := by
    have live : t2.ms = none := h.live
    change advance .clock .macosX86 p t2 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff] <;> rfl
  have early : (engine .macos p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t2 .second q := by
    have sp : t2.regs.rsp = p.frame .clock (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .clock (profile .macos)-8) =
        plus p.entry (Clock.resume .macosX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun h => by cases h),allowed.1,allowed.2,params⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.fs,h.gs,h.csr⟩,
    scratch,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 83 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41256), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope828a10000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30154})), 6⟩ decode_ff25ca750000 destPC h.live ?_) veneer
  rw [opff25ca750000_eq t1 h.live canJump]
  exact .nil _


theorem transfer_windows_1 {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.rip = plus p.entry 30) (q : Query)
    (resumePC : Clock.resume .windowsX86 q = 35)
    (params : Clock.Arguments .windowsX86 p .first (args .windows u) q)
    (allowed : Permitted .windows p u .first) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .clock .windowsX86 p 30 5 .pushReturn,bridge p ⟨0x1400206d0,[0xff,0x25,0x72,0x14,0x00,0x00],0x140021b48⟩ 0 6 true] t ∧ TransferOK .windows p s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x1400206d0,[0xff,0x25,0x72,0x14,0x00,0x00],0x140021b48⟩
  have mem : b ∈ (image .clock (profile .windows)).imports := .head _
  have destEq : plus p.entry 30+5+3037 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001fad0#64+l.slide)+30+5+3037 = 0x1400206d0#64+l.slide
    bv_omega
  let t1 := ope8dd0b0000 u
  have pc0 : u.rip = plus p.entry 30 := atPC
  have ev0 : observe u ⟨.call (.rel 3037), 5⟩ = ⟨plus p.entry 30,5,Operand.data .clock .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3037 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3037) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .clock (profile .windows) := h.sp
  have scratch : MemoryFrame (area .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .clock (profile .windows)-8) = plus p.entry 35 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5234 = b.slot+p.slide := by
    rw [destPC]
    change 0x1400206d0#64+p.slide+6+5234 = 0x140021b48#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5234) = p.api 0 := by
    rw [slotAddr]
    exact e.slotValue (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5234)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff2572140000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5234})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .windows p).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .clock .windowsX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .windows p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .clock (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .clock (profile .windows)-8) =
        plus p.entry (Clock.resume .windowsX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun _ => by simpa [plus] using g.room 0 32 (by decide) (by decide)),allowed.1,allowed.2,params⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.fs,h.gs,h.csr⟩,
    scratch,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 30 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3037), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8dd0b0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5234})), 6⟩ decode_ff2572140000 destPC h.live ?_) veneer
  rw [opff2572140000_eq t1 h.live canJump]
  exact .nil _


theorem transfer_windows_2 {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.rip = plus p.entry 85) (q : Query)
    (resumePC : Clock.resume .windowsX86 q = 90)
    (params : Clock.Arguments .windowsX86 p .second (args .windows u) q)
    (allowed : Permitted .windows p u .second) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .clock .windowsX86 p 85 5 .pushReturn,bridge p ⟨0x1400206e0,[0xff,0x25,0x0a,0x15,0x00,0x00],0x140021bf0⟩ 0 6 true] t ∧ TransferOK .windows p s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x1400206e0,[0xff,0x25,0x0a,0x15,0x00,0x00],0x140021bf0⟩
  have mem : b ∈ (image .clock (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 85+5+2998 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001fad0#64+l.slide)+85+5+2998 = 0x1400206e0#64+l.slide
    bv_omega
  let t1 := ope8b60b0000 u
  have pc0 : u.rip = plus p.entry 85 := atPC
  have ev0 : observe u ⟨.call (.rel 2998), 5⟩ = ⟨plus p.entry 85,5,Operand.data .clock .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+2998 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+2998) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .clock (profile .windows) := h.sp
  have scratch : MemoryFrame (area .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t1.mem.readSize .q (p.frame .clock (profile .windows)-8) = plus p.entry 90 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5386 = b.slot+p.slide := by
    rw [destPC]
    change 0x1400206e0#64+p.slide+6+5386 = 0x140021bf0#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5386) = p.api 1 := by
    rw [slotAddr]
    exact e.slotValue (t := t1) bridgeFrame 1 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5386)) = true := by
    rw [value];exact (e.slots 1 (by decide)).2
  let t2 := opff250a150000 t1
  have api : t2.rip = p.api 1 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5386})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .windows p).step t2 = some (.native none .second) := by
    have live : t2.ms = none := h.live
    change advance .clock .windowsX86 p t2 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff] <;> rfl
  have early : (engine .windows p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t2 .second q := by
    have sp : t2.regs.rsp = p.frame .clock (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    have back : t2.mem.readSize .q (p.frame .clock (profile .windows)-8) =
        plus p.entry (Clock.resume .windowsX86 q) := by rw [resumePC];exact resume
    exact ⟨h.live,h.df,alignedFrame g,⟨sp,back⟩,(fun _ => by simpa [plus] using g.room 0 32 (by decide) (by decide)),allowed.1,allowed.2,params⟩
  have keep := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ hx => scratchArea g hx))
  refine ⟨t2,?_,⟨early,gate,⟨by decide,ready,bridgeFrame,keep,h.arg,h.fs,h.gs,h.csr⟩,
    scratch,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad 85 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 2998), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8b60b0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5386})), 6⟩ decode_ff250a150000 destPC h.live ?_) veneer
  rw [opff250a150000_eq t1 h.live canJump]
  exact .nil _


end Quic.ShellTime.X86_64
