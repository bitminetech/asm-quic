import Proofs.QuicOnClientHelloX86ChoiceSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

structure FlagsAt (a : Invocation os) (s : Cpu)
    (pc : Nat) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s pc q mark
  bits : s.regs.rax = indicators q

def readFlagsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2311,4,[(.read,cell p b 0,8)]⟩]

theorem readFlags (e : Loaded l a) (c : Children Cpu) (g : ScanAt a s 2311 q mark) :
    ∃ t, Route engine os.profile a.b c ((readFlagsLog os.profile a.b).map Observation.step) s t ∧
      FlagsAt a t 2315 q mark := by
  have f := g.exit
  have pc : s.rip = a.b.entry + 2311 := f.pc
  have addr : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have r := at_inst2311 e f.frame f.live pc
  have path : Path engine os.profile a.b (readFlagsLog os.profile a.b) s (inst2311 s) := by
    unfold readFlagsLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,pc] using r
  have scope : Scoped os.profile a.b (readFlagsLog os.profile a.b) := by
    refine Scoped.cons (e.geometry.observed (d := 2311)
      (by rw [size os];decide) (by decide) (singleAccess
        (x := (.read,cell os.profile a.b 0,8)) ?_)) .empty
    exact (show reads os.profile a.b (cell os.profile a.b 0) 8 from
      .inr (.inr (.inl (e.geometry.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
  have next : (inst2311 s).rip = a.b.entry + 2315 := by
    change s.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  refine ⟨_,.block path scope,⟨⟨f.frame,f.live,next,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
    g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,?_⟩
  change s.mem.readSize .q s.regs.rsp = _
  rw [addr,read_word _ _ (e.geometry.frameFit (d := 0) (by cases os <;> decide)),g.flags]

def tls13GateLog (b : Buffers) : List Event :=
  [⟨b.entry+2315,2,[]⟩,
   ⟨b.entry+2317,6,[]⟩]

theorem tls13GateScope (e : Loaded l a) : Scoped os.profile a.b (tls13GateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2315)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2317)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tls13Gate (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2315 q mark) :
    ∃ t, Route engine os.profile a.b c ((tls13GateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.tls13 then 2323 else 2478) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2315 := f.pc
  have r0 := at_inst2315 e f.frame f.live p0
  let u := inst2315 s
  have p1 : u.rip = a.b.entry + 2317 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2317 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tls13GateLog a.b) s (inst2317 u) := by
    simpa [observe,tls13GateLog,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = (!q.tls13) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 1) s.undefBit.1 s.flags) = _
    rw [h.bits,maskByte,mask_tls13]
    cases q.tls13 <;> rfl
  have run := Route.block (c := c) path (tls13GateScope e)
  rw [inst2317,flag] at run
  cases eq : q.tls13
  · simp only [eq,Bool.not_false,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 + 155 = a.b.entry + 2478 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 2478) (by rw [size os];decide))).2
    change canonical (a.b.entry+2478) = true at canon
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩
  · simp only [eq,Bool.not_true,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2323 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩

def cipherGateLog (b : Buffers) : List Event :=
  [⟨b.entry+2323,2,[]⟩,
   ⟨b.entry+2325,6,[]⟩]

theorem cipherGateScope (e : Loaded l a) : Scoped os.profile a.b (cipherGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2323)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2325)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cipherGate (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2323 q mark) :
    ∃ t, Route engine os.profile a.b c ((cipherGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.cipher then 2331 else 2485) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2323 := f.pc
  have r0 := at_inst2323 e f.frame f.live p0
  let u := inst2323 s
  have p1 : u.rip = a.b.entry + 2325 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2325 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (cipherGateLog a.b) s (inst2325 u) := by
    simpa [observe,cipherGateLog,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = (!q.cipher) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 2) s.undefBit.1 s.flags) = _
    rw [h.bits,maskByte,mask_cipher]
    cases q.cipher <;> rfl
  have run := Route.block (c := c) path (cipherGateScope e)
  rw [inst2325,flag] at run
  cases eq : q.cipher
  · simp only [eq,Bool.not_false,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 + 154 = a.b.entry + 2485 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 2485) (by rw [size os];decide))).2
    change canonical (a.b.entry+2485) = true at canon
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩
  · simp only [eq,Bool.not_true,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2331 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩

def signatureGateLog (b : Buffers) : List Event :=
  [⟨b.entry+2331,2,[]⟩,
   ⟨b.entry+2333,6,[]⟩]

theorem signatureGateScope (e : Loaded l a) : Scoped os.profile a.b (signatureGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2331)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2333)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem signatureGate (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2331 q mark) :
    ∃ t, Route engine os.profile a.b c ((signatureGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.signature then 2339 else 2485) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2331 := f.pc
  have r0 := at_inst2331 e f.frame f.live p0
  let u := inst2331 s
  have p1 : u.rip = a.b.entry + 2333 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2333 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (signatureGateLog a.b) s (inst2333 u) := by
    simpa [observe,signatureGateLog,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = (!q.signature) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 4) s.undefBit.1 s.flags) = _
    rw [h.bits,maskByte,mask_signature]
    cases q.signature <;> rfl
  have run := Route.block (c := c) path (signatureGateScope e)
  rw [inst2333,flag] at run
  cases eq : q.signature
  · simp only [eq,Bool.not_false,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 + 146 = a.b.entry + 2485 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 2485) (by rw [size os];decide))).2
    change canonical (a.b.entry+2485) = true at canon
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩
  · simp only [eq,Bool.not_true,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2339 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩

def alpnGateLog (b : Buffers) : List Event :=
  [⟨b.entry+2339,2,[]⟩,
   ⟨b.entry+2341,6,[]⟩]

theorem alpnGateScope (e : Loaded l a) : Scoped os.profile a.b (alpnGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2339)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2341)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnGate (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2339 q mark) :
    ∃ t, Route engine os.profile a.b c ((alpnGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.alpn then 2347 else 2492) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2339 := f.pc
  have r0 := at_inst2339 e f.frame f.live p0
  let u := inst2339 s
  have p1 : u.rip = a.b.entry + 2341 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2341 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (alpnGateLog a.b) s (inst2341 u) := by
    simpa [observe,alpnGateLog,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = (!q.alpn) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 8) s.undefBit.1 s.flags) = _
    rw [h.bits,maskByte,mask_alpn]
    cases q.alpn <;> rfl
  have run := Route.block (c := c) path (alpnGateScope e)
  rw [inst2341,flag] at run
  cases eq : q.alpn
  · simp only [eq,Bool.not_false,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 + 145 = a.b.entry + 2492 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 2492) (by rw [size os];decide))).2
    change canonical (a.b.entry+2492) = true at canon
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩
  · simp only [eq,Bool.not_true,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2347 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩

def paramsGateLog (b : Buffers) : List Event :=
  [⟨b.entry+2347,2,[]⟩,
   ⟨b.entry+2349,6,[]⟩]

theorem paramsGateScope (e : Loaded l a) : Scoped os.profile a.b (paramsGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2347)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2349)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem paramsGate (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2347 q mark) :
    ∃ t, Route engine os.profile a.b c ((paramsGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.params.isSome then 2355 else 2506) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2347 := f.pc
  have r0 := at_inst2347 e f.frame f.live p0
  let u := inst2347 s
  have p1 : u.rip = a.b.entry + 2349 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2349 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (paramsGateLog a.b) s (inst2349 u) := by
    simpa [observe,paramsGateLog,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = (!q.params.isSome) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 16) s.undefBit.1 s.flags) = _
    rw [h.bits,maskByte,mask_params]
    cases q.params.isSome <;> rfl
  have run := Route.block (c := c) path (paramsGateScope e)
  rw [inst2349,flag] at run
  cases eq : q.params.isSome
  · simp only [eq,Bool.not_false,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 + 151 = a.b.entry + 2506 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 2506) (by rw [size os];decide))).2
    change canonical (a.b.entry+2506) = true at canon
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩
  · simp only [eq,Bool.not_true,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2355 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩

def shareGateLog (b : Buffers) : List Event :=
  [⟨b.entry+2355,2,[]⟩,
   ⟨b.entry+2357,2,[]⟩]

theorem shareGateScope (e : Loaded l a) : Scoped os.profile a.b (shareGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2355)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2357)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem shareGate (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2355 q mark) :
    ∃ t, Route engine os.profile a.b c ((shareGateLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if q.share.isSome then 2359 else 2389) q mark := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2355 := f.pc
  have r0 := at_inst2355 e f.frame f.live p0
  let u := inst2355 s
  have p1 : u.rip = a.b.entry + 2357 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2357 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (shareGateLog a.b) s (inst2357 u) := by
    simpa [observe,shareGateLog,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = (!q.share.isSome) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 128) s.undefBit.1 s.flags) = _
    rw [h.bits,maskByte,mask_share]
    cases q.share.isSome <;> rfl
  have run := Route.block (c := c) path (shareGateScope e)
  rw [inst2357,flag] at run
  cases eq : q.share.isSome
  · simp only [eq,Bool.not_false,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 30 = a.b.entry + 2389 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 2389) (by rw [size os];decide))).2
    change canonical (a.b.entry+2389) = true at canon
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩
  · simp only [eq,Bool.not_true,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2359 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩

end Quic.OnClientHello.X86_64
