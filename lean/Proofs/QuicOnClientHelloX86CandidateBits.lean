import Proofs.QuicOnClientHelloX86Candidate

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

variable {groupId : Nat}

def x25519GateLog (b : Buffers) : List Event :=
  [⟨b.entry+2405,2,[]⟩,
   ⟨b.entry+2407,2,[]⟩]

theorem x25519GateScope (e : Loaded l a) : Scoped os.profile a.b (x25519GateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2405)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2407)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem x25519Gate (e : Loaded l a) (c : Children Cpu)
    (h : Candidate a s mark payload q 2405 groupId) :
    ∃ t, Route engine os.profile a.b c ((x25519GateLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q (if q.x25519 then 2419 else 2409) groupId := by
  have g := h
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2405 := f.pc
  have r0 := at_inst2405 e f.frame f.live p0
  let u := inst2405 s
  have p1 : u.rip = a.b.entry + 2407 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2407 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (x25519GateLog a.b) s (inst2407 u) := by
    simpa [observe,x25519GateLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = q.x25519 := by
    change Cc.ne.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 32) s.undefBit.1 s.flags) = _
    rw [h.flags,maskByte,mask_x25519]
    cases q.x25519 <;> rfl
  have run := Route.block (c := c) path (x25519GateScope e)
  rw [inst2407,flag] at run
  cases eq : q.x25519
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2409 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 10 = a.b.entry + 2419 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2419) = true :=
      (e.executable _ (e.geometry.site (d := 2419) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩

def p256GateLog (b : Buffers) : List Event :=
  [⟨b.entry+2415,2,[]⟩,
   ⟨b.entry+2417,2,[]⟩]

theorem p256GateScope (e : Loaded l a) : Scoped os.profile a.b (p256GateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2415)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2417)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem p256Gate (e : Loaded l a) (c : Children Cpu)
    (h : Candidate a s mark payload q 2415 groupId) :
    ∃ t, Route engine os.profile a.b c ((p256GateLog a.b).map Observation.step) s t ∧
      Candidate a t mark payload q (if q.p256 then 2419 else 2485) groupId := by
  have g := h
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2415 := f.pc
  have r0 := at_inst2415 e f.frame f.live p0
  let u := inst2415 s
  have p1 : u.rip = a.b.entry + 2417 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2417 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (p256GateLog a.b) s (inst2417 u) := by
    simpa [observe,p256GateLog,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = (!q.p256) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 64) s.undefBit.1 s.flags) = _
    rw [h.flags,maskByte,mask_p256]
    cases q.p256 <;> rfl
  have run := Route.block (c := c) path (p256GateScope e)
  rw [inst2417,flag] at run
  cases eq : q.p256
  · simp only [eq,Bool.not_false,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 66 = a.b.entry + 2485 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2485) = true :=
      (e.executable _ (e.geometry.site (d := 2485) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩
  · simp only [eq,Bool.not_true,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2419 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.data,
      g.conn,g.tls,g.key,g.group,g.length,g.flags,g.params⟩

end Quic.OnClientHello.X86_64
