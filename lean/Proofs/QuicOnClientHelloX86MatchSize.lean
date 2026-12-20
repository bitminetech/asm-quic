import Proofs.QuicOnClientHelloX86MatchGateSites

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

structure SizedAt (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address)
    (payload xs : Wire) (q : Offers) (mark : Address) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  start : s.regs.rax = cur
  count : s.regs.rcx = BitVec.ofNat 64 payload.length

namespace Sig

def matchSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+2111,3,[]⟩,
   ⟨b.entry+2114,3,[]⟩,
   ⟨b.entry+2117,6,[]⟩,
   ⟨b.entry+2123,3,[]⟩,
   ⟨b.entry+2126,7,[]⟩,
   ⟨b.entry+2133,6,[]⟩]

theorem matchSizeScope (e : Loaded l a) : Scoped os.profile a.b (matchSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2111)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2114)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2117)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2123)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2126)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2133)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem matchSize (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 2111 cur payload xs q mark 13) :
    ∃ t, Route engine os.profile a.b c ((matchSizeLog a.b).map Observation.step) s t ∧
      SizedAt a t (if 4080 < payload.length then 2464 else 2139) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have dist : endOf cur payload - cur = BitVec.ofNat 64 payload.length := by
    rw [endOf,BitVec.add_comm,BitVec.add_sub_cancel]
  have len : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ordered : ¬ (endOf cur payload).toNat < cur.toNat := by
    rw [h.input.endOf_nat];omega
  have p0 := f.pc
  have r0 := at_inst2111 (s := s) e f.frame f.live p0
  let u1 := inst2111 s
  have p1 : u1.rip = a.b.entry + 2114 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2114 (s := u1) e f.frame f.live p1
  let u2 := inst2114 u1
  have p2 : u2.rip = a.b.entry + 2117 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst2117 (s := u2) e f.frame f.live p2
  have good : Cc.b.eval u2.flags = false := by
    change Cc.b.eval (Flags.sub .q s.regs.r12 s.regs.rax u1.flags) = _
    rw [below,h.loop.cursor,h.start,decide_eq_false ordered]
  rw [inst2117,good,if_neg (by decide)] at r2
  let u3 := {u2 with rip := u2.rip+6}
  have p3 : u3.rip = a.b.entry + 2123 := by
    change u2.rip+6 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst2123 (s := u3) e f.frame f.live p3
  let u4 := inst2123 u3
  have p4 : u4.rip = a.b.entry + 2126 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst2126 (s := u4) e f.frame f.live p4
  let u5 := inst2126 u4
  have p5 : u5.rip = a.b.entry + 2133 := by
    change u4.rip+7 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst2133 (s := u5) e f.frame f.live p5
  have path : Path engine os.profile a.b (matchSizeLog a.b) s (inst2133 u5) := by
    simpa [observe,matchSizeLog,p0,p1,p2,p3,p4,p5] using r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  have width : u5.regs.rcx = BitVec.ofNat 64 payload.length := by
    change s.regs.r12 - s.regs.rax = _
    rw [h.loop.cursor,h.start,dist]
  have flag : Cc.a.eval u5.flags = decide (4080 < payload.length) := by
    change Cc.a.eval (Flags.sub .q u5.regs.rcx 4080 u4.flags) = _
    rw [unsignedHi,width,len];rfl
  have run := Route.block (c := c) path (matchSizeScope e)
  rw [inst2133,flag] at run
  by_cases large : 4080 < payload.length
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u5.rip + 6 + 325 = a.b.entry + 2464 := by
      rw [p5];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u5.rip + 6 = a.b.entry + 2139 := by
      rw [p5];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩

end Sig

namespace Alpn

def matchSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+2202,3,[]⟩,
   ⟨b.entry+2205,3,[]⟩,
   ⟨b.entry+2208,7,[]⟩,
   ⟨b.entry+2215,6,[]⟩]

theorem matchSizeScope (e : Loaded l a) : Scoped os.profile a.b (matchSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2202)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2205)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2215)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem matchSize (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 2202 cur payload xs q mark 16) :
    ∃ t, Route engine os.profile a.b c ((matchSizeLog a.b).map Observation.step) s t ∧
      SizedAt a t (if 4080 < payload.length then 2464 else 2221) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have dist : endOf cur payload - cur = BitVec.ofNat 64 payload.length := by
    rw [endOf,BitVec.add_comm,BitVec.add_sub_cancel]
  have len : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p0 := f.pc
  have r0 := at_inst2202 (s := s) e f.frame f.live p0
  let u1 := inst2202 s
  have p1 : u1.rip = a.b.entry + 2205 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2205 (s := u1) e f.frame f.live p1
  let u2 := inst2205 u1
  have p2 : u2.rip = a.b.entry + 2208 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst2208 (s := u2) e f.frame f.live p2
  let u3 := inst2208 u2
  have p3 : u3.rip = a.b.entry + 2215 := by
    change u2.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst2215 (s := u3) e f.frame f.live p3
  have path : Path engine os.profile a.b (matchSizeLog a.b) s (inst2215 u3) := by
    simpa [observe,matchSizeLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append (r3)))
  have width : u3.regs.rcx = BitVec.ofNat 64 payload.length := by
    change s.regs.r12 - s.regs.rax = _
    rw [h.loop.cursor,h.start,dist]
  have flag : Cc.a.eval u3.flags = decide (4080 < payload.length) := by
    change Cc.a.eval (Flags.sub .q u3.regs.rcx 4080 u2.flags) = _
    rw [unsignedHi,width,len];rfl
  have run := Route.block (c := c) path (matchSizeScope e)
  rw [inst2215,flag] at run
  by_cases large : 4080 < payload.length
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u3.rip + 6 + 243 = a.b.entry + 2464 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 2221 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩

end Alpn

end Quic.OnClientHello.X86_64
