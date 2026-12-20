import Proofs.QuicOnClientHelloARM64MatchGateSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

structure SizedAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address)
    (payload xs : Wire) (q : Offers) (mark : Address) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  start : reg s 0 = cur
  count : reg s 9 = BitVec.ofNat 64 payload.length

namespace Sig

def matchSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+1660,4,[]⟩,
   ⟨b.entry+1664,4,[]⟩,
   ⟨b.entry+1668,4,[]⟩,
   ⟨b.entry+1672,4,[]⟩,
   ⟨b.entry+1676,4,[]⟩]

theorem matchSizeScope (e : Loaded l a) : Scoped os.profile a.b (matchSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1660)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1664)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1668)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1672)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1676)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem matchSize (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 1660 cur payload xs q mark 13) :
    ∃ t, Route engine os.profile a.b c ((matchSizeLog a.b).map Observation.step) s t ∧
      SizedAt a t (if 4080 < payload.length then 1972 else 1680) cur payload xs q mark := by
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
  have r0 := at_inst1660 (s := s) e f.frame f.live p0
  let u1 := inst1660 s
  have p1 : u1.pc = a.b.entry + 1664 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1664 (s := u1) e f.frame f.live p1
  have good : ConditionHolds .CC u1.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 21) (~~~reg s 0) true).2 = _
    rw [unsignedBelow,h.loop.cursor,h.start,decide_eq_false ordered]
  rw [inst1664,good,if_neg (by decide)] at r1
  let u2 := {u1 with pc := u1.pc+4}
  have p2 : u2.pc = a.b.entry + 1668 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1668 (s := u2) e f.frame f.live p2
  let u3 := inst1668 u2
  have p3 : u3.pc = a.b.entry + 1672 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1672 (s := u3) e f.frame f.live p3
  let u4 := inst1672 u3
  have p4 : u4.pc = a.b.entry + 1676 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst1676 (s := u4) e f.frame f.live p4
  have path : Path engine os.profile a.b (matchSizeLog a.b) s (inst1676 u4) := by
    exact r0.append (r1.append (r2.append (r3.append (r4))))
  have width : reg u4 9 = BitVec.ofNat 64 payload.length := by
    change reg s 21 - reg s 0 = _
    rw [h.loop.cursor,h.start,dist]
  have flag : ConditionHolds .HI u4.pstate = decide (4080 < payload.length) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u4 9) (~~~4080#64) true).2 = _
    rw [unsignedHi,width,len];rfl
  have run := Route.block (c := c) path (matchSizeScope e)
  rw [inst1676,flag] at run
  by_cases large : 4080 < payload.length
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u4.pc + 296 = a.b.entry + 1972 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u4.pc + 4 = a.b.entry + 1680 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩

end Sig

namespace Alpn

def matchSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+1760,4,[]⟩,
   ⟨b.entry+1764,4,[]⟩,
   ⟨b.entry+1768,4,[]⟩]

theorem matchSizeScope (e : Loaded l a) : Scoped os.profile a.b (matchSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1760)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1764)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1768)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem matchSize (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 1760 cur payload xs q mark 16) :
    ∃ t, Route engine os.profile a.b c ((matchSizeLog a.b).map Observation.step) s t ∧
      SizedAt a t (if 4080 < payload.length then 1972 else 1772) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have dist : endOf cur payload - cur = BitVec.ofNat 64 payload.length := by
    rw [endOf,BitVec.add_comm,BitVec.add_sub_cancel]
  have len : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p0 := f.pc
  have r0 := at_inst1760 (s := s) e f.frame f.live p0
  let u1 := inst1760 s
  have p1 : u1.pc = a.b.entry + 1764 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1764 (s := u1) e f.frame f.live p1
  let u2 := inst1764 u1
  have p2 : u2.pc = a.b.entry + 1768 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1768 (s := u2) e f.frame f.live p2
  have path : Path engine os.profile a.b (matchSizeLog a.b) s (inst1768 u2) := by
    exact r0.append (r1.append (r2))
  have width : reg u2 9 = BitVec.ofNat 64 payload.length := by
    change reg s 21 - reg s 0 = _
    rw [h.loop.cursor,h.start,dist]
  have flag : ConditionHolds .HI u2.pstate = decide (4080 < payload.length) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u2 9) (~~~4080#64) true).2 = _
    rw [unsignedHi,width,len];rfl
  have run := Route.block (c := c) path (matchSizeScope e)
  rw [inst1768,flag] at run
  by_cases large : 4080 < payload.length
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u2.pc + 204 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 1772 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,h.input,h.start,width⟩

end Alpn

end Quic.OnClientHello.ARM64
