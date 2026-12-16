import Proofs.QuicDropSpaceRecordsARM64Tidy

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

open Quic.RingTidy.ARM64 (referenceMemory referenceHead referenceCount slotLive)

theorem Last.output (h : Last c s) :
    Context c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) 12 (referenceMemory s) := by
  obtain ⟨cap,hd,num⟩ := h.dimensions
  obtain ⟨hb,nb⟩ := c.valid.nextBounds h.positive (slotLive s)
  have room := c.valid.room
  have ptr (j : Nat) : conn c.a.b c.a.q + w j = offset c.a.b.state (c.a.q.connection+j) :=
    Registered.add _ _ _
  have p1 : conn c.a.b c.a.q+2200+8 = offset c.a.b.state (c.a.q.connection+2208) := by
    rw [BitVec.add_assoc];exact ptr 2208
  have p2 : conn c.a.b c.a.q+2200+16 = offset c.a.b.state (c.a.q.connection+2216) := by
    rw [BitVec.add_assoc];exact ptr 2216
  rw [tidyFrom _ h.surviving h.positive,referenceMemory,referenceHead,referenceCount,cap,hd,num,
    h.metaPtr,p1,p2]
  exact (h.live.mem.store (by decide) (i := c.a.q.connection+2208) (by omega) hb).store
    (by decide) (i := c.a.q.connection+2216) (by omega) nb

theorem Last.returned (h : Last c s) :
    ∃ t, Route c.a.b s ((tidyTrace c.a.key).map Event.nested) t ∧
      Live c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) t ∧ t.pc = addr c.a.b.base 55 := by
  obtain ⟨es,t,f,ret,running,_,mem,sp,regs,_,_,_,_,_,pub,env,raw,_⟩ :=
    Quic.RingTidy.ARM64.trace_platform _ s h.entry
  rw [pub] at f
  have route := Route.tidy (b := c.a.b) h.entry h.link f ret
  rw [h.trace] at route
  have fixed : ambient t = ambient s :=
    congrArg (fun a : State => {a with sp := 0,status := .Running}) env
  refine ⟨t,route,⟨?_,sp.trans h.live.sp,running,fixed.trans h.live.fixed,
    ⟨(regs 18 (by decide)).trans h.live.x18.1,
     raw.trans h.live.x18.2⟩⟩,ret.trans h.link⟩
  rw [mem];exact h.output

theorem invokeTidy (h : Config c (complete c.a.data c.a.q c.a.r) s) (pos : 0 < c.a.r.count)
    (pc : s.pc = addr c.a.b.base 51) :
    ∃ t, Route c.a.b s (tidyEvents c.a.key) t ∧
      Live c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) t ∧ t.pc = addr c.a.b.base 55 := by
  let b := c.a.b
  have text := h.mem.permits.image
  have header := h.mem.geometry ((completeRing c.valid.layout c.a.data).trans c.valid.ring)
  let s52 := (set s 0 (conn b c.a.q+2200)).setPC (addr b.base 52)
  have e51 : Route b s [.fetch (addr b.base 51)] s52 := by
    refine tick (n := 51) (s := s) (i := .addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 2200 false) (by decide) text h.running pc
      (by decide +kernel) rfl ?_
    rw [addImm,show s.readReg64 (.gpr 19) = conn b c.a.q from h.x19]
    exact advanceEq (b := b) (n := 51) pc
  have x19 : reg s52 19 = conn b c.a.q := h.x19
  have can : s52.mem.canRead (reg s52 19+2192) 8 = true := by
    rw [x19];exact h.mem.permits.stateRead _ (c.fitsConn (j := 2192) (by decide))
  let s53 := (set s52 1 (w c.a.r.records)).setPC (addr b.base 53)
  have e52 : Route b s52 [.fetch (addr b.base 52),.read (conn b c.a.q+2192) 8] s53 := by
    refine unitStep (n := 52) (s := s52) (i := .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 2192)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s52.pc,.read (reg s52 19+2192) 8] = _;rw [x19];rfl) (by simp [readHere,writeHere]) ?_
    rw [loadAt _ _ _ _ can,x19,show s52.mem = s.mem from rfl,header.records]
    exact advanceEq (b := b) (n := 52) rfl
  let s54 := (set s53 1 (offset b.state c.a.r.records)).setPC (addr b.base 54)
  have e53 : Route b s53 [.fetch (addr b.base 53)] s54 := by
    refine tick (n := 53) (s := s53) (i := .addSubShift .W64 .ADD (.gpr 1) (.gpr 27) (.gpr 1) .LSL 0) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [addRegs,show reg s53 27 = b.state from h.x27]
    exact advanceEq (b := b) (n := 53) rfl

  let u := (set s54 30 (addr b.base 55)).setPC (b.base-80)
  have e54 : Route b s54 [.fetch (addr b.base 54)] u :=
    callStep (s := s54) (n := 54) (by decide) text h.running rfl nestedBLs.2.2 (b.base-80)
      (by simp [b,addr,BitVec.sub_eq_add_neg,BitVec.add_assoc])
  have pre : Last c u := ⟨⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩,pos,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,f,res⟩ := pre.returned
  exact ⟨t,e51.append (e52.append (e53.append (e54.append (f)))),res⟩

end Quic.DropSpaceRecords.ARM64
