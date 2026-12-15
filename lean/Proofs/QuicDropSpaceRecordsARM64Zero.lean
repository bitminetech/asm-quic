import Proofs.QuicDropSpaceRecordsARM64Space

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem countBranch (b : Buffers) (s : State) (n : Nat) (small : n < 2^64)
    (pc : s.pc = addr b.base 50) (x : reg s 9 = w n) :
    program.evalInst (.cbz .W64 false (.gpr 9) 20) s =
      s.setPC (addr b.base (if n = 0 then 55 else 51)) := by
  have step : program.evalInst (.cbz .W64 false (.gpr 9) 20) s =
      if reg s 9 = 0 then s.setPC (s.pc+20) else s.advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,reg]
  have eq : w n = 0 ↔ n = 0 := by
    constructor
    · intro h
      have same := congrArg BitVec.toNat h
      rw [wn small] at same;exact same
    · rintro rfl;rfl
  rw [step,x,pc,advanceEq (b := b) pc]
  simp only [eq]
  split <;> simp [addr,BitVec.add_assoc]

theorem zeroOutstanding (h : Config c (progress c.a.data c.a.q c.a.r c.a.r.count) s)
    (pc : s.pc = addr c.a.b.base 46)
    (slot : s.mem.read64 (fp c.a.b+104) = w (spaceOffset c.a.q.space)) :
    ∃ t, Route c.a.b s (zeroEvents c.a.b c.a.q) t ∧ Config c (complete c.a.data c.a.q c.a.r) t ∧
      t.pc = addr c.a.b.base (if c.a.r.count = 0 then 55 else 51) := by
  let b := c.a.b
  have text := h.mem.permits.image
  have ok : s.mem.canRead (s.sp+104) 8 = true := by
    rw [h.sp];exact h.mem.permits.stackRead _ (c.ws (j := 13) (by decide))
  let s47 := (set s 0 (w (spaceOffset c.a.q.space))).setPC (addr b.base 47)
  have e46 : Route b s [.fetch (addr b.base 46),.read (fp b+104) 8] s47 := by
    refine unitStep (n := 46) (s := s) (i := .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) (by decide) text h.running pc
      (by decide +kernel) (by change [Event.fetch s.pc,.read (s.sp+104) 8] = _;rw [pc,h.sp]) (by simp [readHere,writeHere]) ?_
    rw [readStack s h.aligned ok,h.sp,slot]
    exact advanceEq (b := b) (n := 46) pc
  let s48 := (set s47 0 (conn b c.a.q + w (spaceOffset c.a.q.space))).setPC (addr b.base 48)
  have e47 : Route b s47 [.fetch (addr b.base 47)] s48 := by
    refine tick (n := 47) (s := s47) (i := .addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [addRegs,show reg s47 19 = conn b c.a.q from h.x19]
    exact advanceEq (b := b) (n := 47) rfl
  have loc : reg s48 0+488 = offset b.state (spaceOutstanding c.a.q) := by
    change offset b.state c.a.q.connection + w (spaceOffset c.a.q.space) + w 488 = _
    rw [Registered.add,Registered.add];rfl
  have room : spaceOutstanding c.a.q+8 ≤ b.extent := by
    have := c.valid.layout.spaceRoom
    have := c.valid.room
    unfold b;omega
  have write : s48.mem.canWrite (reg s48 0+488) 8 = true := by
    rw [loc];exact h.mem.permits.stateWrite _ (c.fitsRAM room)
  let s49 := (s48.setMem (s48.mem.write64 (offset b.state (spaceOutstanding c.a.q)) 0)).setPC (addr b.base 49)
  have e48 : Route b s48 [.fetch (addr b.base 48),.write (offset b.state (spaceOutstanding c.a.q)) 8] s49 := by
    refine unitStep (n := 48) (s := s48) (i := .str .X64 .xzr (.Offset (.gpr 0) 488)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s48.pc,.write (reg s48 0+488) 8] = _;rw [loc];rfl) (by simp [readHere,writeHere]) ?_
    change (if !(s48.mem.canWrite (reg s48 0+488) 8) then _ else _) = _
    rw [write]
    change (s48.setMem (s48.mem.write64 (reg s48 0+488) 0)).advancePC = _
    rw [loc]
    exact advanceEq (b := b) (n := 48) rfl
  have cleared : Context c (complete c.a.data c.a.q c.a.r) 12 s49.mem :=
    h.mem.store (by decide) room (x := 0) (by decide)
  have header := cleared.geometry ((completeRing c.valid.layout c.a.data).trans c.valid.ring)
  have x : reg s49 19 = conn b c.a.q := h.x19
  have read : s49.mem.canRead (reg s49 19+2216) 8 = true := by
    rw [x];exact cleared.permits.stateRead _ (c.fitsConn (j := 2216) (by decide))
  let s50 := (set s49 9 (w c.a.r.count)).setPC (addr b.base 50)
  have e49 : Route b s49 [.fetch (addr b.base 49),.read (conn b c.a.q+2216) 8] s50 := by
    refine unitStep (n := 49) (s := s49) (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2216)) (by decide) cleared.permits.image h.running rfl
      (by decide +kernel) (by change [Event.fetch s49.pc,.read (reg s49 19+2216) 8] = _;rw [x];rfl) (by simp [readHere,writeHere]) ?_
    rw [loadAt _ _ _ _ read,x,header.count]
    exact advanceEq (b := b) (n := 49) rfl
  have text50 : ImageAt b.base s50.mem body := by
    simp only [s50,State.setPC,set,State.writeReg64];exact cleared.permits.image
  let s51 := s50.setPC (addr b.base (if c.a.r.count = 0 then 55 else 51))
  have e50 : Route b s50 [.fetch (addr b.base 50)] s51 := by
    refine tick (n := 50) (s := s50) (i := .cbz .W64 false (.gpr 9) 20) (by decide) text50 h.running rfl
      (by decide +kernel) rfl ?_
    have go := countBranch b s50 c.a.r.count c.valid.small.2.2 rfl rfl
    exact go

  have last : Context c (complete c.a.data c.a.q c.a.r) 12 s51.mem := by
    simp only [s51,s50,State.setPC,set,State.writeReg64];exact cleared
  exact ⟨s51,e46.append (e47.append (e48.append (e49.append (e50)))),⟨⟨last,h.sp,h.running,h.fixed,h.x18⟩,
    h.x19,h.x20,h.x27⟩,rfl⟩

end Quic.DropSpaceRecords.ARM64
