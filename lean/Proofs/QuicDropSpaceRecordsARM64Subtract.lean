import Proofs.QuicDropSpaceRecordsARM64Flags

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem saturate (s : State) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (word : reg s 10 = w a - w b) (flags : s.pstate = Quic.RecordAt.ARM64.compareFlags (w a) (w b)) :
    program.evalInst (.condSelect .W64 .CSEL (.gpr 10) .xzr (.gpr 10) .CC) s =
      (set s 10 (w (a-b))).advancePC := by
  have op : program.evalInst (.condSelect .W64 .CSEL (.gpr 10) .xzr (.gpr 10) .CC) s =
      (set s 10 (if !s.pstate.c then 0 else reg s 10)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,ConditionHolds,set,reg,
      State.readReg64]
  rw [op,word,flags,Quic.RecordAt.ARM64.compareCarry,← subMask ha hb]
  by_cases cmp : w b ≤ w a
  · have := BitVec.le_def.mp cmp
    rw [decide_eq_true this,if_pos cmp];rfl
  · have ne : ¬(w b).toNat ≤ (w a).toNat := fun le => cmp (BitVec.le_def.mpr le)
    rw [decide_eq_false ne,if_neg cmp];rfl

theorem deduct (h : Next c d i s) (pc : s.pc = addr c.a.b.base 35)
    (row : Nat) (raw : reg s 22 = w row) (bound : row < 2^64) :
    ∃ t, Route c.a.b s (subtract c.a.b c.a.q) t ∧
      Ready c (i+1) (writeWord d (flight c.a.q) (readWord d (flight c.a.q)-packetSize row)) t := by
  let b := c.a.b
  let old := readWord d (flight c.a.q)
  have text := h.mem.permits.image
  have fit := c.fitsConn (j := 2224) (by decide)
  let s36 := (set s 9 (w (packetSize row))).setPC (addr b.base 36)
  have e35 : Route b s [.fetch (addr b.base 35)] s36 := by
    refine tick (n := 35) (s := s) (i := .logicalImm .W64 .AND (.gpr 9) (.gpr 22) 65535) (by decide) text h.running pc
      (by decide +kernel) rfl ?_
    rw [andImm,raw]
    have mask : w row &&& 65535 = w (packetSize row) := sizeMask bound
    rw [mask]
    exact advanceEq (b := b) (n := 35) pc
  have x19 : reg s36 19 = conn b c.a.q := h.x19
  have can : s36.mem.canRead (reg s36 19+2224) 8 = true := by
    rw [x19];exact h.mem.permits.stateRead _ fit
  have read : s.mem.read64 (conn b c.a.q+2224) = w old := h.mem.header (i := 2224) (by decide)
  let s37 := (set s36 10 (w old)).setPC (addr b.base 37)
  have e36 : Route b s36 [.fetch (addr b.base 36),.read (conn b c.a.q+2224) 8] s37 := by
    refine unitStep (n := 36) (s := s36) (i := .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2224)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s36.pc,.read (reg s36 19+2224) 8] = _;rw [x19];rfl) (by simp [readHere,writeHere]) ?_
    rw [loadAt _ _ _ _ can,x19,show s36.mem = s.mem from rfl,read]
    exact advanceEq (b := b) (n := 36) rfl
  let flags := Quic.RecordAt.ARM64.compareFlags (w old) (w (packetSize row))
  let s38 := ((set s37 10 (w old - w (packetSize row))).setPState flags).setPC (addr b.base 38)
  have e37 : Route b s37 [.fetch (addr b.base 37)] s38 := by
    refine tick (n := 37) (s := s37) (i := .addSubShift .W64 .SUBS (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    have st : program.evalInst (.addSubShift .W64 .SUBS (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) s37 =
        ((set s37 10 (w old - w (packetSize row))).setPState flags).advancePC :=
      Quic.RecordAt.ARM64.subExec 0 s37 10 10 9
    rw [st]
    exact advanceEq (b := b) (n := 37) rfl
  let s39 := (set s38 10 (w (old-packetSize row))).setPC (addr b.base 39)
  have e38 : Route b s38 [.fetch (addr b.base 38)] s39 := by
    refine tick (n := 38) (s := s38) (i := .condSelect .W64 .CSEL (.gpr 10) .xzr (.gpr 10) .CC) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [saturate s38 old (packetSize row) (readBound d (flight c.a.q)) (sizeBound _) rfl rfl]
    exact advanceEq (b := b) (n := 38) rfl
  have x : reg s39 19 = conn b c.a.q := h.x19
  have write : s39.mem.canWrite (reg s39 19+2224) 8 = true := by
    rw [x];exact h.mem.permits.stateWrite _ fit
  have loc : conn b c.a.q + 2224 = offset b.state (flight c.a.q) :=
    Registered.add b.state c.a.q.connection 2224
  let s40 := (s39.setMem (s39.mem.write64 (offset b.state (flight c.a.q)) (w (old-packetSize row)))).setPC (addr b.base 40)
  have e39 : Route b s39 [.fetch (addr b.base 39),.write (conn b c.a.q+2224) 8] s40 := by
    refine unitStep (n := 39) (s := s39) (i := .str .X64 (.gpr 10) (.Offset (.gpr 19) 2224)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s39.pc,.write (reg s39 19+2224) 8] = _;rw [x];rfl) (by simp [readHere,writeHere]) ?_
    have st : program.evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 19) 2224)) s39 =
        (s39.setMem (s39.mem.write64 (reg s39 19+2224) (reg s39 10))).advancePC :=
      Quic.RecordAt.ARM64.wordStore 0 s39 10 19 2224 write
    rw [st,x,loc]
    exact advanceEq (b := b) (n := 39) rfl
  have boundOld : old < 2^64 := readBound _ _
  have post : Context c (writeWord d (flight c.a.q) (old-packetSize row)) 12 s40.mem :=
    h.mem.store (by decide) (by have := c.valid.room;unfold flight;omega) (by omega)
  have updated := post.permits.image
  let s41 := s40.setPC (addr b.base 12)
  have e40 : Route b s40 [.fetch (addr b.base 40)] s41 := by
    refine tick (n := 40) (s := s40) (i := .b (-112)) (by decide) updated h.running rfl
      (by decide +kernel) rfl ?_
    change s40.setPC (s40.pc+(-112)) = _
    rw [show s40.pc = addr b.base 40 from rfl]
    rw [show addr b.base 40 + (-112) = addr b.base 12 by simp [addr,BitVec.add_assoc]]

  have last : Context c (writeWord d (flight c.a.q) (old-packetSize row)) 12 s41.mem := by
    simp only [s41,State.setPC];exact post
  exact ⟨s41,e35.append (e36.append (e37.append (e38.append (e39.append (e40))))),⟨⟨⟨last,h.sp,h.running,h.fixed,h.x18⟩,
    h.x19,h.x20,h.x27⟩,rfl,h.idx⟩⟩

end Quic.DropSpaceRecords.ARM64
