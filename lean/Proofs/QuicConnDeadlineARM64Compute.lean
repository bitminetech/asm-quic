import Proofs.QuicConnDeadlineARM64Branch
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)


open Quic.ConnFindODCID.ARM64 (load64)
open Quic.StreamDropRx.ARM64 (spAligned_of_mod)
open Quic.HeapAlloc.ARM64 (addCarry)
set_option linter.unusedSimpArgs false

theorem productStep (s : State) (base x : Address)
    (a : s.readReg64 (.gpr 10) = x) (b : s.readReg64 (.gpr 11) = 1000) :
    (program base).evalInst (.dataProc3 .W64 .MADD (.gpr 10) (.gpr 10) (.gpr 11) .xzr) s =
      set s 10 (x * 1000) := by
  change set s 10 (s.readReg64 .xzr + s.readReg64 (.gpr 10) * s.readReg64 (.gpr 11)) = _
  rw [a,b,show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add]

theorem sumStep (s : State) (base x y : Address)
    (a : s.readReg64 (.gpr 10) = x) (b : s.readReg64 (.gpr 11) = y) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 10) (.gpr 11) .LSL 0) s =
      set s 0 (y+x) := by
  simp [Program.evalInst,execInstWithSvc,execAddSubShift,evalAddSub,shiftVal,shift64,
    State.readReg,State.writeReg,addCarry,set]
  change set s 0 (s.readReg64 (.gpr 10) + s.readReg64 (.gpr 11)) = set s 0 (y+x)
  rw [a,b,BitVec.add_comm]

theorem compute {prior : Address} (k : Flow c s (c.d.entry+140) prior) :
    ∃ t, Route c s ((block c.d.toArgs 7).take 6) t ∧ Flow c t (c.d.entry+164) prior ∧
      t.mem.read64 (c.d.base+48) = c.d.t.handshake := by
  let a := set s 10 c.d.t.handshakeMs
  let b := set a 11 1000
  let d := set b 10 (c.d.t.handshakeMs * 1000)
  let e := set d 11 c.d.t.start
  let f := set e 0 c.d.t.handshake
  let t := (f.setMem (spill c s.mem 48 c.d.t.handshake)).advancePC
  have pa : a.pc = c.d.entry+144 := by change s.pc+4 = _;rw [k.pc,BitVec.add_assoc];rfl
  have pb : b.pc = c.d.entry+148 := by change a.pc+4 = _;rw [pa,BitVec.add_assoc];rfl
  have pd : d.pc = c.d.entry+152 := by change b.pc+4 = _;rw [pb,BitVec.add_assoc];rfl
  have pe : e.pc = c.d.entry+156 := by change d.pc+4 = _;rw [pd,BitVec.add_assoc];rfl
  have pf : f.pc = c.d.entry+160 := by change e.pc+4 = _;rw [pe,BitVec.add_assoc];rfl
  have pt : t.pc = c.d.entry+164 := by change f.pc+4 = _;rw [pf,BitVec.add_assoc];rfl
  have x : Route c s [(c.d.entry+140,some (c.d.node+104,8),none)] a := by
    have read : s.mem.read64 (c.d.node+104) = c.d.t.handshakeMs :=
      congrArg Timers.handshakeMs (timers k).symm
    have reg20 : s.readReg64 (.gpr 20) = c.d.node := k.node
    have fit : inside c.d.header (c.d.node+104) 8 :=
      (portion c.loans.node (i := 104) (n := 8) (by change 104+8 ≤ 216;decide)).2
    have allow : s.mem.canRead (s.readReg64 (.gpr 20)+104) 8 = true := by
      rw [reg20];exact k.mem.readable _ _ (c.read _ _ (.inl (.inr (.inl fit))))
    refine tick (i := 35) (op := .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 104))
      (by decide) k.pc k.live k.mem (by decide +kernel) ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,k.pc];exact reg20
    · refine (load64 _ _ 10 20 104 allow).trans ?_
      change set s 10 (s.mem.read64 (s.readReg64 (.gpr 20)+104)) = _;rw [reg20,read]
    · intro a n eq;cases eq;exact .inr (.inl fit)
  have y : Route c a [(c.d.entry+144,none,none)] b :=
    quiet (i := 36) (op := .moveWide .W64 .MOVZ (.gpr 11) 1000 0)
      (by decide) pa k.live k.mem (by decide +kernel) rfl rfl
  have z : Route c b [(c.d.entry+148,none,none)] d :=
    quiet (i := 37) (op := .dataProc3 .W64 .MADD (.gpr 10) (.gpr 10) (.gpr 11) .xzr)
      (by decide) pb k.live k.mem (by decide +kernel) rfl (productStep b _ _ rfl rfl)
  have w : Route c d [(c.d.entry+152,some (c.d.conn+2328,8),none)] e := by
    have read : d.mem.read64 (c.d.conn+2328) = c.d.t.start :=
      congrArg Timers.start (timers k).symm
    have reg19 : d.readReg64 (.gpr 19) = c.d.conn := k.conn
    have fit : inside c.d.connection (c.d.conn+2328) 8 :=
      (portion c.loans.conn (i := 2328) (n := 8) (by change 2328+8 ≤ 2520;decide)).2
    have allow : d.mem.canRead (d.readReg64 (.gpr 19)+2328) 8 = true := by
      rw [reg19];exact k.mem.readable _ _ (c.read _ _ (.inl (.inl fit)))
    refine tick (i := 38) (op := .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 2328))
      (by decide) pd k.live k.mem (by decide +kernel) ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,pd];exact reg19
    · refine (load64 _ _ 11 19 2328 allow).trans ?_
      change set d 11 (d.mem.read64 (d.readReg64 (.gpr 19)+2328)) = _;rw [reg19,read]
    · intro a n eq;cases eq;exact .inl fit
  have m : Route c e [(c.d.entry+156,none,none)] f :=
    quiet (i := 39) (op := .addSubShift .W64 .ADD (.gpr 0) (.gpr 10) (.gpr 11) .LSL 0)
      (by decide) pe k.live k.mem (by decide +kernel) rfl
      (sumStep e _ (c.d.t.handshakeMs * 1000) c.d.t.start rfl rfl)
  have n : Route c f [(c.d.entry+160,none,some (c.d.base+48,8))] t := by
    have sp : f.sp = c.d.base := k.sp
    have al : f.spAligned = true := spAligned_of_mod _ (by rw [sp];exact stackAligned c)
    have can : f.mem.canWrite (c.d.base+48#64) 8 = true := grant c k.mem 48 (by decide)
    have word : f.readReg64 (.gpr 0#5) = c.d.t.handshake := rfl
    refine tick (i := 40) (op := .str .X64 (.gpr 0) (.Offset .sp 48))
      (by decide) pf k.live k.mem (by decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_
    · simp [observe,pf,State.readReg64,sp]
    · change _ = (f.setMem (f.mem.write64 (c.d.base+48) c.d.t.handshake)).advancePC
      simp [Program.evalInst,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,
        checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,al,can,word,
        show f.readReg64 .sp = c.d.base from sp]
    · intro a n eq;cases eq;exact localFit c (i := 48) (by decide)
  have same (j) (hj : j+8 ≤ 48) :=
    peekOther c s.mem c.d.t.handshake 48 j (by decide) (by omega) (.inr hj)
  refine ⟨t,.cons x (.cons y (.cons z (.cons w (.cons m n)))),
    ⟨⟨k.mem.trans (spillFrame c _ _ 48 (by decide)),k.live,k.conn,k.node,k.wake,k.vector,k.saved18,
      ?_,(same 0 (by decide)).trans k.saved29,(same 8 (by decide)).trans k.saved30,
      (same 16 (by decide)).trans k.saved19,(same 24 (by decide)).trans k.saved20,
      (same 32 (by decide)).trans k.saved21,(same 40 (by decide)).trans k.saved22⟩,pt,k.sp,
      (wakeOther c s.mem _ 48 (by decide)).trans k.current⟩,peekSelf c _ _ 48⟩
  intro i hi hn hm
  have a0 : i ≠ 0#5 := by intro h;subst i;contradiction
  have a10 : i ≠ 10#5 := by intro h;subst i;contradiction
  have a11 : i ≠ 11#5 := by intro h;subst i;contradiction
  simp [t,f,e,d,b,a,State.setMem,State.advancePC,set,State.writeReg64,RegFile.read,RegFile.write,a0,a10,a11]
  exact k.high i hi hn hm

end Quic.ConnDeadline.ARM64
