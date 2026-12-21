import Proofs.QuicFrameAckSpaceLink
import Proofs.QuicFrameAckRISCV64Position
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64ResultSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def successLog (b : Buffers) : List Event :=
  [⟨address b.entry 472,fetchWidth (address b.entry 472) 472,[]⟩,
   ⟨address b.entry 474,fetchWidth (address b.entry 474) 474,[]⟩]

theorem successScope (e : Loaded l a) : Scoped .linuxRV a.b (successLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 472)
    (by change 472 + _ ≤ 536;have := (fw 472).2;omega) (fw 472).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 474)
    (by change 474 + _ ≤ 536;have := (fw 474).2;omega) (fw 474).1 noAccess) ?_
  exact .empty

theorem returnSuccess {origin : RAMMachine} (e : Loaded l a) (h : AtResult (origin := origin) l a s 472) {next : Address}
    (cur : HasWord s 18 (a.b.packet+next))
    (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((successLog a.b ++ (positionLog a.b ++ (resultLog a.b ++ restoreLog a.b))).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      bytes a t = finishBytes a.b (bytes a s) next 0 := by
  have p0 := h.pc
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (inst472 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 472 s 11 0
  change At (origin := origin) (a := a) l u1 474 at p1
  have high : HasWord u1 11 0 := word_set (validReg _ (by decide)) _
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have pos : HasWord u1 18 (a.b.packet+next) := cur.regKeep (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 472,
    fetchWidth (address l.actualEntry 472) 472,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  obtain ⟨mv1,p2⟩ := one_jal e p1 (dest := 482) (by decide +kernel)
    (inst474 u1 (e.controls _ p1.frame).2.1) 8 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u2 := jumpStep l.actualEntry 474 u1 (address l.actualEntry 482)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 474,
    fetchWidth (address l.actualEntry 474) 474,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have ready : AtResult (origin := origin) l a u2 482 := ⟨p2,(jump_keeps sp (by decide) (by decide)),h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 0)
    (jump_keeps pos (by decide) (by decide)) (jump_keeps high (by decide) (by decide)) c
  have path : Path engine .linuxRV a.b (successLog a.b) s u2 := r0.append (r1)
  rw [List.map_append]
  exact ⟨t,(Route.block path (successScope e)).append tail,abi,status,out⟩

def malformedLog (b : Buffers) : List Event :=
  [⟨address b.entry 476,fetchWidth (address b.entry 476) 476,[]⟩,
   ⟨address b.entry 478,fetchWidth (address b.entry 478) 478,[]⟩]

theorem malformedScope (e : Loaded l a) : Scoped .linuxRV a.b (malformedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 476)
    (by change 476 + _ ≤ 536;have := (fw 476).2;omega) (fw 476).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 478)
    (by change 478 + _ ≤ 536;have := (fw 478).2;omega) (fw 478).1 noAccess) ?_
  exact .empty

theorem returnMalformed (e : Loaded l a) (h : AtResult l a s 476) {next : Address}
    (cur : HasWord s 18 (a.b.packet+next))
    (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((malformedLog a.b ++ (positionLog a.b ++ (resultLog a.b ++ restoreLog a.b))).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      bytes a t = finishBytes a.b (bytes a s) next 7 := by
  have p0 := h.pc
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (inst476 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 7 rfl
  let u1 := regStep l.actualEntry 476 s 11 7
  change At (a := a) l u1 478 at p1
  have high : HasWord u1 11 7 := word_set (validReg _ (by decide)) _
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have pos : HasWord u1 18 (a.b.packet+next) := cur.regKeep (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 476,
    fetchWidth (address l.actualEntry 476) 476,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  obtain ⟨mv1,p2⟩ := one_jal e p1 (dest := 482) (by decide +kernel)
    (inst478 u1 (e.controls _ p1.frame).2.1) 4 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u2 := jumpStep l.actualEntry 478 u1 (address l.actualEntry 482)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 478,
    fetchWidth (address l.actualEntry 478) 478,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have ready : AtResult l a u2 482 := ⟨p2,(jump_keeps sp (by decide) (by decide)),h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 7)
    (jump_keeps pos (by decide) (by decide)) (jump_keeps high (by decide) (by decide)) c
  have path : Path engine .linuxRV a.b (malformedLog a.b) s u2 := r0.append (r1)
  rw [List.map_append]
  exact ⟨t,(Route.block path (malformedScope e)).append tail,abi,status,out⟩

def violationLog (b : Buffers) : List Event :=
  [⟨address b.entry 480,fetchWidth (address b.entry 480) 480,[]⟩]

theorem violationScope (e : Loaded l a) : Scoped .linuxRV a.b (violationLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 480)
    (by change 480 + _ ≤ 536;have := (fw 480).2;omega) (fw 480).1 noAccess) ?_
  exact .empty

theorem returnViolation (e : Loaded l a) (h : AtResult l a s 480) {next : Address}
    (cur : HasWord s 18 (a.b.packet+next))
    (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((violationLog a.b ++ (positionLog a.b ++ (resultLog a.b ++ restoreLog a.b))).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      bytes a t = finishBytes a.b (bytes a s) next 10 := by
  have p0 := h.pc
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (inst480 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 10 rfl
  let u1 := regStep l.actualEntry 480 s 11 10
  change At (a := a) l u1 482 at p1
  have high : HasWord u1 11 10 := word_set (validReg _ (by decide)) _
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have pos : HasWord u1 18 (a.b.packet+next) := cur.regKeep (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 480,
    fetchWidth (address l.actualEntry 480) 480,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have ready : AtResult l a u1 482 := ⟨p1,sp,h.bank⟩
  obtain ⟨t,tail,abi,status,out⟩ := returnPosition e ready (next := next) (err := 10)
    pos high c
  have path : Path engine .linuxRV a.b (violationLog a.b) s u1 := r0
  rw [List.map_append]
  exact ⟨t,(Route.block path (violationScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.RISCV64
