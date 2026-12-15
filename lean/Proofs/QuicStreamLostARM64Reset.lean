import Proofs.QuicStreamLostARM64Read
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem bitBranch {data : Bytes} {j yes : Nat} (w : RegWidth) (r : BitVec 5)
    (bit : Nat) (o : Address) (h : At c data j s) (hi : j < words.length)
    (dec : instruction j = .tbz w true (.gpr r) bit o)
    (target : address c.d.b.entry j + o = address c.d.b.entry yes)
    (b : Bool) (test : (reg s r).getLsbD bit = b) :
    let i := if b then yes else j+1
    let t := s.setPC (address c.d.b.entry i)
    Route c s [cpu c.d.key j none] t ∧ At c data i t := by
  refine ⟨tick hi h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change (if (reg s r).getLsbD bit == true then s.setPC (s.pc+o) else s.setPC (s.pc+4)) = _
    rw [test,h.2,nextAddress,target]
    cases b <;> rfl

theorem clear (h : At c c.d.m 11 s) :
    Route c s [cpu c.d.key 11 none] (set s 0 0).advancePC ∧
    At c c.d.m 12 (set s 0 0).advancePC := by
  refine ⟨tick (i := 11) (op := .logicalShift .W64 .ORR (.gpr 0) .xzr .xzr .LSL 0)
    (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · simp [program,Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,
      State.readReg,State.readReg64,set,State.writeReg]
  · change s.pc+4 = _;rw [h.2,nextAddress]

structure Inputs (c : Call os) (s : State) : Prop where
  state : reg s 20 = c.d.b.state
  first : reg s 21 = c.d.q.first
  stop : reg s 22 = c.d.q.stop
  zero : reg s 0 = 0

theorem resetBlock (h : At c c.d.m 7 s) (slot : reg s 0 = c.d.b.state)
    (req : reg s 1 = c.d.b.request) :
    ∃ t, At c c.d.m (if c.d.key.reset then 29 else 13) t ∧ Inputs c t ∧
      reg t 3 = c.d.q.fin ∧ reg t 9 = c.d.s.flags ∧ Route c s (resetEvents c.d.key) t := by
  obtain ⟨p1,h1⟩ := moveAt 20 0 h (by decide) (by decide +kernel) slot rfl
  obtain ⟨p2,h2⟩ := endpoints h1 req
  obtain ⟨p3,h3⟩ := loadAt 3 1 16 h2 (by decide) (by decide +kernel)
    (by change reg s 1 + 16 = _;rw [req];rfl) h2.1.view.fin rfl
  obtain ⟨p4,h4⟩ := loadAt 9 20 48 h3 (by decide) (by decide +kernel) rfl h3.1.view.flagsAt rfl
  obtain ⟨p5,h5⟩ := clear h4
  obtain ⟨p6,h6⟩ := bitBranch (yes := 29) .W32 9 11 68 h5 (by decide)
    (by decide +kernel) (by unfold address;bv_omega) c.d.key.reset rfl
  exact ⟨_,h6,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,p1.cons (p2.cons (p3.cons (p4.cons (p5.cons p6))))⟩

end Quic.StreamLoss.ARM64
