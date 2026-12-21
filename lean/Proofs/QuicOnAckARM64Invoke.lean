import Proofs.QuicOnAckARM64CallSites

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .choose => 88
  | .lookup => 356
  | .retire => 528
  | .sample => 612
  | .detect => 636
  | .rescan => 676
  | .grow => 740
  | .tidy => 760
  | .evidence => 796
  | .timer => 832

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 4)

theorem resume_eq (e : Loaded l a) (j : Call) :
    resume a.b j = continuation (a.calls (j.index os.profile)) :=
  j.resumed e.incoming.1 e.located e.link (next := callOffset j + 4)
    (by cases os <;> cases j <;> decide +kernel)

def callEvent (b : Buffers) (j : Call) : Event :=
  ⟨b.entry + BitVec.ofNat 64 (callOffset j),4,[]⟩

theorem callScope (e : Loaded l a) (j : Call) :
    Scoped os.profile a.b [callEvent a.b j] := by
  refine Scoped.cons (e.geometry.observed (d := callOffset j) (w := 4)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) .empty

def invoke (b : Buffers) (j : Call) (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (resume b j),pc := b.child j.kind}

theorem invokePath (j : Call) (e : Loaded l a) {s : Arm64.State}
    (f : Framed a s) (pc : s.pc = a.b.entry + BitVec.ofNat 64 (callOffset j))
    (live : s.status = .Running) :
    Path engine os.profile a.b [callEvent a.b j] s (invoke a.b j s) := by
  cases j
  · have target : a.b.entry + (-3744) = a.b.child (Call.choose).kind :=
      Call.relocate .choose e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst88 e f live pc
    have addr : s.pc+(-3832) = a.b.child (Call.choose).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .choose := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst88 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-1648) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst356 e f live pc
    have addr : s.pc+(-2004) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst356 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-1248) = a.b.child (Call.retire).kind :=
      Call.relocate .retire e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst528 e f live pc
    have addr : s.pc+(-1776) = a.b.child (Call.retire).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .retire := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst528 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (880) = a.b.child (Call.sample).kind :=
      Call.relocate .sample e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst612 e f live pc
    have addr : s.pc+(268) = a.b.child (Call.sample).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .sample := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst612 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1072) = a.b.child (Call.detect).kind :=
      Call.relocate .detect e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst636 e f live pc
    have addr : s.pc+(436) = a.b.child (Call.detect).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .detect := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst636 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-1648) = a.b.child (Call.rescan).kind :=
      Call.relocate .rescan e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst676 e f live pc
    have addr : s.pc+(-2324) = a.b.child (Call.rescan).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .rescan := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst676 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1696) = a.b.child (Call.grow).kind :=
      Call.relocate .grow e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst740 e f live pc
    have addr : s.pc+(956) = a.b.child (Call.grow).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .grow := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst740 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-1008) = a.b.child (Call.tidy).kind :=
      Call.relocate .tidy e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst760 e f live pc
    have addr : s.pc+(-1768) = a.b.child (Call.tidy).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .tidy := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst760 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-3744) = a.b.child (Call.evidence).kind :=
      Call.relocate .evidence e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst796 e f live pc
    have addr : s.pc+(-4540) = a.b.child (Call.evidence).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .evidence := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst796 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1920) = a.b.child (Call.timer).kind :=
      Call.relocate .timer e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst832 e f live pc
    have addr : s.pc+(1088) = a.b.child (Call.timer).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .timer := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst832 at path
    rw [addr,ret] at path
    exact path
end Quic.OnAck.ARM64
