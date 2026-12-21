import Proofs.QuicFrameAckDecoderRegions
import Proofs.QuicFrameAckARM64CallSites

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .header => 80
  | .choose => 116
  | .first => 256
  | .extra => 404
  | .ecn => 532
  | .recover => 580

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
  · have target : a.b.entry + (-272) = a.b.child (Call.header).kind :=
      Call.relocate .header e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst80 e f live pc
    have addr : s.pc+(-352) = a.b.child (Call.header).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .header := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst80 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-20416) = a.b.child (Call.choose).kind :=
      Call.relocate .choose e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst116 e f live pc
    have addr : s.pc+(-20532) = a.b.child (Call.choose).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .choose := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst116 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-57520) = a.b.child (Call.first).kind :=
      Call.relocate .first e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst256 e f live pc
    have addr : s.pc+(-57776) = a.b.child (Call.first).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .first := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst256 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-512) = a.b.child (Call.extra).kind :=
      Call.relocate .extra e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst404 e f live pc
    have addr : s.pc+(-916) = a.b.child (Call.extra).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .extra := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst404 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-272) = a.b.child (Call.ecn).kind :=
      Call.relocate .ecn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst532 e f live pc
    have addr : s.pc+(-804) = a.b.child (Call.ecn).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .ecn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst532 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-16672) = a.b.child (Call.recover).kind :=
      Call.relocate .recover e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst580 e f live pc
    have addr : s.pc+(-17252) = a.b.child (Call.recover).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .recover := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst580 at path
    rw [addr,ret] at path
    exact path

end Quic.FrameAck.ARM64
