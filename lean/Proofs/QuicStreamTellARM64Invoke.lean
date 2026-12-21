import Proofs.QuicStreamTellARM64CallSites

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .openRoom => 112
  | .openAction => 156
  | .openStream => 188
  | .openConn => 204
  | .dataRoom => 280
  | .dataAction => 348
  | .dataStream => 380
  | .moveData => 404
  | .releaseBlock => 468
  | .finRoom => 572
  | .finAction => 616
  | .finStream => 648
  | .resetRoom => 692
  | .resetAction => 736
  | .resetStream => 768
  | .ackRoom => 824
  | .ackAction => 868
  | .ackStream => 900
  | .credit => 936
  | .release => 1052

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
  · have target : a.b.entry + (-49648) = a.b.child (Call.openRoom).kind :=
      Call.relocate .openRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst112 e f live pc
    have addr : s.pc+(-49760) = a.b.child (Call.openRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .openRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst112 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49760) = a.b.child (Call.openAction).kind :=
      Call.relocate .openAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst156 e f live pc
    have addr : s.pc+(-49916) = a.b.child (Call.openAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .openAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst156 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49168) = a.b.child (Call.openStream).kind :=
      Call.relocate .openStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst188 e f live pc
    have addr : s.pc+(-49356) = a.b.child (Call.openStream).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .openStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst188 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49280) = a.b.child (Call.openConn).kind :=
      Call.relocate .openConn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst204 e f live pc
    have addr : s.pc+(-49484) = a.b.child (Call.openConn).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .openConn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst204 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49648) = a.b.child (Call.dataRoom).kind :=
      Call.relocate .dataRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst280 e f live pc
    have addr : s.pc+(-49928) = a.b.child (Call.dataRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst280 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49760) = a.b.child (Call.dataAction).kind :=
      Call.relocate .dataAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst348 e f live pc
    have addr : s.pc+(-50108) = a.b.child (Call.dataAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst348 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49168) = a.b.child (Call.dataStream).kind :=
      Call.relocate .dataStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst380 e f live pc
    have addr : s.pc+(-49548) = a.b.child (Call.dataStream).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst380 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-50880) = a.b.child (Call.moveData).kind :=
      Call.relocate .moveData e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst404 e f live pc
    have addr : s.pc+(-51284) = a.b.child (Call.moveData).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .moveData := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst404 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-50448) = a.b.child (Call.releaseBlock).kind :=
      Call.relocate .releaseBlock e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst468 e f live pc
    have addr : s.pc+(-50916) = a.b.child (Call.releaseBlock).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .releaseBlock := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst468 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49648) = a.b.child (Call.finRoom).kind :=
      Call.relocate .finRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst572 e f live pc
    have addr : s.pc+(-50220) = a.b.child (Call.finRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .finRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst572 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49760) = a.b.child (Call.finAction).kind :=
      Call.relocate .finAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst616 e f live pc
    have addr : s.pc+(-50376) = a.b.child (Call.finAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .finAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst616 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49168) = a.b.child (Call.finStream).kind :=
      Call.relocate .finStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst648 e f live pc
    have addr : s.pc+(-49816) = a.b.child (Call.finStream).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .finStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst648 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49648) = a.b.child (Call.resetRoom).kind :=
      Call.relocate .resetRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst692 e f live pc
    have addr : s.pc+(-50340) = a.b.child (Call.resetRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst692 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49760) = a.b.child (Call.resetAction).kind :=
      Call.relocate .resetAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst736 e f live pc
    have addr : s.pc+(-50496) = a.b.child (Call.resetAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst736 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49168) = a.b.child (Call.resetStream).kind :=
      Call.relocate .resetStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst768 e f live pc
    have addr : s.pc+(-49936) = a.b.child (Call.resetStream).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst768 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49648) = a.b.child (Call.ackRoom).kind :=
      Call.relocate .ackRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst824 e f live pc
    have addr : s.pc+(-50472) = a.b.child (Call.ackRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .ackRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst824 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49760) = a.b.child (Call.ackAction).kind :=
      Call.relocate .ackAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst868 e f live pc
    have addr : s.pc+(-50628) = a.b.child (Call.ackAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .ackAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst868 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-49168) = a.b.child (Call.ackStream).kind :=
      Call.relocate .ackStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst900 e f live pc
    have addr : s.pc+(-50068) = a.b.child (Call.ackStream).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .ackStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst900 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1168) = a.b.child (Call.credit).kind :=
      Call.relocate .credit e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst936 e f live pc
    have addr : s.pc+(232) = a.b.child (Call.credit).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .credit := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst936 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-4256) = a.b.child (Call.release).kind :=
      Call.relocate .release e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1052 e f live pc
    have addr : s.pc+(-5308) = a.b.child (Call.release).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .release := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1052 at path
    rw [addr,ret] at path
    exact path

end Quic.StreamTell.ARM64
