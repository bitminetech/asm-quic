import Proofs.QuicConnTellARM64CallSites

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .openRoom => 92
  | .openAction => 136
  | .openConn => 168
  | .copyAddress => 220
  | .copyKey => 248
  | .lookup => 324
  | .visit => 372
  | .failRoom => 432
  | .failAction => 476
  | .closeRoom => 520
  | .closeAction => 564
  | .closeConn => 596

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
  · have target : a.b.entry + (-73296) = a.b.child (Call.openRoom).kind :=
      Call.relocate .openRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst92 e f live pc
    have addr : s.pc+(-73388) = a.b.child (Call.openRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .openRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst92 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-73408) = a.b.child (Call.openAction).kind :=
      Call.relocate .openAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst136 e f live pc
    have addr : s.pc+(-73544) = a.b.child (Call.openAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .openAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst136 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-72928) = a.b.child (Call.openConn).kind :=
      Call.relocate .openConn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst168 e f live pc
    have addr : s.pc+(-73096) = a.b.child (Call.openConn).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .openConn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst168 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-74528) = a.b.child (Call.copyAddress).kind :=
      Call.relocate .copyAddress e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst220 e f live pc
    have addr : s.pc+(-74748) = a.b.child (Call.copyAddress).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .copyAddress := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst220 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-74528) = a.b.child (Call.copyKey).kind :=
      Call.relocate .copyKey e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst248 e f live pc
    have addr : s.pc+(-74776) = a.b.child (Call.copyKey).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .copyKey := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst248 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-72624) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst324 e f live pc
    have addr : s.pc+(-72948) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst324 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-23648) = a.b.child (Call.visit).kind :=
      Call.relocate .visit e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst372 e f live pc
    have addr : s.pc+(-24020) = a.b.child (Call.visit).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .visit := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst372 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-73296) = a.b.child (Call.failRoom).kind :=
      Call.relocate .failRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst432 e f live pc
    have addr : s.pc+(-73728) = a.b.child (Call.failRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .failRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst432 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-73408) = a.b.child (Call.failAction).kind :=
      Call.relocate .failAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst476 e f live pc
    have addr : s.pc+(-73884) = a.b.child (Call.failAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .failAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst476 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-73296) = a.b.child (Call.closeRoom).kind :=
      Call.relocate .closeRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst520 e f live pc
    have addr : s.pc+(-73816) = a.b.child (Call.closeRoom).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .closeRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst520 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-73408) = a.b.child (Call.closeAction).kind :=
      Call.relocate .closeAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst564 e f live pc
    have addr : s.pc+(-73972) = a.b.child (Call.closeAction).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .closeAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst564 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-72928) = a.b.child (Call.closeConn).kind :=
      Call.relocate .closeConn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst596 e f live pc
    have addr : s.pc+(-73524) = a.b.child (Call.closeConn).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .closeConn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst596 at path
    rw [addr,ret] at path
    exact path

end Quic.ConnTell.ARM64
