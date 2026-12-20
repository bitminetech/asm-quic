import Proofs.QuicFramesOutARM64CallSites

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .pending => 164
  | .ack => 208
  | .closeValue => 376
  | .appSpace => 468
  | .handshakeSpace => 516
  | .cryptoGate => 608
  | .cryptoOffset => 700
  | .cryptoLength => 768
  | .cryptoCopy => 844
  | .cryptoRecord => 940
  | .cryptoMark => 948
  | .application => 1016
  | .pingGate => 1108
  | .pingMark => 1132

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
  · have target : a.b.entry + (1888) = a.b.child (Call.pending).kind :=
      Call.relocate .pending e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst164 e f live pc
    have addr : s.pc+(1724) = a.b.child (Call.pending).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .pending := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst164 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1216) = a.b.child (Call.ack).kind :=
      Call.relocate .ack e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst208 e f live pc
    have addr : s.pc+(1008) = a.b.child (Call.ack).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .ack := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst208 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-63232) = a.b.child (Call.closeValue).kind :=
      Call.relocate .closeValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst376 e f live pc
    have addr : s.pc+(-63608) = a.b.child (Call.closeValue).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .closeValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst376 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-25968) = a.b.child (Call.appSpace).kind :=
      Call.relocate .appSpace e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst468 e f live pc
    have addr : s.pc+(-26436) = a.b.child (Call.appSpace).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .appSpace := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst468 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-25968) = a.b.child (Call.handshakeSpace).kind :=
      Call.relocate .handshakeSpace e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst516 e f live pc
    have addr : s.pc+(-26484) = a.b.child (Call.handshakeSpace).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .handshakeSpace := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst516 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-240) = a.b.child (Call.cryptoGate).kind :=
      Call.relocate .cryptoGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst608 e f live pc
    have addr : s.pc+(-848) = a.b.child (Call.cryptoGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .cryptoGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst608 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-63232) = a.b.child (Call.cryptoOffset).kind :=
      Call.relocate .cryptoOffset e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst700 e f live pc
    have addr : s.pc+(-63932) = a.b.child (Call.cryptoOffset).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .cryptoOffset := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst700 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-63104) = a.b.child (Call.cryptoLength).kind :=
      Call.relocate .cryptoLength e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst768 e f live pc
    have addr : s.pc+(-63872) = a.b.child (Call.cryptoLength).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .cryptoLength := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst768 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-65392) = a.b.child (Call.cryptoCopy).kind :=
      Call.relocate .cryptoCopy e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst844 e f live pc
    have addr : s.pc+(-66236) = a.b.child (Call.cryptoCopy).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .cryptoCopy := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst844 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-48) = a.b.child (Call.cryptoRecord).kind :=
      Call.relocate .cryptoRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst940 e f live pc
    have addr : s.pc+(-988) = a.b.child (Call.cryptoRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .cryptoRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst940 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-80) = a.b.child (Call.cryptoMark).kind :=
      Call.relocate .cryptoMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst948 e f live pc
    have addr : s.pc+(-1028) = a.b.child (Call.cryptoMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .cryptoMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst948 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (2176) = a.b.child (Call.application).kind :=
      Call.relocate .application e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1016 e f live pc
    have addr : s.pc+(1160) = a.b.child (Call.application).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .application := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1016 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-240) = a.b.child (Call.pingGate).kind :=
      Call.relocate .pingGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1108 e f live pc
    have addr : s.pc+(-1348) = a.b.child (Call.pingGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .pingGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1108 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-80) = a.b.child (Call.pingMark).kind :=
      Call.relocate .pingMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1132 e f live pc
    have addr : s.pc+(-1212) = a.b.child (Call.pingMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .pingMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1132 at path
    rw [addr,ret] at path
    exact path
end Quic.FramesOut.ARM64
