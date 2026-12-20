import Proofs.QuicStreamFrameARM64CallSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 8500000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .gate => 96
  | .streamID => 152
  | .streamOffset => 172
  | .dataSize => 264
  | .reader => 304
  | .addRef => 448
  | .elicit => 456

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
  · have target : a.b.entry + (-4848) = a.b.child (Call.gate).kind :=
      Call.relocate .gate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst96 e f live pc
    have addr : s.pc+(-4944) = a.b.child (Call.gate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .gate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst96 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-67840) = a.b.child (Call.streamID).kind :=
      Call.relocate .streamID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst152 e f live pc
    have addr : s.pc+(-67992) = a.b.child (Call.streamID).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .streamID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst152 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-67840) = a.b.child (Call.streamOffset).kind :=
      Call.relocate .streamOffset e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst172 e f live pc
    have addr : s.pc+(-68012) = a.b.child (Call.streamOffset).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .streamOffset := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst172 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-67712) = a.b.child (Call.dataSize).kind :=
      Call.relocate .dataSize e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst264 e f live pc
    have addr : s.pc+(-67976) = a.b.child (Call.dataSize).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataSize := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst264 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (528) = a.b.child (Call.reader).kind :=
      Call.relocate .reader e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst304 e f live pc
    have addr : s.pc+(224) = a.b.child (Call.reader).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .reader := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst304 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-4656) = a.b.child (Call.addRef).kind :=
      Call.relocate .addRef e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst448 e f live pc
    have addr : s.pc+(-5104) = a.b.child (Call.addRef).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .addRef := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst448 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-4688) = a.b.child (Call.elicit).kind :=
      Call.relocate .elicit e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst456 e f live pc
    have addr : s.pc+(-5144) = a.b.child (Call.elicit).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .elicit := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst456 at path
    rw [addr,ret] at path
    exact path

end Quic.StreamFrame.ARM64
