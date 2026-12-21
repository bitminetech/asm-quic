import Proofs.QuicPacketBuildARM64CallSites

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .space => 72
  | .clear => 104
  | .varint => 288
  | .frames => 504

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
  · have target : a.b.entry + (-24976) = a.b.child (Call.space).kind :=
      Call.relocate .space e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst72 e f live pc
    have addr : s.pc+(-25048) = a.b.child (Call.space).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .space := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst72 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-64336) = a.b.child (Call.clear).kind :=
      Call.relocate .clear e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst104 e f live pc
    have addr : s.pc+(-64440) = a.b.child (Call.clear).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .clear := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst104 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-62240) = a.b.child (Call.varint).kind :=
      Call.relocate .varint e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst288 e f live pc
    have addr : s.pc+(-62528) = a.b.child (Call.varint).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .varint := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst288 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (992) = a.b.child (Call.frames).kind :=
      Call.relocate .frames e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst504 e f live pc
    have addr : s.pc+(488) = a.b.child (Call.frames).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .frames := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst504 at path
    rw [addr,ret] at path
    exact path

end Quic.PacketBuild.ARM64
