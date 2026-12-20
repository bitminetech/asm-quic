import Proofs.QuicStreamOutARM64CallSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .lookup => 96
  | .resetGate => 164
  | .resetID => 204
  | .resetCode => 252
  | .resetFinal => 300
  | .resetRecord => 364
  | .resetMark => 372
  | .stopGate => 428
  | .stopID => 468
  | .stopCode => 516
  | .stopRecord => 580
  | .stopMark => 588
  | .creditGate => 652
  | .creditID => 692
  | .creditValue => 740
  | .creditRecord => 792
  | .creditMark => 800
  | .remove => 904
  | .data => 1132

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
  · have target : a.b.entry + (-66624) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst96 e f live pc
    have addr : s.pc+(-66720) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst96 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-3408) = a.b.child (Call.resetGate).kind :=
      Call.relocate .resetGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst164 e f live pc
    have addr : s.pc+(-3572) = a.b.child (Call.resetGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst164 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-66400) = a.b.child (Call.resetID).kind :=
      Call.relocate .resetID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst204 e f live pc
    have addr : s.pc+(-66604) = a.b.child (Call.resetID).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst204 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-66400) = a.b.child (Call.resetCode).kind :=
      Call.relocate .resetCode e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst252 e f live pc
    have addr : s.pc+(-66652) = a.b.child (Call.resetCode).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetCode := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst252 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-66400) = a.b.child (Call.resetFinal).kind :=
      Call.relocate .resetFinal e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst300 e f live pc
    have addr : s.pc+(-66700) = a.b.child (Call.resetFinal).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetFinal := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst300 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1376) = a.b.child (Call.resetRecord).kind :=
      Call.relocate .resetRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst364 e f live pc
    have addr : s.pc+(1012) = a.b.child (Call.resetRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst364 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-3248) = a.b.child (Call.resetMark).kind :=
      Call.relocate .resetMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst372 e f live pc
    have addr : s.pc+(-3620) = a.b.child (Call.resetMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .resetMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst372 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-3408) = a.b.child (Call.stopGate).kind :=
      Call.relocate .stopGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst428 e f live pc
    have addr : s.pc+(-3836) = a.b.child (Call.stopGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .stopGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst428 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-66400) = a.b.child (Call.stopID).kind :=
      Call.relocate .stopID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst468 e f live pc
    have addr : s.pc+(-66868) = a.b.child (Call.stopID).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .stopID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst468 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-66400) = a.b.child (Call.stopCode).kind :=
      Call.relocate .stopCode e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst516 e f live pc
    have addr : s.pc+(-66916) = a.b.child (Call.stopCode).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .stopCode := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst516 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1376) = a.b.child (Call.stopRecord).kind :=
      Call.relocate .stopRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst580 e f live pc
    have addr : s.pc+(796) = a.b.child (Call.stopRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .stopRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst580 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-3248) = a.b.child (Call.stopMark).kind :=
      Call.relocate .stopMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst588 e f live pc
    have addr : s.pc+(-3836) = a.b.child (Call.stopMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .stopMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst588 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-3408) = a.b.child (Call.creditGate).kind :=
      Call.relocate .creditGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst652 e f live pc
    have addr : s.pc+(-4060) = a.b.child (Call.creditGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .creditGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst652 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-66400) = a.b.child (Call.creditID).kind :=
      Call.relocate .creditID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst692 e f live pc
    have addr : s.pc+(-67092) = a.b.child (Call.creditID).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .creditID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst692 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-66400) = a.b.child (Call.creditValue).kind :=
      Call.relocate .creditValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst740 e f live pc
    have addr : s.pc+(-67140) = a.b.child (Call.creditValue).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .creditValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst740 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1376) = a.b.child (Call.creditRecord).kind :=
      Call.relocate .creditRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst792 e f live pc
    have addr : s.pc+(584) = a.b.child (Call.creditRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .creditRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst792 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-3248) = a.b.child (Call.creditMark).kind :=
      Call.relocate .creditMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst800 e f live pc
    have addr : s.pc+(-4048) = a.b.child (Call.creditMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .creditMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst800 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-19344) = a.b.child (Call.remove).kind :=
      Call.relocate .remove e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst904 e f live pc
    have addr : s.pc+(-20248) = a.b.child (Call.remove).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .remove := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst904 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (1440) = a.b.child (Call.data).kind :=
      Call.relocate .data e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1132 e f live pc
    have addr : s.pc+(308) = a.b.child (Call.data).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .data := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1132 at path
    rw [addr,ret] at path
    exact path

end Quic.StreamOut.ARM64
