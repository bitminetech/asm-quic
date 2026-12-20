import Proofs.QuicAppFramesARM64CallSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .doneGate => 128
  | .doneRecord => 176
  | .doneMark => 184
  | .responseGate => 240
  | .responseMark => 284
  | .retireGate => 340
  | .retireValue => 380
  | .retireRecord => 432
  | .retireMark => 440
  | .dataGate => 496
  | .dataValue => 536
  | .dataRecord => 592
  | .dataMark => 600
  | .streamsGate => 656
  | .streamsValue => 696
  | .streamsRecord => 752
  | .streamsMark => 760
  | .lookup => 796
  | .stream => 876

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
  · have target : a.b.entry + (-2416) = a.b.child (Call.doneGate).kind :=
      Call.relocate .doneGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst128 e f live pc
    have addr : s.pc+(-2544) = a.b.child (Call.doneGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .doneGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst128 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2224) = a.b.child (Call.doneRecord).kind :=
      Call.relocate .doneRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst176 e f live pc
    have addr : s.pc+(-2400) = a.b.child (Call.doneRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .doneRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst176 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.doneMark).kind :=
      Call.relocate .doneMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst184 e f live pc
    have addr : s.pc+(-2440) = a.b.child (Call.doneMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .doneMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst184 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2416) = a.b.child (Call.responseGate).kind :=
      Call.relocate .responseGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst240 e f live pc
    have addr : s.pc+(-2656) = a.b.child (Call.responseGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .responseGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst240 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.responseMark).kind :=
      Call.relocate .responseMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst284 e f live pc
    have addr : s.pc+(-2540) = a.b.child (Call.responseMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .responseMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst284 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2416) = a.b.child (Call.retireGate).kind :=
      Call.relocate .retireGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst340 e f live pc
    have addr : s.pc+(-2756) = a.b.child (Call.retireGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .retireGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst340 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-65408) = a.b.child (Call.retireValue).kind :=
      Call.relocate .retireValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst380 e f live pc
    have addr : s.pc+(-65788) = a.b.child (Call.retireValue).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .retireValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst380 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2224) = a.b.child (Call.retireRecord).kind :=
      Call.relocate .retireRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst432 e f live pc
    have addr : s.pc+(-2656) = a.b.child (Call.retireRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .retireRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst432 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.retireMark).kind :=
      Call.relocate .retireMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst440 e f live pc
    have addr : s.pc+(-2696) = a.b.child (Call.retireMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .retireMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst440 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2416) = a.b.child (Call.dataGate).kind :=
      Call.relocate .dataGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst496 e f live pc
    have addr : s.pc+(-2912) = a.b.child (Call.dataGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst496 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-65408) = a.b.child (Call.dataValue).kind :=
      Call.relocate .dataValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst536 e f live pc
    have addr : s.pc+(-65944) = a.b.child (Call.dataValue).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst536 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2224) = a.b.child (Call.dataRecord).kind :=
      Call.relocate .dataRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst592 e f live pc
    have addr : s.pc+(-2816) = a.b.child (Call.dataRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst592 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.dataMark).kind :=
      Call.relocate .dataMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst600 e f live pc
    have addr : s.pc+(-2856) = a.b.child (Call.dataMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .dataMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst600 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2416) = a.b.child (Call.streamsGate).kind :=
      Call.relocate .streamsGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst656 e f live pc
    have addr : s.pc+(-3072) = a.b.child (Call.streamsGate).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .streamsGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst656 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-65408) = a.b.child (Call.streamsValue).kind :=
      Call.relocate .streamsValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst696 e f live pc
    have addr : s.pc+(-66104) = a.b.child (Call.streamsValue).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .streamsValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst696 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2224) = a.b.child (Call.streamsRecord).kind :=
      Call.relocate .streamsRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst752 e f live pc
    have addr : s.pc+(-2976) = a.b.child (Call.streamsRecord).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .streamsRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst752 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.streamsMark).kind :=
      Call.relocate .streamsMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst760 e f live pc
    have addr : s.pc+(-3016) = a.b.child (Call.streamsMark).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .streamsMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst760 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (-65664) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst796 e f live pc
    have addr : s.pc+(-66460) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst796 at path
    rw [addr,ret] at path
    exact path
  · have target : a.b.entry + (992) = a.b.child (Call.stream).kind :=
      Call.relocate .stream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst876 e f live pc
    have addr : s.pc+(116) = a.b.child (Call.stream).kind := by
      rw [pc,BitVec.add_assoc];exact target
    have ret : s.pc+4 = resume a.b .stream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst876 at path
    rw [addr,ret] at path
    exact path

end Quic.AppFrames.ARM64
