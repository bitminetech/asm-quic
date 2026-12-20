import Proofs.QuicAppFramesX86CallSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .doneGate => 114
  | .doneRecord => 168
  | .doneMark => 177
  | .responseGate => 235
  | .responseMark => 283
  | .retireGate => 357
  | .retireValue => 404
  | .retireRecord => 471
  | .retireMark => 480
  | .dataGate => 546
  | .dataValue => 593
  | .dataRecord => 656
  | .dataMark => 665
  | .streamsGate => 731
  | .streamsValue => 778
  | .streamsRecord => 841
  | .streamsMark => 850
  | .lookup => 904
  | .stream => 1008

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 5)

theorem resume_eq (e : Loaded l a) (j : Call) :
    resume a.b j = continuation (a.calls (j.index os.profile)) :=
  j.resumed e.incoming.1 e.located e.link (next := callOffset j + 5)
    (by cases os <;> cases j <;> decide +kernel)

def callEvent (p : Profile) (b : Buffers) (j : Call) : Event :=
  ⟨b.entry + BitVec.ofNat 64 (callOffset j),5,[(.write,b.fp p-8,8)]⟩

theorem returnWord (e : Loaded l a) :
    writes os.profile a.b (a.b.fp os.profile-8) 8 := by
  have g := e.geometry
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have n : (a.b.fp os.profile - 8).toNat = (a.b.fp os.profile).toNat - 8 := by
    have h := g.nested_sp
    rw [st] at h
    exact h
  have := g.below
  refine .inr (.inr (.inr (.inr ?_)))
  simp only [Quic.HeapFree.Registered.inside,Buffers.scratch,n,g.stack_nat,g.fp_nat]
  unfold writable depth at *
  rw [st]
  omega

theorem callScope (e : Loaded l a) (j : Call) :
    Scoped os.profile a.b [callEvent os.profile a.b j] := by
  refine Scoped.cons (e.geometry.observed (d := callOffset j) (w := 5)
    (by rw [size os];cases j <;> decide) (by decide)
    (singleAccess (x := (.write,a.b.fp os.profile-8,8)) (returnWord e))) .empty

def invoke (b : Buffers) (j : Call) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (resume b j), rip := b.child j.kind}

theorem invokePath (j : Call) (e : Loaded l a) {s : Cpu}
    (f : Framed a s) (pc : s.rip = a.b.entry + BitVec.ofNat 64 (callOffset j))
    (live : s.ms = none)
    (sp : s.regs.rsp = a.b.fp os.profile) (dest : canonical (a.b.child j.kind) = true) :
    Path engine os.profile a.b [callEvent os.profile a.b j] s (invoke a.b j s) := by
  cases j
  · have target : a.b.entry + (-2448) = a.b.child (Call.doneGate).kind :=
      Call.relocate .doneGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst114 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2567) = a.b.child (Call.doneGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .doneGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst114 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.doneRecord).kind :=
      Call.relocate .doneRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst168 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2429) = a.b.child (Call.doneRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .doneRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst168 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2272) = a.b.child (Call.doneMark).kind :=
      Call.relocate .doneMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst177 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2454) = a.b.child (Call.doneMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .doneMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst177 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2448) = a.b.child (Call.responseGate).kind :=
      Call.relocate .responseGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst235 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2688) = a.b.child (Call.responseGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .responseGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst235 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2272) = a.b.child (Call.responseMark).kind :=
      Call.relocate .responseMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst283 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2560) = a.b.child (Call.responseMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .responseMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst283 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2448) = a.b.child (Call.retireGate).kind :=
      Call.relocate .retireGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst357 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2810) = a.b.child (Call.retireGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .retireGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst357 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-66544) = a.b.child (Call.retireValue).kind :=
      Call.relocate .retireValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst404 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-66953) = a.b.child (Call.retireValue).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .retireValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst404 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.retireRecord).kind :=
      Call.relocate .retireRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst471 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2732) = a.b.child (Call.retireRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .retireRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst471 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2272) = a.b.child (Call.retireMark).kind :=
      Call.relocate .retireMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst480 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2757) = a.b.child (Call.retireMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .retireMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst480 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2448) = a.b.child (Call.dataGate).kind :=
      Call.relocate .dataGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst546 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2999) = a.b.child (Call.dataGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst546 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-66544) = a.b.child (Call.dataValue).kind :=
      Call.relocate .dataValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst593 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-67142) = a.b.child (Call.dataValue).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst593 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.dataRecord).kind :=
      Call.relocate .dataRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst656 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2917) = a.b.child (Call.dataRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst656 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2272) = a.b.child (Call.dataMark).kind :=
      Call.relocate .dataMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst665 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-2942) = a.b.child (Call.dataMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst665 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2448) = a.b.child (Call.streamsGate).kind :=
      Call.relocate .streamsGate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst731 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-3184) = a.b.child (Call.streamsGate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .streamsGate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst731 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-66544) = a.b.child (Call.streamsValue).kind :=
      Call.relocate .streamsValue e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst778 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-67327) = a.b.child (Call.streamsValue).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .streamsValue := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst778 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2256) = a.b.child (Call.streamsRecord).kind :=
      Call.relocate .streamsRecord e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst841 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-3102) = a.b.child (Call.streamsRecord).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .streamsRecord := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst841 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-2272) = a.b.child (Call.streamsMark).kind :=
      Call.relocate .streamsMark e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst850 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-3127) = a.b.child (Call.streamsMark).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .streamsMark := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst850 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-66672) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst904 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-67581) = a.b.child (Call.lookup).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .lookup := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst904 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1136) = a.b.child (Call.stream).kind :=
      Call.relocate .stream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1008 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(123) = a.b.child (Call.stream).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .stream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1008 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path

end Quic.AppFrames.X86_64
