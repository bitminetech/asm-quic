import Proofs.QuicAppFramesRISCV64CallSites

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def callOffset : Call → Nat
  | .doneGate => 100
  | .doneRecord => 138
  | .doneMark => 146
  | .responseGate => 190
  | .responseMark => 256
  | .retireGate => 296
  | .retireValue => 324
  | .retireRecord => 364
  | .retireMark => 372
  | .dataGate => 414
  | .dataValue => 446
  | .dataRecord => 492
  | .dataMark => 500
  | .streamsGate => 542
  | .streamsValue => 574
  | .streamsRecord => 620
  | .streamsMark => 628
  | .lookup => 658
  | .stream => 722

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 4)

theorem resume_eq (e : Loaded l a) (j : Call) :
    resume a.b j = continuation (a.calls (j.index .linuxRV)) :=
  j.resumed e.incoming.1 e.located e.link (next := callOffset j + 4)
    (by cases j <;> decide +kernel)

def callEvent (b : Buffers) (j : Call) : Event :=
  let pc := address b.entry (callOffset j)
  ⟨pc,fetchWidth pc (callOffset j),[]⟩

theorem callScope (e : Loaded l a) (j : Call) :
    Scoped .linuxRV a.b [callEvent a.b j] := by
  have fw : 0 < fetchWidth (address a.b.entry (callOffset j)) (callOffset j) ∧
      fetchWidth (address a.b.entry (callOffset j)) (callOffset j) ≤ 4 := by
    unfold fetchWidth; split <;> decide
  have bound : callOffset j ≤ 722 := by cases j <;> decide
  refine Scoped.cons (e.geometry.observed (d := callOffset j)
    (by change callOffset j + _ ≤ 774; omega) fw.1 noAccess) .empty

theorem invokePath (j : Call) (e : Loaded l a) (atCall : At (a := a) l s (callOffset j))
    (dest : (a.b.child j.kind).toNat % 4 = 0) :
    let t := callStep l.actualEntry (callOffset j) (a.b.child j.kind) s
    Path engine .linuxRV a.b [callEvent a.b j] s t ∧
      t.regs.get? .PC = some (a.b.child j.kind) ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (resume a.b j) := by
  cases j
  · have target : a.b.entry + (-2160) = a.b.child (Call.doneGate).kind :=
      Call.relocate .doneGate e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst100 s (e.controls _ atCall.frame).2.2) (-2260) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2000) = a.b.child (Call.doneRecord).kind :=
      Call.relocate .doneRecord e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst138 s (e.controls _ atCall.frame).2.2) (-2138) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2016) = a.b.child (Call.doneMark).kind :=
      Call.relocate .doneMark e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst146 s (e.controls _ atCall.frame).2.2) (-2162) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2160) = a.b.child (Call.responseGate).kind :=
      Call.relocate .responseGate e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst190 s (e.controls _ atCall.frame).2.2) (-2350) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2016) = a.b.child (Call.responseMark).kind :=
      Call.relocate .responseMark e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst256 s (e.controls _ atCall.frame).2.2) (-2272) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2160) = a.b.child (Call.retireGate).kind :=
      Call.relocate .retireGate e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst296 s (e.controls _ atCall.frame).2.2) (-2456) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-55280) = a.b.child (Call.retireValue).kind :=
      Call.relocate .retireValue e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst324 s (e.controls _ atCall.frame).2.2) (-55604) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2000) = a.b.child (Call.retireRecord).kind :=
      Call.relocate .retireRecord e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst364 s (e.controls _ atCall.frame).2.2) (-2364) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2016) = a.b.child (Call.retireMark).kind :=
      Call.relocate .retireMark e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst372 s (e.controls _ atCall.frame).2.2) (-2388) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2160) = a.b.child (Call.dataGate).kind :=
      Call.relocate .dataGate e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst414 s (e.controls _ atCall.frame).2.2) (-2574) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-55280) = a.b.child (Call.dataValue).kind :=
      Call.relocate .dataValue e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst446 s (e.controls _ atCall.frame).2.2) (-55726) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2000) = a.b.child (Call.dataRecord).kind :=
      Call.relocate .dataRecord e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst492 s (e.controls _ atCall.frame).2.2) (-2492) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2016) = a.b.child (Call.dataMark).kind :=
      Call.relocate .dataMark e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst500 s (e.controls _ atCall.frame).2.2) (-2516) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2160) = a.b.child (Call.streamsGate).kind :=
      Call.relocate .streamsGate e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst542 s (e.controls _ atCall.frame).2.2) (-2702) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-55280) = a.b.child (Call.streamsValue).kind :=
      Call.relocate .streamsValue e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst574 s (e.controls _ atCall.frame).2.2) (-55854) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2000) = a.b.child (Call.streamsRecord).kind :=
      Call.relocate .streamsRecord e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst620 s (e.controls _ atCall.frame).2.2) (-2620) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-2016) = a.b.child (Call.streamsMark).kind :=
      Call.relocate .streamsMark e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst628 s (e.controls _ atCall.frame).2.2) (-2644) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-55392) = a.b.child (Call.lookup).kind :=
      Call.relocate .lookup e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst658 s (e.controls _ atCall.frame).2.2) (-56050) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (944) = a.b.child (Call.stream).kind :=
      Call.relocate .stream e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst722 s (e.controls _ atCall.frame).2.2) (222) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path

end Quic.AppFrames.RISCV64
