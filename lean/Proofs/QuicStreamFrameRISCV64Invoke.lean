import Proofs.QuicStreamFrameRISCV64CallSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 8500000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def callOffset : Call → Nat
  | .gate => 66
  | .streamID => 116
  | .streamOffset => 130
  | .dataSize => 202
  | .reader => 230
  | .addRef => 352
  | .elicit => 360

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
  have bound : callOffset j ≤ 360 := by cases j <;> decide
  refine Scoped.cons (e.geometry.observed (d := callOffset j)
    (by change callOffset j + _ ≤ 424; omega) fw.1 noAccess) .empty

theorem invokePath {origin : RAMMachine} (j : Call) (e : Loaded l a) (atCall : At (a := a) (origin := origin) l s (callOffset j))
    (dest : (a.b.child j.kind).toNat % 4 = 0) :
    let t := callStep l.actualEntry (callOffset j) (a.b.child j.kind) s
    Path engine .linuxRV a.b [callEvent a.b j] s t ∧
      t.regs.get? .PC = some (a.b.child j.kind) ∧ CallFrame a t origin ∧
      t.regs.get? .x1 = some (resume a.b j) := by
  cases j
  · have target : a.b.entry + (-4432) = a.b.child (Call.gate).kind :=
      Call.relocate .gate e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst66 s (e.controls _ atCall.frame).2.2) (-4498) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-57552) = a.b.child (Call.streamID).kind :=
      Call.relocate .streamID e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst116 s (e.controls _ atCall.frame).2.2) (-57668) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-57552) = a.b.child (Call.streamOffset).kind :=
      Call.relocate .streamOffset e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst130 s (e.controls _ atCall.frame).2.2) (-57682) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-57456) = a.b.child (Call.dataSize).kind :=
      Call.relocate .dataSize e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst202 s (e.controls _ atCall.frame).2.2) (-57658) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (448) = a.b.child (Call.reader).kind :=
      Call.relocate .reader e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst230 s (e.controls _ atCall.frame).2.2) (218) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-4272) = a.b.child (Call.addRef).kind :=
      Call.relocate .addRef e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst352 s (e.controls _ atCall.frame).2.2) (-4624) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-4288) = a.b.child (Call.elicit).kind :=
      Call.relocate .elicit e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst360 s (e.controls _ atCall.frame).2.2) (-4648) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path

end Quic.StreamFrame.RISCV64
