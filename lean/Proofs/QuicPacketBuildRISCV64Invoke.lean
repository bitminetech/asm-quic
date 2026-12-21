import Proofs.QuicPacketBuildRISCV64CallSites

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def callOffset : Call → Nat
  | .space => 52
  | .clear => 72
  | .varint => 244
  | .frames => 462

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
  have bound : callOffset j ≤ 462 := by cases j <;> decide
  refine Scoped.cons (e.geometry.observed (d := callOffset j)
    (by change callOffset j + _ ≤ 520; omega) fw.1 noAccess) .empty

theorem invokePath (j : Call) (e : Loaded l a) (atCall : At (a := a) l s (callOffset j))
    (dest : (a.b.child j.kind).toNat % 4 = 0) :
    let t := callStep l.actualEntry (callOffset j) (a.b.child j.kind) s
    Path engine .linuxRV a.b [callEvent a.b j] s t ∧
      t.regs.get? .PC = some (a.b.child j.kind) ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (resume a.b j) := by
  cases j
  · have target : a.b.entry + (-21184) = a.b.child (Call.space).kind :=
      Call.relocate .space e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst52 s (e.controls _ atCall.frame).2.2) (-21236) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-54224) = a.b.child (Call.clear).kind :=
      Call.relocate .clear e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst72 s (e.controls _ atCall.frame).2.2) (-54296) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-52416) = a.b.child (Call.varint).kind :=
      Call.relocate .varint e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst244 s (e.controls _ atCall.frame).2.2) (-52660) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (896) = a.b.child (Call.frames).kind :=
      Call.relocate .frames e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst462 s (e.controls _ atCall.frame).2.2) (434) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path

end Quic.PacketBuild.RISCV64
