import Proofs.QuicAppFramesPutSlots

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address} {flags : UInt64}

theorem Installed.writeState (bank : Installed p b m t slots) (g : Geometry p b)
    (hit : inside b.state v 8) (store : u = Quic.StreamFree.Registered.written t v w) :
    Installed p b (Quic.StreamFree.Registered.written m v w) u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x away
    simp only [Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,bank.outside x away]
  · intro d value live
    refine (sameWord g.scratch (bank.aligned d _ live).1 ?_).trans (bank.value d _ live)
    intro x here
    have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat + 8) :=
      fun h => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) x
        (submem hit h) (submem (Geometry.scratchStack p b) here)
    simp only [Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,miss,if_false]

inductive Flagged where
  | done | response | data | streams

def Flagged.control : Flagged → Control
  | .done => .done
  | .response => .response
  | .data => .data
  | .streams => .streams

theorem Geometry.flagRange (g : Geometry p b) : inside b.state (b.connection+72) 8 ∧
    (b.connection+72).toNat % 8 = 0 :=
  ⟨g.connectionRead (i := 72) (by decide),g.connectionAligned (d := 72) (by decide) (by decide)⟩

def retireClear (b : Buffers) (m : Bytes) :=
  Quic.StreamFree.Registered.written m (b.connection+224) 0xffffffffffffffff

theorem retireWrite (p : Profile) (b : Buffers) : writes p b (b.connection+224) 8 :=
  .inl ⟨⟨b.connection+224,8⟩,by simp [Buffers.changed],includes (Nat.le_refl 8)⟩

def clearValue (c : Flagged) (flags : UInt64) := (flags &&& (~~~c.control.mask)).toBitVec

def clearFlags (b : Buffers) (c : Flagged) (flags : UInt64) (m : Bytes) :=
  Quic.StreamFree.Registered.written m (b.connection+72) (clearValue c flags)

theorem flagWrite (p : Profile) (b : Buffers) : writes p b (b.connection+72) 8 :=
  .inl ⟨⟨b.connection+72,8⟩,by simp [Buffers.changed],includes (Nat.le_refl 8)⟩

theorem Installed.flagValue (bank : Installed p b m t slots) (g : Geometry p b)
    (data : wordAt m (b.connection+72) = flags.toBitVec) :
    wordAt t (b.connection+72) = flags.toBitVec :=
  (sameWord g.state g.flagRange.1 (fun _ => bank.state g)).trans data

theorem Installed.cleared (bank : Installed p b m t slots) (g : Geometry p b)
    {c : Flagged} (store : u = clearFlags b c flags t) :
    Installed p b (clearFlags b c flags m) u slots :=
  bank.writeState g g.flagRange.1 store

theorem clearedFlags (b : Buffers) (c : Flagged) (flags : UInt64) (m : Bytes) :
    wordAt (clearFlags b c flags m) (b.connection+72) = clearValue c flags :=
  wordWritten _ _ _

theorem ControlData.cleared (data : ControlData b m) (g : Geometry p b)
    (c : Flagged) (flags : UInt64) : ControlData b (clearFlags b c flags m) := by
  intro j h
  refine (wordPreserved _ _ _ _ ?_).trans (data j h)
  have addr : (b.connection+72).toNat = b.connection.toNat + 72 :=
    offset_nat (subvalid g.state g.connRange) (d := 72) (w := 8) (by change 72+8 ≤ 2520;decide) (by decide)
  have ptr : (j.ptr b).toNat = b.connection.toNat + j.source :=
    offset_nat (subvalid g.state g.connRange) (d := j.source) (w := 8) (by change _ ≤ 2520;cases j <;> decide) (by decide)
  rw [addr,ptr]
  cases j <;> simp only [Field.source] <;> omega

end Quic.AppFrames.Registered
