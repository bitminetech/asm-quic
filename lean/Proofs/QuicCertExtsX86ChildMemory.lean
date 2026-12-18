import Proofs.QuicCertExtsX86PolicyStage
import Proofs.QuicCertExtsX86Stage
import Proofs.QuicCertExtsEffects
import Proofs.QuicCertExtsX86Retain
import Expected.QuicCertExtsX86Machine

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem derMemory (e : Loaded load a) (f : Framed a s) {j : Site} {i : Nat} {bs : List UInt8}
    (mem : t.mem = Quic.DerNext.X86_64.specMemory (derKey os.profile a.b j i bs) s.mem) :
    Framed a t ∧ bytes t.mem =
      derEffect os.profile a.b (bytes s.mem) (DerNext.results (derKey os.profile a.b j i bs)).2 := by
  unfold Quic.DerNext.X86_64.specMemory at mem
  cases value : (DerNext.results (derKey os.profile a.b j i bs)).2 with
  | none =>
    rw [value] at mem
    change t.mem = s.mem at mem
    unfold Framed
    rw [mem]
    exact ⟨f,rfl⟩
  | some v =>
    obtain ⟨tag,start,stop⟩ := v
    rw [value] at mem
    dsimp only [derKey] at mem
    rw [Buffers.slotAdd,Buffers.slotAdd] at mem
    let u := { s with mem := s.mem.writeSize .q (a.b.slot os.profile 16) tag }
    obtain ⟨f1,b1⟩ := store_at e f (t := u) (w := tag)
      (.inr (e.geometry.slotInside (off := 16) (n := 8) (by decide) (by decide)).1) rfl
    let z := { u with mem := u.mem.writeSize .q (a.b.slot os.profile 24) start }
    obtain ⟨f2,b2⟩ := store_at e f1 (t := z) (w := start)
      (.inr (e.geometry.slotInside (off := 24) (n := 8) (by decide) (by decide)).1) rfl
    obtain ⟨f3,b3⟩ := store_at e f2 (t := t) (w := stop)
      (.inr (e.geometry.slotInside (off := 32) (n := 8) (by decide) (by decide)).1) mem
    rw [b3,b2,b1]
    exact ⟨f3,rfl⟩

end Quic.CertExts.X86_64
