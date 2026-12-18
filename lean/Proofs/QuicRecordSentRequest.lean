import Proofs.QuicRecordSentArena
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}

structure RequestWord (b : Buffers) (v : Address) (d : Nat) : Prop where
  span : d + 8 ≤ 144
  hit : inside b.input v 8
  aligned : v.toNat % 8 = 0
  pos : v.toNat = b.request.toNat + d

theorem Geometry.requestWord (g : Geometry p b) (span : d + 8 ≤ 144) (al : d % 8 = 0) :
    RequestWord b (b.request + BitVec.ofNat 64 d) d := by
  have pos : (b.request + BitVec.ofNat 64 d).toNat = b.request.toNat + d :=
    offset_nat g.event span (by decide)
  exact ⟨span,inside_offset g.event span (by decide),by have := g.requestAlign; omega,pos⟩

theorem RequestWord.read {v} (f : RequestWord b v d) (g : Geometry p b)
    (input : Agrees b orig x)
    (same : ∀ v : Address, b.input.Contains v → m v.toNat = orig v.toNat) :
    wordAt m v = BitVec.ofNat 64 (readLE x.request d 8) := by
  rw [wordAt,f.pos]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  rw [Nat.add_assoc]
  have lt : d + i < 144 := by have := f.span; omega
  have pos : (b.request + BitVec.ofNat 64 (d+i)).toNat = b.request.toNat + (d+i) :=
    offset_nat g.event (d := d+i) (w := 1) lt (by decide)
  have h := same (b.request + BitVec.ofNat 64 (d+i))
    (offset_in g.event (a := b.request) (w := 144) ⟨Nat.le_refl _,Nat.le_refl _⟩ lt)
  rw [pos] at h
  exact h.trans (input.request _ lt)

theorem Geometry.zeroWord (g : Geometry p b) : RequestWord b b.request 0 := by
  simpa using g.requestWord (d := 0) (by decide) (by decide)

end Quic.RecordSent.Registered
