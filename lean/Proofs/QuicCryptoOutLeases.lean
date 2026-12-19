import Proofs.QuicCryptoOutDescriptor

namespace Quic.CryptoOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes Heap)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.TlsAppend (atOffset suffixKey prefixSize imageLength capacity)

variable {p : Profile} {b : Buffers} {x : Input} {m : Bytes} {i : Nat}

abbrev Buffers.tls (b : Buffers) (x : Input) := b.state + BitVec.ofNat 64 x.request.transcript
abbrev Buffers.key (b : Buffers) (p : Profile) (x : Input) := b.appendKey p x.request x.used

structure Leases (p : Profile) (b : Buffers) (x : Input) : Prop where
  full : TlsAppend.AlignedGeometry p (b.key p x)
  body : TlsAppend.Geometry p (suffixKey p (b.key p x))
  tls : inside b.arena (b.tls x) (8 + capacity)
  count : inside b.arena (b.tls x) 8
  align : (b.tls x).toNat % 8 = 0
  pos : (b.tls x).toNat = b.state.toNat + x.request.transcript

theorem Agrees.leases (a : Agrees b m x) (g : Geometry p b) : Leases p b x := by
  obtain ⟨v⟩ := a.valid
  have ok : ∃ h : Heap x.arena b.extent, Layout h x.request := by
    rw [a.extent];exact ⟨v.heap,v.layout⟩
  obtain ⟨h,layout⟩ := ok
  have size : x.request.count ≤ b.msgSize := by rw [a.size];exact v.fits
  have span := (fields layout).2.2
  have fit : x.request.transcript + 8 ≤ b.extent := by omega
  exact ⟨g.appendGeo layout size _,g.bodyGeo layout size _,g.tlsInside layout,
    inside_offset g.state fit (by decide),g.tlsAligned layout,
    offset_nat g.state (w := 8) fit (by decide)⟩

theorem Geometry.sourceAt (g : Geometry p b) (hi : i < b.msgSize) :
    inside b.source (atOffset b.msg i) 1 :=
  inside_offset g.sourceValid hi (by decide)

theorem Leases.writeAt (a : Leases p b x) (g : Geometry p b) (hi : i < capacity) :
    inside b.arena (atOffset (b.tls x) (8+i)) 1 :=
  subinside a.tls (inside_offset (subvalid g.state a.tls) (by change 8+i+1 ≤ 8+capacity;omega) (by decide))

theorem Geometry.prefixAt (g : Geometry p b) (hi : i < prefixSize p) :
    Executable p b (atOffset b.append i) := by
  have ok : i < (b.appendCode p).size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  exact ⟨b.appendCode p,by simp [Buffers.images],
    Quic.HeapAlloc.Registered.offset_in g.appendCode
      (show inside (b.appendCode p) b.append (b.appendCode p).size from ⟨Nat.le_refl _,Nat.le_refl _⟩) ok⟩

theorem Geometry.bodyAt (g : Geometry p b) (hi : i < imageLength p) :
    Executable p b (atOffset (atOffset b.append (prefixSize p)) i) :=
  ⟨b.appendCode p,by simp [Buffers.images],
    Quic.HeapAlloc.Registered.offset_in g.appendCode g.suffixInside hi⟩

end Quic.CryptoOut.Registered
