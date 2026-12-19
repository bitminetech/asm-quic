import Proofs.QuicCryptoOutTranscript

namespace Quic.CryptoOut.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.TlsAppend (atOffset countRegion destination dst)
open Quic.StreamFree.Registered (submem subvalid)
attribute [local irreducible] Input.used HeapAlloc.readLE

variable {p : Profile} {b : Buffers} {x : Input} {m n prior : Bytes} {i : Nat} {v : Address}

theorem Leases.addr (l : Leases p b x) (go : x.Proceed) (g : Geometry p b)
    (hi : i < x.request.count) :
    (atOffset (dst (b.key p x)) i).toNat =
      b.state.toNat + (x.request.transcript + 8 + x.used + i) := by
  have fit := (x.enough_iff.mp go.1).1
  have ok : 8 + x.used + i < 8 + TlsAppend.capacity := by omega
  rw [TlsAppend.at_dst]
  change (atOffset (b.tls x) (8 + x.used + i)).toNat = _
  rw [TlsAppend.offset_nat (subvalid g.state l.tls) ok,l.pos]
  omega

theorem Leases.dest (l : Leases p b x) (go : x.Proceed) (g : Geometry p b)
    (h : (destination (b.key p x)).Contains v) :
    ∃ i < x.request.count, v = atOffset (dst (b.key p x)) i := by
  have valid : (TlsAppend.stateRegion (b.key p x)).Valid := subvalid g.state l.tls
  have pos : 0 < (b.key p x).count := Nat.pos_of_ne_zero (by
    intro zero
    change _ ≤ _ ∧ _ < _ + (b.key p x).count at h
    rw [zero,Nat.add_zero] at h
    exact Nat.not_lt_of_le h.1 h.2)
  exact TlsAppend.at_offset_of_inside (TlsAppend.dst_valid valid (transcriptFits go) pos) h

theorem Leases.notTouched (l : Leases p b x) (go : x.Proceed) (g : Geometry p b)
    (away : ¬ b.arena.Contains v) :
    ¬ (countRegion (b.key p x)).Contains v ∧ ¬ (destination (b.key p x)).Contains v := by
  refine ⟨fun h => away (submem l.count h),?_⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := l.dest go g h
  exact away (submem l.tls (TlsAppend.destination_inside
    (k := b.key p x) (subvalid g.state l.tls) (transcriptFits go) hi))

theorem Appended.outside (h : Appended p b x m n) (l : Leases p b x) (go : x.Proceed)
    (g : Geometry p b) (away : ¬ b.arena.Contains v) : n v.toNat = m v.toNat :=
  (l.notTouched go g away).elim (h.kept v)

theorem Appended.mirror (h : Appended p b x m n) (l : Leases p b x) (g : Geometry p b)
    (d : Descriptor p b x m) (src : Mirror b.msgSize (view m b.msg) x.msg)
    (extent : x.request.count ≤ b.msgSize) : Mirror b.extent (view n b.state) (recorded x) := by
  intro i hi
  by_cases count : x.request.transcript ≤ i ∧ i < x.request.transcript + 8
  · exact OnOpenStream.word_eq (h.countLE d.good l) (by omega)
  have dev : ¬ (x.request.transcript ≤ i ∧ i < x.request.transcript + 8) := count
  unfold recorded store Write.apply
  dsimp only
  rw [if_neg dev]
  unfold append
  split
  next hit =>
    let j := i - (x.request.transcript + 8 + x.used)
    have less : j < x.request.count := by unfold j;omega
    have bound := Nat.lt_of_lt_of_le less extent
    have copy := h.copy j less
    rw [l.addr d.good g less,TlsAppend.offset_nat g.sourceValid bound,
      show x.request.transcript + 8 + x.used + j = i by unfold j;omega] at copy
    exact copy.trans (src j bound)
  next miss =>
    let v := atOffset b.state i
    have pos : v.toNat = b.state.toNat + i := TlsAppend.offset_nat g.state hi
    have notCount : ¬ (countRegion (b.key p x)).Contains v := by
      change ¬ ((b.tls x).toNat ≤ v.toNat ∧ v.toNat < (b.tls x).toNat + 8)
      rw [pos,l.pos];omega
    have notDst : ¬ (destination (b.key p x)).Contains v := by
      intro hv
      obtain ⟨j,hj,eq⟩ := l.dest d.good g hv
      have atj := congrArg BitVec.toNat eq
      rw [l.addr d.good g hj,pos] at atj
      omega
    have keep := h.kept v notCount notDst
    rw [pos] at keep
    exact keep.trans (d.arena i hi)

end Quic.CryptoOut.Registered
