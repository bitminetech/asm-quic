import Expected.QuicOnClientHelloSelection
import Proofs.QuicOnClientHelloRequired
import Proofs.QuicOnClientHelloSpan

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)

variable {p : Profile} {b : Buffers} {m t : Bytes} {d : Nat}

theorem Geometry.sessionWord (g : Geometry p b) (fit : d + 8 ≤ 8176) :
    inside b.session (b.tls + BitVec.ofNat 64 d) 8 :=
  inside_offset g.session (d := d) fit (by decide)

theorem Geometry.sessionPos (g : Geometry p b) (fit : d + 8 ≤ 8176) :
    (b.tls + BitVec.ofNat 64 d).toNat = b.tls.toNat + d :=
  offset_nat g.session (d := d) (w := 8) fit (by decide)

theorem Geometry.sessionAligned (g : Geometry p b) (fit : d + 8 ≤ 8176) (al : d % 8 = 0) :
    (b.tls + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  rw [g.sessionPos fit,Nat.add_mod,g.tlsAlign,al]

theorem Unpublished.retry (h : Unpublished p b m t) (g : Geometry p b) :
    sentRetry b m = (wordAt t (b.tls+16) != 0) := by
  have fit := g.sessionWord (d := 16) (by decide)
  have val := subvalid g.session fit
  have eq : wordAt t (b.tls+16) = wordAt m (b.tls+16) := by
    apply congrArg (BitVec.ofNat 64)
    apply Quic.StreamDropRx.readLE_agree
    intro i hi
    have live := offset_in g.session fit hi
    have addr : (b.tls+16+BitVec.ofNat 64 i).toNat = (b.tls+16).toNat+i :=
      offset_nat val (d := i) (w := 1) hi (by decide)
    rw [← addr]
    exact h _ (fun hit => g.sessionStack _ (submem (Geometry.scratchStack _ _) hit) live)
      (fun hit => g.stageApart _ hit live)
  rw [eq];rfl

theorem selectionWords (g : Geometry p b) (m : Bytes) (choice : Selection) :
    let out := selectedBytes b m choice
    wordAt out (b.tls+8) = groupWord choice ∧
    wordAt out (b.tls+632) = keyWord b choice ∧
    wordAt out (b.tls+640) = lengthWord choice := by
  let group := written m (b.tls+8) (groupWord choice)
  let key := written group (b.tls+632) (keyWord b choice)
  let out := written key (b.tls+640) (lengthWord choice)
  have loc : (b.tls+8).toNat = b.tls.toNat + 8 := g.sessionPos (d := 8) (by decide)
  have ptr : (b.tls+632).toNat = b.tls.toNat + 632 := g.sessionPos (d := 632) (by decide)
  have len : (b.tls+640).toNat = b.tls.toNat + 640 := g.sessionPos (d := 640) (by decide)
  change wordAt out _ = _ ∧ wordAt out _ = _ ∧ wordAt out _ = _
  unfold out key group
  rw [wordPreserved _ _ _ (b.tls+8) (by omega),wordPreserved _ _ _ (b.tls+8) (by omega),
    wordPreserved _ _ _ (b.tls+632) (by omega),wordWritten,wordWritten,wordWritten]
  exact ⟨rfl,rfl,rfl⟩

theorem keyOffset (g : Geometry p b) {key : Share} (fit : key.offset + key.count ≤ b.input.size) :
    (keyWord b (.accept key)).toNat = b.start.toNat + key.offset - b.stateBase.toNat ∧
    b.stateBase + keyWord b (.accept key) = b.start + BitVec.ofNat 64 key.offset := by
  have start := g.stateStart
  have limit := g.ordered
  simp only [Buffers.input] at fit
  have addr : (b.start+BitVec.ofNat 64 key.offset).toNat = b.start.toNat+key.offset := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show key.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [keyWord]
  constructor
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),addr]
  · bv_omega

end Quic.OnClientHello.Registered
