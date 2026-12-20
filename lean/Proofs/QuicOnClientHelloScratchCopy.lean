import Expected.QuicSigalgsOkBaseline
import Proofs.QuicOnClientHelloRemember
import Expected.QuicAlpnLibp2pBaseline

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.TPWrite.Registered (ByteWrite)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire)

def plus (v : Address) (i : Nat) := v + BitVec.ofNat 64 i

theorem plus_next (v : Address) (i : Nat) : plus v i + 1 = plus v (i+1) := by
  rw [plus,plus,BitVec.ofNat_add,BitVec.add_assoc];rfl

@[simp] theorem plus_zero (v : Address) : plus v 0 = v := by simp [plus]

def Copied (b : Buffers) (m : Bytes) (payload : Wire) (n : Nat) :=
  ∀ i, i < n → ∀ hi : i < payload.length, m (plus b.stage i).toNat = payload[i]

variable {p : Profile} {b : Buffers} {m t : Bytes} {cur : Address}
  {payload xs : Wire} {i : Nat} {x : UInt8}

theorem Geometry.stage_byte (g : Geometry p b) (pos : i < 4080) :
    inside b.staging (plus b.stage i) 1 ∧ b.staging.Contains (plus b.stage i) ∧
    (plus b.stage i).toNat = b.stage.toNat+i := by
  have fit : i+1 ≤ b.staging.size := Nat.le_trans pos (show 4080 ≤ 4096 by decide)
  have addr : (plus b.stage i).toNat = b.stage.toNat+i :=
    offset_nat g.staging fit (by decide)
  refine ⟨?_,?_,addr⟩
  · simp only [inside,Buffers.staging,addr];omega
  · simp only [Region.Contains,Buffers.staging,addr];omega

theorem Geometry.stage_write (g : Geometry p b) (pos : i < 4080) :
    Writable p b (plus b.stage i) := .inr (.inr (.inl (g.stage_byte pos).2.1))

theorem Span.payloadByte (h : Span b m cur (payload ++ xs)) (hi : i < payload.length) :
    inside b.input (plus cur i) 1 ∧ m (plus cur i).toNat = payload[i] := by
  obtain ⟨_,ok,_,value⟩ := h.location (i := i) (by rw [List.length_append];omega)
  rw [List.getElem_append_left hi] at value
  exact ⟨ok,value⟩

theorem Copied.next (h : Copied b m payload i) (g : Geometry p b)
    (len : payload.length ≤ 4080) (hi : i < payload.length)
    (store : ByteWrite m t (plus b.stage i) payload[i]) :
    Copied b t payload (i+1) := by
  intro j hj live
  rw [store]
  by_cases eq : j = i
  · subst j;rw [if_pos rfl]
  · have diff : plus b.stage j ≠ plus b.stage i := by
      intro same
      have e := congrArg BitVec.toNat same
      rw [(g.stage_byte (i := j) (by omega)).2.2,(g.stage_byte (i := i) (by omega)).2.2] at e
      omega
    rw [if_neg diff,h j (by omega) live]

theorem stage_change (g : Geometry p b) (hi : i < 4080) (store : ByteWrite m t (plus b.stage i) x) :
    Unpublished p b m t ∧
    (∀ v : Address, (b.scratch p).Contains v → t v.toNat = m v.toNat) ∧
    (∀ d, d+8 ≤ frame p → wordAt t (cell p b d) = wordAt m (cell p b d)) := by
  have same (v : Address) (miss : ¬ b.staging.Contains v) : t v.toNat = m v.toNat := by
    rw [store,if_neg (fun eq : v = plus b.stage i => miss (eq.symm ▸ (g.stage_byte hi).2.1))]
  have stack (v : Address) (hit : (b.scratch p).Contains v) : t v.toNat = m v.toNat :=
    same _ (g.workApart v (submem (Geometry.scratchStack p b) hit))
  refine ⟨fun v _ => same v,stack,?_⟩
  intro d fit
  have ok : inside (b.scratch p) (cell p b d) 8 := g.frameWord fit (by decide)
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro j hj
  have addr : (cell p b d + BitVec.ofNat 64 j).toNat = (cell p b d).toNat + j :=
    offset_nat (Quic.StreamFree.Registered.subvalid g.scratch ok) (d := j) (w := 1) hj (by decide)
  rw [← addr]
  exact stack _ (offset_in g.scratch ok hj)

theorem Copied.slice (h : Copied b m payload payload.length)
    (read : Address → BitVec 8) (access : ∀ v : Address, UInt8.ofNat (read v).toNat = m v.toNat) :
    AlpnLibp2p.slice read b.stage payload.length = payload := by
  have aux (n i : Nat) (sum : n+i = payload.length) :
      AlpnLibp2p.slice read (plus b.stage i) n = payload.drop i := by
    induction n generalizing i with
    | zero =>
      rw [AlpnLibp2p.slice,List.drop_eq_nil_of_le (by omega)]
    | succ n ih =>
      have ok : i < payload.length := by omega
      rw [AlpnLibp2p.slice,plus_next,ih (i+1) (by omega),access,h i (by omega) ok]
      exact (List.drop_eq_getElem_cons ok).symm
  simpa using aux payload.length 0 rfl

theorem Copied.signatureSlice (h : Copied b m payload payload.length)
    (read : Address → BitVec 8) (access : ∀ v : Address, UInt8.ofNat (read v).toNat = m v.toNat) :
    SigalgsOk.slice read b.stage payload.length = payload := by
  have aux (n i : Nat) (sum : n+i = payload.length) :
      SigalgsOk.slice read (plus b.stage i) n = payload.drop i := by
    induction n generalizing i with
    | zero =>
      rw [SigalgsOk.slice,List.drop_eq_nil_of_le (by omega)]
    | succ n ih =>
      have ok : i < payload.length := by omega
      rw [SigalgsOk.slice,plus_next,ih (i+1) (by omega),access,h i (by omega) ok]
      exact (List.drop_eq_getElem_cons ok).symm
  simpa using aux payload.length 0 rfl

end Quic.OnClientHello.Registered
