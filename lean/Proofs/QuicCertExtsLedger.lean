import Proofs.QuicCertExtsResultSlots

namespace Quic.CertExts.Registered

open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {orig m q : Bytes} {input body : Input}
  {base pos : Nat} {st : ScanState} {rows : Directory}

def hostKey : Key := libp2pOid.data.toList

theorem isHost (ext : Extension) : (ext.oid == libp2pOid) = true ↔ key ext = hostKey := by
  change (ext.oid.data == libp2pOid.data) = true ↔ _
  simp [key,hostKey]

def Consistent (s : ScanState) :=
  (s.result.found = true → hostKey ∈ s.seen) ∧ (s.result.found = false → s.result = reject)

theorem Consistent.initial (start : Nat) : Consistent (.initial start) := by
  exact ⟨by intro h;contradiction,fun _ => rfl⟩

theorem Consistent.add (u : Consistent st) (v : Der.Value) (ext : Extension) :
    Consistent (st.add v ext) := by
  unfold Consistent ScanState.add
  simp only [isHost,List.mem_append,List.mem_singleton]
  split
  · rename_i h
    exact ⟨fun _ => .inl (u.1 h),fun bad => by simp [h] at bad⟩
  · split
    · rename_i h
      exact ⟨fun _ => .inr h.symm,fun bad => by contradiction⟩
    · exact ⟨fun bad => by contradiction,fun _ => rfl⟩

theorem Consistent.result (u : Consistent st) (v : Der.Value) (ext : Extension)
    (fresh : key ext ∉ st.seen) :
    (st.add v ext).result =
      if key ext = hostKey then ⟨true,st.cursor+v.encoded.size-ext.value.size,st.cursor+v.encoded.size⟩
      else st.result := by
  simp only [ScanState.add,isHost]
  cases f : st.result.found
  · simp [u.2 f]
  · have ne : key ext ≠ hostKey := by intro h;exact fresh (h.symm ▸ u.1 f)
    simp [ne]

theorem allowedKey (ext : Extension) :
    allowed ext = if key ext = hostKey then true else !ext.critical || ExtUnderstood.understood (key ext) := by
  by_cases same : key ext = hostKey
  · simp [allowed,(isHost ext).mpr same,same]
  · have diff : (ext.oid == libp2pOid) = false := by
      exact Bool.eq_false_iff.mpr (fun h => same ((isHost ext).mp h))
    rw [if_neg same];simp [allowed,diff,key]

theorem afterKey {o : Der.Value} {i : Input} {n : Nat} {ext : Extension}
    (h : afterOID o i n = some ext) : ext.oid = o.content := by
  unfold afterOID at h
  split at h <;> try contradiction
  all_goals
    revert h
    cases e : next i n <;> simp only [Option.bind_none,Option.bind_some] <;> intro h <;> try contradiction
    split at h
    · split at h <;> try contradiction
      unfold dataField at h
      revert h
      cases next i _ <;> simp only [Option.bind_none,Option.bind_some] <;> intro h <;> try contradiction
      split at h <;> try contradiction
      cases h;rfl
    · split at h <;> try contradiction
      cases h;rfl

structure Ledger (p : Profile) (b : Buffers) (orig m : Bytes) (input : Input) (base : Nat)
    (body : Input) (pos : Nat) (st : ScanState) (rows : Directory) : Prop where
  scan : Scan p b orig m input base body pos st
  consistent : Consistent st
  keys : rows.map Prod.snd = st.seen
  locations : Locations p b m rows

theorem Ledger.work (h : Ledger p b orig m input base body pos st rows)
    (g : Geometry p b) (delta : Work p b m q) : Ledger p b orig q input base body pos st rows :=
  ⟨h.scan.work g delta,h.consistent,h.keys,h.locations.work delta⟩

theorem Ledger.length (h : Ledger p b orig m input base body pos st rows) :
    rows.length = st.seen.length := by rw [←h.keys,List.length_map]

end Quic.CertExts.Registered
