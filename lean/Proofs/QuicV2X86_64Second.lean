import Proofs.QuicV2X86_64Copy

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.TPInt.X86_64 (read_write_word)
variable {os : OS} {a : Call os} {s t : Cpu} {x : Nat}

def suffix (a : Call os) := (a.bytes.drop a.key.first).take 8

theorem arguments (e : Copy a x (clipped a.key) s) (more : a.key.first < a.key.extent.toNat) :
    let t := callCpu a.key s
    Enter a t 139 ∧ Arguments a.key t (fp a.key+40) (fp a.key+48) (count a.key) ∧
    t.mem.readSize .q (fp a.key+72) = cursor a.key ∧
    wireBytes (count a.key) t.mem.read (fp a.key+40) = suffix a ∧
    Quic.Vget.width (count a.key) t.mem.read (fp a.key+40) = a.key.second := by
  let t := callCpu a.key s
  have size := a.size
  have bound := a.clipBound
  have cap (i : Nat) (hi : i ≤ 144) (lo : 8 ≤ i) :
      t.mem.readSize .q (relativeAddress (fp a.key) i) =
      s.mem.readSize .q (relativeAddress (fp a.key) i) := by
    have h := readOther s.mem (fp a.key) i 0 (a.key.base+139) (by omega) (by omega)
    rw [show relativeAddress (fp a.key) 0 = fp a.key by simp [relativeAddress]] at h
    exact h
  have placed (i : Nat) (hi : i < clipped a.key) :
      t.mem.read (relativeAddress (fp a.key+40) i) =
      a.s.mem.read (relativeAddress a.key.wire (a.key.first+i)) := by
    apply Eq.trans _ (e.placed _ hi)
    apply writeOther
    intro j hj
    change j < 8 at hj
    have h := disjoint (fp a.key) 40 0 8 8 (by decide) (by decide) (by decide) i (by omega) j hj
    simpa [relativeAddress] using h
  have w : Work a t.mem := by
    have h := e.work.put 0 (by decide) (a.key.base+139)
    change Work a (s.mem.writeSize .q (fp a.key) (a.key.base+139))
    simpa [relativeAddress] using h
  have pos : 0 < clipped a.key := by unfold clipped;omega
  have nz : count a.key ≠ 0 := fun eq => by rw [eq] at size;change 0 = _ at size;omega
  refine ⟨⟨rfl,e.run,e.stable,rfl,read_write_word ..,rfl,w,by decide⟩,
    ⟨rfl,rfl,(cap 48 (by decide) (by decide)).trans e.size,?_,a.grants.length,?_,?_,?_,?_⟩,
    (cap 72 (by decide) (by decide)).trans e.saved,?_,?_⟩
  · obtain ⟨align,valid⟩ := a.grants.staged
    refine ⟨align,?_⟩
    change (fp a.key+40).toNat + 8 ≤ 2^64 at valid
    change (fp a.key+40).toNat + (count a.key).toNat ≤ 2^64
    omega
  · exact disjoint _ 56 40 16 _ (by decide) (by omega) (by omega)
  · exact disjoint _ 56 48 16 8 (by decide) (by decide) (by decide)
  · intro i hi
    have can : Canon (fp a.key) 152 := a.grants.stack
    have h := can (40+i) (by omega)
    rw [← shift] at h
    exact h
  · intro i hi
    have can : Canon (fp a.key) 152 := a.grants.stack
    have h := can (48+i) (by omega)
    rw [← shift] at h
    exact h
  · exact Decode.staged_bytes size (fun i hi => placed i (by omega))
  · have same := placed 0 pos
    simp [relativeAddress] at same
    change Quic.Vget.width _ t.mem.read _ = if a.key.first < a.key.extent.toNat then
      2 ^ ((a.s.mem.read (relativeAddress a.key.wire a.key.first)).toNat / 64) else 0
    rw [Quic.Vget.width,if_neg nz,if_pos more]
    exact congrArg (fun b : BitVec 8 => 2 ^ (b.toNat / 64)) same

theorem Work.pair {m : Mem} (w : Work a m) (n v : Val) :
    Work a (putPair a.key m n v) :=
  (w.put 56 (by decide) n).put 64 (by decide) v

theorem pairReads (k : Public) (m : Mem) (n v : Val) :
    (putPair k m n v).readSize .q (fp k+56) = n ∧
    (putPair k m n v).readSize .q (fp k+64) = v ∧
    (putPair k m n v).readSize .q (fp k+72) = m.readSize .q (fp k+72) :=
  ⟨(readOther _ _ 56 64 _ (by decide) (by decide)).trans (read_write_word ..),read_write_word ..,
    (readOther _ _ 72 64 _ (by decide) (by decide)).trans (readOther _ _ 72 56 _ (by decide) (by decide))⟩

theorem consumed (a : Call os) (x y : Nat) (good : result a.bytes = .ok (a.key.first+a.key.second,x,y)) :
    BitVec.ofNat 64 a.key.second + cursor a.key ≠ 0 ∧
    BitVec.ofNat 64 a.key.second + cursor a.key - a.key.wire =
      BitVec.ofNat 64 (a.key.first+a.key.second) := by
  have len : a.bytes.length = a.key.extent.toNat := by simp [Call.bytes,wireBytes]
  have bound := result_width _ _ _ _ good
  have room : a.key.wire.toNat + a.key.extent.toNat < 2^64 := a.owned.extent
  rw [BitVec.add_comm,cursor,relativeAddress,BitVec.add_assoc,← BitVec.ofNat_add]
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.key.first+a.key.second < 2^64),
      Nat.mod_eq_of_lt (by omega : a.key.wire.toNat+(a.key.first+a.key.second) < 2^64)] at h
    change _ = 0 at h
    omega
  · rw [BitVec.add_comm,BitVec.add_sub_cancel]

end Quic.V2.X86_64
