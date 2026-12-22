import Expected.QuicInitialDeriveMemory
import Proofs.QuicInitialDeriveReference
import Proofs.QuicDeriveKeysMemory

namespace Quic.InitialDerive
open Quic.HkdfExtract (Addr within atByte plus inside)
open Quic.ExpandLabel (Reader Span collect collect_eq collect_size collect_split)
open Quic.DeriveKeys (subspan slice pos)
variable {lo prk tmp a : Addr} {size n depth i : Nat} {p : Args} {m t u : Reader}
  {done : List UInt8} {side : Side}

theorem inputSize (p : Args) (n : Nat) (m : Reader) : (input p n m).length = n :=
  collect_size _ _ _

theorem Buffers.id (g : Buffers lo size p) (hn : n ≤ 20) :
    Span lo size (atByte p.cid 8) n :=
  slice g.cid (by decide) (by omega) (Nat.le_refl _)

theorem Buffers.expand (g : Buffers lo size p)
    (key : Span a depth prk 32) (dest : Span a depth tmp 32)
    (sub : ∀ b, within a depth b → within lo size b) (k : Side) :
    Quic.ExpandLabel.Buffers a depth (InitialDerive.expand p prk tmp k) := by
  have pool : Span a depth p.pool 60 :=
    ⟨g.pool.bound,fun b hb w => g.pool.apart b hb (sub b w)⟩
  refine ⟨by change (9 : Addr).toNat ≤ 32;decide,by change (0 : Addr).toNat ≤ 32;decide,
    by change (32 : Addr).toNat ≤ 64;decide,key,?_,⟨?_,?_⟩,dest⟩
  · exact slice (k:=9) pool (by cases k <;> decide) (by cases k <;> decide) (Nat.le_refl depth)
  · change (0 : Addr).toNat + 0 ≤ 2^64
    decide
  · intro b h
    change within 0 0 b at h
    simp [within] at h

theorem Buffers.derive (g : Buffers lo size p) (le : depth ≤ size)
    (mem : Workspace lo size prk tmp) (key : Span lo depth tmp 32) (k : Side) :
    Quic.DeriveKeys.Buffers lo depth (InitialDerive.derive p tmp k) := by
  refine ⟨key,slice (k:=48) g.output (by cases k <;> decide) (by cases k <;> decide) le,
    slice (k:=22) g.pool (by decide) (by decide) le,?_⟩
  intro b hb
  change within (atByte p.dst k.start) 48 b at hb
  have out : within p.dst 96 b := by
    rw [within,pos g.output.bound (by cases k <;> decide)] at hb
    have : k.start + 48 ≤ 96 := by cases k <;> decide
    unfold within
    omega
  refine ⟨fun w => g.output.apart b out (mem.secret b w),?_⟩
  change ¬within (atByte p.pool 38) 22 b
  rw [within,pos g.pool.bound (by decide)]
  have := (g.separate b out).1
  unfold within at this
  omega

theorem Progress.pool (h : Progress lo size p m t done) (g : Buffers lo size p)
    (le : done.length ≤ 96) (bytes : collect m p.pool 60 = literals) :
    collect t p.pool 60 = literals := by
  refine (collect_eq ?_).trans bytes
  intro i hi
  exact h.frame _ (g.pool.away hi) (subspan le (fun w => (g.separate _ w).1 (inside g.pool.bound hi)))

theorem label (bytes : collect m p.pool 60 = literals) (k : Side) :
    collect m (atByte p.pool k.offset) 9 = k.label := by
  have split : k.offset + (9 + (60 - (k.offset+9))) = 60 := by cases k <;> decide
  have part : (literals.drop k.offset).take 9 = k.label := by cases k <;> decide
  rw [← split,collect_split,collect_split m (atByte p.pool k.offset)] at bytes
  rw [← part,← bytes]
  simp only [List.drop_left' (collect_size m p.pool k.offset),
    List.take_left' (collect_size m (atByte p.pool k.offset) 9)]

theorem packetLabels (bytes : collect m p.pool 60 = literals) :
    collect m (atByte p.pool 38) 22 = Quic.DeriveKeys.labels := by
  have part : literals.drop 38 = Quic.DeriveKeys.labels := by decide
  rw [show 60 = 38+22 by decide,collect_split] at bytes
  rw [← part,← bytes,List.drop_left' (collect_size m p.pool 38)]

end Quic.InitialDerive
