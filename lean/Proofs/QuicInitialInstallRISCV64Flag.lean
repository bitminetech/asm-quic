import Proofs.QuicInitialInstallRISCV64Reload
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}


def flagLog (base a : Address) :=
  [touch base 228 false a 8,quiet base 232,touch base 236 true a 8]

theorem flagPath (e : Entry p base s perm)
    (h : Held p base s t (reference (input (pointers base s) (count p s) (view p s).byteAt)).keys)
    (pos : At p base s t 228) (res : HasWord t 10 v) :
    ∃ u, Path base t (flagLog base (conn s+344)) u ∧ Written p base s u v ∧
      Post (bottom s) 2272 (pointers base s) (count p s) (view p s).byteAt (view p u).byteAt := by
  let a := conn s+344
  have ok : writeAt p s a 8 := .inr ⟨rfl,rfl⟩
  have addr : a + sign_extend (m:=64) (0 : BitVec 12) = a := BitVec.add_zero _
  have al : a.toNat % 8 = 0 := by have := e.connAligned;simp [a,BitVec.toNat_add];omega
  obtain ⟨p1,a1⟩ := pos.load8 e h.space (.inr (valid 18 (by decide))) 5 (valid 5 (by decide))
    0 site228 addr (.inl ok) al
  let val := mappedBytes (view p t) a 8
  let t1 := set t (offset base 232) 5 val
  obtain ⟨p2,a2⟩ := a1.ori e (written a1 (by decide)) (valid 5 (by decide)) 3 site232
  let t2 := set t1 (offset base 236) 5 (val ||| 3)
  have ptr : HasWord t2 18 a := (h.space.keep (by decide)).keep (by decide)
  obtain ⟨p3,a3⟩ := a2.store8 e ptr (written a2 (by decide))
    (.inr (valid 18 (by decide))) (.inr (valid 5 (by decide))) 0 site236 addr ok al
  let u := store p t2 (offset base 240) a 8 (val ||| 3)
  have events : [observe (offset base 228) 228 t] ++
      ([observe (offset base 232) 232 t1] ++ [observe (offset base 236) 236 t2]) =
      flagLog base a := by
    simp only [observe,flagLog,reg18 ptr,reg18 h.space,BitVec.add_zero] <;> rfl
  have away (x : Address) (far : ¬within a 8 x) : (view p u).byteAt x = (view p t).byteAt x := by
    apply outside e ok
    rintro i hi rfl
    have bound : a.toNat + 8 ≤ 2^64 := by
      have full : a.toNat + 496 ≤ 2^64 := e.buffers.space.bound
      omega
    exact far (Quic.HkdfExtract.inside bound hi)
  refine ⟨u,?_,⟨a3,((h.sp.keep (by decide)).keep (by decide)).stored,
    ((res.keep (by decide)).keep (by decide)).stored,?_⟩,?_⟩
  · change Path base t (flagLog base a) u
    rw [← events];exact p1.trans (p2.trans p3)
  · intro j hj
    refine Eq.trans ?_ (h.slots j hj)
    apply mapped_agrees
    intro k hk
    apply away
    intro hit
    apply e.buffers.space.apart _ ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 8 ≤ 496) _)⟩
    change within _ _ (atByte (atByte (stack s) (8*j)) k)
    rw [plus];exact narrow e ((floor e).absolute (by omega))
  · apply finish e.buffers h.data.progress
    · rw [← wordRead,← wordRead];exact storedWord e ok _
    · exact away

#print axioms flagPath
end Quic.InitialInstall.RISCV64
