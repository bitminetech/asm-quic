import Proofs.QuicInitialInstallRISCV64Select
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


def rxReloadLog (base : Address) (s : RAMMachine) :=
  [touch base 88 false (slot s 27) 8,quiet base 90]

theorem rxReload (e : Entry p base s perm) (h : Held p base s t done) (pos : At p base s t 88) :
    ∃ u, Path base t (rxReloadLog base s) u ∧ Held p base s u done ∧ At p base s u 138 ∧
      HasWord u 10 (rd p t (slot s 27)) := by
  obtain ⟨path,a⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 216 site88
    (d:=slot s 27) rfl (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  have obs : observe (offset base 88) 88 t = touch base 88 false (slot s 27) 8 := by
    rw [show slot s 27 = reg t .x2+216 by rw [reg2 h.sp];rfl];rfl
  rw [obs] at path
  obtain ⟨q,b⟩ := a.go e 48 site90 (dest:=138) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  exact ⟨_,path.trans q,(heldSet a h (by decide)).jump,b,(written a (by decide)).jump⟩

def txReloadLog (base : Address) (s : RAMMachine) :=
  [touch base 178 false (slot s 27) 8,quiet base 180]

theorem txReload (e : Entry p base s perm) (h : Held p base s t done) (pos : At p base s t 178) :
    ∃ u, Path base t (txReloadLog base s) u ∧ Held p base s u done ∧ At p base s u 228 ∧
      HasWord u 10 (rd p t (slot s 27)) := by
  obtain ⟨path,a⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 216 site178
    (d:=slot s 27) rfl (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  have obs : observe (offset base 178) 178 t = touch base 178 false (slot s 27) 8 := by
    rw [show slot s 27 = reg t .x2+216 by rw [reg2 h.sp];rfl];rfl
  rw [obs] at path
  obtain ⟨q,b⟩ := a.go e 48 site180 (dest:=228) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  exact ⟨_,path.trans q,(heldSet a h (by decide)).jump,b,(written a (by decide)).jump⟩
end Quic.InitialInstall.RISCV64
