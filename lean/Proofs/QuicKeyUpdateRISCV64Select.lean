import Proofs.QuicKeyUpdateRISCV64Prefix
import Proofs.QuicKeyUpdateRISCV64Role
import Proofs.QuicKeyUpdateRISCV64Tx
import Proofs.QuicKeyUpdateRISCV64Reload
import Proofs.QuicKeyUpdateRISCV64End
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


open Quic.ExpandLabel (collect_eq)

def setupLog (p : Placement) (base : Address) (s : RAMMachine) :=
  (againLog base s ++ roleLog p base s) ++ txLog base s

theorem setupBound (p : Placement) (base : Address) (s : RAMMachine) :
    (setupLog p base s).length ≤ 15 := by
  unfold setupLog againLog roleLog txLog
  split <;> simp

def Selected (p : Placement) (base : Address) (s t u : RAMMachine) :=
  Path base t (setupLog p base s) u ∧ HasWord u 19 (conn s+1336) ∧
    Outside (bottom s) 1984 (view p t).byteAt (view p u).byteAt ∧
    Quic.ExpandLabel.collect (view p u).byteAt (tmp s) 16 = read (pointers base s) 1688 16 (view p t).byteAt

def Restored (p : Placement) (base : Address) (s t u : RAMMachine) :=
  Path base t (reloadLog base s) u ∧ Change (bottom s) 1984 (pointers base s) 1688 16
    (view p t).byteAt (view p u).byteAt ∧
    read (pointers base s) 1688 16 (view p u).byteAt = Quic.ExpandLabel.collect (view p t).byteAt (tmp s) 16

theorem selectTx (e : Entry p base s perm) (r : Sealed p base s t u .server) :
    ∃ v, Selected p base s u v ∧ ReadyTx p base s v := by
  obtain ⟨x,first,m1,h,pos,block⟩ := donePath e r.toResident r.pos r.block r.idx
  obtain ⟨y,pick,m2,h2,pos2,block2,src⟩ := choose e h pos block
  obtain ⟨v,issue,ready,keep,stable,hp⟩ := txPath e h2 pos2 block2 src
  rw [sameBytes p (m2.trans m1)] at stable hp
  exact ⟨v,⟨(first.trans pick).trans issue,keep,stable,hp⟩,ready⟩

theorem refresh (e : Entry p base s perm) (r : Selected p base s t u) (run : AfterTx p base s u v) :
    ∃ x, Restored p base s v x ∧ ReadyNext p base s x := by
  have block : HasWord v 19 (conn s+1336) := run.2.2.1.trans r.2.1
  obtain ⟨x,path,ready,keep,hp⟩ := reloadPath e run.1 run.2.1 block
  exact ⟨x,⟨path,keep,hp⟩,ready⟩

theorem txPreserves (e : Entry p base s perm) (run : AfterTx p base s t u) :
    Quic.ExpandLabel.collect (view p u).byteAt (tmp s) 16 =
      Quic.ExpandLabel.collect (view p t).byteAt (tmp s) 16 := by
  apply collect_eq
  intro j hj
  have low := e.lower
  have sn := stackNat e
  have tmpNat : (tmp s).toNat = (stackPointer s).toNat - 160 + 112 :=
    (offset_nat _ _ (by omega)).trans (by rw [sn])
  have inside : within (tmp s) 32 (atByte (tmp s) j) :=
    Quic.HkdfExtract.inside (by omega) (by omega)
  apply run.2.2.2.frame
  · have below : (stack s-1632).toNat = (stackPointer s).toNat-160-1632 :=
      lowNat e (n:=1632) (by decide)
    unfold within at *
    omega
  · rw [Quic.DeriveKeys.length]
    exact fun h => (e.inputs.span (i:=1656) (k:=48) (by decide) (by decide)).apart _ h (e.inputs.scratch _ inside)

end Quic.KeyUpdate.RISCV64
