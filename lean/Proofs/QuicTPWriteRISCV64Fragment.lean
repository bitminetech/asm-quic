import Proofs.QuicTPWriteRISCV64Material

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {i : Fin 3} {x : Address} {n : Nat} {bs : List (BitVec 8)}

theorem fragmentPC (base : Address) (i : Fin 3) :
    writerResultPC base i 4 = selectPC base (writerResultStage i) 0 := by
  have eq : ∀ j : Fin 3, writerResultOffset j 4 = selectOffset (writerResultStage j) 0 := by decide +kernel
  rw [writerResultPC,selectPC,eq]

theorem fragmentSource (z : Environment a) (j : Nat) (hj : j < 8) :
    a.physical (temp a.b 168 + BitVec.ofNat 64 j) =
      Vput.wireAddress (a.physical (temp a.b 160)) j := by
  have eq : temp a.b 168 + BitVec.ofNat 64 j =
      temp a.b 160 + BitVec.ofNat 64 (8+j) := by
    rw [temp,temp,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    rw [← Nat.add_assoc]
  rw [eq,z.contiguous (8+j) (by omega)]
  rfl

theorem WriterReturn.copy (h : WriterReturn a i t) (z : Environment a) (small : bs.length ≤ 8)
    (wire : ∀ j (hj : j < bs.length), t.mem[(Vput.wireAddress
        (a.physical (temp a.b 160)) j).toNat]? = some bs[j]) (x : Address) (n : Nat) :
    CopyStart a (writerResultStage i) (fragment a n bs)
      (stageCopyStart t (a.b.child .integer) i (operands a x (cursor a.b n)) (fragment a n bs)) := by
  refine ⟨h.result _ 4,?_,?_,?_,?_,?_⟩
  · exact (read_put _ _ _).trans (congrArg some (fragmentPC _ i))
  · simp (disch := decide) only [stageCopyStart,writerResultState,writerResultBefore,
      read_put_other,read_put,stageResultData,operands,fragment,material]
  · simp (disch := decide) only [stageCopyStart,writerResultState,writerResultBefore,
      read_put_other,read_put,stageResultData,operands,fragment,material]
    <;> rfl
  · simp (disch := decide) only [stageCopyStart,writerResultState,writerResultBefore,
      read_put_other,read_put,stageResultData,operands,fragment,material]
  · intro j hj
    change j < bs.length at hj
    change t.mem[(a.physical (temp a.b 168 + BitVec.ofNat 64 j)).toNat]? = some bs[j]
    rw [fragmentSource z j (by omega)]
    exact wire j hj

theorem Loaded.cursorFree (e : Loaded l a) (z : Environment a) :
    ∀ j < 8, ∀ m < 16,
      (a.physical (temp a.b 176) + BitVec.ofNat 64 j).toNat ≠
        (a.physical (temp a.b 160) + BitVec.ofNat 64 m).toNat := by
  intro j hj m hm bad
  have d := e.localSlot (j := 176) (by decide) (by decide)
  rw [← e.writeLinear _ _ d.write _ hj,← z.contiguous _ hm] at bad
  have alias := e.writeInjective _ _ _ d.write _ hj (BitVec.eq_of_toNat_eq bad)
  have lo := Quic.HeapAlloc.Registered.offset_nat (d.valid e) (d := j) (w := 1) hj (by decide)
  have valid := Quic.StreamFree.Registered.subvalid e.geometry.scratch
    (e.inFrame (j := 160) (n := 16) (by decide) (by decide)).1
  have hi := Quic.HeapAlloc.Registered.offset_nat valid (d := m) (w := 1) hm (by decide)
  dsimp only at lo hi
  rw [alias,hi] at lo
  have := (e.inFrame (j := 160) (n := 16) (by decide) (by decide)).2
  have := (e.inFrame (j := 176) (n := 8) (by decide) (by decide)).2
  omega

end Quic.TPWrite.RISCV64
