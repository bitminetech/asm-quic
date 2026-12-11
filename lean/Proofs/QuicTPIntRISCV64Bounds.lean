import Expected.QuicTPIntRISCV64Bounds
import Proofs.QuicTPIntRISCV64Call
import Proofs.QuicTPIntReference
import Proofs.QuicVputReference

namespace Quic.TPInt.RISCV64
open Quic.RISCV64.LinuxRAM

private theorem widthBound (v : Address) : Quic.Vput.widthClass v ≤ 8 := by
  unfold Quic.Vput.widthClass
  split <;> try decide
  split <;> try decide
  split <;> decide

private theorem widthFuel (c : Quic.Vlen.RISCV64.EntryContext) : Quic.Vlen.RISCV64.fuel c ≤ 12 := by
  unfold Quic.Vlen.RISCV64.fuel
  split <;> try decide
  split <;> try decide
  split <;> decide

private theorem writerFuel (c : Quic.Vput.RISCV64.EntryContext) : Quic.Vput.RISCV64.fuel c ≤ 62 := by
  have w := widthBound (Quic.Vput.RISCV64.value c)
  unfold Quic.Vput.RISCV64.fuel
  dsimp only
  repeat' split
  all_goals omega

private theorem copyFuelBound (v : CopyMaterial) : copyFuel v ≤ 6+7*v.wire.length := by
  have tailLen : (copyByteData v).wire.length = v.wire.length - 8*copyWords v := by simp [copyByteData]
  unfold copyFuel
  rw [tailLen]
  by_cases aligned : copyMask v.pointers = 0
  · rw [if_pos aligned]
    have words : copyWords v ≤ v.wire.length := by
      rw [copyWords,if_pos aligned]
      omega
    omega
  · rw [if_neg aligned]
    omega

private theorem stageBound (p : CallPlan) (s : RAMMachine) (base : Address) (e : CallEntry s base p) (i : Fin 3) :
    stageFuel i (p.stage i) ≤ 138 := by
  obtain ⟨bound,entry⟩ := e.stages i
  have packets : (p.stage i).material.wire.length ≤ 8 := by
    rw [entry.bytes,stageWire,List.length_map,Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length]
    exact widthBound (p.stage i).data.value
  have writer := writerFuel (p.stage i).leaf
  have copy := copyFuelBound (p.stage i).material
  unfold stageFuel
  split <;> omega

theorem bounds_equal : BoundsExpected := by
  intro s base p e
  refine ⟨(call_equal base s p e).1,?_⟩
  have s0 := stageBound p s base e 0
  have s1 := stageBound p s base e 1
  have s2 := stageBound p s base e 2
  have width := widthFuel p.width
  have finalCopy := copyFuelBound p.finish.payload
  have bytes : p.finish.payload.wire.length ≤ 17 := by
    rw [e.wire,List.length_map]
    exact (reference_equal (UInt64.ofBitVec p.input.id) (UInt64.ofBitVec p.input.value)
      (UInt64.ofBitVec p.input.capacity) e.validID e.validValue).2.2.2.1
  unfold callFuel
  split <;> omega

end Quic.TPInt.RISCV64
