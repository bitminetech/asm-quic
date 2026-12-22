import Expected.QuicFrameAckRISCV64SingleEntry
import Proofs.QuicFrameAckSingleSlots
import Proofs.QuicTPReadRISCV64Vget

noncomputable section
namespace Quic.FrameAck.RISCV64.Decoder
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget Quic.Vget.RISCV64
open Quic.FrameAck.Registered
open Quic.HeapFree.Registered (inside)

theorem entry {b : Buffers} {c : Quic.Vget.RISCV64.Context}
    (g : Geometry .linuxRV b) (env : Environment c)
    (pc : c.initial.regs.get? .PC = some c.base)
    (ra : c.initial.regs.get? .x1 = some c.target)
    (r10 : c.initial.regs.get? .x10 = some c.input)
    (r11 : c.initial.regs.get? .x11 = some c.capacity)
    (r12 : c.initial.regs.get? .x12 = some c.output)
    (r2 : c.initial.regs.get? .x2 = some c.stack)
    (sp : c.stack = b.fp .linuxRV)
    (arg : c.input = b.slot .linuxRV) (count : c.capacity = b.slot .linuxRV + 8)
    (out : c.output = b.slot .linuxRV + 16) (bound : (available c).toNat ≤ 8)
    (sep : (b.stack .linuxRV).Disjoint ⟨c.base,imageBytes.length⟩)
    (read : ∀ v n, inside (b.scratch .linuxRV) v n → 0 < n → n ≤ 8 → c.scope v n (.Load .Data)) :
    Entry c := by
  obtain ⟨wire,capacity,result,io,co,_,_⟩ := g.decoder bound
  have valid := (g.decoderCode env.codeRegion sep).2
  refine ⟨env.platform,env.wordRAM,env.codeScope,?_,?_,pc,r10,r11,r12,ra,r2,
    env.baseAligned,env.targetAligned,by rw [sp,g.fp_aligned],
    by rw [arg]; exact wire.1,by rw [count]; exact capacity.1,by rw [out]; exact result.1,
    by rw [arg]; exact wire.2,by rw [count]; exact capacity.2,by rw [out]; exact result.2,
    env.codeRegion,env.physicalRegion,by rw [arg,out]; exact io,by rw [count,out]; exact co,
    by rw [out]; exact valid,env.outputUnprotected,env.misa,env.supervisor,env.machine,
    env.privilege,env.statusReg,env.mp,env.modeGrant,env.unmaskedInput,env.unmaskedCapacity,
    env.readInput,env.readCapacity,env.writeWidth,env.writeValue,env.fetchAt⟩
  · intro i hi
    rw [arg]
    exact read _ _ (g.slot_part (i := i) (by omega) (by omega)).1 (by decide) (by decide)
  · rw [count]
    exact read _ _ (g.slot_part (i := 8) (by decide) (by decide)).1 (by decide) (by decide)

end Quic.FrameAck.RISCV64.Decoder
