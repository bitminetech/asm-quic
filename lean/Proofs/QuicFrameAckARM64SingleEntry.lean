import Proofs.QuicFrameAckSingleSlots
import Proofs.QuicTPReadARM64Vget

namespace Quic.FrameAck.ARM64.Decoder
open Quic.Baseline (Region)
open Quic.Vget Quic.Vget.ARM64
open Quic.FrameAck.Registered
open Quic.HeapFree.Registered (inside)

theorem entry {p : Quic.Put24.Contract.Profile} {b : Buffers} {base : Word} {s : Arm64.State}
    (g : Geometry p b) (pc : s.pc = base) (live : s.status = .Running)
    (sp : s.sp = b.fp p) (ret : (s.readReg64 (.gpr 30)).toNat % 4 = 0)
    (arg : input s = b.slot p) (count : availablePtr s = b.slot p + 8)
    (out : output s = b.slot p + 16) (bound : (available s).toNat ≤ 8)
    (image : HasImage base s.mem) (code : (Region.mk base imageBytes.length).Valid)
    (sep : (b.stack p).Disjoint ⟨base,imageBytes.length⟩)
    (read : ∀ v n, inside (b.scratch p) v n → 0 < n → n ≤ 8 → s.mem.canRead v n = true)
    (write : ∀ v, inside (b.scratch p) v 8 → s.mem.canWrite v 8 = true) : Entry base s := by
  obtain ⟨wire,capacity,result,_,_,io,co⟩ := g.decoder bound
  have valid := (g.decoderCode code sep).1
  refine ⟨image,pc,live,by rw [sp,g.fp_aligned],ret,code,
    by rw [arg]; exact wire,by rw [count]; exact capacity,by rw [out]; exact result,
    by rw [out]; exact valid,by rw [arg,out]; exact io,
    by rw [out,count]; exact co,?_,?_,?_,?_⟩
  · rw [count]
    exact read _ _ (g.slot_part (i := 8) (by decide) (by decide)).1 (by decide) (by decide)
  · intro i hi
    rw [arg]
    exact read _ _ (g.slot_part (i := i) (by omega) (by omega)).1 (by decide) (by decide)
  · rw [out]
    exact write _ (g.slot_part (i := 16) (by decide) (by decide)).1
  · rw [out,relativeAddress,BitVec.add_assoc]
    exact write _ (g.slot_part (i := 24) (by decide) (by decide)).1

end Quic.FrameAck.ARM64.Decoder
