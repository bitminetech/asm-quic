import Proofs.QuicAppPendingX86_64Decode
import Expected.QuicAppPendingX86_64Baseline

namespace Quic.AppPending.X86_64

open X86
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.X86_64 (OS)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private def widthAt (off : Nat) : Nat := widths[sites.idxOf off]!

private theorem sliceCertificate :
    (List.range image.length).all (fun i => widthAt i + i ≤ image.length &&
      decide (decode ((List.range (widthAt i)).map fun j => image[i+j]!) = decode (image.drop i))) = true := by
  decide +kernel

theorem fetchExact {base : Val} {s : Cpu} {off : Nat} {inst : Instr}
    (loaded : Loaded base s.mem) (pc : s.rip = address base off) (fit : off < 2^64)
    (decoded : decode (image.drop off) = some inst) :
    off < image.length ∧ fetchInstruction base s = some inst := by
  have within : off < image.length := by
    by_cases h : off < image.length
    · exact h
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at decoded
      contradiction
  have all := (List.all_eq_true.mp sliceCertificate) off (List.mem_range.mpr within)
  obtain ⟨width, same⟩ := Bool.and_eq_true_iff.mp all
  have size : widthAt off + off ≤ image.length := of_decide_eq_true width
  have equal : decode ((List.range (widthAt off)).map fun j => image[off+j]!) =
      decode (image.drop off) := of_decide_eq_true same
  refine ⟨within, ?_⟩
  have sub : (s.rip - base).toNat = off := by
    rw [pc, address, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  unfold fetchInstruction
  rw [sub]
  change decode ((List.range (widthAt off)).map fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) = _
  have rows : (List.range (widthAt off)).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (List.range (widthAt off)).map (fun j => image[off+j]!) := by
    apply List.map_congr_left
    intro j hj
    have jb := List.mem_range.mp hj
    rw [pc, show address (address base off) j = address base (off + j) by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc], loaded _ (by omega)]
  rw [rows, equal, decoded]

theorem imageSize (os : OS) : imageExtent os.profile = image.length := by
  cases os <;> decide +kernel

theorem stackSize (os : OS) : os.profile.stack = 8 := by
  cases os <;> decide

end Quic.AppPending.X86_64
