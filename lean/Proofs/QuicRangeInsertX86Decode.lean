import Expected.QuicRangeInsertX86Decode

namespace Quic.RangeInsert.X86_64
open X86

theorem decode_image : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

theorem image_partition : PartitionExpected := by
  unfold PartitionExpected
  decide +kernel

theorem fetch_instruction : FetchExpected := by
  intro base s loaded i pc
  have mapped : (List.range image.length).map (fun j => UInt8.ofBitVec (s.mem.read (addr base j))) = image := by
    apply List.ext_getElem
    · simp
    · intro j h hj
      simp [List.getElem_map, List.getElem_range, loaded j hj, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hj]
  have boundAll : ∀ k : Fin offsets.length, offsets[k.val] < 2^64 := by decide +kernel
  have bounds := boundAll i
  have sub : addr base offsets[i.val] - base = BitVec.ofNat 64 offsets[i.val] := by
    unfold addr
    bv_omega
  unfold fetch
  rw [mapped, pc, sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounds]
  have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
  dsimp only at atSite
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
  exact Option.some.inj atSite

end Quic.RangeInsert.X86_64
