import Models.QuicVlenX86_64

namespace Quic.Vlen.X86_64

theorem decode_image : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map X86.Instr.len).scanl Nat.add 0 = offsets ++ [bytes.length] := by
  decide +kernel

#print axioms decode_image
#print axioms offsets_cover_image
end Quic.Vlen.X86_64
