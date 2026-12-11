import Models.QuicDetectLossARM64
import Models.QuicDetectLossX86_64

namespace Quic.DetectLoss

theorem armImageDecodes :
    (ARM64.words.map fun word => (Arm64.decode word).isSome).all id = true := by
  decide +kernel

theorem x86ImageDecodes :
    let positions := Artifact.offsets .linuxX86
    let ends := positions.drop 1 ++ [Artifact.x86Image.length]
    (positions.zip ends).all (fun (start, stop) =>
      (X86_64.decode (Artifact.x86Image.drop start)).map X86.Instr.len == some (stop - start)) =
      true := by
  decide +kernel

end Quic.DetectLoss
